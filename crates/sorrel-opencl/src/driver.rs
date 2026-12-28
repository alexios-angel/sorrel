//! The driver of the GPU, which is a C library with the interface of OpenCL 1.2.
//!
//! This is the only file with unsafe code. What it offers to the rest of the crate is safe: every list
//! is as long as the kernel needs, and lives until the GPU is done with it. The names, the types and the
//! numbers below come from the standard (Khronos, "The OpenCL Specification", version 3.0, 2020).

use crate::product::{COLUMNS, ROWS};
use libloading::Library;
use sorrel_base::{Error, Result};
use std::ffi::{CStr, c_char, c_void};
use std::fmt;
use std::mem::{ManuallyDrop, size_of, size_of_val};
use std::ops::Range;
use std::ptr::{null, null_mut};

const SOURCE: &str = include_str!("generated/matrix.cl");
const KERNEL: &CStr = c"matrix_tile";

/// Where the driver is. Each GPU's own driver is found by this one.
const LIBRARIES: &[&str] = if cfg!(windows) {
    &["OpenCL.dll"]
} else if cfg!(target_os = "macos") {
    &["/System/Library/Frameworks/OpenCL.framework/OpenCL"]
} else {
    &["libOpenCL.so.1", "libOpenCL.so"]
};

const DEVICE_TYPE_GPU: u64 = 4;
const DEVICE_NAME: u32 = 0x102b;
const PROGRAM_BUILD_LOG: u32 = 0x1183;
const WRITE_ONLY: u64 = 1 << 1;
const READ_ONLY: u64 = 1 << 2;
const COPY_FROM_HOST: u64 = 1 << 5;
const TRUE: u32 = 1;

/// Something that belongs to the driver.
type Raw = *mut c_void;
type Release = unsafe extern "system" fn(Raw) -> i32;
/// A function that the driver could call back. Sorrel never passes one.
type Callback = Option<unsafe extern "system" fn()>;

/// Declares the functions, and a way to get all of them from the library.
macro_rules! functions {
    ($($name:ident = $symbol:literal: fn($($type:ty),*) -> $result:ty;)*) => {
        /// The functions of the driver, with the types that the standard gives them.
        #[derive(Clone, Copy)]
        struct Functions {
            $($name: unsafe extern "system" fn($($type),*) -> $result,)*
        }

        impl Functions {
            /// Looks all of them up.
            fn find(library: &Library) -> std::result::Result<Functions, libloading::Error> {
                // SAFETY: a function has the type that the standard says, and these are copied from
                // there. They stay valid, because the library is never closed.
                Ok(unsafe { Functions { $($name: *library.get($symbol)?,)* } })
            }
        }
    };
}

functions! {
    platforms = c"clGetPlatformIDs": fn(u32, *mut Raw, *mut u32) -> i32;
    devices = c"clGetDeviceIDs": fn(Raw, u64, u32, *mut Raw, *mut u32) -> i32;
    device_info = c"clGetDeviceInfo": fn(Raw, u32, usize, Raw, *mut usize) -> i32;
    create_context = c"clCreateContext": fn(*const isize, u32, *const Raw, Callback, Raw, *mut i32) -> Raw;
    release_context = c"clReleaseContext": fn(Raw) -> i32;
    create_queue = c"clCreateCommandQueue": fn(Raw, Raw, u64, *mut i32) -> Raw;
    release_queue = c"clReleaseCommandQueue": fn(Raw) -> i32;
    create_program = c"clCreateProgramWithSource": fn(Raw, u32, *const *const c_char, *const usize, *mut i32) -> Raw;
    build_program = c"clBuildProgram": fn(Raw, u32, *const Raw, *const c_char, Callback, Raw) -> i32;
    build_info = c"clGetProgramBuildInfo": fn(Raw, Raw, u32, usize, Raw, *mut usize) -> i32;
    release_program = c"clReleaseProgram": fn(Raw) -> i32;
    create_kernel = c"clCreateKernel": fn(Raw, *const c_char, *mut i32) -> Raw;
    release_kernel = c"clReleaseKernel": fn(Raw) -> i32;
    set_argument = c"clSetKernelArg": fn(Raw, u32, usize, *const c_void) -> i32;
    create_buffer = c"clCreateBuffer": fn(Raw, u64, usize, Raw, *mut i32) -> Raw;
    release_buffer = c"clReleaseMemObject": fn(Raw) -> i32;
    run_kernel = c"clEnqueueNDRangeKernel":
        fn(Raw, Raw, u32, *const usize, *const usize, *const usize, u32, *const Raw, *mut Raw) -> i32;
    read_buffer = c"clEnqueueReadBuffer":
        fn(Raw, Raw, u32, usize, usize, Raw, u32, *const Raw, *mut Raw) -> i32;
    finish = c"clFinish": fn(Raw) -> i32;
}

/// Turns the code that a function gives into a result.
fn checked(code: i32, what: &str) -> Result<()> {
    if code == 0 {
        return Ok(());
    }
    Err(Error::unsupported(format!("{what} on this GPU (OpenCL error {code})")))
}

/// Something of the driver that is given back when nobody needs it any more.
struct Owned {
    raw: Raw,
    release: Release,
}

impl Owned {
    /// Takes what a function made, unless the function says in `code` that it failed.
    fn new(raw: Raw, release: Release, code: i32, what: &str) -> Result<Owned> {
        checked(code, what)?;
        if raw.is_null() { Err(Error::unsupported(what)) } else { Ok(Owned { raw, release }) }
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        // SAFETY: `raw` was made by the function that belongs to `release`, and is given back once.
        unsafe { (self.release)(self.raw) };
    }
}

// SAFETY: the standard allows calls from any thread, except that two threads must not set arguments of
// the same kernel. Each `Lists` has a kernel of its own, sets its arguments before anybody else has it,
// and never changes them.
unsafe impl Send for Owned {}
// SAFETY: as above.
unsafe impl Sync for Owned {}

/// A GPU with the program for products of matrices.
///
/// ```
/// use sorrel_opencl::Gpu;
/// match Gpu::new() {
///     Ok(gpu) => assert!(!gpu.name().is_empty()),
///     Err(error) => assert!(error.to_string().starts_with("not supported: ")),
/// }
/// ```
pub struct Gpu {
    // What was made last is given back first.
    program: Owned,
    queue: Owned,
    context: Owned,
    functions: Functions,
    name: String,
}

impl fmt::Debug for Gpu {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Gpu({})", self.name)
    }
}

impl Gpu {
    /// The first GPU of this computer, or an error if there is none or it has no driver.
    pub fn new() -> Result<Gpu> {
        let functions = open()?;
        let device = first_gpu(&functions)?;
        let name = name(&functions, device)?;
        let mut code = 0;
        // SAFETY: there is one device in the list, and `code` lives long enough. Without properties and
        // a callback, both are null.
        let raw =
            unsafe { (functions.create_context)(null(), 1, &device, None, null_mut(), &mut code) };
        let context = Owned::new(raw, functions.release_context, code, "a context")?;
        // SAFETY: the context is alive and was made for this device.
        let raw = unsafe { (functions.create_queue)(context.raw, device, 0, &mut code) };
        let queue = Owned::new(raw, functions.release_queue, code, "a queue")?;
        let program = build(&functions, &context, device)?;
        Ok(Gpu { program, queue, context, functions, name })
    }

    /// What the maker calls it.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Memory of the GPU for so many numbers, which are copied from a list if there is one.
    fn buffer(&self, length: usize, list: Option<&[u32]>) -> Result<Owned> {
        let (flags, start) = match list {
            Some(list) if list.len() >= length => {
                (READ_ONLY | COPY_FROM_HOST, list.as_ptr().cast_mut().cast())
            }
            Some(_) => return Err(Error::invalid("a list for the GPU is too short")),
            None => (WRITE_ONLY, null_mut()),
        };
        let bytes = length.saturating_mul(size_of::<u32>());
        let mut code = 0;
        // SAFETY: the list has at least so many bytes, and is copied before the function returns. With
        // these flags it is only read.
        let raw = unsafe {
            (self.functions.create_buffer)(self.context.raw, flags, bytes, start, &mut code)
        };
        Owned::new(raw, self.functions.release_buffer, code, "memory for these matrices")
    }
}

/// Opens a library that the system knows by this name.
#[cfg(not(windows))]
fn library(name: &str) -> std::result::Result<Library, libloading::Error> {
    // SAFETY: this runs the code with which the library starts itself. It is the one that the system has
    // for this purpose, and every program that uses the GPU does the same.
    unsafe { Library::new(name) }
}

/// Opens a library in the folder of the system. Windows would also look into the current folder, where
/// anybody could have put a file with this name.
#[cfg(windows)]
fn library(name: &str) -> std::result::Result<Library, libloading::Error> {
    use libloading::os::windows;
    // SAFETY: as for the other systems.
    unsafe { windows::Library::load_with_flags(name, windows::LOAD_LIBRARY_SEARCH_SYSTEM32) }
        .map(Library::from)
}

/// Opens the library and finds its functions.
fn open() -> Result<Functions> {
    let library = LIBRARIES.iter().find_map(|name| library(name).ok());
    let missing = || Error::unsupported("a GPU, because this computer has no OpenCL driver");
    // Drivers start threads of their own and don't expect to be closed, so this one stays open. Opening
    // it again gives the same one.
    let library = ManuallyDrop::new(library.ok_or_else(missing)?);
    Functions::find(&library)
        .map_err(|error| Error::unsupported(format!("this OpenCL driver ({error})")))
}

/// The first GPU of all drivers.
fn first_gpu(functions: &Functions) -> Result<Raw> {
    let mut platforms = [null_mut(); 16];
    let mut count = 0;
    // SAFETY: the list has 16 places, and `count` lives long enough.
    let code = unsafe { (functions.platforms)(16, platforms.as_mut_ptr(), &mut count) };
    let count = if code == 0 { platforms.len().min(count as usize) } else { 0 };
    let gpu = |&platform: &Raw| {
        let mut device = null_mut();
        // SAFETY: the platform is one of those that the driver gave, and there is room for one device.
        let code =
            unsafe { (functions.devices)(platform, DEVICE_TYPE_GPU, 1, &mut device, null_mut()) };
        (code == 0 && !device.is_null()).then_some(device)
    };
    let missing = || Error::unsupported("a GPU, because OpenCL finds none in this computer");
    platforms[..count].iter().find_map(gpu).ok_or_else(missing)
}

/// The name of a GPU.
fn name(functions: &Functions, device: Raw) -> Result<String> {
    let mut text = [0u8; 256];
    let start = text.as_mut_ptr().cast();
    // SAFETY: there is room for so many bytes, and the device is one that the driver gave.
    let code =
        unsafe { (functions.device_info)(device, DEVICE_NAME, text.len(), start, null_mut()) };
    checked(code, "a name")?;
    Ok(until_zero(&text))
}

/// The text up to the first zero, which is how text ends in C.
fn until_zero(text: &[u8]) -> String {
    let text = text.split(|&byte| byte == 0).next().unwrap_or_default();
    String::from_utf8_lossy(text).trim().to_string()
}

/// Lets the driver compile the kernel.
fn build(functions: &Functions, context: &Owned, device: Raw) -> Result<Owned> {
    let (text, length) = (SOURCE.as_ptr().cast(), SOURCE.len());
    let mut code = 0;
    // SAFETY: there is one text with its length, and the driver makes a copy.
    let raw = unsafe { (functions.create_program)(context.raw, 1, &text, &length, &mut code) };
    let program = Owned::new(raw, functions.release_program, code, "a program")?;
    // SAFETY: the program and the device belong to the same context. Without a callback, the function
    // returns when it is done.
    let code = unsafe {
        (functions.build_program)(program.raw, 1, &device, c"".as_ptr(), None, null_mut())
    };
    if code == 0 {
        return Ok(program);
    }
    let mut log = vec![0u8; 1 << 16];
    let start = log.as_mut_ptr().cast();
    // SAFETY: there is room for so many bytes. A longer log is an error, and leaves only zeros.
    unsafe {
        (functions.build_info)(program.raw, device, PROGRAM_BUILD_LOG, log.len(), start, null_mut())
    };
    Err(Error::unsupported(format!("this GPU, whose driver says: {}", until_zero(&log))))
}

/// Two matrices in strips on the GPU, and room for the tiles of their product.
pub(crate) struct Lists<'a> {
    kernel: Owned,
    out: Owned,
    /// The kernel uses them for as long as it lives.
    _inputs: [Owned; 2],
    gpu: &'a Gpu,
    /// How many tiles there are, down and across.
    tiles: [usize; 2],
}

impl<'a> Lists<'a> {
    /// Copies both matrices to the GPU. `sizes` are the tiles down and across, and the groups of eight
    /// places in each strip. `numbers` are p, the largest multiple of p up to 2^63, and 2^64 / p.
    pub(crate) fn new(
        gpu: &'a Gpu,
        [left, right]: [&[u32]; 2],
        [down, across, runs]: [usize; 3],
        [p, fold, reciprocal]: [u64; 3],
    ) -> Result<Lists<'a>> {
        // The kernel reads and writes these many numbers and no others.
        let size = |sides: [usize; 3]| sides.into_iter().fold(1, usize::saturating_mul);
        let left = gpu.buffer(size([down, runs, 8 * ROWS]), Some(left))?;
        let right = gpu.buffer(size([across, runs, 8 * COLUMNS]), Some(right))?;
        let out = gpu.buffer(size([down, across, ROWS * COLUMNS]), None)?;
        let mut code = 0;
        // SAFETY: the program was built, and the name ends with a zero.
        let raw =
            unsafe { (gpu.functions.create_kernel)(gpu.program.raw, KERNEL.as_ptr(), &mut code) };
        let kernel = Owned::new(raw, gpu.functions.release_kernel, code, "a kernel")?;
        let lists = Lists { kernel, out, _inputs: [left, right], gpu, tiles: [down, across] };
        let [left, right] = &lists._inputs;
        for (place, list) in [left, right, &lists.out].into_iter().enumerate() {
            lists.set(place, &list.raw)?;
        }
        for (place, x) in [across as u64, runs as u64, p, fold, reciprocal].iter().enumerate() {
            lists.set(3 + place, x)?;
        }
        Ok(lists)
    }

    /// Sets one argument of the kernel. The driver compares its size with what the kernel wants.
    fn set<T>(&self, place: usize, value: &T) -> Result<()> {
        let start = std::ptr::from_ref(value).cast();
        // SAFETY: `start` points to so many bytes, which are copied. This is only called while the lists
        // are made, so no other thread has this kernel.
        let code = unsafe {
            (self.gpu.functions.set_argument)(
                self.kernel.raw,
                place as u32,
                size_of_val(value),
                start,
            )
        };
        checked(code, "an argument of the kernel")
    }

    /// Finds some of the tiles, and waits until they are there.
    pub(crate) fn run(&self, [down, across]: [Range<usize>; 2]) -> Result<()> {
        if down.is_empty() || across.is_empty() {
            return Ok(());
        }
        if down.end > self.tiles[0] || across.end > self.tiles[1] {
            return Err(Error::invalid("there are no such tiles"));
        }
        // There is one work item for each column of a tile.
        let first = [across.start * COLUMNS, down.start];
        let count = [across.len() * COLUMNS, down.len()];
        let (queue, together) = (self.gpu.queue.raw, [COLUMNS, 1]);
        // SAFETY: all lists have two places. The work items are inside of the tiles for which `new` made
        // the lists, and the kernel stays inside of its tile. All of them live until `clFinish` returns.
        let code = unsafe {
            (self.gpu.functions.run_kernel)(
                queue,
                self.kernel.raw,
                2,
                first.as_ptr(),
                count.as_ptr(),
                together.as_ptr(),
                0,
                null(),
                null_mut(),
            )
        };
        checked(code, "running the kernel")?;
        // SAFETY: the queue is alive.
        checked(unsafe { (self.gpu.functions.finish)(queue) }, "waiting for the kernel")
    }

    /// All tiles, one row of tiles after the other.
    pub(crate) fn read(&self) -> Result<Vec<u32>> {
        let [down, across] = self.tiles;
        let mut out = vec![0u32; down * across * ROWS * COLUMNS];
        let (bytes, start) = (size_of_val(&out[..]), out.as_mut_ptr().cast());
        let (functions, queue) = (&self.gpu.functions, self.gpu.queue.raw);
        // SAFETY: the list has so many bytes, as many as the memory on the GPU. The function returns when
        // everything is copied, because it is told to wait.
        let code = unsafe {
            (functions.read_buffer)(
                queue,
                self.out.raw,
                TRUE,
                0,
                bytes,
                start,
                0,
                null(),
                null_mut(),
            )
        };
        checked(code, "reading the product")?;
        Ok(out)
    }
}
