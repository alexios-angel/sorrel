//! Which processors this build is for, and which build suits the processor that is there.

use pyo3::prelude::*;

/// The processors that this build of Sorrel is for.
///
/// "x86-64-v3" needs a processor with AVX2, and "x86-64" runs on every processor of that kind. The
/// package for x86-64 has both, and `import sorrel` takes the faster one that works. To get the
/// other one on any processor, set SORREL_BUILD=x86-64 before Python starts.
///
/// >>> import sorrel
/// >>> sorrel.build() in {"x86-64", "x86-64-v3", "aarch64"}
/// True
#[pyfunction]
pub fn build() -> &'static str {
    if cfg!(target_feature = "avx2") { "x86-64-v3" } else { name_without_features() }
}

fn name_without_features() -> &'static str {
    if cfg!(target_arch = "x86_64") { "x86-64" } else { std::env::consts::ARCH }
}

/// The fastest build that can run here.
#[pyfunction]
pub fn best_build() -> &'static str {
    // What Rust's compiler uses for x86-64-v3 beyond the features that come with AVX2.
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("avx2")
        && is_x86_feature_detected!("bmi1")
        && is_x86_feature_detected!("bmi2")
        && is_x86_feature_detected!("f16c")
        && is_x86_feature_detected!("fma")
        && is_x86_feature_detected!("lzcnt")
        && is_x86_feature_detected!("movbe")
    {
        return "x86-64-v3";
    }
    name_without_features()
}
