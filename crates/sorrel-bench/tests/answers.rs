//! Runs the program on small questions, and computes the hashes of the answers again.

use std::path::Path;
use std::process::Command;

/// A file in the format of `benchmarks/questions.py`, with 8 bytes for each number.
fn question(operation: &str, arguments: &[&[i64]]) -> Vec<u8> {
    let mut bytes = operation.as_bytes().to_vec();
    bytes.resize(32, 0);
    bytes.extend((arguments.len() as u64).to_le_bytes());
    for numbers in arguments {
        bytes.extend((numbers.len() as u64).to_le_bytes());
        bytes.extend(8u64.to_le_bytes());
        numbers.iter().for_each(|x| bytes.extend(x.to_le_bytes()));
    }
    bytes
}

/// What the judges print for a list of integers with at most one digit.
fn hash(numbers: &[i64]) -> String {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let mut put = |word: u64| {
        hash = (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        hash ^= hash >> 32;
    };
    for &x in numbers {
        put(2 * u64::from(x != 0) + u64::from(x < 0));
        if x != 0 {
            put(x.unsigned_abs());
        }
    }
    format!("{hash:016x}")
}

/// Starts the program. For another processor, `./platforms` says in EMULATOR what has to run it.
fn program() -> Command {
    let program = env!("CARGO_BIN_EXE_sorrel-bench");
    let emulator = std::env::var("EMULATOR").unwrap_or_default();
    let mut words = emulator.split_whitespace().chain([program]);
    let mut command = Command::new(words.next().unwrap());
    command.args(words);
    command
}

/// The exit code, and the last word of what the program printed.
fn ask(name: &str, bytes: &[u8]) -> (Option<i32>, String) {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, bytes).unwrap();
    let output = program().arg(path).arg("0.001").output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    (output.status.code(), text.split_whitespace().last().unwrap_or_default().to_string())
}

#[test]
fn signs_and_zeros_reach_the_hash() {
    let (a, b) = ([3, -5, 0, i64::MIN], [4, 1, 0, 0]);
    let right = |numbers: &[i64]| (Some(0), hash(numbers));
    assert_eq!(ask("sums", &question("ints_add", &[&a, &b])), right(&[7, -4, 0, i64::MIN]));
    assert_eq!(ask("dot", &question("ints_dot", &[&a, &b])), right(&[7]));
    assert_ne!(hash(&[-4]), hash(&[4]));
}

#[test]
fn bad_files_and_unknown_questions_have_their_own_exit_codes() {
    let whole = question("ints_add", &[&[1], &[2]]);
    assert_eq!(ask("short", &whole[..whole.len() - 1]).0, Some(2));
    assert_eq!(ask("unknown", &question("ints_guess", &[&[1]])).0, Some(3));
}

#[test]
fn the_areas_leave_the_questions_of_others_alone() {
    // These two are asked last, so every other area has seen the questions before.
    let smith = question("lattice_smith", &[&[2, 2], &[2, 4, 6, 8]]);
    assert_eq!(ask("smith", &smith), (Some(0), hash(&[2, 0, 0, 4])));
    let factors = question("intpoly_factor", &[&[-1, 0, 1]]);
    assert_eq!(ask("factors", &factors).0, Some(0));
}
