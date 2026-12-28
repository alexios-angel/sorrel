//! Answers one benchmark question with Sorrel: `sorrel-bench FILE SECONDS`.
//!
//! It prints the best time in seconds, the peak memory in KiB, and the answer or a hash of it. The exit
//! code is 3 when Sorrel can't answer the question.
#![forbid(unsafe_code)]

mod fields;
mod matrices;
mod numbers;
mod polynomials;
mod question;
mod run;

use question::Question;
use run::Run;
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let [path, seconds] = &arguments[..] else {
        eprintln!("usage: sorrel-bench FILE SECONDS");
        return ExitCode::from(2);
    };
    let mut question = match Question::read(Path::new(path)) {
        Ok(question) => question,
        Err(error) => {
            eprintln!("{path}: {error}");
            return ExitCode::from(2);
        }
    };
    let seconds = seconds.parse().ok().and_then(|x| Duration::try_from_secs_f64(x).ok());
    let mut run = Run::new(seconds.unwrap_or_default());
    let areas = [numbers::answer, fields::answer, polynomials::answer, matrices::answer];
    if !areas.iter().any(|answer| answer(&mut question, &mut run)) {
        eprintln!("not supported yet: {}", question.operation);
        return ExitCode::from(3);
    }
    println!("{:.4e} {} {}", run.best, run.peak_memory, run.answer());
    ExitCode::SUCCESS
}
