//! Answers one benchmark question with Sorrel: `sorrel-bench FILE SECONDS`.
//!
//! It prints the best time in seconds, the peak memory in KiB, and the answer or a hash of it. The exit
//! code is 3 when Sorrel can't answer the question.
#![forbid(unsafe_code)]

mod expressions;
mod factors;
mod fields;
mod lattices;
mod matrices;
mod numbers;
mod polynomials;
mod primes;
mod question;
mod run;
mod several;

use question::Question;
use run::Run;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

fn seconds(text: &str) -> Result<Duration, String> {
    let seconds = text.parse().map_err(|_| format!("{text} is not a number"))?;
    Duration::try_from_secs_f64(seconds).map_err(|error| error.to_string())
}

/// The file with the question, and how long to measure.
fn arguments() -> Option<(PathBuf, Duration)> {
    let mut matches = clap::Command::new("sorrel-bench")
        .about("Answers one benchmark question with Sorrel")
        .arg(clap::arg!(<FILE> "the question").value_parser(clap::value_parser!(PathBuf)))
        .arg(clap::arg!(<SECONDS> "how long to measure").value_parser(seconds))
        .get_matches();
    Some((matches.remove_one("FILE")?, matches.remove_one("SECONDS")?))
}

fn main() -> ExitCode {
    let Some((path, time)) = arguments() else { return ExitCode::from(2) };
    let mut question = match Question::read(&path) {
        Ok(question) => question,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return ExitCode::from(2);
        }
    };
    let mut run = Run::new(time);
    let areas = [
        numbers::answer,
        fields::answer,
        polynomials::answer,
        matrices::answer,
        expressions::answer,
        several::answer,
        lattices::answer,
        factors::answer,
        primes::answer,
    ];
    if !areas.iter().any(|answer| answer(&mut question, &mut run)) {
        eprintln!("not supported yet: {}", question.operation);
        return ExitCode::from(3);
    }
    println!("{:.4e} {} {}", run.best, run.peak_memory, run.answer());
    ExitCode::SUCCESS
}
