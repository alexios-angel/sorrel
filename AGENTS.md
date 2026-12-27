# Instructions for AI assistants

- Run `./check` before you say that something works. CI runs the same script.
- A wrong answer is the worst fault that Sorrel can have. Mend it before anything else, and keep the
  question as a small test.
- When something is missing, refuse it by its name. Never return a guess. An answer that is only
  probably right, or that rests on an unproven conjecture, says so.
- Break new code on purpose, and see that a test notices.
- No input may make the library panic. Errors are a `Result`.
- Crates depend on each other one way only. The table is in `tests/test_crates.py`.
- No unsafe code, and no crate that compiles or links C. The same test holds the few exceptions.
- Code may be ported from FLINT, GMP and other projects under the LGPL-3.0-or-later or a permissive
  licence. The file keeps their copyright lines and says what was changed, and `NOTICE` gets a line.
  From programs that are only under the GPL, such as PARI and Sage, take ideas but no code.
- FLINT, PARI and others are for tests and comparisons. Sorrel never calls one.
- The benchmarks in `benchmarks/questions.py` are fixed. Add new ones, but never change or remove one.
- Change the README when a command or its behaviour changes.

## Commits

- Hooks check each commit. When one is refused, read every line of the list, mend the message or
  the code, and commit again. Never use `--no-verify`.
- Write `area: do x` as the subject, at most 75 characters. Then say why the change is made, and
  after that what it does, wrapped at 72.
- Write for a reader who has this repository and nothing else. Name no step of a plan, no file that
  git does not track, and nothing that was said in a conversation.
- One logical change to a commit. Do not add a `Signed-off-by` line.
- End with `Co-Authored-By: <your model and version> <noreply@your-maker>`. Name the model, not the
  tool that runs it.
