//! Sums as text.

/// Writes a sum as Python code. Each term is a coefficient and a product of powers, both as text; the
/// product may be empty.
///
/// ```
/// use sorrel_ring::sum_text;
/// let terms = [("1", "x**2"), ("-3/2", "x"), ("a + 1", "y"), ("-1", "")];
/// let text = sum_text(terms.map(|(a, b)| (a.to_string(), b.to_string())));
/// assert_eq!(text, "x**2 - 3*x/2 + (a + 1)*y - 1");
/// assert_eq!(sum_text([]), "0");
/// ```
pub fn sum_text(terms: impl IntoIterator<Item = (String, String)>) -> String {
    let mut out = String::new();
    for (coefficient, powers) in terms {
        let is_sum = coefficient.contains(' ');
        let (is_negative, size) = match coefficient.strip_prefix('-') {
            Some(size) if !is_sum => (true, size),
            _ => (false, &coefficient[..]),
        };
        out.push_str(match (out.is_empty(), is_negative) {
            (true, false) => "",
            (true, true) => "-",
            (false, false) => " + ",
            (false, true) => " - ",
        });
        out.push_str(&product_text(size, &powers, is_sum));
    }
    if out.is_empty() { "0".to_string() } else { out }
}

/// A product, with the denominator of a fraction at its end: 1/2 * x is a rounded number for Python, and
/// x/2 isn't.
fn product_text(size: &str, powers: &str, is_sum: bool) -> String {
    match size.split_once('/') {
        _ if is_sum && powers.is_empty() => format!("({size})"),
        _ if is_sum => format!("({size})*{powers}"),
        _ if powers.is_empty() => size.to_string(),
        Some(("1", below)) => format!("{powers}/{below}"),
        Some((above, below)) => format!("{above}*{powers}/{below}"),
        None if size == "1" => powers.to_string(),
        None => format!("{size}*{powers}"),
    }
}

/// A power as Python code, or nothing for the power 0.
///
/// ```
/// use sorrel_ring::power_text;
/// assert_eq!([0, 1, 2].map(|n| power_text("x", n)), ["", "x", "x**2"]);
/// ```
#[must_use]
pub fn power_text(variable: &str, exponent: usize) -> String {
    match exponent {
        0 => String::new(),
        1 => variable.to_string(),
        _ => format!("{variable}**{exponent}"),
    }
}
