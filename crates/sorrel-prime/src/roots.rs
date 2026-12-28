//! Square roots modulo a prime.

use sorrel_word::Modulus;

/// A square root of `a` modulo an odd prime p, or nothing if `a` is no square.
///
/// This is the method of Tonelli and Shanks (Shanks, "Five number-theoretic algorithms", 1973):
/// with p - 1 = q 2^s for an odd q, a^((q + 1) / 2) is right up to a root of unity of order 2^s,
/// which powers of a non-square mend one bit at a time.
pub(crate) fn sqrt_mod_prime(a: u64, p: &Modulus) -> Option<u64> {
    let a = p.reduce(a);
    let minus_one = p.value() - 1;
    if a == 0 || p.value() == 2 {
        return Some(a);
    }
    if p.power(a, minus_one / 2) != 1 {
        return None;
    }
    let twos = minus_one.trailing_zeros();
    let odd = minus_one >> twos;
    // Half of all residues are no squares, so this ends soon for a prime.
    let z = (2..p.value()).find(|&z| p.power(z, minus_one / 2) == minus_one)?;
    let (mut order, mut c) = (twos, p.power(z, odd));
    let (mut t, mut root) = (p.power(a, odd), p.power(a, odd.div_ceil(2)));
    while t != 1 {
        // The least i with t^(2^i) = 1, which is below the order.
        let i = (1..order).find(|&i| p.power(t, 1 << i) == 1)?;
        let b = p.power(c, 1 << (order - i - 1));
        (order, c) = (i, p.mul(b, b));
        (t, root) = (p.mul(t, c), p.mul(root, b));
    }
    Some(root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_word::is_prime;

    #[test]
    fn all_residues_of_small_primes() {
        for p in (3..400).filter(|&p| is_prime(p)) {
            let modulus = Modulus::new(p).unwrap();
            for a in 0..p {
                let is_square = (0..p).any(|x| x * x % p == a);
                let root = sqrt_mod_prime(a, &modulus);
                assert_eq!(root.is_some(), is_square, "{a} mod {p}");
                assert!(root.is_none_or(|r| modulus.mul(r, r) == a), "{a} mod {p}");
            }
        }
    }

    #[test]
    fn large_primes_with_many_twos() {
        // 2^64 - 2^32 + 1 has p - 1 = (2^32 - 1) 2^32.
        for p in [18_446_744_069_414_584_321u64, 998_244_353, 18_446_744_073_709_551_557] {
            let modulus = Modulus::new(p).unwrap();
            for x in [2u64, 3, 12_345_678_901, p - 2] {
                let x = modulus.reduce(x);
                let a = modulus.mul(x, x);
                let r = sqrt_mod_prime(a, &modulus).unwrap();
                assert!(r == x || r == p - x, "{x} mod {p}");
            }
        }
    }
}
