//! Factors of expressions.
//!
//! What counts as a factor, and where numbers go, follows `_symbolic_factor_list`, `_generic_factor_list`,
//! `_sorted_factors` and `factor` in SymPy's `polys/polytools.py` (Copyright 2006-2023 SymPy Development
//! Team, BSD licence). Two things differ: a factor that is found twice is listed once, with the sum of the
//! exponents, and square-free parts have nothing in common even if they come from different factors.

use crate::node::{Constant, Expr, Kind};
use crate::polynomials::Polynomials;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Fraction;
use sorrel_mpoly::{Factorization, MPoly, MPolyRing};
use sorrel_ring::{Rationals, Ring};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

/// How an expression is taken apart.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, Factoring};
/// let limits = Limits::none();
/// let f = Expr::read("2*x**5 + 2*x**4*y + 4*x**3 + 4*x**2*y + 2*x + 2*y", &limits)?;
/// let factored = Factoring::default().apply(&f, &limits)?;
/// assert_eq!(factored.to_string(), "2*(x + y)*(x**2 + 1)**2");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Factoring {
    /// What counts as a variable. When nothing is given, everything does that isn't a number. Otherwise a
    /// part without any of these stays whole.
    pub generators: Vec<Expr>,
    /// Stop at parts without square factors, one for each exponent.
    pub square_free: bool,
    /// Don't bring sums to a common denominator first.
    pub keeps_sums: bool,
}

/// A product taken apart.
#[derive(Clone, Debug)]
pub struct FactorList {
    /// The number in front, or whatever has none of the given generators.
    pub unit: Expr,
    /// The polynomials with their exponents, in the order of SymPy.
    pub factors: Vec<(Polynomials, Expr)>,
}

/// One power in a product.
struct Power {
    base: Expr,
    exponent: Expr,
    /// The base as a polynomial, if it was read as one.
    polynomial: Option<Polynomials>,
}

/// The powers that were found so far.
struct Product<'a> {
    how: &'a Factoring,
    limits: &'a Limits,
    unit: Expr,
    powers: Vec<Power>,
    /// Where each base stands in the list: once with a number or a whole n as its exponent, and once with
    /// any other, as in `x**(n + 2)*x**y`.
    places: HashMap<(Expr, bool), usize>,
    /// How many polynomials were taken apart.
    count: usize,
}

/// Whether this is a number like 3, `I` or `1 + 2*I`.
fn is_number(e: &Expr) -> bool {
    e.as_number().is_some() || *e == Expr::constant(Constant::I) || e.complex_parts().is_some()
}

/// The part of a polynomial that has none of the given generators, and the rest.
fn split_content(polys: &Polynomials, limits: &Limits) -> Result<[MPoly<Fraction>; 2]> {
    let (ring, f) = (polys.ring(), &polys.polys()[0]);
    let coefficients = polys.coefficients(f)?.into_values().collect();
    let content = ring.gcd_of_all(coefficients, limits)?;
    let rest = ring.divide_exactly(f, &content, limits)?;
    Ok([content, rest])
}

/// The square-free parts, with integers without a common divisor as coefficients.
fn square_free(
    ring: &MPolyRing<Rationals>,
    f: &MPoly<Fraction>,
    limits: &Limits,
) -> Result<Factorization<Fraction>> {
    let parts = ring.square_free(f, limits)?.factors;
    let factors = parts.into_iter().map(|(part, times)| (ring.primitive_part(&part).1, times));
    let content = ring.primitive_part(f).0;
    let is_negative = f.coefficients().first().is_some_and(Fraction::is_negative);
    let unit = if is_negative { -content } else { content };
    Ok(Factorization { unit, factors: factors.collect() })
}

impl Product<'_> {
    fn add_power(
        &mut self,
        base: Expr,
        exponent: &Expr,
        polynomial: Option<Polynomials>,
    ) -> Result<()> {
        let next = self.powers.len();
        let is_plain = exponent.as_number().is_some() || exponent.is_known("integer");
        let place = *self.places.entry((base.clone(), is_plain)).or_insert(next);
        if place == next {
            self.powers.push(Power { base, exponent: exponent.clone(), polynomial });
        } else {
            let power = &mut self.powers[place];
            power.exponent = power.exponent.plus(exponent)?;
        }
        Ok(())
    }

    /// Takes a product apart.
    fn add(&mut self, product: &Expr) -> Result<()> {
        for factor in &product.ordered_factors()? {
            self.limits.check()?;
            let (base, exponent) = match factor.kind() {
                // A power of E is a function: exp.
                Kind::Power(base, exponent) if *base != Expr::constant(Constant::E) => {
                    (base.clone(), exponent.clone())
                }
                _ => (factor.clone(), Expr::integer(1)),
            };
            if is_number(factor) || base.as_number().is_some() && exponent.as_number().is_some() {
                self.unit = self.unit.times(factor)?;
            } else if base.as_number().is_some() {
                self.add_power(base, &exponent, None)?;
            } else {
                self.add_base(&base, &exponent)?;
            }
        }
        Ok(())
    }

    fn add_base(&mut self, base: &Expr, exponent: &Expr) -> Result<()> {
        let given = &self.how.generators;
        let polys = Polynomials::new(std::slice::from_ref(base), given, self.limits)?;
        if polys.generators().is_empty() {
            return self.add_power(base.expand(self.limits)?, exponent, None);
        }
        self.count += 1;
        let ring = polys.ring();
        let [content, rest] = match given.is_empty() || polys.polys()[0].is_empty() {
            true => [ring.one(), polys.polys()[0].clone()],
            false => split_content(&polys, self.limits)?,
        };
        let Factorization { unit, factors } = match self.how.square_free {
            true => square_free(ring, &rest, self.limits)?,
            false => ring.factor(&rest, self.limits)?,
        };
        let unit = ring.mul(&content, &ring.constant(unit));
        let unit = polys.expression(&unit, self.limits)?;
        if exponent.is_known("integer") {
            self.add_whole_powers(&polys, unit, factors, exponent)
        } else {
            self.add_roots(&polys, unit, factors, exponent)
        }
    }

    /// `(u*f*g**2)**n` is `u**n*f**n*g**(2*n)` for a whole n.
    fn add_whole_powers(
        &mut self,
        polys: &Polynomials,
        unit: Expr,
        factors: Vec<(MPoly<Fraction>, usize)>,
        exponent: &Expr,
    ) -> Result<()> {
        if exponent.as_number().is_some() {
            self.unit = self.unit.times(&unit.power(exponent, self.limits)?)?;
        } else if !unit.is_integer_value(1) {
            self.add_power(unit, exponent, None)?;
        }
        for (f, times) in factors {
            let base = polys.expression(&f, self.limits)?;
            let exponent = exponent.times(&Expr::integer(times as u64))?;
            self.add_power(base, &exponent, Some(polys.with(f)))?;
        }
        Ok(())
    }

    /// For any other exponent only factors that are known to be positive can be taken out.
    fn add_roots(
        &mut self,
        polys: &Polynomials,
        unit: Expr,
        factors: Vec<(MPoly<Fraction>, usize)>,
        exponent: &Expr,
    ) -> Result<()> {
        let mut rest = Vec::new();
        if !unit.is_known("positive") {
            rest.push(unit);
        } else if unit.as_number().is_some() && exponent.as_number().is_some() {
            self.unit = self.unit.times(&unit.power(exponent, self.limits)?)?;
        } else if !unit.is_integer_value(1) {
            self.add_power(unit, exponent, None)?;
        }
        for (f, times) in factors {
            let base = polys.expression(&f, self.limits)?;
            let times = Expr::integer(times as u64);
            if base.is_known("positive") {
                self.add_power(base, &exponent.times(&times)?, Some(polys.with(f)))?;
            } else {
                rest.push(base.power(&times, self.limits)?);
            }
        }
        if !rest.is_empty() {
            self.add_power(Expr::product(&rest, self.limits)?, exponent, None)?;
        }
        Ok(())
    }

    /// Splits square-free parts from different polynomials until no two of them have anything in common,
    /// and multiplies those with the same exponent. Exponents that aren't whole numbers stay alone.
    fn join(&mut self) -> Result<()> {
        if self.count < 2 {
            return Ok(());
        }
        let is_whole = |power: &Power| {
            power.polynomial.is_some()
                && power.exponent.as_number().is_some_and(|n| n.to_integer().is_some())
        };
        let powers = std::mem::take(&mut self.powers);
        let (whole, others): (Vec<_>, Vec<_>) = powers.into_iter().partition(is_whole);
        self.places.clear();
        for power in others {
            self.add_power(power.base, &power.exponent, power.polynomial)?;
        }
        let bases: Vec<Expr> = whole.iter().map(|power| power.base.clone()).collect();
        let polys = Polynomials::new(&bases, &self.how.generators, self.limits)?;
        let mut parts = Vec::new();
        for (f, power) in polys.polys().iter().zip(&whole) {
            let times = power.exponent.as_number().cloned().unwrap_or(Fraction::ZERO);
            self.insert(polys.ring(), &mut parts, (f.clone(), times))?;
        }
        self.add_joined(&polys, parts)
    }

    /// Adds the parts, multiplied together where the exponents are the same.
    fn add_joined(
        &mut self,
        polys: &Polynomials,
        parts: Vec<(MPoly<Fraction>, Fraction)>,
    ) -> Result<()> {
        let mut products: BTreeMap<Fraction, MPoly<Fraction>> = BTreeMap::new();
        for (f, times) in parts.into_iter().filter(|(_, times)| !times.is_zero()) {
            let product = products.entry(times).or_insert_with(|| polys.ring().one());
            *product = polys.ring().multiply(product, &f, self.limits)?;
        }
        for (times, f) in products {
            let base = polys.expression(&f, self.limits)?;
            self.add_power(base, &Expr::number(times), Some(polys.with(f)))?;
        }
        Ok(())
    }

    /// Adds a square-free part to parts without common factors.
    fn insert(
        &self,
        ring: &MPolyRing<Rationals>,
        parts: &mut Vec<(MPoly<Fraction>, Fraction)>,
        (mut f, times): (MPoly<Fraction>, Fraction),
    ) -> Result<()> {
        let mut common_parts = Vec::new();
        for (part, own) in parts.iter_mut() {
            let common = ring.gcd(part, &f, self.limits)?;
            if common == ring.one() {
                continue;
            }
            // Parts with integers as coefficients, like all the others.
            let common = ring.primitive_part(&common).1;
            *part = ring.divide_exactly(part, &common, self.limits)?;
            f = ring.divide_exactly(&f, &common, self.limits)?;
            common_parts.push((common, &*own + &times));
        }
        parts.push((f, times));
        parts.append(&mut common_parts);
        parts.retain(|(part, _)| *part != ring.one());
        Ok(())
    }

    /// All powers multiplied, with the number in front.
    fn product(&self) -> Result<Expr> {
        let powers = self.powers.iter().map(|power| power.base.power(&power.exponent, self.limits));
        let product = Expr::product(&powers.collect::<Result<Vec<_>>>()?, self.limits)?;
        match (self.unit.as_number(), product.as_number()) {
            (Some(number), _) => product.with_number_in_front(number),
            (None, Some(number)) => self.unit.with_number_in_front(number),
            _ => self.unit.times(&product),
        }
    }

    /// The powers as polynomials, sorted.
    fn list(self) -> Result<FactorList> {
        let (how, limits) = (self.how, self.limits);
        let mut factors = Vec::with_capacity(self.powers.len());
        for Power { base, exponent, polynomial } in self.powers {
            let polys = match polynomial {
                Some(polys) => polys,
                None => Polynomials::new(std::slice::from_ref(&base), &how.generators, limits)?,
            };
            if polys.generators().is_empty() {
                return Err(Error::invalid(format!("a polynomial expected, got {base}")));
            }
            factors.push((polys, exponent));
        }
        let mut unclear = None;
        factors.sort_by(|a, b| {
            compare(a, b, how.square_free).unwrap_or_else(|| {
                unclear = Some(format!("sorting factors with the exponents {} and {}", a.1, b.1));
                Ordering::Equal
            })
        });
        match unclear {
            Some(what) => Err(Error::unsupported(what)),
            None => Ok(FactorList { unit: self.unit, factors }),
        }
    }
}

/// What stands for a variable in the coefficients, as text. SymPy sorts by its name for the ring.
fn coefficient_names(f: &Polynomials) -> String {
    let names: Vec<String> =
        f.generators()[f.variables().len()..].iter().map(Expr::to_string).collect();
    if names.is_empty() { String::new() } else { format!("[{}]", names.join(",")) }
}

/// Compares two factors by the degree in the first variable, the number of variables, the exponent and
/// the coefficients, or by the exponent first. Nothing if one exponent isn't a number.
fn compare(
    (f, n): &(Polynomials, Expr),
    (g, m): &(Polynomials, Expr),
    exponent_first: bool,
) -> Option<Ordering> {
    let shape = |f: &Polynomials| {
        let degree = f.ring().degrees(&f.polys()[0]).map_or(0, |degrees| degrees[0]);
        (degree, f.variables().len())
    };
    let by_shape = shape(f).cmp(&shape(g));
    if !exponent_first && by_shape.is_ne() {
        return Some(by_shape);
    }
    let by_exponent = if n == m { Ordering::Equal } else { n.as_number()?.cmp(m.as_number()?) };
    let order = if exponent_first { by_exponent.then(by_shape) } else { by_exponent };
    let by_names = || coefficient_names(f).cmp(&coefficient_names(g));
    let by_lists = || f.ring().compare_as_lists(&f.polys()[0], &g.polys()[0], f.variables().len());
    Some(order.then_with(by_names).then_with(by_lists))
}

/// Collects an expression and all of its parts, each of them once.
fn collect_parts(e: &Expr, found: &mut HashSet<Expr>, limits: &Limits) -> Result<()> {
    limits.check()?;
    if found.insert(e.clone()) {
        e.parts()?.iter().try_for_each(|part| collect_parts(part, found, limits))?;
    }
    Ok(())
}

fn is_product_or_power(e: &Expr) -> bool {
    matches!(e.kind(), Kind::Product(_) | Kind::Power(..))
}

impl Factoring {
    fn product<'a>(&'a self, e: &Expr, limits: &'a Limits) -> Result<Product<'a>> {
        let (powers, places) = (Vec::new(), HashMap::new());
        let unit = Expr::integer(1);
        let mut product = Product { how: self, limits, unit, powers, places, count: 0 };
        product.add(e)?;
        if self.square_free {
            product.join()?;
        }
        Ok(product)
    }

    /// The expression as a product of powers. Products and powers are taken apart as they are, and only sums
    /// are multiplied out, so exponents may be very large.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Factoring};
    /// let limits = Limits::none();
    /// let f = Expr::read("(x**2 + 4*x + 4)**10000000*(x**2 + 1)", &limits)?;
    /// let factored = Factoring::default().apply(&f, &limits)?;
    /// assert_eq!(factored.to_string(), "(x + 2)**20000000*(x**2 + 1)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn apply(&self, e: &Expr, limits: &Limits) -> Result<Expr> {
        self.product(&e.together(false, !self.keeps_sums, limits)?, limits)?.product()
    }

    /// The same for each part of the expression, from the innermost ones out.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Factoring};
    /// let limits = Limits::none();
    /// let f = Expr::read("2**(x**2 + 2*x + 1)", &limits)?;
    /// let factored = Factoring::default().apply_deep(&f, &limits)?;
    /// assert_eq!(factored.to_string(), "2**((x + 1)**2)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn apply_deep(&self, e: &Expr, limits: &Limits) -> Result<Expr> {
        let e = self.inner_parts_first(e, limits)?;
        // Taking a factor out may have multiplied out what was factored before.
        let mut parts = HashSet::new();
        collect_parts(&e, &mut parts, limits)?;
        let mut better = HashMap::new();
        parts.retain(|part| matches!(part.kind(), Kind::Sum(_) | Kind::Product(_)));
        for part in parts {
            let factored = self.apply(&part, limits)?;
            if is_product_or_power(&factored) && factored != part {
                better.insert(part, factored);
            }
        }
        e.replace_parts(&|part| better.get(part).cloned(), limits)
    }

    fn inner_parts_first(&self, e: &Expr, limits: &Limits) -> Result<Expr> {
        if matches!(e.kind(), Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_)) {
            return Ok(e.clone());
        }
        let e = e.map_terms(limits, &mut |part| self.inner_parts_first(part, limits))?;
        let factored = self.apply(&e, limits)?;
        Ok(if is_product_or_power(&factored) { factored } else { e })
    }

    /// The factors above and below the fraction line.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Factoring};
    /// let limits = Limits::none();
    /// let f = Expr::read("(x**2 - 1)/(2*x + 4)", &limits)?;
    /// let [above, below] = Factoring::default().lists(&f, &limits)?;
    /// assert_eq!((above.factors.len(), below.factors.len()), (2, 1));
    /// assert_eq!(below.unit, Expr::integer(2));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn lists(&self, e: &Expr, limits: &Limits) -> Result<[FactorList; 2]> {
        let (above, below) = e.together(false, true, limits)?.fraction(limits)?;
        Ok([self.product(&above, limits)?.list()?, self.product(&below, limits)?.list()?])
    }
}
