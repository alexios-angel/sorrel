//! The monomials of a polynomial as a tree, for numbers in the places of one variable after the other.

use sorrel_ring::Ring;

/// The monomials of a polynomial whose variables have some order.
///
/// The nodes of level k are all different monomials that are left when the variables after the first k + 1
/// become 1. A number in the place of the last variable adds each node, times a power of this number, to
/// its parent. Which node goes where is always the same, so many numbers can follow each other quickly.
#[derive(Clone, Debug, Default)]
pub(crate) struct Tree {
    levels: Vec<Level>,
}

/// The exponents of one variable.
#[derive(Clone, Debug, Default)]
struct Level {
    /// The node in the level before that each node belongs to. Nodes with the same parent are neighbours.
    parents: Vec<u32>,
    exponents: Vec<u32>,
    /// All different exponents, the lowest one first.
    steps: Vec<u32>,
    /// The place of each node's exponent among these.
    places: Vec<u32>,
}

impl Level {
    /// Lists the different exponents, once all nodes are there.
    fn finish(&mut self) {
        self.steps.clone_from(&self.exponents);
        self.steps.sort_unstable();
        self.steps.dedup();
        let place = |e: &u32| self.steps.partition_point(|step| step < e) as u32;
        self.places = self.exponents.iter().map(place).collect();
    }

    /// The powers of a number with the different exponents.
    fn powers<F: Ring>(&self, field: &F, number: &F::Element) -> Vec<F::Element> {
        let (mut last, mut power) = (0, field.one());
        let powers = self.steps.iter().map(|&e| {
            power = field.mul(&power, &field.power(number, (e - last).into()));
            last = e;
            power.clone()
        });
        powers.collect()
    }
}

impl Tree {
    /// The tree of monomials that come from the highest one down in the order lex. Each row of `rows` has
    /// the exponents of one of them.
    pub fn new(rows: &[u32], variables: usize) -> Tree {
        let mut tree = Tree { levels: vec![Level::default(); variables] };
        let mut last: &[u32] = &[];
        for row in rows.chunks_exact(variables) {
            let same = last.iter().zip(row).take_while(|(a, b)| a == b).count();
            for (k, &e) in row.iter().enumerate().skip(same) {
                let parent = if k == 0 { 0 } else { tree.levels[k - 1].exponents.len() - 1 };
                tree.levels[k].parents.push(parent as u32);
                tree.levels[k].exponents.push(e);
            }
            last = row;
        }
        tree.levels.iter_mut().for_each(Level::finish);
        tree
    }

    /// Adds a level, given by the parent and the exponent of each node.
    pub fn grow(&mut self, nodes: impl Iterator<Item = (usize, usize)>) {
        let (parents, exponents) = nodes.map(|(parent, e)| (parent as u32, e as u32)).unzip();
        let mut level = Level { parents, exponents, ..Level::default() };
        level.finish();
        self.levels.push(level);
    }

    /// The last level.
    pub fn top(&self) -> usize {
        self.levels.len() - 1
    }

    /// How many nodes a level has.
    pub fn len(&self, level: usize) -> usize {
        self.levels[level].exponents.len()
    }

    /// The exponents of the first variable, the highest one first.
    pub fn first(&self) -> impl ExactSizeIterator<Item = usize> {
        self.levels[0].exponents.iter().map(|&e| e as usize)
    }

    /// Puts these numbers in the places of the variables after level `from`: what each node of the last
    /// of these levels has to be multiplied with, and which node of level `from` it goes to.
    pub fn factors<F: Ring>(
        &self,
        field: &F,
        from: usize,
        numbers: &[F::Element],
    ) -> (Vec<F::Element>, Vec<u32>) {
        let (mut factors, mut places) = (Vec::new(), Vec::new());
        for (level, number) in self.levels[from + 1..].iter().zip(numbers) {
            let powers = level.powers(field, number);
            let power = level.places.iter().map(|&place| &powers[place as usize]);
            if places.is_empty() {
                factors = power.cloned().collect();
                places.clone_from(&level.parents);
                continue;
            }
            let above = level.parents.iter().map(|&parent| &factors[parent as usize]);
            factors = power.zip(above).map(|(power, above)| field.mul(power, above)).collect();
            places = level.parents.iter().map(|&parent| places[parent as usize]).collect();
        }
        (factors, places)
    }

    /// For each level up to this one: how many nodes of this one belong to the same node there, at most.
    pub fn crowds(&self, level: usize) -> Vec<usize> {
        let mut counts = vec![1; self.len(level)];
        let mut most = vec![1; level + 1];
        for k in (0..level).rev() {
            let mut above = vec![0; self.len(k)];
            let parents = &self.levels[k + 1].parents;
            parents.iter().zip(counts).for_each(|(&parent, count)| above[parent as usize] += count);
            most[k] = above.iter().copied().max().unwrap_or(1);
            counts = above;
        }
        most
    }

    /// The exponents of each node of the last level, for all variables one after the other.
    pub fn rows(&self) -> Vec<Vec<u64>> {
        let mut rows = vec![Vec::new()];
        for level in &self.levels {
            let nodes = level.parents.iter().zip(&level.exponents);
            let row = |(&parent, &e): (&u32, &u32)| {
                let mut row = rows[parent as usize].clone();
                row.push(e.into());
                row
            };
            rows = nodes.map(row).collect();
        }
        rows
    }
}
