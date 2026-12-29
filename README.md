<p align="center">
  <img src="docs/banner.svg" width="100%" alt="Sorrel, a computer algebra system in pure Rust. Exact mathematics, no rounding and no guessing. Beside the name is a green leaf with rust-red veins.">
</p>

<p align="center">
  <a href="#licence"><img alt="Licence: LGPL-3.0-or-later" src="https://img.shields.io/badge/licence-LGPL--3.0--or--later-7fb548"></a>
  <img alt="Rust 1.91 or later" src="https://img.shields.io/badge/Rust-1.91%2B-f4683f?logo=rust">
  <img alt="Python 3.11 or later" src="https://img.shields.io/badge/Python-3.11%2B-3776ab?logo=python&logoColor=white">
  <img alt="Unsafe code: one file, which calls the driver of a GPU" src="https://img.shields.io/badge/unsafe-one%20file-7fb548">
  <img alt="No C or C++ in the library" src="https://img.shields.io/badge/C%20and%20C%2B%2B-none-64748b">
</p>

<p align="center">
  <a href="#new-here-">New here?</a> ·
  <a href="#try-it-">Try it</a> ·
  <a href="#take-a-tour-">Take a tour</a> ·
  <a href="#what-works-">What works</a> ·
  <a href="#under-the-hood-">Under the hood</a> ·
  <a href="#why-believe-it-">Why believe it?</a> ·
  <a href="#how-fast-">How fast?</a> ·
  <a href="#hack-on-it-">Hack on it</a>
</p>

Sorrel computes with exact numbers, polynomials and matrices, from Python or from Rust. It is meant to
take over what FLINT, PARI/GP and SageMath are used for. Sorrel is a herb like sage, and the word for a
rust-red horse, because it is built to run. 🐎

## One formula, three answers 🤯

In 1988, Siegfried Rump wrote down a formula that looks harmless. A mainframe computed it in three
precisions and got 1.1726 each time. All three were wrong, and your computer still falls for it:

```pycon
>>> def rump(a, b):
...     return (
...         1335 * b**6 / 4
...         + a**2 * (11 * a**2 * b**2 - b**6 - 121 * b**4 - 2)
...         + 11 * b**8 / 2
...         + a / (2 * b)
...     )
>>> rump(77617, 33096)
1.1726039400531787

```

Write `77617.0` and `33096.0`, and you get something like -1,180,591,620,717,411,303,424 instead. Now the
same function with Sorrel's numbers:

```pycon
>>> from sorrel import QQ
>>> exact = rump(QQ(77617), QQ(33096))
>>> print(exact, "is about", round(float(exact), 4))
-54767/66192 is about -0.8274

```

So not even the sign was right. Python rounded at every step, and in the end only the mistakes were left.
Sorrel rounds nothing. `QQ` stands for the fractions, and a fraction stays a fraction.

| You are | Start here |
|---|---|
| 🌱 new to all this | [New here?](#new-here-) It takes three minutes |
| 🎒 curious what it's good for | [Take a tour](#take-a-tour-): share a secret, look inside AES, find the end of a number with 209 quadrillion digits |
| 🔬 a mathematician or an engineer | [What works](#what-works-), and [Under the hood](#under-the-hood-) with the paper behind each method |
| 🏎️ here for the speed | [How fast?](#how-fast-) It also shows where Sorrel is slow |
| 🔧 about to change something | [Hack on it](#hack-on-it-) |

<details>
<summary>🧭 <b>New words?</b> Ring, field, GF(p), determinant and others, in plain words</summary>

| Word | What it is |
|---|---|
| exact | kept as 1/3, and never as 0.333333 |
| polynomial | a sum such as x² − 3x + 2 |
| matrix | a table of numbers. It can hold a list of equations, or a movement in space |
| determinant, `det` | one number for a square matrix. If it isn't 0, the equations in the table have exactly one solution |
| gcd | the greatest common divisor: 6 for 12 and 18 |
| ring | things that you can add, subtract and multiply, such as the whole numbers (`ZZ`) or polynomials |
| field | a ring where you can also divide by everything but 0, such as the fractions (`QQ`) |
| mod n, `Zmod(n)` | only the remainder counts, as on a clock. Five hours after 10 o'clock it is 3 |
| finite field, `GF(q)` | a field with only q elements. Encryption, QR codes and error correction run on them |
| symbolic | with letters in place of numbers |
| factoring | taking something apart into a product: 15 = 3 · 5, and x² − 1 = (x − 1)(x + 1) |
| lattice | a regular grid of points. Many questions about whole numbers come down to the shortest step in one |

</details>

> [!NOTE]
> Sorrel is young, and names may still change. Power series, real numbers with error bounds and SymPy's class
> `Poly` are not there yet.
> [What works](#what-works-) says exactly what is there.

## New here? 🌱

A calculator rounds. A computer algebra system doesn't:

```pycon
>>> 0.1 + 0.2 == 0.3
False
>>> QQ(1, 10) + QQ(2, 10) == QQ(3, 10)
True

```

It also computes with things that no calculator knows. You only say where your numbers live:

```pycon
>>> from sorrel import GF, ZZ, Matrix, Zmod
>>> ZZ(2) ** 100  # whole numbers of any size
1267650600228229401496703205376
>>> print(Zmod(12)(10) + 5)  # a clock: five hours after 10
3
>>> print(GF(7)(3) ** -1)  # modulo 7, where 3 * 5 = 15 = 1
5
>>> x = QQ["x"].gen()  # polynomials
>>> (x**2 - 1).gcd(x**3 - 1)  # the largest one that divides both
x - 1
>>> table = Matrix(QQ, [[2, 1], [1, 3]])
>>> print(table.solve([3, 4]))  # 2a + b = 3 and a + 3b = 4
Matrix([[1], [1]])

```

Letters work too, as at school:

```pycon
>>> from sorrel import cancel, diff, expand, factor, symbols
>>> a, b = symbols("a b")
>>> expand((a + b) ** 3)
a**3 + 3*a**2*b + 3*a*b**2 + b**3
>>> factor(a**4 - b**4)  # and back into a product
(a - b)*(a + b)*(a**2 + b**2)
>>> cancel((a**2 - b**2) / (a**2 + a * b))  # lowest terms, as in 6/4 = 3/2
(a - b)/a
>>> diff(a**3 * b, a)  # the derivative: how fast it grows with a
3*a**2*b

```

And when you slip, it tells you what to write instead:

```pycon
>>> x ^ 2
Traceback (most recent call last):
TypeError: ^ is not a power in Python. Write a ** b instead
>>> x + 0.5
Traceback (most recent call last):
TypeError: 0.5 is a rounded number, and Sorrel is exact. Write QQ(1, 2) instead

```

Whatever Sorrel shows can be pasted back in. Where it can't answer, it says so and never guesses.

## Try it 🚀

With Python 3.11 or later on Windows or Linux, x86-64 or 64-bit ARM, there is nothing to compile:

```sh
pip install --no-index --find-links https://github.com/alexios-angel/sorrel/releases/expanded_assets/v0.1.0 sorrel-cas
```

pip takes the file for your system from the [releases](https://github.com/alexios-angel/sorrel/releases).
Sorrel isn't on PyPI, and `--no-index` keeps pip from looking for it there. Linux needs glibc 2.35 or later, as
in Ubuntu 22.04 and Debian 12. For macOS there is no package yet, so compile it there.

**From the source**, you need [Rust](https://rustup.rs) 1.91 or later and [uv](https://docs.astral.sh/uv/).
There is no C to compile and no library to install.

```sh
git clone https://github.com/alexios-angel/sorrel
cd sorrel
uv run python
```

The first start compiles Sorrel. For your own project, `pip install ./sorrel` does the same with all
optimisations. That takes a few minutes, but only once.

**In Rust**, take only the crates that you need:

```toml
[dependencies]
sorrel-base = { git = "https://github.com/alexios-angel/sorrel" }
sorrel-matrix = { git = "https://github.com/alexios-angel/sorrel" }
sorrel-ring = { git = "https://github.com/alexios-angel/sorrel" }
```

```rust
use sorrel_base::Limits;
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::ZZ;

let table = Matrix::new(2, 2, [2, 1, 1, 3].map(Into::into).to_vec()).unwrap();
let determinant = Matrices::new(ZZ).determinant(&table, &Limits::none()).unwrap();
assert_eq!(determinant, 5);
```

## Take a tour 🧭

Open what you're curious about. Each example runs as a test, so what you see is what you get.

<details>
<summary>🍕 <b>What comes after 1, 2, 4, 8, 16?</b> Finding a rule behind numbers</summary>

Put points on a circle, and connect each one with all the others. With 1, 2, 3, 4 and 5 points you get 1,
2, 4, 8 and 16 pieces. So with 6 points it's 32, isn't it? Let's ask for the polynomial of degree 4 that
goes through these five values:

```pycon
>>> from sorrel import QQ, Matrix
>>> powers = Matrix(QQ, [[n**k for k in range(5)] for n in range(1, 6)])
>>> x = QQ["x"].gen()
>>> rule = sum(c * x**k for k, [c] in enumerate(powers.solve([1, 2, 4, 8, 16]).tolist()))
>>> rule
x**4/24 - x**3/4 + 23*x**2/24 - 3*x/4 + 1
>>> [int(rule(n)) for n in range(1, 9)]
[1, 2, 4, 8, 16, 31, 57, 99]

```

It's 31, and that is what you get when you draw it. This is
[Moser's circle problem](https://en.wikipedia.org/wiki/Dividing_a_circle_into_areas), a classic warning
against guessing from the first few numbers.

</details>

<details>
<summary>🐇 <b>How does a number end that nobody can write down?</b> Fibonacci's rabbits</summary>

In the row 1, 1, 2, 3, 5, 8, … each number is the sum of the two before it. The one at place
1,000,000,000,000,000,000 has 208,987,640,249,978,734 digits. No disk can hold them, but here are the
last nine:

```pycon
>>> from sorrel import Matrix, Zmod
>>> step = Matrix(Zmod(10**9), [[1, 1], [1, 0]])
>>> print((step**10**18)[0, 1])
560546875

```

One step along the row is a product with this small matrix. Squaring sixty times is enough for 10¹⁸ steps,
and modulo 10⁹ no number ever gets longer than nine digits.

</details>

<details>
<summary>🐚 <b>How can a sum with √5 in it always be a whole number?</b> The golden ratio</summary>

Take the golden ratio (1 + √5) / 2 and its little sister (1 − √5) / 2. Raise both to the same power,
subtract, and divide by √5. All the roots cancel, and what is left are Fibonacci's numbers again:

```pycon
>>> from sorrel import expand, sqrt
>>> golden, sister = (1 + sqrt(5)) / 2, (1 - sqrt(5)) / 2
>>> [expand((golden**n - sister**n) / sqrt(5)) for n in range(1, 11)]
[1, 1, 2, 3, 5, 8, 13, 21, 34, 55]
>>> expand((golden**100 - sister**100) / sqrt(5))
354224848179261915075

```

With a `float`, the last one is wrong from the 15th digit on. Here √5 stays √5.

</details>

<details>
<summary>🧩 <b>Which polynomial falls apart everywhere but at home?</b> Factoring</summary>

Factoring is multiplying backwards: 15 is 3 · 5, and x⁴ + 4 is a product too. But x⁴ + 1 isn't, as long
as you stay with whole numbers:

```pycon
>>> from sorrel import GF, ZZ
>>> x = ZZ["x"].gen()
>>> print((x**4 + 4).factor())
(x**2 - 2*x + 2) * (x**2 + 2*x + 2)
>>> print((x**4 + 1).factor())
(x**4 + 1)

```

Now let only remainders count. Whichever prime number you divide by, it falls apart every time:

```pycon
>>> for p in (2, 3, 5, 7, 17):
...     x = GF(p)["x"].gen()
...     print(p, (x**4 + 1).factor())
2 (x + 1)**4
3 (x**2 + x + 2) * (x**2 + 2*x + 2)
5 (x**2 + 2) * (x**2 + 3)
7 (x**2 + 3*x + 1) * (x**2 + 4*x + 1)
17 (x + 2) * (x + 8) * (x + 9) * (x + 15)

```

That is why factoring is hard. A program finds the small pieces modulo p first, and then has to find out
which of them belong together. With more than eight pieces, Sorrel doesn't try every choice. It asks a
lattice.

</details>

<details>
<summary>🔐 <b>Can five people keep a secret that takes three of them to open?</b> A finite field</summary>

Hide the number in a polynomial of degree 2, and give everybody one point of it. Three points are enough
to find the polynomial. Two points say nothing at all about the secret, because every number still fits.

```pycon
>>> from sorrel import GF, Matrix
>>> field = GF(2**61 - 1)
>>> hidden = field["x"]([20261228, 1234567890123, 9876543210987])  # the last two are random
>>> share = {person: hidden(person) for person in (1, 2, 3, 4, 5)}
>>> three = [2, 3, 5]
>>> powers = Matrix(field, [[1, n, n**2] for n in three])
>>> print(powers.solve([share[n] for n in three])[0, 0])
20261228

```

This is from Shamir, "How to share a secret", 1979. It only works this well in a finite field, where
nothing is larger or closer than anything else.

</details>

<details>
<summary>🌐 <b>What does your browser do with every byte?</b> The field inside AES</summary>

AES, which encrypts most of the web, treats a byte as one of the 256 elements of a field. Each one but 0
has an inverse:

```pycon
>>> from sorrel import GF, Matrix
>>> field = GF(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])  # x**8 + x**4 + x**3 + x + 1
>>> def byte(n):
...     return field([n >> bit & 1 for bit in range(8)])
>>> def number(a):
...     return sum(int(c) << bit for bit, c in enumerate(a.lift().coefficients()))
>>> print(byte(0x53) * byte(0xCA))
1

```

To encrypt, AES multiplies each column of four bytes by a matrix. To decrypt, it needs the inverse of that
matrix, and the standard lists it as 0e, 0b, 0d, 09. Is that right?

```pycon
>>> mix = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]
>>> inverse = Matrix(field, [[byte(n) for n in row] for row in mix]).inv()
>>> [f"{number(a):02x}" for a in inverse.tolist()[0]]
['0e', '0b', '0d', '09']

```

</details>

<details>
<summary>💥 <b>Which matrix is too much for floating-point numbers?</b> Hilbert's</summary>

It has 1, 1/2, 1/3, … in its first row, 1/2, 1/3, 1/4, … in the second, and so on. With 14 rows, a tiny
change in the input can become more than 10¹⁹ times as large in the inverse. A `float` has 16 digits, so
none of them is left. The true inverse has only whole numbers:

```pycon
>>> from sorrel import QQ, Matrix
>>> hilbert = Matrix(QQ, [[QQ(1, i + j + 1) for j in range(14)] for i in range(14)])
>>> inverse = hilbert.inv()
>>> print(inverse[0, 0], inverse[0, 1], inverse[13, 13])
196 -19110 2920656969720000
>>> hilbert * inverse == Matrix(QQ, [[int(i == j) for j in range(14)] for i in range(14)])
True

```

</details>

<details>
<summary>🐍 <b>How does it get along with the rest of Python?</b> NumPy, limits and Ctrl-C</summary>

`int`, `Fraction` and NumPy arrays go in and out without extra steps:

```pycon
>>> import numpy
>>> from fractions import Fraction
>>> from sorrel import GF, LimitReached, Matrix
>>> print(Matrix([[Fraction(1, 2), 1], [1, 3]]).det())
1/2
>>> a = Matrix(GF(97), numpy.arange(1, 5).reshape(2, 2))
>>> numpy.asarray(a.inv())
array([[95,  1],
       [50, 48]])

```

Every call that may take long has limits, and Ctrl-C stops it. Other threads go on meanwhile.

```pycon
>>> large = Matrix([[(3 * i + 5 * j) ** 200 for j in range(200)] for i in range(200)])
>>> try:
...     large.charpoly(seconds=0.1, megabytes=500)
... except LimitReached as reason:
...     print(reason)
the time limit was reached

```

</details>

## What works 🧱

Everything here is written in Rust. The level says how an area compares with FLINT: *level* is as fast,
*close* takes at most twice as long, and *correct* means that at least one benchmark takes longer. One slow
benchmark is enough, see [How fast?](#how-fast-)

| Area | What works | What doesn't yet | Level |
|---|---|---|---|
| Integers | arithmetic, gcd, roots, powers modulo n, text | | correct |
| Primes and number theory | sieving, tests, factoring up to 300 bits, and above that when all factors but one have up to about 25 digits; divisors, orders, roots and logarithms modulo n, partitions, continued and Egyptian fractions, with SymPy's names | a proof for every prime above 2¹⁶⁸, sieving with several threads | close |
| Fractions | arithmetic, rounding, to and from `Fraction` | | correct |
| Integers mod n, GF(p) | arithmetic, inverses, powers | square roots, logarithms | correct |
| GF(pᵏ) | arithmetic, standard and own moduli, lifting | maps between two such fields | correct |
| Polynomials in one variable mod p | arithmetic, gcd, resultant, values, powers modulo f, factoring; interpolation only from Rust | | correct |
| The same over ZZ, QQ | arithmetic, gcd, resultant, discriminant, values, composition and taking it apart again, factoring, real roots in intervals as small as you like; interpolation only from Rust | complex roots | correct |
| Polynomials in several variables | arithmetic, exact division, division by a list, values, substitution, derivatives, integrals, symmetric reduction; gcd, resultant and discriminant over ZZ, QQ and finite fields; factoring over ZZ, QQ | gcd mod n, factoring over finite fields | correct |
| Matrices mod p | product, determinant, inverse, solving, rank, echelon form, kernel, characteristic polynomial | eigenvalues | close |
| Matrices mod p on a GPU | products, each one checked, and with them determinant, inverse, solving and the rest | primes of 2³⁰ and more; p = 2 stays on the processor | not compared |
| The same over ZZ, QQ | the same; Hermite and Smith forms and lattice reduction only from Rust | eigenvalues | correct |
| Calls from Python | `int`, `Fraction` and NumPy arrays go in and out; limits on time and memory; Ctrl-C | | correct |
| Formulas | sums, products, powers and roots of symbols, `exp`; `expand`, `factor`, `cancel`, `collect`, `together`, derivatives, substitution; reading and writing them as SymPy does | `apart`, `Poly`, matrices of formulas, `sin` and other functions, solving, integrals | level, against SymEngine |

There is no C in Sorrel, so it can run wherever Rust does. `./platforms` tries that:

| Machine | How it is tested |
|---|---|
| Linux on x86-64, with AVX2 and without | all tests |
| Windows on x86-64 | all tests |
| Linux on RISC-V and s390x | the tests in Rust, emulated |
| Linux on 32-bit ARM and x86 | the tests in Rust, emulated or in 32-bit mode |
| Windows and Linux on 64-bit ARM | the tests in Rust and Python, on GitHub before each release |
| macOS | it compiles, but nobody has run it there yet |

## Under the hood 🔬

Sorrel is a row of small crates. Each one knows only those before it, and `base`, which has the errors
and the limits:

```mermaid
flowchart TB
    subgraph one [" "]
        direction LR
        word["<b>word</b><br>loops over<br>64-bit words"] --> int["<b>int</b><br>integers,<br>fractions"]
        int --> ring["<b>ring</b><br>what a ring is,<br>ZZ, QQ, GF(p)"]
        ring --> poly["<b>poly</b><br>polynomials in<br>one variable"]
        poly --> finite["<b>finite</b><br>GF(p^k)"]
    end
    subgraph two [" "]
        direction LR
        matrix["<b>matrix</b><br>matrices"] --> opencl["<b>opencl</b><br>products<br>on a GPU"]
        matrix --> lattice["<b>lattice</b><br>LLL, Hermite,<br>Smith"]
        lattice --> factor["<b>factor</b><br>factoring"]
        factor --> mpoly["<b>mpoly</b><br>several<br>variables"]
        mpoly --> expr["<b>expr</b><br>formulas"]
        expr --> py["<b>py</b><br>Python"]
    end
    one --> two
```

Four ideas carry the rest:

- **A ring is a value, and its elements are plain data.** A matrix with a million entries modulo p stores
  p once. Algorithms ask for the weakest trait that is enough, so the same code works for fractions, for
  GF(p) and for the ring that you add yourself.
- **Python decides once per call.** At the edge there is one list of rings. A call picks the Rust function
  for its ring, and from there on all types are fixed.
- **A hot loop is written once, in MLIR.** A tool turns it into safe Rust, and the compiler turns that into
  the vector instructions of each processor.
- **Nothing is global.** Limits are an argument, and so are threads. There are no hidden caches and no
  settings that one part of a program could change for another.

<details>
<summary>📚 <b>Which method does what</b>, and the paper behind it</summary>

The size of the input decides between the methods of a row, and measurements say where to switch.

| Part | Method | From |
|---|---|---|
| words mod n | a precomputed inverse; for odd n, Montgomery's form | Möller and Granlund 2011; Montgomery 1985 |
| primes below 2⁶⁴ | a strong test to base 2, and a strong Lucas test. No number in this range passes both by mistake | Baillie, Pomerance, Selfridge, Wagstaff; checked by Feitsma and Galway 2013 |
| larger primes | the same two tests, then a proof: 13 bases up to 2⁸¹, and above that the factors of n − 1 or n + 1 | Sorenson and Webster 2017; Brillhart, Lehmer and Selfridge 1975; Morrison 1975 |
| factoring integers | trial division; Pollard's rho for words; elliptic curves for small factors; a quadratic sieve that sets itself up | Brent 1980; Montgomery 1987; Contini 1997 |
| long products | digit by digit; Karatsuba; transforms modulo several primes | Karatsuba and Ofman 1962; Bernstein 2001 |
| the transform, with fused multiply-add | residues as `f64`, and never rounded | van der Hoeven, Lecerf and Quintin 2016 |
| the transform, without it | residues as `u64` | Harvey 2014 |
| long divisions | by halves | Brent and Zimmermann 2010 |
| gcd of integers | Lehmer's steps; half-gcd | Jebelean 1995; Möller 2008 |
| square roots | by halves, with one division for each | Zimmermann 1999 |
| gcd of polynomials over a field | Euclid; half-gcd | Thull and Yap 1990 |
| gcd and resultant over ZZ, QQ | modulo several primes | Brown 1971 |
| products in several variables | exponents packed into words; a heap of products, or Kronecker's substitution when the terms are dense | Johnson 1974; Monagan and Pearce 2007; Kronecker 1882 |
| gcd in several variables | images modulo primes and at points, interpolated sparsely or densely | Zippel 1979; Brown 1971 |
| resultants in several variables | subresultants with exact divisions | Ducos 2000 |
| factoring over finite fields | by degree, then by random traces | Kaltofen and Shoup 1998; Cantor and Zassenhaus 1981 |
| factoring over ZZ, QQ | factors modulo p are lifted, then put together by trial, or by a lattice if there are many | Zassenhaus 1969; van Hoeij 2002 |
| factoring in several variables | leading coefficients found in advance, then Hensel lifting | Wang 1978 |
| values and interpolation | a tree of products | Fiduccia 1972 |
| GF(pᵏ) | tables of logarithms while the field is small; Kronecker's substitution above that | Huber 1990; von zur Gathen and Gerhard 2013 |
| products of matrices | tiles that fit into the caches; modulo 2, the four Russians | Goto and van de Geijn 2008; Arlazarov and others 1970 |
| products of matrices on a GPU | the same loop as OpenCL C, and a check of each product with random vectors | Freivalds 1977 |
| elimination mod p | by halves of the columns, so that products do the work | Jeannerod, Pernet and Storjohann 2013 |
| linear equations over ZZ, QQ | digits in base p, then fractions from them | Dixon 1982; Wang 1981 |
| lattice reduction | LLL in `f64`, and a proof for each result | Lenstra, Lenstra and Lovász 1982; Nguyen and Stehlé 2009; Villard 2007 |
| Hermite and Smith forms | modulo a determinant, which is made short first | Domich, Kannan and Trotter 1987; Pernet and Stein 2010; Iliopoulos 1989 |
| determinants over ZZ | a large factor from random equations, the rest modulo primes | Abbott, Bronstein and Mulders 1999 |
| matrices over any other ring | elimination with exact divisions, or no divisions at all | Bareiss 1968; Berkowitz 1984 |

The full title is in a comment beside each function.

</details>

## Why believe it? 🔎

A wrong answer is the worst thing that Sorrel could give you. So its answers are checked in five ways:

- **Against others.** Sorrel answered 100,008 random questions, and each answer was compared with FLINT
  3.6.0, PARI 2.17.2 or both. None differed. Formulas are compared with SymPy.
- **Against itself.** Each ring has to obey its laws on random elements. Quotients are multiplied back,
  and solutions are put into their equations.
- **Against sloppy tests.** `tests/break.py` makes 172 mistakes in the code on purpose, one after the
  other, and fails unless a test notices each one.
- **On other machines.** `./platforms` runs the tests on Windows and on six kinds of processors. One of them,
  s390x, stores numbers the other way round.
- **Against surprises.** There is `unsafe` code in a single file, which calls the driver of a GPU, and nowhere
  else. Input that makes no sense is an error and never a crash. Above 2¹⁶⁸ Sorrel can prove a prime p only
  when p − 1 or p + 1 has enough small factors. When it can't, `GF(p)` refuses such a p until you vouch for
  it with `check=False`.

`./compare` asks all three programs the same questions, and prints each difference after making it as
small as it can. Half of the questions go to the build for this processor, and half to the one for any
x86-64 processor.

```sh
./compare --count 100000
./compare Integers Matrices --seed monday
./compare --planted
```

The last one makes two mistakes on purpose, and fails unless both are found.

Where Sorrel has what [SymPy](https://sympy.org) has, it uses the same names. `./sympy` runs the examples
from SymPy's documentation with nothing changed but the imports. Each one passes, or fails, or needs
something that Sorrel refuses by its name.

```sh
./sympy
./sympy "Number theory" --only factorint,isprime --long
```

## How fast? ⚡

<p align="center">
  <img src="docs/speed.svg" width="100%" alt="A chart with one dot for each of 84 benchmarks. Most take between 0.4 and 3 times as long as FLINT. Matrices modulo 2 and NumPy arrays are far faster, and decimal text and products of polynomials with fractions are the slowest. The table below has the numbers.">
</p>

FLINT has been tuned for almost twenty years, so *as fast as FLINT* is a high bar. Sorrel takes at most
twice as long in 60 of the 84 benchmarks for numbers, polynomials in one variable and matrices, without any
unsafe code. It isn't there yet for decimal text and for polynomials with fractions. Two dots flatter it:
FLINT has no special code for matrices modulo 2, and its Python package doesn't know NumPy.

Many cheap and old processors have no fast vector instructions. So each benchmark runs a second time
as if on such a machine, with code for any x86-64 processor, one thread and 512 MB of memory:

| Area | Slowest | Slowest, small machine | At most twice | At most twice, small machine |
|---|---|---|---|---|
| Integers | 10.7 | 5.7 | 17 of 27 | 15 of 27 |
| Fractions | 3.2 | 2.7 | 2 of 3 | 2 of 3 |
| Integers mod n | 2.1 | 1.9 | 4 of 5 | 5 of 5 |
| GF(pᵏ) | 1.6 | 2.3 | 6 of 6 | 5 of 6 |
| Polynomials mod p | 2.9 | 2.0 | 6 of 11 | 11 of 11 |
| Polynomials over ZZ, QQ | 7.3 | 2.6 | 2 of 6 | 4 of 6 |
| Matrices mod p | 1.4 | 1.8 | 8 of 8 | 8 of 8 |
| Matrices over ZZ, QQ | 2.3 | 2.0 | 5 of 6 | 5 of 6 |
| Calls from Python | 2.9 | 2.9 | 10 of 12 | 10 of 12 |

Factoring polynomials in one variable has eight benchmarks of its own. There, Sorrel takes between 0.03
and 1.5 times as long as FLINT, and between 0.03 and 1.2 times on the small machine.

Primes and the factors of integers have seven benchmarks of their own. There, Sorrel takes between 0.5
and 1.9 times as long as FLINT, and between 0.5 and 1.4 times on the small machine.

The numbers say how many times as long Sorrel takes. You don't have to choose: the package for x86-64 has a
build for each kind of processor, and `import sorrel` takes the fastest one that works. `sorrel.build()` says
which one that is.

A GPU is faster still for large matrices modulo a prime below 2³⁰, if it has a driver for OpenCL:

```python
from sorrel import GF, Gpu, Matrix

field = GF(1_073_741_789).on(Gpu())
a = Matrix(field, rows)  # products, determinants, inverses and solutions use the GPU
```

With the graphics inside of an Intel processor from 2024, a product of two matrices with 4096 rows and columns
takes 1.0 s. FLINT needs 5.6 s on one core of that processor. A GPU and its driver are a lot of code from
others, so Sorrel checks each product before you see it. A wrong one would pass with a chance of at most
2⁻⁵⁷.

The judges are FLINT 3.6.0, python-flint for calls
from Python, and SymEngine for formulas. They run in a [podman](https://podman.io) image, which the first
run makes in about half an hour. `./bench` compares times, memory and answers:

```sh
./bench --list
./bench multiply gcd --setting small
```

The questions are in `benchmarks/questions.py`. They were fixed before any tuning, and none is ever
changed or removed.

## Hack on it 🔧

You need [uv](https://docs.astral.sh/uv/), [Rust](https://rustup.rs),
[cargo-deny](https://embarkstudios.github.io/cargo-deny/) and [pre-commit](https://pre-commit.com).
Then:

```sh
pre-commit install
./check
```

`./check` runs everything that CI runs. `./platforms` runs the tests on other processors and systems, and needs
[podman](https://podman.io). `tools/wheels.py` makes the package for users, with both builds in it. With
`SORREL_BUILD=x86-64` before Python starts, you get the slower one on any processor.

A tag such as `v0.1.0` starts `.github/workflows/release.yml`. It builds and tests the package on Linux
and Windows, and makes a draft of a release with the files.

The rest of this part shows the usual changes, one by one.

Every new function gets an example that runs as a test, a test that checks its answers in a second way,
an operation in `comparison/operations.py`, and a planned mistake in `tests/breaks.toml` that its tests
have to notice.

### Add a ring

A ring is a small value, and its elements are plain data that don't know their ring. This one has the
numbers a + b·i with integers a and b:

```rust
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_matrix::{Entries, Matrices, Matrix};
use sorrel_ring::{Ring, ZZ, laws};

#[derive(Clone, Debug, PartialEq)]
struct Gaussian;

impl Ring for Gaussian {
    type Element = [Integer; 2];

    fn zero(&self) -> Self::Element {
        self.integer(&Integer::ZERO)
    }
    fn one(&self) -> Self::Element {
        self.integer(&Integer::ONE)
    }
    fn integer(&self, n: &Integer) -> Self::Element {
        [n.clone(), Integer::ZERO]
    }
    fn is_zero(&self, a: &Self::Element) -> bool {
        a[0].is_zero() && a[1].is_zero()
    }
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] + &b[0], &a[1] + &b[1]]
    }
    fn sub(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] - &b[0], &a[1] - &b[1]]
    }
    fn negate(&self, a: &Self::Element) -> Self::Element {
        self.sub(&self.zero(), a)
    }
    fn mul(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] * &b[0] - &a[1] * &b[1], &a[0] * &b[1] + &a[1] * &b[0]]
    }
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        // Times c - d*i, the divisor c + d*i becomes the integer c^2 + d^2.
        let size = &b[0] * &b[0] + &b[1] * &b[1];
        let [x, y] = self.mul(a, &[b[0].clone(), -&b[1]]);
        Ok([ZZ.divide(&x, &size)?, ZZ.divide(&y, &size)?])
    }
    fn characteristic(&self) -> Integer {
        Integer::ZERO
    }
    fn size(&self) -> Integer {
        Integer::ZERO
    }
    fn text(&self, a: &Self::Element) -> String {
        format!("{} + {}*i", a[0], a[1])
    }
}

// The usual ways to compute with matrices are right for every ring.
impl Entries for Gaussian {}

let number = |a: i64, b: i64| [Integer::from(a), Integer::from(b)];
let some = [number(0, 0), number(1, 0), number(0, 1), number(-2, 3), number(5, 5)];
assert_eq!(laws::check(&Gaussian, &some), Ok(()));

let a = Matrix::new(2, 2, vec![number(1, 1), number(0, 2), number(3, 0), number(1, -1)]).unwrap();
let determinant = Matrices::new(Gaussian).determinant(&a, &Limits::none()).unwrap();
assert_eq!(determinant, number(2, -6));
```

`laws::check` tries the laws that every ring obeys, and all functions for whole lists. When a benchmark
shows that one of these functions is too slow, the ring replaces it, and everything above gets faster.
One more line, `impl sorrel_mpoly::Multivariate for Gaussian {}`, makes polynomials in several variables
with coefficients in this ring.

Python can use the rings in one list, at the end of `crates/sorrel-py/src/rings.rs`. A new one also needs
its lines in the table of conversions, `crates/sorrel-py/src/convert.rs`.

### Add an algorithm

Ask for the weakest trait that is enough, so that it works for as many rings as possible:

```rust
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::{EuclideanDomain, ZZ};

/// The greatest common divisor of a whole list: of integers, or of polynomials over a field.
fn common_divisor<R: EuclideanDomain>(
    ring: &R,
    list: &[R::Element],
    limits: &Limits,
) -> Result<R::Element> {
    let mut common = ring.zero();
    for x in list {
        limits.check()?;
        [common, _, _] = ring.extended_gcd(&common, x, limits)?;
    }
    Ok(common)
}

let list = [12, 18, 30].map(Integer::from);
assert_eq!(common_divisor(&ZZ, &list, &Limits::none()), Ok(Integer::from(6)));
```

- Name the book or the paper that it comes from.
- Take `&Limits`, and ask `check` in every long loop. Then a user can stop it, or give it a limit.
- An input that makes no sense is an `Error`. Nothing may panic.
- Write a special version for one ring only when a benchmark shows that it pays.

### Add a kernel

A kernel is an innermost loop that takes nearly all the time. It is written once, in MLIR, and says what
one number of the result is:

```mlir
// kernels/matrix.mlir
%product = arith.muli %x_wide, %y_wide : i64
```

`uv run tools/kernels.py` turns it into OpenCL C for a GPU, and into Rust that computes many of these numbers
side by side:

```rust,ignore
// crates/sorrel-word/src/generated/matrix.rs
let product: [[u64; COLUMNS]; ROWS] =
    from_fn(|i| from_fn(|j| x_wide[i].wrapping_mul(y_wide[j])));
```

Put the new kernel into `kernels/`, run the tool, and commit all three files. `./check` fails when they don't
belong together. An operation that the tool doesn't know is refused by its name, and gets a line in
its tables `OPERATIONS` and `OPENCL_OPERATIONS`. A planned mistake in a kernel has to be noticed with AVX2,
without it, and on a GPU. A kernel stays only if it is at least as fast as the same loop by hand.

### Add a Python function

It goes into the class that it belongs to. `each!` picks the Rust function for the ring once per call:

```rust,ignore
// crates/sorrel-py/src/matrix.rs
/// The sum of the entries on the diagonal.
///
/// >>> from sorrel import Matrix
/// >>> Matrix([[1, 2], [3, 4]]).trace()
/// 5
fn trace<'py>(&self, py: Python<'py>) -> Answer<'py> {
    wrap(
        py,
        each!(AnyMatrix, &*self.now(), a => {
            a.entry(a.space().trace(&a.matrix).map_err(Failure)?)
        }),
    )
}
```

Its types go into the stub, and `./check` compares the two:

```python
# python/sorrel/_native.pyi
def trace(self) -> Any: ...
```

A function that may take long also gets `**limits` and does its work in `run`, as `det` does. Then Python
can do other things meanwhile, and Ctrl-C stops it. `uv run pytest` builds the package again by itself.

### Turn a prototype into Rust

A new idea may start in Python, in `python/sorrel/prototype/`, with nothing but the standard library and
Sorrel. Nothing else may import from there, and its tests call the function that users will call. Once
its name and its arguments no longer change:

1. Write it in Rust with the same name and arguments. The same tests now run on the new version.
2. Move the Python version to `tests/`, where it stays as a slow second opinion.
3. Compare both on random questions, and measure both.

```python
import random

from sorrel import ZZ


def gcd(a, b):
    """The former prototype."""
    while b:
        a, b = b, a % b
    return abs(a)


def test_gcd_like_the_prototype():
    for _ in range(100):
        a, b = (ZZ(random.getrandbits(200)) for _ in range(2))
        assert a.gcd(b) == gcd(a, b)
```

## Licence

[LGPL-3.0-or-later](COPYING.LESSER), like FLINT. [NOTICE](NOTICE) names the files with code from
other projects, and [LICENCES.txt](LICENCES.txt) has the licences of the crates in the package.
