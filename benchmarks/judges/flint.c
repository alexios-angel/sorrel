/* Answers the questions of ../questions.py with FLINT: flint FILE SECONDS
 *
 * It prints the best time in seconds, the peak memory in KiB while it worked, and the answer. Long
 * answers are shortened to a hash, which Sorrel's program computes in the same way.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <acb.h>
#include <arb.h>
#include <arb_fmpz_poly.h>
#include <arb_mat.h>
#include <flint.h>
#include <fmpq.h>
#include <fmpq_mat.h>
#include <fmpq_poly.h>
#include <fmpq_vec.h>
#include <fmpz.h>
#include <fmpz_factor.h>
#include <fmpz_lll.h>
#include <fmpz_mat.h>
#include <fmpz_mod.h>
#include <fmpz_mod_vec.h>
#include <fmpz_mpoly.h>
#include <fmpz_mpoly_factor.h>
#include <fmpz_poly.h>
#include <fmpz_poly_factor.h>
#include <fmpz_vec.h>
#include <fq_nmod.h>
#include <fq_zech.h>
#include <nmod_mat.h>
#include <nmod_poly.h>
#include <nmod_poly_factor.h>
#include <nmod_vec.h>
#include <ulong_extras.h>

/* ---------------------------------------------------------------- questions */

typedef struct {
	ulong count, width;
	unsigned char *data;
} argument;

static char operation[33];
static argument arguments[8];
static double budget;

static void read_question(const char *path)
{
	FILE *file = fopen(path, "rb");
	ulong count, i;

	if (!file || fread(operation, 1, 32, file) != 32 || fread(&count, 8, 1, file) != 1)
		exit(2);
	for (i = 0; i < count; i++) {
		argument *a = &arguments[i];
		ulong size;

		if (fread(a, 8, 2, file) != 2)
			exit(2);
		size = (a->count * a->width + 7) / 8 * 8;
		a->data = malloc(size + 8);
		if (fread(a->data, 1, size, file) != size)
			exit(2);
	}
	fclose(file);
}

static slong count_of(int i)
{
	return arguments[i].count;
}

/* An argument as small numbers. */
static ulong *words(int i)
{
	argument *a = &arguments[i];
	ulong *result = malloc(8 * a->count + 8), k;

	for (k = 0; k < a->count; k++)
		result[k] = a->width == 1 ? a->data[k] : *(ulong *)(a->data + k * a->width);
	return result;
}

static slong number(int i, int k)
{
	return *(slong *)(arguments[i].data + k * arguments[i].width);
}

/* An argument as integers of any size. */
static fmpz *integers(int i)
{
	argument *a = &arguments[i];
	fmpz *result = _fmpz_vec_init(a->count);
	ulong k;

	for (k = 0; k < a->count; k++)
		fmpz_set_signed_ui_array(result + k, (ulong *)(a->data + k * a->width),
					 a->width / 8);
	return result;
}

static fmpq *fractions(int i)
{
	slong count = count_of(i), k;
	fmpz *a = integers(i), *b = integers(i + 1);
	fmpq *result = _fmpq_vec_init(count);

	for (k = 0; k < count; k++)
		fmpq_set_fmpz_frac(result + k, a + k, b + k);
	return result;
}

/* ------------------------------------------------------------------ answers */

static ulong hash = 0xcbf29ce484222325;

static void put_word(ulong word)
{
	hash = (hash ^ word) * 0x9e3779b97f4a7c15;
	hash ^= hash >> 32;
}

/* An integer goes in as twice its length plus its sign, and then its digits. */
static void put_ui(ulong x)
{
	put_word(2 * (x != 0));
	if (x)
		put_word(x);
}

static void put_fmpz(const fmpz_t x)
{
	slong size = fmpz_is_zero(x) ? 0 : fmpz_size(x), i;
	ulong *digits = malloc(8 * size + 8);
	fmpz_t absolute;

	put_word(2 * size + (fmpz_sgn(x) < 0));
	fmpz_init(absolute);
	fmpz_abs(absolute, x);
	fmpz_get_ui_array(digits, size, absolute);
	for (i = 0; i < size; i++)
		put_word(digits[i]);
	fmpz_clear(absolute);
	free(digits);
}

static void put_words(const ulong *x, slong count)
{
	while (count-- > 0)
		put_ui(*x++);
}

static void put_integers(const fmpz *x, slong count)
{
	while (count-- > 0)
		put_fmpz(x++);
}

static void put_fmpq(const fmpq_t x)
{
	put_fmpz(fmpq_numref(x));
	put_fmpz(fmpq_denref(x));
}

static void put_text(const char *text)
{
	while (*text)
		put_word(*text++);
}

/* For factors, whose order is free: hash each one from the start and add the hashes. */
static ulong total;

static void end_part(ulong exponent)
{
	put_ui(exponent);
	total += hash;
	hash = 0xcbf29ce484222325;
}

/* ------------------------------------------------------------------- timing */

static double best = 1e300;

static double now(void)
{
	struct timespec t;

	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec + 1e-9 * t.tv_nsec;
}

static void forget_peak_memory(void)
{
	FILE *file = fopen("/proc/self/clear_refs", "w");

	if (file) {
		fputs("5", file);
		fclose(file);
	}
}

static long peak_memory(void)
{
	char line[256];
	long result = 0;
	FILE *file = fopen("/proc/self/status", "r");

	while (file && fgets(line, sizeof(line), file))
		sscanf(line, "VmHWM: %ld", &result);
	return result;
}

/* Runs the body again and again until the time is used up. Short ones run in groups, so that
 * reading the clock doesn't count. */
#define TIME(...) do {                                                          \
	ulong group = 1, turn;                                                  \
	double start, end = now() + budget, taken;                              \
	int i_;                                                                 \
	for (i_ = 0; i_ < 8; i_++)                                              \
		free(arguments[i_].data);                                       \
	forget_peak_memory();                                                   \
	do {                                                                    \
		start = now();                                                  \
		for (turn = 0; turn < group; turn++) {                          \
			__VA_ARGS__;                                            \
		}                                                               \
		taken = now() - start;                                          \
		if (taken < 5e-5)                                               \
			group *= 2;                                             \
		else if (taken / group < best)                                  \
			best = taken / group;                                   \
	} while (start + taken < end || best > 1e299);                          \
} while (0)

#define IS(name) (!strcmp(operation, name))

/* ----------------------------------------------------- integers, fractions */

static int answer_integers(void)
{
	slong n = count_of(0), i;
	fmpz *a, *b, *c;
	fmpz_t q, r, s;

	fmpz_init(q), fmpz_init(r), fmpz_init(s);
	if (strncmp(operation, "int", 3) || !strncmp(operation, "intpoly", 7) ||
	    !strncmp(operation, "intmat", 6) || IS("int_factor"))
		return 0;
	a = integers(0);
	b = arguments[1].data ? integers(1) : NULL;
	c = arguments[2].data ? integers(2) : _fmpz_vec_init(n);
	if (IS("ints_add")) {
		TIME(_fmpz_vec_add(c, a, b, n));
		put_integers(c, n);
	} else if (IS("ints_mul")) {
		TIME(for (i = 0; i < n; i++) fmpz_mul(c + i, a + i, b + i));
		put_integers(c, n);
	} else if (IS("ints_dot")) {
		TIME(_fmpz_vec_dot(q, a, b, n));
		put_fmpz(q);
	} else if (IS("int_mul")) {
		TIME(fmpz_mul(q, a, b));
		put_fmpz(q);
	} else if (IS("int_div")) {
		TIME(fmpz_fdiv_qr(q, r, a, b));
		put_fmpz(q), put_fmpz(r);
	} else if (IS("int_gcd")) {
		TIME(fmpz_gcd(q, a, b));
		put_fmpz(q);
	} else if (IS("int_gcdext")) {
		TIME(fmpz_xgcd(q, r, s, a, b));
		put_fmpz(q);
		fmpz_mul(r, r, a), fmpz_addmul(r, s, b);
		put_ui(fmpz_equal(r, q));
	} else if (IS("int_powmod")) {
		TIME(fmpz_powm(q, a, b, c));
		put_fmpz(q);
	} else {
		return 0;
	}
	return 1;
}

static int answer_decimal(void)
{
	fmpz *a;
	char *text;
	fmpz_t q;

	if (!IS("int_to_decimal") && !IS("int_from_decimal"))
		return 0;
	a = integers(0);
	text = fmpz_get_str(NULL, 10, a);
	if (IS("int_to_decimal")) {
		TIME(flint_free(fmpz_get_str(NULL, 10, a)));
		put_text(text);
	} else {
		fmpz_init(q);
		TIME(fmpz_set_str(q, text, 10));
		put_fmpz(q);
	}
	return 1;
}

static int answer_fractions(void)
{
	fmpq_t r, term;
	slong k, n = count_of(0);

	fmpq_init(r), fmpq_init(term);
	if (IS("fraction_harmonic")) {
		n = number(0, 0);
		TIME(fmpq_zero(r);
		     for (k = 1; k <= n; k++) {
			fmpq_set_si(term, 1, k);
			fmpq_add(r, r, term);
		     });
	} else if (IS("fractions_dot")) {
		fmpq *a = fractions(0), *b = fractions(2);

		TIME(_fmpq_vec_dot(r, a, b, n));
	} else if (IS("fraction_mul")) {
		fmpq *a = fractions(0), *b = fractions(2);

		TIME(fmpq_mul(r, a, b));
	} else {
		return 0;
	}
	put_fmpq(r);
	return 1;
}

/* ------------------------------------------------ integers mod n, GF(p^k) */

static int answer_long_modulus(void)
{
	fmpz *m, *x, *y;
	fmpz_mod_ctx_t ctx;
	fmpz_t r;

	if (!IS("bigmod_dot"))
		return 0;
	m = integers(0), x = integers(1), y = integers(2);
	fmpz_init(r);
	fmpz_mod_ctx_init(ctx, m);
	TIME(_fmpz_mod_vec_dot(r, x, y, count_of(1), ctx));
	put_fmpz(r);
	return 1;
}

static int answer_modular(void)
{
	slong n = count_of(1), i;
	ulong *a, *b, *c, one;
	nmod_t mod;

	if (strncmp(operation, "mod_", 4))
		return 0;
	a = words(1);
	b = arguments[2].data ? words(2) : NULL;
	c = malloc(8 * n);
	nmod_init(&mod, number(0, 0));
	if (IS("mod_dot")) {
		dot_params_t params = _nmod_vec_dot_params(n, mod);

		TIME(one = _nmod_vec_dot(a, b, n, mod, params));
		put_ui(one);
	} else if (IS("mod_inverses")) {
		TIME(for (i = 0; i < n; i++) c[i] = nmod_inv(a[i], mod));
		put_words(c, n);
	} else if (IS("mod_powers")) {
		TIME(for (i = 0; i < n; i++) c[i] = nmod_pow_ui(a[i], b[i], mod));
		put_words(c, n);
	} else {
		return 0;
	}
	return 1;
}

static void set_nmod_poly(nmod_poly_t f, const ulong *x, slong count)
{
	while (count-- > 0)
		nmod_poly_set_coeff_ui(f, count, x[count]);
}

/* The same steps for both kinds of fields in FLINT. The one with tables is faster and has to have
 * a small field. Its fq_zech_get_nmod_poly leaves old coefficients above the new ones, so f has to
 * be zero before. */
#define FIELD(T) do {                                                           \
	T##_ctx_t ctx;                                                          \
	T##_struct *a = malloc(n * sizeof(T##_struct));                         \
	T##_struct *b = malloc(n * sizeof(T##_struct));                         \
	T##_struct *c = malloc(n * sizeof(T##_struct));                         \
	T##_ctx_init_modulus(ctx, modulus, "a");                                \
	for (i = 0; i < n; i++) {                                               \
		T##_init(a + i, ctx), T##_init(b + i, ctx), T##_init(c + i, ctx); \
		nmod_poly_zero(f);                                              \
		set_nmod_poly(f, x + i * d, d);                                 \
		T##_set_nmod_poly(a + i, f, ctx);                               \
		nmod_poly_zero(f);                                              \
		set_nmod_poly(f, y + i * d, d);                                 \
		T##_set_nmod_poly(b + i, f, ctx);                               \
		if (IS("field_inverse") && T##_is_zero(a + i, ctx))             \
			T##_one(a + i, ctx);                                    \
	}                                                                       \
	if (IS("field_mul"))                                                    \
		TIME(for (i = 0; i < n; i++) T##_mul(c + i, a + i, b + i, ctx)); \
	else                                                                    \
		TIME(for (i = 0; i < n; i++) T##_inv(c + i, a + i, ctx));       \
	for (i = 0; i < n; i++) {                                               \
		nmod_poly_zero(f);                                              \
		T##_get_nmod_poly(f, c + i, ctx);                               \
		for (k = 0; k < d; k++)                                         \
			put_ui(nmod_poly_get_coeff_ui(f, k));                   \
	}                                                                       \
} while (0)

static int answer_fields(void)
{
	ulong p, *x, *y;
	slong d, n, i, k;
	nmod_poly_t modulus, f;

	if (strncmp(operation, "field_", 6))
		return 0;
	p = number(0, 0);
	d = count_of(1) - 1;
	n = count_of(2) / d;
	x = words(2), y = words(3);
	nmod_poly_init(modulus, p), nmod_poly_init(f, p);
	set_nmod_poly(modulus, words(1), d + 1);
	if (p < 100)
		FIELD(fq_zech);
	else
		FIELD(fq_nmod);
	return 1;
}

/* ------------------------------------------------------------- polynomials */

static void put_nmod_poly(const nmod_poly_t f)
{
	put_ui(f->length);
	put_words(f->coeffs, f->length);
}

static void put_nmod_factors(const nmod_poly_factor_t factors)
{
	slong i;

	for (i = 0; i < factors->num; i++) {
		put_nmod_poly(factors->p + i);
		end_part(factors->exp[i]);
	}
}

static void factor_mod(const nmod_poly_t a)
{
	nmod_poly_factor_t factors;

	TIME(nmod_poly_factor_init(factors);
	     nmod_poly_factor(factors, a);
	     nmod_poly_factor_clear(factors));
	nmod_poly_factor_init(factors);
	nmod_poly_factor(factors, a);
	put_nmod_factors(factors);
}

static void roots_mod(const nmod_poly_t a)
{
	nmod_poly_factor_t factors;

	nmod_poly_factor_init(factors);
	TIME(nmod_poly_roots(factors, a, 0));
	put_nmod_factors(factors);
}

static void power_mod(const nmod_poly_t a)
{
	fmpz *e = integers(2);
	nmod_poly_t c, f, inverse;

	nmod_poly_init(c, a->mod.n), nmod_poly_init(f, a->mod.n);
	nmod_poly_init(inverse, a->mod.n);
	set_nmod_poly(f, words(3), count_of(3));
	TIME(nmod_poly_reverse(inverse, f, f->length);
	     nmod_poly_inv_series(inverse, inverse, f->length);
	     nmod_poly_powmod_fmpz_binexp_preinv(c, a, e, f, inverse));
	put_nmod_poly(c);
}

static void values_mod(const nmod_poly_t a)
{
	slong n = count_of(2);
	ulong *points = words(2), *values = malloc(8 * n);

	TIME(nmod_poly_evaluate_nmod_vec(values, a, points, n));
	put_words(values, n);
}

static int answer_polynomials_mod(void)
{
	nmod_poly_t a, b, c, d;
	ulong p = number(0, 0);

	if (strncmp(operation, "modpoly_", 8))
		return 0;
	nmod_poly_init(a, p), nmod_poly_init(b, p), nmod_poly_init(c, p), nmod_poly_init(d, p);
	set_nmod_poly(a, words(1), count_of(1));
	if (arguments[2].data)
		set_nmod_poly(b, words(2), count_of(2));
	if (IS("modpoly_mul")) {
		TIME(nmod_poly_mul(c, a, b));
		put_nmod_poly(c);
	} else if (IS("modpoly_divrem")) {
		TIME(nmod_poly_divrem(c, d, a, b));
		put_nmod_poly(c), put_nmod_poly(d);
	} else if (IS("modpoly_gcd")) {
		TIME(nmod_poly_gcd(c, a, b));
		put_nmod_poly(c);
	} else if (IS("modpoly_values")) {
		values_mod(a);
	} else if (IS("modpoly_powmod")) {
		power_mod(a);
	} else if (IS("modpoly_factor")) {
		factor_mod(a);
	} else if (IS("modpoly_roots")) {
		roots_mod(a);
	} else {
		return 0;
	}
	return 1;
}

static void set_fmpz_poly(fmpz_poly_t f, int i)
{
	slong count = count_of(i);
	fmpz *a = integers(i);

	while (count-- > 0)
		fmpz_poly_set_coeff_fmpz(f, count, a + count);
}

static void set_fmpq_poly(fmpq_poly_t f, int i)
{
	slong count = count_of(i);
	fmpq *a = fractions(i);

	while (count-- > 0)
		fmpq_poly_set_coeff_fmpq(f, count, a + count);
}

static void put_fmpz_poly(const fmpz_poly_t f)
{
	put_ui(f->length);
	put_integers(f->coeffs, f->length);
}

static void put_fmpq_poly(const fmpq_poly_t f)
{
	slong i, count = fmpq_poly_length(f);
	fmpq_t x;

	fmpq_init(x);
	put_ui(count);
	for (i = 0; i < count; i++) {
		fmpq_poly_get_coeff_fmpq(x, f, i);
		put_fmpq(x);
	}
}

static int answer_polynomials_qq(void)
{
	fmpq_poly_t f, g, h;

	if (!IS("ratpoly_mul"))
		return 0;
	fmpq_poly_init(f), fmpq_poly_init(g), fmpq_poly_init(h);
	set_fmpq_poly(f, 0), set_fmpq_poly(g, 2);
	TIME(fmpq_poly_mul(h, f, g));
	put_fmpq_poly(h);
	return 1;
}

static void factor_poly(const fmpz_poly_t a)
{
	fmpz_poly_factor_t factors;
	slong i;

	TIME(fmpz_poly_factor_init(factors);
	     fmpz_poly_factor(factors, a);
	     fmpz_poly_factor_clear(factors));
	fmpz_poly_factor_init(factors);
	fmpz_poly_factor(factors, a);
	for (i = 0; i < factors->num; i++) {
		put_fmpz_poly(factors->p + i);
		end_part(factors->exp[i]);
	}
	put_fmpz(&factors->c);
}

static int answer_polynomials(void)
{
	fmpz_poly_t a, b, c;
	fmpz_t r;

	if (strncmp(operation, "intpoly_", 8))
		return 0;
	fmpz_init(r);
	fmpz_poly_init(a), fmpz_poly_init(b), fmpz_poly_init(c);
	set_fmpz_poly(a, 0);
	if (arguments[1].data)
		set_fmpz_poly(b, 1);
	if (IS("intpoly_mul")) {
		TIME(fmpz_poly_mul(c, a, b));
		put_fmpz_poly(c);
	} else if (IS("intpoly_gcd")) {
		TIME(fmpz_poly_gcd(c, a, b));
		put_fmpz_poly(c);
	} else if (IS("intpoly_resultant")) {
		TIME(fmpz_poly_resultant(r, a, b));
		put_fmpz(r);
	} else if (IS("intpoly_factor")) {
		factor_poly(a);
	} else {
		return 0;
	}
	return 1;
}

/* ---------------------------------------------------------------- matrices */

static void set_nmod_mat(nmod_mat_t a, slong rows, slong columns, int i)
{
	ulong *x = words(i);
	slong r, c;

	nmod_mat_init(a, rows, columns, number(0, 0));
	for (r = 0; r < rows; r++)
		for (c = 0; c < columns; c++)
			nmod_mat_entry(a, r, c) = x[r * columns + c];
	free(x);
}

static void put_nmod_mat(const nmod_mat_t a)
{
	slong r, c;

	for (r = 0; r < a->r; r++)
		for (c = 0; c < a->c; c++)
			put_ui(nmod_mat_entry(a, r, c));
}

static int answer_matrices_mod(void)
{
	slong n;
	nmod_mat_t a, b, c;
	ulong r = 0;

	if (strncmp(operation, "modmat_", 7))
		return 0;
	n = number(1, 0);
	if (IS("modmat_mul") || IS("modmat_mul_gpu")) {
		slong k = number(1, 1), m = number(1, 2);

		set_nmod_mat(a, n, k, 2);
		set_nmod_mat(b, k, m, 3);
		nmod_mat_init(c, n, m, a->mod.n);
		TIME(nmod_mat_mul(c, a, b));
		put_nmod_mat(c);
		return 1;
	}
	set_nmod_mat(a, n, n, 2);
	if (IS("modmat_det")) {
		TIME(r = nmod_mat_det(a));
		put_ui(r);
	} else if (IS("modmat_inverse")) {
		nmod_mat_init(c, n, n, a->mod.n);
		TIME(nmod_mat_inv(c, a));
		put_nmod_mat(c);
	} else if (IS("modmat_solve")) {
		ulong *x = malloc(8 * n), *y = words(3);

		TIME(nmod_mat_solve_vec(x, a, y));
		put_words(x, n);
	} else {
		return 0;
	}
	return 1;
}

static void set_fmpz_mat(fmpz_mat_t a, slong rows, slong columns, int i)
{
	fmpz *x = integers(i);
	slong r, c;

	fmpz_mat_init(a, rows, columns);
	for (r = 0; r < rows; r++)
		for (c = 0; c < columns; c++)
			fmpz_swap(fmpz_mat_entry(a, r, c), x + r * columns + c);
	_fmpz_vec_clear(x, rows * columns);
}

static void put_fmpz_mat(const fmpz_mat_t a)
{
	slong r, c;

	for (r = 0; r < a->r; r++)
		for (c = 0; c < a->c; c++)
			put_fmpz(fmpz_mat_entry(a, r, c));
}

static int answer_matrices_qq(void)
{
	slong n = number(0, 0), m = number(0, 1), i;
	fmpq_mat_t f, g;
	fmpq *x;

	if (!IS("ratmat_rref"))
		return 0;
	x = fractions(1);
	fmpq_mat_init(f, n, m), fmpq_mat_init(g, n, m);
	for (i = 0; i < n * m; i++)
		fmpq_set(fmpq_mat_entry(f, i / m, i % m), x + i);
	TIME(fmpq_mat_rref(g, f));
	for (i = 0; i < n * m; i++)
		put_fmpq(fmpq_mat_entry(g, i / m, i % m));
	return 1;
}

static int multiply_matrices(void)
{
	slong n = number(0, 0), k = number(0, 1), m = number(0, 2);
	fmpz_mat_t a, b, c;

	if (!IS("intmat_mul"))
		return 0;
	set_fmpz_mat(a, n, k, 1);
	set_fmpz_mat(b, k, m, 2);
	fmpz_mat_init(c, n, m);
	TIME(fmpz_mat_mul(c, a, b));
	put_fmpz_mat(c);
	return 1;
}

static int answer_matrices(void)
{
	slong n = number(0, 0), i;
	fmpz_mat_t a, b, c;
	fmpz_t r;

	if (strncmp(operation, "intmat_", 7) || IS("intmat_mul"))
		return 0;
	fmpz_init(r);
	set_fmpz_mat(a, n, n, 1);
	if (IS("intmat_det")) {
		TIME(fmpz_mat_det(r, a));
		put_fmpz(r);
	} else if (IS("intmat_solve")) {
		fmpq_t x;

		set_fmpz_mat(b, n, 1, 2);
		fmpz_mat_init(c, n, 1);
		TIME(fmpz_mat_solve(c, r, a, b));
		fmpq_init(x);
		for (i = 0; i < n; i++) {
			fmpq_set_fmpz_frac(x, fmpz_mat_entry(c, i, 0), r);
			put_fmpq(x);
		}
	} else if (IS("intmat_charpoly")) {
		fmpz_poly_t f;

		fmpz_poly_init(f);
		TIME(fmpz_mat_charpoly(f, a));
		put_fmpz_poly(f);
	} else {
		return 0;
	}
	return 1;
}

/* ------------------------------------------------------------------ primes */

static void factor_words(void)
{
	slong n = count_of(0), i, k;
	ulong *a = words(0);
	n_factor_t *factors = malloc(n * sizeof(n_factor_t));

	TIME(for (i = 0; i < n; i++) {
		n_factor_init(factors + i);
		n_factor(factors + i, a[i], 1);
	     });
	for (i = 0; i < n; i++)
		for (k = 0; k < factors[i].num; k++) {
			put_ui(factors[i].p[k]);
			end_part(factors[i].exp[k]);
		}
}

static void factor_integer(void)
{
	fmpz *a = integers(0);
	fmpz_factor_t factors;
	slong i;

	TIME(fmpz_factor_init(factors);
	     fmpz_factor(factors, a);
	     fmpz_factor_clear(factors));
	fmpz_factor_init(factors);
	fmpz_factor(factors, a);
	for (i = 0; i < factors->num; i++) {
		put_fmpz(factors->p + i);
		end_part(factors->exp[i]);
	}
}

static void primes_below(ulong limit)
{
	ulong count, sum, p;
	n_primes_t primes;

	TIME(n_primes_init(primes);
	     count = 0;
	     sum = 0;
	     while ((p = n_primes_next(primes)) < limit) {
		count++;
		sum += p;
	     }
	     n_primes_clear(primes));
	put_ui(count), put_ui(sum);
}

static int answer_primes(void)
{
	slong n = count_of(0), i;

	if (IS("primes_test")) {
		ulong *a = words(0), *b = malloc(8 * n);

		TIME(for (i = 0; i < n; i++) b[i] = n_is_prime(a[i]));
		put_words(b, n);
	} else if (IS("next_probable_prime")) {
		fmpz *a = integers(0);
		fmpz_t p;

		fmpz_init(p);
		TIME(fmpz_nextprime(p, a, 0));
		put_fmpz(p);
	} else if (IS("primes_below")) {
		primes_below(number(0, 0));
	} else if (IS("factor_words")) {
		factor_words();
	} else if (IS("int_factor")) {
		factor_integer();
	} else {
		return 0;
	}
	return 1;
}

/* ---------------------------------------------------------------- lattices */

static int answer_lattices(void)
{
	slong rows, columns;
	fmpz_mat_t a, b, h;

	if (strncmp(operation, "lattice_", 8))
		return 0;
	rows = number(0, 0), columns = number(0, 1);
	set_fmpz_mat(a, rows, columns, 1);
	fmpz_mat_init(b, rows, columns), fmpz_mat_init(h, rows, columns);
	if (IS("lattice_lll")) {
		fmpz_lll_t parameters;

		/* A reduced basis isn't unique. The Hermite form shows that the lattice is right. */
		fmpz_lll_context_init_default(parameters);
		TIME(fmpz_mat_set(b, a); fmpz_lll(b, NULL, parameters));
		put_ui(fmpz_lll_is_reduced(b, parameters, 1000));
		fmpz_mat_hnf(h, b);
	} else if (IS("lattice_hermite")) {
		TIME(fmpz_mat_hnf(h, a));
	} else if (IS("lattice_smith")) {
		TIME(fmpz_mat_snf(h, a));
	} else {
		return 0;
	}
	put_fmpz_mat(h);
	return 1;
}

/* ------------------------------------------------------- several variables */

static void set_fmpz_mpoly(fmpz_mpoly_t f, int i, const fmpz_mpoly_ctx_t ctx)
{
	slong count = count_of(i + 1), n = number(0, 0), k;
	ulong *exponents = words(i);
	fmpz *a = integers(i + 1);

	fmpz_mpoly_init(f, ctx);
	for (k = 0; k < count; k++)
		fmpz_mpoly_push_term_fmpz_ui(f, a + k, exponents + k * n, ctx);
	fmpz_mpoly_sort_terms(f, ctx);
	_fmpz_vec_clear(a, count);
	free(exponents);
}

/* The order of terms is free, too. A factor may have the other sign. */
static ulong hash_of_terms(const fmpz_mpoly_t f, const fmpz_mpoly_ctx_t ctx)
{
	slong n = fmpz_mpoly_ctx_nvars(ctx), i;
	ulong exponents[8], before = total, result;
	int is_negative;
	fmpz_t c;

	fmpz_init(c);
	total = 0;
	fmpz_mpoly_get_term_coeff_fmpz(c, f, 0, ctx);
	is_negative = fmpz_sgn(c) < 0;
	for (i = 0; i < f->length; i++) {
		fmpz_mpoly_get_term_coeff_fmpz(c, f, i, ctx);
		fmpz_mpoly_get_term_exp_ui(exponents, f, i, ctx);
		if (is_negative)
			fmpz_neg(c, c);
		put_fmpz(c);
		put_words(exponents, n);
		end_part(1);
	}
	result = total;
	total = before;
	return result;
}

static int answer_several(void)
{
	fmpz_mpoly_ctx_t ctx;
	fmpz_mpoly_t a, b, c;

	if (strncmp(operation, "mpoly_", 6))
		return 0;
	fmpz_mpoly_ctx_init(ctx, number(0, 0), ORD_LEX);
	set_fmpz_mpoly(a, 1, ctx);
	if (arguments[3].data)
		set_fmpz_mpoly(b, 3, ctx);
	fmpz_mpoly_init(c, ctx);
	if (IS("mpoly_mul")) {
		TIME(fmpz_mpoly_mul(c, a, b, ctx));
	} else if (IS("mpoly_divide")) {
		TIME(fmpz_mpoly_divides(c, a, b, ctx));
	} else if (IS("mpoly_gcd")) {
		TIME(fmpz_mpoly_gcd(c, a, b, ctx));
	} else if (IS("mpoly_factor")) {
		fmpz_mpoly_factor_t factors;
		slong i;

		fmpz_mpoly_factor_init(factors, ctx);
		TIME(fmpz_mpoly_factor(factors, a, ctx));
		for (i = 0; i < factors->num; i++) {
			put_ui(hash_of_terms(factors->poly + i, ctx));
			end_part(fmpz_get_ui(factors->exp + i));
		}
		return 1;
	} else {
		return 0;
	}
	total = hash_of_terms(c, ctx);
	return 1;
}

/* ------------------------------------------------------------ power series */

static int answer_series(void)
{
	nmod_poly_t a, b;
	slong n;

	if (IS("ratseries_exp")) {
		fmpq_poly_t f, g;

		n = count_of(0);
		fmpq_poly_init(f), fmpq_poly_init(g);
		set_fmpq_poly(f, 0);
		TIME(fmpq_poly_exp_series(g, f, n));
		put_fmpq_poly(g);
		return 1;
	}
	if (strncmp(operation, "series_", 7))
		return 0;
	n = count_of(1);
	nmod_poly_init(a, number(0, 0)), nmod_poly_init(b, number(0, 0));
	set_nmod_poly(a, words(1), n);
	if (IS("series_inverse"))
		TIME(nmod_poly_inv_series(b, a, n));
	else if (IS("series_log"))
		TIME(nmod_poly_log_series(b, a, n));
	else if (IS("series_exp"))
		TIME(nmod_poly_exp_series(b, a, n));
	else if (IS("series_reversion"))
		TIME(nmod_poly_revert_series(b, a, n));
	else
		return 0;
	put_nmod_poly(b);
	return 1;
}

/* -------------------------------------------- real numbers with error bounds */

/* These answers are printed with their bounds. They agree when the two intervals meet. */
static void print_real(const arb_t x, slong bits)
{
	printf("%.9e %ld %s\n", best, peak_memory(), arb_get_str(x, bits * 0.30103, ARB_STR_MORE));
}

static int answer_functions(arb_t y, slong *bits)
{
	arb_t x;

	if (strncmp(operation, "real_", 5) || IS("real_pi"))
		return 0;
	*bits = number(2, 0);
	arb_init(x);
	arb_set_fmpz_2exp(x, integers(0), integers(1));
	if (IS("real_exp"))
		TIME(arb_exp(y, x, *bits));
	else if (IS("real_sin"))
		TIME(arb_sin(y, x, *bits));
	else if (IS("real_log"))
		TIME(arb_log(y, x, *bits));
	else if (IS("real_gamma"))
		TIME(arb_gamma(y, x, *bits));
	else if (IS("real_zeta"))
		TIME(arb_zeta(y, x, *bits));
	else
		return 0;
	return 1;
}

static void set_arb_mat(arb_mat_t a, slong n, int i)
{
	fmpz *entries = integers(i), *exponent = integers(3);
	slong k;

	arb_mat_init(a, n, n);
	for (k = 0; k < n * n; k++)
		arb_set_fmpz_2exp(arb_mat_entry(a, k / n, k % n), entries + k, exponent);
}

static int answer_matrix_real(arb_t y, slong *bits)
{
	slong n = number(0, 0), i;
	arb_mat_t a, b, c;

	if (!IS("realmat_mul"))
		return 0;
	*bits = number(4, 0);
	set_arb_mat(a, n, 1), set_arb_mat(b, n, 2);
	arb_mat_init(c, n, n);
	TIME(arb_mat_mul(c, a, b, *bits));
	for (i = 0; i < n * n; i++)
		arb_addmul_si(y, arb_mat_entry(c, i / n, i % n), i + 1, *bits);
	return 1;
}

static int answer_roots_complex(arb_t y, slong *bits)
{
	slong n = count_of(0) - 1, i;
	fmpz_poly_t f;
	acb_ptr roots;
	acb_t power;

	if (!IS("realpoly_roots"))
		return 0;
	*bits = number(1, 0);
	roots = _acb_vec_init(n);
	fmpz_poly_init(f);
	set_fmpz_poly(f, 0);
	TIME(arb_fmpz_poly_complex_roots(roots, f, 0, *bits));
	acb_init(power);
	for (i = 0; i < n; i++) {
		acb_pow_ui(power, roots + i, 3, *bits + 30);
		arb_add(y, y, acb_realref(power), *bits + 30);
	}
	*bits -= 20;
	return 1;
}

static int answer_reals(void)
{
	slong bits = 0;
	arb_t y;

	arb_init(y);
	if (IS("real_pi")) {
		bits = number(0, 0) * 3.3219280948873624 + 10;
		/* FLINT keeps the digits that it has computed, so forget them each time. */
		TIME(flint_cleanup(); arb_const_pi(y, bits));
	} else if (!answer_functions(y, &bits) && !answer_matrix_real(y, &bits) &&
		   !answer_roots_complex(y, &bits)) {
		return 0;
	}
	print_real(y, bits);
	exit(0);
}

int main(int argc, char **argv)
{
	if (argc != 3)
		return 2;
	read_question(argv[1]);
	budget = atof(argv[2]);
	if (answer_integers() || answer_decimal() || answer_fractions() || answer_modular() ||
	    answer_long_modulus() || answer_fields() || answer_polynomials_mod() ||
	    answer_polynomials() || answer_polynomials_qq() || answer_matrices_mod() ||
	    multiply_matrices() || answer_matrices() || answer_matrices_qq() || answer_primes() ||
	    answer_lattices() || answer_several() || answer_series() || answer_reals()) {
		printf("%.9e %ld %016lx\n", best, peak_memory(), hash + total);
		return 0;
	}
	fprintf(stderr, "not a question for FLINT: %s\n", operation);
	return 3;
}
