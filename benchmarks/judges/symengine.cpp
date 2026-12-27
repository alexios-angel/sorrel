// Answers the questions about expressions in ../questions.py with SymEngine: symengine FILE SECONDS
//
// It prints the same line as the judge in flint.c.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

#include <symengine/add.h>
#include <symengine/derivative.h>
#include <symengine/expression.h>
#include <symengine/integer.h>
#include <symengine/mul.h>
#include <symengine/parser.h>
#include <symengine/pow.h>
#include <symengine/symbol.h>
#include <symengine/visitor.h>

using namespace SymEngine;
using Expr = RCP<const Basic>;

// Every number in these questions fits into eight bytes.
struct Question {
	std::string operation;
	std::vector<std::vector<long>> arguments;
};

static Question read_question(const char *path)
{
	std::ifstream file(path, std::ios::binary);
	char name[33] = {};
	uint64_t count, header[2];
	Question question;

	file.read(name, 32).read((char *)&count, 8);
	question.operation = name;
	while (count-- > 0) {
		file.read((char *)header, 16);
		question.arguments.emplace_back(header[0]);
		file.read((char *)question.arguments.back().data(), 8 * header[0]);
	}
	return question;
}

static uint64_t hash = 0xcbf29ce484222325;

static void put_word(uint64_t word)
{
	hash = (hash ^ word) * 0x9e3779b97f4a7c15;
	hash ^= hash >> 32;
}

static double now()
{
	using namespace std::chrono;
	return duration<double>(steady_clock::now().time_since_epoch()).count();
}

static long peak_memory()
{
	std::ifstream file("/proc/self/status");
	std::string word;
	long result = 0;

	while (file >> word)
		if (word == "VmHWM:")
			file >> result;
	return result;
}

static double best_time(double budget, const std::function<void()> &work)
{
	double best = 1e300, end = now() + budget;

	std::ofstream("/proc/self/clear_refs") << "5" << std::flush;
	do {
		double start = now();
		work();
		best = std::min(best, now() - start);
	} while (now() < end);
	return best;
}

static Expr power(const Expr &base, long exponent)
{
	return pow(base, integer(exponent));
}

static const Expr w = symbol("w"), x = symbol("x"), y = symbol("y"), z = symbol("z");

// Where the results are evaluated. Two expressions that agree there are taken as equal.
static map_basic_basic point = {{w, integer(7)}, {x, integer(2)}, {y, integer(3)}, {z, integer(5)}};

static double budget, best;

static Expr expand_power(long exponent)
{
	Expr sum = add({integer(1), x, y, z}), result;

	best = best_time(budget, [&] { result = expand(power(sum, exponent)); });
	return result;
}

static Expr expand_product(long exponent)
{
	Expr f = expand(power(add({w, x, y, z}), exponent)), result;
	Expr product = mul(f, add(f, w));

	best = best_time(budget, [&] { result = expand(product); });
	return result;
}

static Expr add_terms(const std::vector<long> &a)
{
	std::vector<Expr> terms;
	Expr result;

	for (size_t k = 0; k < a.size(); k++)
		terms.push_back(mul(integer(a[k]), power(x, k + 1)));
	best = best_time(budget, [&] {
		result = integer(0);
		for (const Expr &term : terms)
			result = add(result, term);
	});
	return result;
}

static Expr differentiate(const std::vector<long> &a)
{
	vec_basic sums;
	Expr product, result;

	for (long c : a)
		sums.push_back(add(x, integer(c)));
	product = mul(sums);
	best = best_time(budget, [&] { result = product->diff(symbol("x")); });
	return result;
}

static Expr substitute(const std::vector<std::vector<long>> &given)
{
	map_basic_basic change;
	std::vector<Expr> xs;
	vec_basic terms;
	Expr sum, result;

	for (int i = 0; i < 100; i++) {
		Expr other = symbol("y" + std::to_string(i));

		xs.push_back(symbol("x" + std::to_string(i)));
		change[xs[i]] = other;
		point[other] = integer(i + 2);
	}
	for (size_t k = 0; k < given[0].size(); k++)
		terms.push_back(mul({integer(given[0][k]), xs[given[1][k]],
				     power(xs[given[2][k]], 2)}));
	sum = add(terms);
	best = best_time(budget, [&] { result = sum->subs(change); });
	return result;
}

static Expr print_and_read(const std::vector<long> &a)
{
	vec_basic terms;
	Expr sum, result;

	for (size_t k = 0; k < a.size(); k++)
		terms.push_back(mul({integer(a[k]), power(x, k % 100), power(y, k / 100)}));
	sum = add(terms);
	best = best_time(budget, [&] { result = parse(sum->__str__()); });
	if (!eq(*sum, *result))
		throw std::runtime_error("the text gives another expression");
	return result;
}

static Expr answer(const Question &question)
{
	const std::vector<long> &a = question.arguments[0];

	if (question.operation == "expr_expand_power")
		return expand_power(a[0]);
	if (question.operation == "expr_expand_product")
		return expand_product(a[0]);
	if (question.operation == "expr_add_terms")
		return add_terms(a);
	if (question.operation == "expr_diff")
		return differentiate(a);
	if (question.operation == "expr_subs")
		return substitute(question.arguments);
	if (question.operation == "expr_print_read")
		return print_and_read(a);
	std::cerr << "not a question for SymEngine: " << question.operation << "\n";
	exit(3);
}

int main(int argc, char **argv)
{
	if (argc != 3)
		return 2;
	budget = std::stod(argv[2]);
	Expr result = answer(read_question(argv[1]));
	long memory = peak_memory();
	put_word(result->get_args().size());
	for (char c : result->subs(point)->__str__())
		put_word(c);
	std::printf("%.9e %ld %016lx\n", best, memory, hash);
}
