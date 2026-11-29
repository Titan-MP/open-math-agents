"""Interval certificates for the fixed odd powerful core 3^7 * 139^2.

Run with the notes/Erdos1052 directory from @ubuwaits/open-math-agents
revision 3956165ebdbbe5920bf147a1d571025cce305579 on PYTHONPATH.
A failed or interrupted computation gives no certificate.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, prod

from core_bounds_1052 import forced
from erdos1052_fermat_bases import certified_prime
from erdos1052_fixed_core_gaps import interval_gap, suffix_options
from search_1052 import factor

CORE = 3**7 * 139**2
SPENT = {5, 19, 23, 137, 151, 547, 4831, 9661}

# Name, divisor of the binary seed, extra forced primes, forbidden primes,
# precision, and whether a Fermat terminal is required.
CASES = (
    ("without31", 1, (), (31,), 80, False),
    ("odd_with31", 3, (31,), (), 150, False),
    ("height2", 17, (), (), 70, False),
    ("height3_with31", 257, (31,), (), 120, False),
    ("height4", 65537, (), (), 40, False),
    ("height5", 641, (), (), 70, False),
    ("high_without61", 1, (31,), (61,), 170, True),
    ("high_with61", 1, (31, 61), (), 170, True),
)


def terminal_interval(ratio, supplies, forbidden, low):
    """Use the mandatory F_t terminal to reject exhausted ternary supplies.

    All interval and reciprocal path bounds are exactly the ones provided
    by @ubuwaits' interval_gap and suffix_options. Only the terminal test
    at the beginning of a node is new.
    """
    supplies = tuple(supplies)
    forbidden = frozenset(forbidden) | {p for p, _ in supplies}
    supply_value = prod(p**e for p, e in supplies)
    scale = supply_value // gcd(supply_value, ratio.denominator)
    nodes, largest = 0, 0

    def visit(previous, stock, numerator, denominator, seen):
        nonlocal nodes, largest
        if not seen and all(p != 3 for p, e in stock):
            return
        nodes += 1
        if numerator >= 2 * denominator:
            return
        target = low.numerator * denominator
        gap = target - low.denominator * numerator
        if gap <= 0:
            raise ArithmeticError("Current ratio falls inside the requested interval.")
        copies = sum(e for _, e in stock)
        ceiling = max(previous, (2*copies+4)*target//gap+1)
        largest = max(largest, ceiling)
        for q, d, j, used, _ in suffix_options(
                stock, previous, ceiling, forbidden, target, gap,
                path_depth=3, distinct_starts=True):
            used = dict(used)
            remaining = tuple((p, e-used.get(p, 0)) for p, e in stock
                              if e > used.get(p, 0))
            if denominator % d:
                raise ArithmeticError("Odd part is unavailable for cancellation.")
            eligible = q % 3 == 2 and q % 512 == 1
            visit(q, remaining+((q, 1),), numerator << j,
                  denominator//d*q, seen or eligible)

    visit(1, supplies, ratio.numerator*scale, ratio.denominator*scale, False)
    return nodes, largest


def check_basics():
    assert forced(CORE, 1) == (SPENT, 1565001, Fraction(2097152, 1565001))
    assert all(p % 512 != 1 or p % 3 != 2 for p in SPENT | {3, 139, 31, 61})
    seeds = {0: 3, 1: 5, 2: 17, 3: 257, 4: 65537, 5: 641, 6: 274177}
    for t, s in seeds.items():
        assert pow(2, 2**t, s) == s-1
    assert forced(CORE, seeds[1]) is None and forced(CORE, seeds[6]) is None
    chain = (59649589127497217, 733, 367, 23)
    assert pow(2, 128, chain[0]) == chain[0]-1
    assert all(certified_prime(p) for p in chain)
    assert all((p+1) % q == 0 for p, q in zip(chain, chain[1:]))
    assert all(p not in SPENT | {3, 139} for p in chain[:-1])
    assert chain[-1] in SPENT


def run_case(row):
    name, seed, forced_primes, excluded, precision, use_terminal = row
    fixed, supply_value, ratio = forced(CORE, seed)
    for p in forced_primes:
        assert certified_prime(p) and p not in fixed and p not in (3, 139)
        odd_part = (p+1) // ((p+1) & -(p+1))
        assert supply_value % odd_part == 0
        supply_value = supply_value // odd_part * p
        ratio *= Fraction(p+1, p)
        fixed = fixed | {p}
    forbidden = fixed | {3, 139} | set(excluded)
    lower = 2 - Fraction(1, 2**precision)
    arguments = ratio, factor(supply_value), forbidden, lower
    if use_terminal:
        result = terminal_interval(*arguments)
    else:
        result = interval_gap(*arguments, max_bits=350, max_nodes=10_000_000,
                              path_depth=3, distinct_starts=True)
    if result is None:
        raise ArithmeticError(f"No interval certificate for {name}.")
    print(name, precision, *result, flush=True)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without the -O option so every assertion is checked.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="Certificate row names; default is every row")
    selected = set(parser.parse_args().cases)
    if selected - {row[0] for row in CASES}:
        parser.error("Unknown certificate row")
    check_basics()
    for row in CASES:
        if not selected or row[0] in selected:
            run_case(row)
