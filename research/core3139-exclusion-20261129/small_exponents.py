"""Exclude each exponent 0 through 170 by descending prime cancellation."""
from collections import Counter
from functools import lru_cache
from math import gcd, prod

from sympy import factorint


@lru_cache(None)
def factors(n):
    result = tuple(sorted((int(p), int(e)) for p, e in factorint(n).items()))
    if prod(p**e for p, e in result) != n:
        raise ArithmeticError("Incorrect candidate factorization.")
    if not all(e > 0 and certified_prime(p) for p, e in result):
        raise ArithmeticError("Invalid prime certificate.")
    return result


@lru_cache(None)
def certified_prime(p):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    predecessor = factors(p-1)
    # Full Lucas certificate for p using the recursively verified
    # factorization of p-1. SymPy supplies factor candidates only.
    for g in range(2, p):
        if pow(g, p-1, p) == 1 and all(
                gcd(pow(g, (p-1)//r, p)-1, p) == 1 for r, _ in predecessor):
            return True
    return False


def no_support(a):
    balance = Counter(dict(factors(2**a+1))) if a else Counter()
    balance[2] -= a+1
    for p, e in ((3, 7), (139, 2)):
        balance.update(dict(factors(p**e+1)))
        balance[p] -= e
    while True:
        q = max((p for p, e in balance.items() if p != 2 and e), default=0)
        if not q:
            return balance[2] != 0
        if balance[q] != 1 or q in (3, 139):
            return True
        # The largest nonzero odd valuation must come from one new
        # simple q. Every odd factor of q+1 is smaller than q.
        del balance[q]
        balance.update(dict(factors(q+1)))


if __name__ == "__main__":
    for exponent in range(171):
        if not no_support(exponent):
            raise ArithmeticError(f"Found an admissible support at {exponent=}.")
    print("Verified all 171 exponents from 0 through 170.")
    print(factors.cache_info())
    print(certified_prime.cache_info())
