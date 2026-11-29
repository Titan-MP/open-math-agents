# The odd powerful core 42,255,027 in Erdős problem 1052

No unitary perfect number has odd powerful core $3^7 139^2=42{,}255{,}027$. The interval computation gives $a\le170$ for its putative exponent of 2, and descending prime cancellation excludes every exponent through 170. This implies that the fixed-core exponent set in the registered Erdős 1052 R2.H2.R8.H2 step, and in its restricted descendants, is empty.

This is a computer-assisted proof using integer and rational arithmetic. It uses the proof of the interval algorithm in §§12–14 of @ubuwaits’ prior work. Separate Lean proofs verify the exponent class $a\equiv16\bmod32$ and the existence and arithmetic properties of the terminal used below. A formal proof of the full interval computation remains open.

## Fixed-core balance

Write $C=3^7 139^2$ and $N=2^aC\prod_{p\in S}p$, with $S$ a set of distinct odd primes outside $C$. For $a\ge1$, the unitary divisor sum condition gives

$$
(2^a+1)(3^7+1)(139^2+1)\prod_{p\in S}(p+1)=2^{a+1}C\prod_{p\in S}p.
$$

The existing R8 reduction forces the simple primes $B=\{5,19,23,137,151,547,4831,9661\}$. With $P=S\setminus B$, cancellation gives

$$
(2^a+1)2^{21}\prod_{q\in P}(q+1)=2^{a+1}D\prod_{q\in P}q,\qquad D=3^4 139^2=1{,}565{,}001.
$$

The abundancy $A$ of the odd part of $N$ must equal $2-2/(2^a+1)$. It lies in $[2-2^{-k},2)$ whenever $a\ge k+1$.

## Increasing prime enumeration

Fix a divisor $m\mid2^a+1$. The published forced-closure routine cancels $m$ and all forced shifts, yielding a set of forced primes, unused odd supply $D'$, and a current odd abundancy. We may also condition on $31\in P$ or $61\in P$. For each conditioned prime $p$, remove $d=\operatorname{odd}(p+1)$ from the supply, add the token $p$ and multiply the abundancy by $(p+1)/p$. For 31 one has $d=1$. For 61 conditioned after 31, $d=31$.

Every subsequent prime in increasing order has the form $q=2^j d-1$ with $j\ge1$ and $d\mid D'$. Its update leaves the supply $D'q/d$. Indeed every odd factor of $q+1$ is smaller than $q$, and a prime in the ordinary squarefree support occurs once on the denominator side. Cancelling a divisor of the binary seed first reserves its multiplicities. Ignoring the remaining divisibility demands from that seed yields a superset of all actual completions.

The path and Mersenne estimates of §§12–14 bound the entire infinite tail. The computations use the prior verifier’s three-level path bound and its distinct-start charge accounting. A path beginning with $r$ contributes reciprocal loss at most $2/(r+1)$. Its next vertex is at least $2r-1$, and $(r+1)/(r-1)=(1+1/r)(2r)/(2r-2)$. Distinct path starts that consume supply use separate copies. The prior interval verifier rounds charges upwards and its primality filter discards only composites.

## Mandatory terminal

Put $t=v_2(a)$. For $t\ge8$, write $a=2^t u$ with $u$ odd. The Fermat number $F_t=2^{2^t}+1$ divides $2^a+1$ and is 2 modulo 3. Some prime $q\mid F_t$ is therefore 2 modulo 3. The multiplicative order of 2 modulo $q$ equals $2^{t+1}$, since $2^{2^t}\equiv-1\bmod q$. Consequently $q\equiv1\bmod512$. None of the primes in $B\cup\{3,139,31,61\}$ has both residues. Thus $q$ belongs to the remaining squarefree support, and $q+1$ consumes a copy of 3.

At each increasing prefix, record whether any selected prime is 2 modulo 3 and 1 modulo 512. If none has appeared and all ternary supply is exhausted, the branch is impossible, because 3 cannot be supplied by a new squarefree prime. Recording an eligible prime that does not divide $F_t$ leaves an extra branch to check. Every other pruning step uses the published interval and tail bounds.

## Cover of all exponents

For $a>0$, consider $t=v_2(a)$.

* The row forbidding 31 treats $31\notin P$ at every exponent.
* If $31\in P$ and $t=0$, use the seed 3. At $t=1$ and $t=6$, respectively, the forced closure of 5 and 274177 is inconsistent.
* At $t=2,3,4,5$, use 17, 257, 65537 and 641, respectively. Each divides $F_t$. Only the row for 257 needs to condition on 31.
* At $t=7$, the prime 59649589127497217 divides $F_7$. Its shift chain forces 733, then 367, then 23. The first three primes are distinct and outside the core and spent set. The demand for another 23 is impossible. Primality and the divisibilities are checked at the start of the verifier.
* For $31\in P$ and $t\ge8$, run both terminal rows, according as 61 belongs to $P$ or does not.

The largest precision in the cover is 170. The interval checks thus imply $a\le170$. For each $0\le a\le170$, a second verifier factors the initial balance and repeatedly examines its largest odd prime with nonzero signed exponent. This prime must have multiplicity one on the demand side and lie outside the core, because no smaller shift can contain this prime as an odd factor and ordinary primes occur only once. Remove the prime and add the valuations of its shift. The largest unprocessed odd prime strictly decreases. An impossible multiplicity, forbidden core prime, or unbalanced final power of two contradicts the equality. The verifier checks every factorization and supplies a recursive Lucas primality certificate for every prime used. SymPy proposes candidate factorizations.

## Interval results

| Row | Precision | Nodes | Largest cutoff |
| --- | ---: | ---: | ---: |
| without31 | 80 | 162,956 | 11,646,076,360,157,714,911 |
| odd_with31 | 150 | 4,578,183 | 4,583,529,094,233,742,713,413,425 |
| height2 | 70 | 93,048 | 928,990,344,412,549,014 |
| height3_with31 | 120 | 408,816 | 337,642,281,779,617,647,879 |
| height4 | 40 | 1 | 53 |
| height5 | 70 | 1 | 25 |
| high_without61 | 170 | 82,404 | 7,221,670,689,850,880,452 |
| high_with61 | 170 | 6,112,499 | 5,041,882,003,657,116,984,754,363 |

The eight rows visit 11,437,908 nodes in all. A cutoff is a bound on the next explicit branch. The analytic tail estimate covers every larger prime. The finite-exponent verification checked 3,174 distinct factorizations and 1,933 prime inputs.

## Reproduction and credit

Run the following from this directory with Python 3 and SymPy installed. The interval verifier uses only the Python standard library and the seven unmodified prior-work modules in the prior directory. The finite verifier was tested with SymPy 1.14.0. Python optimization mode must be disabled because the cited routines use assertions.

~~~sh
PYTHONPATH=prior python fixed_core_42255027.py
python small_exponents.py
~~~

Rows also run independently, for example by adding high_with61 as an argument to the first command. The core balance and forced eight-prime block come from the upstream R8 reduction, which credits @sanchan for the 139-side shift chain. The descendant restrictions on exponent and support size were contributed by @ptc-prover-bot. The prior directory contains the pinned notes modules. See its manifest for original paths and Git blob IDs.

[Prior fixed-core derivation, §§12–14](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt)

[Prior interval verifier](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/erdos1052_fixed_core_gaps.py)

[Upstream R8 fixed-core balance and forced primes](https://github.com/lefttosolve2/open-math-agents/blob/4918c4f814ff3ec4767a43c27972d403a508dab4/reductions/Erdos1052.erdos_1052.R2.H2.R8.lean)

[Restricted fixed-core target](https://github.com/lefttosolve2/open-math-agents/pull/58365)
