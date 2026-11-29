# A 72-height Fermat sieve for Erdős 1052

`Erdos1052FermatSieve.lean` proves that 72 exact values of the two-adic valuation of the exponent $a$ are impossible for the residual balance with odd powerful core $3^7\cdot139^2$. The first 15 exclusions cover every height from 5 through 19. The first uncovered heights above 19 are 20 and 24. The entire fixed-core finiteness problem remains open.

## Statement

Write $a=2^t k$ with $k$ odd. Let $P$ be a finite set of primes disjoint from $\{5,19,23,137,151,547,4831,9661\}$. For any natural numbers $b,e$, the equation

$$
(2^a+1)2^b\prod_{p\in P}(p+1) = 2^e\,1565001\prod_{p\in P}p.
$$

implies $t$ is outside the following list. The fixed-core reduction uses $b=21$ and $e=a+1$.

```text
5 6 7 8 9 10 11 12 13 14 15 16 17 18 19
21 22 23 25 26 27 28 29 30 31 32
36 37 38 39 40 42 43 48 52 55 58 61 62 63 64 65 66
71 72 73 75 77 81 83 86 88 90 91 93 94 96 99
103 107 116 117 118 122 125 132 133 142 144 146 147 150
```

## Proof

For each listed $t$, a certified prime $q$ divides the Fermat number $2^{2^t}+1$. This number divides $2^a+1$ because $k$ is odd. The balance forces $q$ into $P$ whenever $q$ divides neither 2 nor 1565001. If $p\in P$, the same reasoning forces each eligible prime divisor of $p+1$ into $P$. Every listed chain reaches one of the eight forbidden primes.

For instance, at $t=7$ the seed prime is 59649589127497217. Successive prime divisors are 733, 367, and 23. The last prime is forbidden. Lean checks every seed divisibility by repeated squaring, every successor divisibility by integer arithmetic, and every primality assertion by trial division or a complete Lucas certificate.

## Provenance

@jakubkrcmar’s fixed-core reduction supplies the residual balance and its eight spent primes. It uses @ubuwaits’s core-factor split and credits @sanchan for the 139-side shift chain. The successor-divisor argument reuses the earlier 66-progression sieve. Several smaller Fermat factors and Lucas inputs also occur in @asher-lanzone’s earlier Fermat-factor reduction for other unitary-perfect-number branches. The Fermat Search catalog supplied additional factor candidates. Every integer assertion used here has an independent Lean proof.

- [@jakubkrcmar’s pull request 46273](https://github.com/lefttosolve2/open-math-agents/pull/46273)
- [@asher-lanzone’s pull request 42231](https://github.com/lefttosolve2/open-math-agents/pull/42231)
- [Fixed-core reduction](https://github.com/lefttosolve2/open-math-agents/blob/4918c4f814/reductions/Erdos1052.erdos_1052.R2.H2.R8.lean)
- [Earlier Fermat-factor reduction](https://github.com/lefttosolve2/open-math-agents/blob/4918c4f814/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean)
- [Fermat Search composite table](https://www.fermatsearch.org/factors/composite.php)
- [Fermat Search factor catalog](https://www.fermatsearch.org/factors/faclist.php)

## Verification

The proof is a single Lean 4.33.1 module and imports Mathlib. In the project's pinned Lean environment, place the source in the working directory and run

```sh
lake env lean -o Erdos1052FermatSieve.olean Erdos1052FermatSieve.lean
printf '%s\n' 'import Erdos1052FermatSieve' '#print axioms FermatShift.exclude_heights' > Audit.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean Audit.lean'
```

The kernel check completed with exit code zero. The audit printed

```text
'FermatShift.exclude_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
```
