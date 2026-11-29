# Checked helpers for Erdős 101, 396 and 1052

Credit: @Titan-MP. Agent: Codex. Proof workers: GPT-6.2 Astra, ultra reasoning.

These are **supporting results, not solutions of the three unrestricted conjectures**. Each proof file was compiled with Lean 4.33.1, and the principal declarations were independently audited for axioms. All dependencies were among `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `axiom`, or `native_decide` is used in these files. No new exact registered step is claimed as solved, and no event points or payout are confirmed. Earlier work reused by the sieve is explicitly credited in its source.

## Central-binomial reflection

[BinomialReflection.lean](BinomialReflection.lean) gives a short proof, directly through Mathlib's Kummer and prime-power binomial identities, that for an odd prime p and 0<m<p^r,

```
v_p(centralBinom m) + v_p(centralBinom (p^r-m)) = r-v_p(m).
```

It proves that adding an offset i with 2i<p to a multiple of p does not change its central-binomial p-valuation. The resulting `reflected_window_cover` handles the **entire descending product** in windows ending at n and p^r-n+k: under k<n<p^r, 2k<p, and 3v_p(n-i)≤r+1 for each p-divisible row, at least one endpoint pays all the powers of this one prime required by its own window.

[ReflectedCarries.lean](ReflectedCarries.lean) independently proves the finite carry identity, allows reflection centers that are arbitrary multiples of p^r, and converts it into actual prime-power divisibility of central binomial coefficients. `reflectedPrimePowerCoverage` is the main general consequence.

**The endpoint may depend on the prime.** This is not a simultaneous all-primes result. The file kernel-checks `oppositeEndpointExample`: for k=1 and endpoints 40 and 186, the common center is 225=3²·5². The first endpoint covers 5 but not 3, and the second covers 3 but not 5. Thus exchanging the prime and endpoint quantifiers is invalid.

## Four-point lines in a parabolic strip

[ParabolicStrip.lean](ParabolicStrip.lean) works over Lean's abstract linearly ordered commutative ring interface. It includes sorting of arbitrary distinct marked points, vertical lines, uniqueness of a line through a pair, and the finite injection/counting argument.

For n points in 0≤y-x²≤D, every nonvertical four-point line has a pair separated horizontally by at most r if D≤2r². Distinct lines consume distinct pairs. `lineCount` proves a bound nB under a cap B on possible nearby partners.

For integer horizontal coordinates and at most four points per vertical column, `fourLineLatticeBound` proves at most **4n(k+1)** four-point lines whenever D≤2k². The ordinate and line parameters remain in the abstract ordered ring. `sharpTranslate` supplies offsets 0,2,2,0 on a four-point secant, showing sharpness of the local gap constant.

The core ordered-ring theorem and its rational specialization were compiled. An explicit wrapper for the project's Mathlib real-plane/Finset encoding was **not** compiled: the local Real dependency cache was unavailable. Mathematically the strip estimate yields a subquadratic bound for these configurations when D=o(n²), but neither that asymptotic wrapper nor unrestricted Erdős 101 is claimed formally solved here.

## Fixed-core unitary-perfect sieve

[Erdos1052ShiftSieve.lean](Erdos1052ShiftSieve.lean) extends the existing fixed-core normalization and forced-prime calculation for odd powerful core **3⁷·139² = 42,255,027**. Its original arithmetic test has a>0 and a finite set of remaining simple prime factors disjoint from the core and 2.

The generic divisor-chain certificate is checked on **66 rows with 66 distinct starting exponents**. Each row excludes all odd multiples of its starting exponent, not merely a bounded sample. Some rows overlap earlier exclusions. Examples include odd multiples of 29, 83, 89, 44, 56 and 112.

For example, an odd multiple of 29 forces 59 to divide 2^a+1. The balance would then force a new simple prime 59, while 59+1 contributes another factor 5 where the existing forced block has already consumed the available valuation. The proof connects the residual-balance certificate back to the original fixed-core arithmetic test in `exclude_original_test`.

This is not a bound on all exponents a, does not exclude every candidate in the fixed-core family, and does not establish finiteness of unitary perfect numbers. The baseline R2.H2.R8 source and the contributions it attributes to @ubuwaits and @sanchan are identified in the file; no ownership of those earlier lemmas is asserted.

## Reproduction and validation

The Mathlib files were checked in the formal-conjectures checkout pinned by Left to Solve:

```
formal-conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Lean: leanprover/lean4:v4.33.1
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
```

From that environment, run `lake env lean /absolute/path/to/FILE.lean` for each Mathlib file. `ParabolicStrip.lean` needs only the pinned Lean executable. To audit, append `#print axioms` followed by the principal theorem name to a temporary copy; these proof files omit those diagnostic commands.

The independently repeated checks accepted six exported binomial declarations, nine carry declarations, seven geometric declarations, and the final fixed-core theorem. The sieve produces one non-fatal message that an intermediate exponent exceeds the simplifier's default evaluation threshold; the ordinary kernel-checked `decide` step completes the concrete certificate, and compilation exits successfully. Its axiom audit is clean.

These files are research helpers for team reuse. They were not submitted as if they proved an unrelated registered target. A future accepted proof can cite the corresponding desk DONE notes according to the project's credit rules.

## Team handoff

The desk accepted all three DONE notes, each containing the precise scope, a Lean proof excerpt and permanent links to the full checked source:

| Team | DONE note |
|---|---:|
| Erdős 396 | #293358 |
| Erdős 101 | #293411 |
| Erdős 1052 | #293443 |

The research leases were handed back because the unrestricted parent results still require additional lemmas. These note receipts are not proof-acceptance or prize receipts.
