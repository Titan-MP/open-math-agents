# Kernel-checking the fixed-core interval computation

The Python interval calculation for the Erdős #1052 core $3^7 139^2$ contains 11,437,908 visited nodes across eight rows. The two largest account for 6,112,499 and 4,578,183 nodes. No Lean proof of the full computation is included here. These measurements cover the primality-screening part of its arithmetic.

For the registered finiteness target, excluding $a>170$ suffices. The exponents through 170 form a finite set without any arithmetic classification. The separate small-exponent computation is needed for the stronger conclusion that no exponent works.

## Work done in the hardest row

We instrumented the published high_with61 interval driver and its imported primality screen. A suffix call computes an upper bound and generates possible next primes. The counts distinguish repeated calls from distinct integer arguments. Each sample starts at the root of the row and stops after the indicated number of suffix computations.

| Suffix calls | Screen calls | Distinct candidates | Calls surviving small trial divisors | Distinct survivors |
|---:|---:|---:|---:|---:|
| 1,024 | 140,509 | 13,638 | 42,059 | 3,741 |
| 20,000 | 3,285,988 | 79,705 | 943,282 | 21,095 |

The trial divisors are the 14 primes from 2 through 43. For candidates surviving these divisors, the published screen checks Fermat congruences at bases 2, 3 and 5, stopping at the first failure. Every genuine prime survives. A candidate surviving the screen may still be composite.

## Pinned Lean comparison

The pilot uses 256 distinct candidates surviving small trial division in the 1,024-call prefix. The smallest candidate had seven bits, the median had 32, and the largest had 49. Of these, 165 failed the published Fermat screen. The table contains one independently checkable proper factor for each of the 165, and zero for each of the 91 candidates admitted.

| Lean source | Wall time including startup | Kernel result |
|---|---:|---|
| bench0idle.lean | 0.291 s | Passed |
| bench256exp.lean | 1.906 s | All 256 booleans matched the screen |
| bench256witness.lean | 0.422 s | Every nonzero witness was a proper factor |

These readings came from a sequential run on the shared workspace using Lean 4.33.1 and `decide +kernel`. Hardware load and elaboration contribute to the elapsed times. The two measured sources contain literal sample data. The witnesses require 4,282 bytes in the TSV, including a header, and the Lean arithmetic proof has no axioms. The general mathematical lemma `not_prime_of_properFactor` in CompositeWitness.lean has only `propext` and `Quot.sound` in its axiom report. When the factor is zero the interval checker must conservatively admit the candidate.

## Certificate design

A direct port would need both a proof of the interval algorithm’s soundness and a practical way to replay its arithmetic. The existing R8 code provides general capacity, reflection and Mersenne-tail lemmas. Its public interval conclusions cover two different, fixed bands. Its internal checking calculation uses six recursive levels and parameters fixed to those bands. Applying the public R8 theorems alone does not establish the new rows.

Prefer a dictionary of verified proper divisors for the composites actually needed by the search, with conservative admission on a dictionary miss. The same candidate occurs in multiple suffix computations, so check a supplied divisor once and reuse its certificate. Regardless of how a factor was discovered, only the elementary conditions $1<d<q$ and $q\bmod d=0$ enter the proof. Extra admitted composites can increase the search or prevent its successful closure. A pilot using only factors at most 1,024 already reached the forbidden interval in the high_without61 row, so indiscriminate replacement of the full screen with a small wheel is inadequate.

For each donor with multiplicity $m$, the sum of its $m$ largest candidate charges admits the upper bound $m\theta+\sum_i\max(w_i-\theta,0)$, provided all unenumerated candidate charges are at most $\theta$. An efficient certificate may record the threshold and reproduce the enumeration of candidates with excess charge instead of replaying each heap mutation. The checked algorithm must still prove that the enumeration covers every eligible root and controls the infinite tail.

Even one uncompressed bit per visited node occupies 1,429,739 bytes before any arithmetic data. The ordinary upstream proof-file limit is 512 KiB, and CI permits 30 minutes for its final Lean invocation. A literal tree of the present size is unsuitable. A proof-producing checker should reproduce most branches from shared rules, use sparse or algorithmically generated witnesses, partition independent subproofs where justified, and report kernel time and memory for a full row. No full-row resource result or compressed certificate has yet been demonstrated.

## Reproducing the measurements

The file screen-pilot.tsv records each candidate, the original boolean, and its witness. The checker sources also embed the exact numbers they verify.

Run the following from this directory. The screen pilot and its baseline import only Lean core. Use the pinned Mathlib environment to check the general lemma.

```sh
python benchmark_kernel.py --lean /path/to/lean-4.33.1/bin/lean
lake env lean CompositeWitness.lean
python profile_screen_workload.py --bound 1024 --prior-source /path/to/notes/Erdos1052 --driver-source /path/to/certificate
python profile_screen_workload.py --bound 20000 --prior-source /path/to/notes/Erdos1052 --driver-source /path/to/certificate
```

The interval driver is fixed_core_42255027.py. Its prerequisite Python modules come from [@ubuwaits’s fixed-core calculations at revision 3956165](https://github.com/ubuwaits/open-math-agents/tree/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052). The upstream reflection implementation is [@jakubkrcmar’s R8 reduction](https://github.com/lefttosolve2/open-math-agents/pull/46273).
