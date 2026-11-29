# Fixed-core high transfer and the 68-height finiteness reduction

Verified 2026-11-29 with Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Main theorem

The checked declaration `Core3139Astra4Strategy.finite_R8_of_68_heights` has two premises.

1. For each of the three low row tags `r` (odd with 31, height two, height three with 31), `excludes false r.forbidden r.precision r.state`.
2. For every `t ∈ intermediateHeights`, the set `exponentsAt t` is finite.

The conclusion is the registered R8.H2 finiteness statement for the original core. Write c = 3⁷·139², b = 2ᵃc, and u = ∏q∣b (1+qᵛᑫ⁽ᵇ⁾), with the product taken over the distinct prime divisors of b. It asserts finiteness of the set of a satisfying a % 6 ≠ 3, 5 ≤ a, and admitting a finite S of at least four primes in [3,u], all coprime to b, with u ∏p∈S(1+p) = 2b ∏p∈S p. The Lean types are reproduced by the compiler in Astra4StrategyAuditFinal.log.

`exponentsAt t` is the set of a with 170 < a, a % 6 ≠ 3 and a = 2ᵗk for some odd k, for which there is a finite P of primes, each different from 2 and outside {3,5,19,23,137,139,151,547,4831,9661}, satisfying (2ᵃ+1)·2²¹·∏p∈P(p+1) = 2ᵃ⁺¹·1565001·∏p∈P p.

`intermediateHeights` filters the integers 8 ≤ t < 140 by removing all heights in the existing Fermat-shift table. The checked list has 68 distinct entries.

```text
20 24 33 34 35 41 44 45 46 47 49 50 51 53 54 56 57
59 60 67 68 69 70 74 76 78 79 80 82 84 85 87 89 92
95 97 98 100 101 102 104 105 106 108 109 110 111 112
113 114 115 119 120 121 123 124 126 127 128 129 130
131 134 135 136 137 138 139
```

Both high interval exclusions disappear as hypotheses. The checked comparison theorem `empty_middle_of_high_rows` proves that the old pair implies emptiness at each of these 68 heights. The new premise asks only for finiteness. The reverse implication and a logical separation between the two sets of premises have not been established. The 68 fixed-height finiteness claims and the three low interval row closures remain open.

## Actual support at high binary height

For every admissible balance with a = 2ᵗk, k odd, t ≥ 140 and a % 6 ≠ 3, `high_prefix` classifies the six least members of P after removing 31. Each starts with 7,11,13. The remaining triples are as follows.

| Membership in P | Fourth, fifth and sixth residual primes |
| --- | --- |
| 61 present | (17,61,2287), (17,61,3613), (17,61,4447), (43,47,61) |
| 61 absent | (17,67,991), (17,103,271), (17,103,277), (17,127,271), (43,47,103) |

`prefix_counts` checks the 4 and 5 counts and the absence of duplicates. The statement provides necessary ordered prefixes and makes no existence claim. It excludes five of the nine previously possible high-with-61 branches in this height range. The classification uses the known nine-prefix odd certificate and does not assume low row closure.

The proof computes the Fermat residues at heights 140 through 148, uses the general terminal congruence at all larger heights, and obtains a terminal z ≥ 2¹⁵¹. The deletion theorem proves that for a ≥ 304 the adjusted target stays in the precision-150 interval. This lets the odd-row argument apply after deleting z.

## Verification and provenance

Eight Lean sources appear in Astra4StrategyVerified.sha256. Their dependency order is Terminal, Model, High, Reduction, FermatTable, Heights, Combined, Audit. The sandbox checker for this pinned installation is /tmp/lean-cover-run. Pass each module with `-j 1 -o Module.olean Module.lean` in that order. Run `sha256sum -c Astra4StrategyVerified.sha256` in the checkpoint directory to verify all eight sources plus the compiler audit and this receipt. The audit covers 12 distinct declarations and reports only propext, Classical.choice and Quot.sound, or a subset.

Astra4StrategyFermatTable.lean adapts the pre-existing 72-height Fermat-shift certificate whose original source SHA-256 is 64767edb171754824b2abe105f16240e61a6d28961382dc5c88c8512abafe6ca. It imports the identical fastPow implementation in FormalBridges and retains the existing arithmetic certificates. The rest of the checkpoint uses the earlier terminal/odd transfer, no-31 exclusion and nine-prefix odd frontier.

| Existing input | SHA-256 |
| --- | --- |
| FormalBridges.lean | bdb17070d85310d4d6e3e7741811fc54cd560bf1560b0fad05e50665a0828895 |
| AstraHighTransfer.lean | d2e1364dda21da70903247490d9012046fbfb0bce3c13bd3f4b3bfbedddc849f |
| No31Astra3Closed.lean | d00b6900c18b3262eca457f2c8e2085114d9567000ddd4eb21b57510ccb5cdbb |
| OddAstra3Frontier9.lean | 37195d75a5642c6f42a15f603b1298342069eb252587dadf55071f6fee70c28f |
