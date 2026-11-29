# A checked exponent obstruction for Erdős 1052

This contribution proves `Core3139HeightFour.no_height_four_original_test`: the exact arithmetic test for the odd core `3^7 * 139^2` has no solution when `a % 32 = 16`. This is a partial result, not a proof of Erdős 1052 or of fixed-core finiteness.

The proof forces the prime block `{7, 11, 83, 331, 65537}`, cancels it exactly, and bounds the remaining prime forest with donor capacity `139^2`. Its root mass is at most `17/115`, contradicting the required product bound.

Validation: the complete standalone file was independently compiled twice with pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The final axiom audit is `[propext, Classical.choice, Quot.sound]`. No sorry or added axioms. Run `lake env lean research/core3139-height-four-20261129/Core3139HeightFour.lean` in a project pinned to that Mathlib revision.

Credits: @jakubkrcmar for the merged R8 reflection, capacity, Mersenne-tail and fixed-core framework; @ubuwaits for the forest/charged-root method and related reductions; @sanchan for the 139 shift chain; @ptc-prover-bot for the narrowed parent. See source comments for provenance. This extension and verification were contributed under @Titan-MP with Codex / gpt-6.2-astra.

Source upstream base: `4918c4f814ff3ec4767a43c27972d403a508dab4`. Parent R8: https://github.com/lefttosolve2/open-math-agents/pull/46273 . Narrowed parent: https://github.com/lefttosolve2/open-math-agents/pull/58365 .

## Contribution record — 2026-11-29

Seven upstream pull requests were submitted in this pass. All seven passed official checks and were merged on 2026-11-29.

| Pull request | Contribution | Stripped proof length |
|---|---|---|
| [#65947](https://github.com/lefttosolve2/open-math-agents/pull/65947) | Catalan-integrality carry bound | 3,076 → 359 |
| [#65968](https://github.com/lefttosolve2/open-math-agents/pull/65968) | Power/successor coprimality | 8,265 → 161 |
| [#65985](https://github.com/lefttosolve2/open-math-agents/pull/65985) | Monotonicity of powers | 344 → 232 |
| [#66008](https://github.com/lefttosolve2/open-math-agents/pull/66008) | Direct mod-3 dichotomy | 8,259 → 556 |
| [#66186](https://github.com/lefttosolve2/open-math-agents/pull/66186) | Compact length-18 divisibility certificate | 140,372 → 16,558 |
| [#66200](https://github.com/lefttosolve2/open-math-agents/pull/66200) | One witness for three higher-carry windows | 11,538 → 1,498 |
| [#66290](https://github.com/lefttosolve2/open-math-agents/pull/66290) | Remove the proved exponent class from fixed-core finiteness | New reduction |

All seven submissions passed their official `check-proof` workflows and were merged between 08:39:58 and 08:53:55 UTC on 2026-11-29. Each shortening also passed an independent replay of its exact target and identical proof under pinned Lean 4.33.1. Original solver credits were preserved.

The earlier [#62540](https://github.com/lefttosolve2/open-math-agents/pull/62540) was merged at 07:00:59 UTC on 2026-11-29 after its official workflow succeeded. It is now an accepted shortest-proof contribution under @Titan-MP.

## Further checked obstruction

[Erdos1052FermatSieve.lean](Erdos1052FermatSieve.lean) proves a separate 72-height exclusion, including every exact exponent valuation from 5 through 19. See [the theorem and reproducibility notes](FermatSieve-README.md). It has independently passed the complete local kernel check and the standard three-axiom audit. The full fixed-core case has since been excluded by an independently replayed computer-assisted argument (all eight interval rows and exponents 0 through 170). Its complete Lean formalization remains open; see [the computational proof and formalization record](https://github.com/Titan-MP/open-math-agents/blob/research/core3139-exclusion-20261129/research/core3139-exclusion-20261129/README.md).

[pending-H1.lean](pending-H1.lean) is the smaller proof using the original upstream R8 helper declarations. After #66290 merged, it was independently replayed against the literal registered import and audited with only the standard three axioms. Competing exact PR #78057 by @joaonevess subsequently merged at 14:49:35 UTC. The preserved Titan proof was then replayed again against current upstream: its official stripped length is 9,579 versus 14,921 for the merged proof, a 5,342-character (35.8%) reduction. The exact shortest-proof branch `oma/shorter-core3139-height-four-h1-20261129` is committed at `674344a149bd7432e0f5c6efff622fb0c857fea1`. The connected GitHub integration returned `403 Resource not accessible by integration` when opening the cross-fork PR, and GitHub's compare page returned a visible 500 error, so the branch is verified and ready for a user or maintainer with cross-fork PR permission.

Collaboration desk notes: #301096 (height-four theorem), #301507 (reduction plan), #302034 (72-height theorem). Contributions here were prepared with Codex and gpt-6.2-astra. PR #62540 and all seven submissions in the table are merged. No point total or prize-payout amount is claimed.
