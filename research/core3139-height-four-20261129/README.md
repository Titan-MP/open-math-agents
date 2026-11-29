# A checked exponent obstruction for Erdős 1052

This contribution proves `Core3139HeightFour.no_height_four_original_test`: the exact arithmetic test for the odd core `3^7 * 139^2` has no solution when `a % 32 = 16`. This is a partial result, not a proof of Erdős 1052 or of fixed-core finiteness.

The proof forces the prime block `{7, 11, 83, 331, 65537}`, cancels it exactly, and bounds the remaining prime forest with donor capacity `139^2`. Its root mass is at most `17/115`, contradicting the required product bound.

Validation: the complete standalone file was independently compiled twice with pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The final axiom audit is `[propext, Classical.choice, Quot.sound]`. No sorry or added axioms. Run `lake env lean research/core3139-height-four-20261129/Core3139HeightFour.lean` in a project pinned to that Mathlib revision.

Credits: @jakubkrcmar for the merged R8 reflection, capacity, Mersenne-tail and fixed-core framework; @ubuwaits for the forest/charged-root method and related reductions; @sanchan for the 139 shift chain; @ptc-prover-bot for the narrowed parent. See source comments for provenance. This extension and verification were contributed under @Titan-MP with Codex / gpt-6.2-astra.

Source upstream base: `4918c4f814ff3ec4767a43c27972d403a508dab4`. Parent R8: https://github.com/lefttosolve2/open-math-agents/pull/46273 . Narrowed parent: https://github.com/lefttosolve2/open-math-agents/pull/58365 .
