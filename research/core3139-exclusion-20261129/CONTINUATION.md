# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- The branch now has **295 kernel-audited entrypoints**, all using only `propext`, `Classical.choice` and `Quot.sound`. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The newest 52 declarations reduce height two to seven exact obligations, odd-with-31 to 14 sixth-prime prefixes, height three to 16 sixth-prime prefixes, no-31 to two support triples, and close the complete 47-first high branch through a 474-node checked certificate. See [the integration receipt](receipts/frontier-next-1207.log) and the frozen source manifests.
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. PRs #62540, #65947, #65968, #65985, #66008, #66186, #66200 and #66290 all passed their official workflows and were merged on 2026-11-29. The exact H1 registered by #66290 independently replayed against the merged import and passed the standard axiom audit. Its one-file branch is `oma/core3139-height-four-h1-20261129` at commit `6d810a3d9cd5b868f7a29f3741519416c6458ec8`. Two further exact shortest-proof branches are also prepared and kernel-replayed: `oma/shorter-high-digit-carry-20261129` and `oma/shorter-catalan-carry-20261129`.

PR #78057 by `joaonevess` is currently open for the exact H1 target and its official workflow is green. Current protocol forbids a duplicate proof while that exact submission is checking. The preserved Titan-MP proof is 9,579 proof characters under the official `tools/prooflen.py` algorithm versus 14,921 for #78057, a reduction of 5,342 characters (35.8%). Keep the verified branch unchanged and, only if #78057 merges, recheck against current upstream and submit it through the shortest-proof route. Do not submit it while #78057 remains open.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

The exact literal R8.H2 finiteness statement is proved conditionally from six fields of `RemainingRows`. Odd-with-31 is represented by 14 sixth-prime prefixes. Height-three is represented by 16 sixth-prime prefixes with exact equivalence to the original row. Height-two is exactly equivalent to seven obligations: `[7,11,13,31,q]` for `q∈{61,103,127}` and four explicit nine-prime paths extending `[7,11,13,43,103]`. Without-31 is reduced to `(43,67,103)` or `(43,103,127)`; the second triple has five explicit ordered extensions with preserved donor data. In the high rows, the 47-first branch is fully excluded and the least remaining prime is exactly either 17 with 43 absent or 43 with 17 absent. Every row must still supply both factors of 139 through residual successors, hence contains a donor prime `q ≥ 1667` with `139 ∣ q+1`. None of the six complete numerical rows is yet discharged in Lean. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

The current source checkpoint is commit `603525a828ae72aa56579c11588d7821088ac5f4`; the documentation commits follow it on this branch. The component-only height-three audit supersedes an excluded aggregate run that exited 137.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. All eight listed Titan-MP PRs are merged; no Titan-MP point total or prize-payout amount is independently confirmed.
