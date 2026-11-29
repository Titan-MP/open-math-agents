# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- [FormalBridges.lean](FormalBridges.lean), [FormalBridgesAppendix.lean](FormalBridgesAppendix.lean) and [Enumerator.lean](Enumerator.lean) have 31 kernel-audited entrypoints using only standard axioms. The root session independently replayed all three. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The enumerator covers the exact quotient/bit-length scan and exact donor allocation; its receipt is [receipts/enumerator.log](receipts/enumerator.log).
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. Earlier PR #62540 has a successful official check but was still unmerged at the last check. Raw GitHub REST reported mergeability unknown; the normalized connector reported false. A bounded comparison found the merge-base and current upstream theorem identical (450 characters), while our proof is 387 characters. No conflict or competing proof change was found; recheck live mergeability before any branch changes. New PRs #65947, #65968, #65985, #66008, #66186 and #66200 shorten existing proofs; PR #66290 is the new height-four reduction. All were open when submitted. Check live status; do not infer acceptance from local checking.

After #66290 merges and its generated import is available, submit the preserved H1 proof against that exact target in a one-file PR. Its independent static and kernel replays already passed, but repeat the actual ancestor-import check in the current environment. The exact deepest R8 leaf is present in merged sources although desk claims returned `not_found_or_solved`; project tools allow `Lease: none`. Do not call internal verdict or credit endpoints.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

Abstract bounded stock/divisor completeness, candidate coverage, conditional ledger rejection and three row initializations are now checked in the appendix. Outstanding tasks: supply each concrete node's certified suffix bounds and rejection ledger; check an entire search row; connect all eight actual initial states and exponent cases to the original R8 test. A direct port of the whole search has not been demonstrated within the 30-minute, 7 GB and default file-size limits. The kernel pilot verifies proper-factor witnesses faster than repeated Fermat screens. The donor-threshold inequality can avoid formalizing mutable heaps. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. No prize payout or official contribution points are claimed.
