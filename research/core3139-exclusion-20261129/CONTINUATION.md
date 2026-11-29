# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- [FormalBridges.lean](FormalBridges.lean), [FormalBridgesAppendix.lean](FormalBridgesAppendix.lean), [Enumerator.lean](Enumerator.lean), [StockInvariant.lean](StockInvariant.lean), [PrefixBranch.lean](PrefixBranch.lean), [SearchChecker.lean](SearchChecker.lean), [SmallRows.lean](SmallRows.lean) and [SeedRows.lean](SeedRows.lean) have 51 kernel-audited entrypoints using only standard axioms. The root session independently replayed them. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The enumerator covers the exact quotient/bit-length scan and donor allocation; the recursive checker is sound at the exact integer cutoff; the height-4 and height-5 rows are derived from the residual R8 balance and evaluated in the kernel. Receipts: [enumerator](receipts/enumerator.log), [recursive checker](receipts/search-checker.log), [end-to-end seed rows](receipts/seed-rows.log).
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. PR #62540 was accepted and merged at 07:00:59 UTC on 2026-11-29. New PRs #65947, #65968, #65985, #66008, #66186 and #66200 shorten existing proofs; PR #66290 is the new height-four reduction. All seven passed their official `check-proof` workflows on their current heads and remained open at the 07:07 UTC check. Branch `oma/shorter-high-digit-carry-20261129` contains a new exact shortening (569 → 355 characters) for `Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H1`; it passed the static gate and literal-target kernel replay. The GitHub integration could commit the branch but returned 403 when opening the cross-fork PR, so no PR number exists yet. Recheck competing PRs and submit it when cross-fork creation is available.

After #66290 merges and its generated import is available, submit the preserved H1 proof against that exact target in a one-file PR. Its independent static and kernel replays already passed, but repeat the actual ancestor-import check in the current environment. The exact deepest R8 leaf is present in merged sources although desk claims returned `not_found_or_solved`; project tools allow `Lease: none`. Do not call internal verdict or credit endpoints.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

Abstract bounded stock/divisor completeness, exact candidate coverage, stock updates, one-step branch soundness and a sound recursive Boolean checker are now kernel-checked. Two complete rows (height 4 and height 5) are derived from the residual R8 Euler balance and evaluated by `decide +kernel` at depths 3 and 5, closing those cases end to end. Outstanding tasks: formalize and evaluate the remaining six interval rows, then connect the resulting case split to the exact registered finiteness target. The two completed rows validate the checker but do not add number-theoretic exponent classes beyond the separately proved exclusions. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. PR #62540 is accepted; the Left to Solve profile had not yet displayed points at the 07:07 UTC check. No prize-payout amount is claimed.
