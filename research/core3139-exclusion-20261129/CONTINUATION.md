# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- The branch now has **141 kernel-audited entrypoints**, all using only `propext`, `Classical.choice` and `Quot.sound`. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The latest 54 entries narrow the low rows to 21 exact leaves, without-31 to five frontier states, force 7/11/13 in the high rows, add a stronger packing callback, and impose a compulsory residual 139-donor. See the individual receipts under [receipts](receipts/).
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. PRs #62540, #65947, #65968, #65985, #66008, #66186, #66200 and #66290 all passed their official workflows and were merged on 2026-11-29. The exact H1 registered by #66290 independently replayed against the merged import and passed the standard axiom audit. Its one-file branch is `oma/core3139-height-four-h1-20261129` at commit `6d810a3d9cd5b868f7a29f3741519416c6458ec8`. Cross-fork pull-request creation still returns GitHub 403, so this verified H1 has no upstream PR number. Two further exact shortest-proof branches are also prepared and kernel-replayed: `oma/shorter-high-digit-carry-20261129` and `oma/shorter-catalan-carry-20261129`; the same integration permission blocks their PRs.

The #66290 condition is now satisfied. The preserved H1 proof was rechecked against the literal merged import, committed as a one-file proof branch, and is ready for upstream submission once cross-fork PR creation is available. Do not alter its theorem target or credits.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

The exact literal R8.H2 finiteness statement is proved conditionally from six fields of `RemainingRows`. These are now narrowed to 21 low-row leaves, five without-31 frontier states and two reduced high rows. Every row must also supply both factors of 139 through residual successors, hence contains a donor prime `q ≥ 1667` with `139 ∣ q+1`. The stronger packing callback closes the benchmark at depth 1. None of the six complete numerical rows is yet discharged in Lean. Several exploratory follow-ups exited 137 and are excluded. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. All eight listed Titan-MP PRs are merged; no Titan-MP point total or prize-payout amount is independently confirmed.
