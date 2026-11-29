# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- The branch now has **87 kernel-audited entrypoints**, all using only `propext`, `Classical.choice` and `Quot.sound`. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The original 51 entrypoints cover the formal bridges, enumerator, recursive checker and two end-to-end seed rows. The next 36 add the exact registered-target bridge, three low-seed models, mandatory 7/11/13 factors, eight congruence-family exclusions, a sound executable suffix-loss callback and forced support choices. See the individual receipts under [receipts](receipts/).
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. PR #62540 was accepted and merged at 07:00:59 UTC on 2026-11-29; Left to Solve records it as merged and credited, but no Titan-MP point total or cash payout is confirmed. PRs #65947, #65968, #65985, #66008, #66186 and #66200 are still open shorter proofs; PR #66290 is still the open height-four reduction. All seven passed their official checks and had no review comments at the latest check. No later Titan-MP PR exists. Two further exact shortest-proof branches are prepared and kernel-replayed: `oma/shorter-high-digit-carry-20261129` (569 → 355 characters) and `oma/shorter-catalan-carry-20261129` (1,259 → 446, also shorter than pending #65180). The GitHub integration returned 403 when opening cross-fork PRs, so neither has a PR number.

After #66290 merges and its generated import is available, submit the preserved H1 proof against that exact target in a one-file PR. Its independent static and kernel replays already passed, but repeat the actual ancestor-import check in the current environment. The exact deepest R8 leaf is present in merged sources although desk claims returned `not_found_or_solved`; project tools allow `Lease: none`. Do not call internal verdict or credit endpoints.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

The exact literal R8.H2 finiteness statement is now proved conditionally from six fields of `RemainingRows`: three low-seed exclusions, without-31, high-without-61 and high-with-61. The original test unconditionally reduces to the residual balance, excludes heights 1, 6 and 7, and bounds every surviving exponent by 170 once those six fields are supplied. Mandatory-factor lemmas force 7 and 11 at useful thresholds; omission of 31 forces both 13 and 17; two low rows also force 13. Eight infinite exponent progressions are excluded. A new sound suffix callback closes a five-step missing-7 search that the unsharpened checker cannot close at the same depth. Nevertheless, none of the six complete numerical rows is yet discharged in Lean. A 2,136-node odd/no-31 attempt exited 137 and is excluded from the verified checkpoint. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. PR #62540 is accepted and credited; no Titan-MP points or prize-payout amount are independently confirmed.
