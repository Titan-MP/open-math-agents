# Continuation checkpoint — 2026-11-29

This branch contains an exact computer-assisted exclusion for odd powerful core `3^7 * 139^2` in Erdős 1052. All eight rows of the clean packaged verifier were replayed, totaling 11,437,908 nodes. The finite verifier excluded exponents 0 through 170 using recursive Lucas checks. The full calculation is **not** a Lean `OMA.solution`.

## Durable records

- Read [README.md](README.md), [proof.md](proof.md), [independent-review.md](independent-review.md) and [kernel-feasibility.md](kernel-feasibility.md).
- The branch now has **419 comparable kernel-audited interface entrypoints**, all using only `propext`, `Classical.choice` and `Quot.sound`; the newest height-two audit also checks 1,056 exported certificate-node helpers individually. The pinned environment is Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The fourth checkpoint leaves 13 height-two paths, six odd-with-31 prefixes, twelve height-three prefixes, five deeper high-without-61 prefixes and seven high-with-61 prefixes. Its literal R8.H2 bridge needs 31 low-prefix exclusions plus finiteness at 68 explicit binary heights, with no unrestricted high-row premise. See [the fourth frontier receipt](receipts/frontier-fourth-1411.log) and [the frozen source manifest](Astra4FinalSourcesVerified.sha256).
- Research branch `research/core3139-height-four-20261129` contains the checked height-four theorem, the 72-height Fermat sieve, the prepared `pending-H1.lean` and the seven-PR contribution record.
- That branch also contains `research/erdos396-search-20261129/search-checkpoint-bundle.json`: 85,699,865 reproducible family tests (no length-19 witness), 824 certified Pell obstructions and 36 unresolved candidates. Do not restart those ranges.

## Submitted work

Upstream is `lefttosolve2/open-math-agents`; author/fork is `Titan-MP/open-math-agents`. PRs #62540, #65947, #65968, #65985, #66008, #66186, #66200 and #66290 all passed their official workflows and were merged on 2026-11-29. The exact H1 registered by #66290 independently replayed against the merged import and passed the standard axiom audit. Its one-file branch is `oma/core3139-height-four-h1-20261129` at commit `6d810a3d9cd5b868f7a29f3741519416c6458ec8`. Two further exact shortest-proof branches are also prepared and kernel-replayed: `oma/shorter-high-digit-carry-20261129` and `oma/shorter-catalan-carry-20261129`.

PR #78057 by `joaonevess` merged at 14:49:35 UTC on 2026-11-29 with a green official workflow. The preserved Titan-MP proof was then independently recompiled against the merged #66290 registered import and passed the standard axiom audit. It is 9,579 proof characters under the official `tools/prooflen.py` algorithm versus 14,921 for the merged proof, a reduction of 5,342 characters (35.8%). The exact one-file shortest-proof branch is `oma/shorter-core3139-height-four-h1-20261129` at commit `674344a149bd7432e0f5c6efff622fb0c857fea1`. Creating the upstream PR was attempted through the connected GitHub integration but returned `403 Resource not accessible by integration`; GitHub's compare page separately returned a visible 500 error. The branch is ready for a maintainer/user with cross-fork PR permission to open through GitHub.

## Next mathematical goal

Prove the **finiteness** target in `Erdos1052.erdos_1052.R2.H2.R8.H2` (or a useful current descendant). It suffices to prove `a ≤ 170`; formalizing the 171 small-exponent exclusions is unnecessary for finiteness. The stronger computer-assisted emptiness claim is documented separately.

[Astra4IntegratedReduction.lean](Astra4IntegratedReduction.lean) proves the exact literal R8.H2 finiteness statement from 31 explicit low-prefix obligations—six odd-with-31, thirteen height-two and twelve height-three—plus finiteness of `exponentsAt t` for 68 listed binary heights in `[8,140)`. [Astra4StrategyCombined.lean](Astra4StrategyCombined.lean) removes both unrestricted high interval rows from this implication; it does not prove the 68 fixed-height sets finite. The older five-row bridge remains checked and useful. No low row and none of the 68 fixed-height arithmetic sets is completely discharged. Do not submit an unverified computation, use forbidden `native_decide`, assume a missing soundness theorem, or claim the complete interval search has passed Lean.

The current source checkpoint is commit `1b34a68e3566c5d20a305781b0b9fcd02c47e521`; the documentation commits follow it on this branch. The exact computer-assisted eight-row replay (11,437,908 nodes) and the 171 checked finite exponents remain separate evidence, not a kernel proof.

## Verification boundaries

The new shortening PRs passed static checks and exact-proposition standalone kernel replays. Full ancestor imports were left to upstream CI because the local bulk Mathlib cache was rate-limited. Preserve all original solver credits. Use current project instructions, check competing proofs and the exact present theorem before further submissions. Notes #302893, #303382 and #303651 record the full computation, formal bridges and clean replay respectively; note #303651 corrects the pilot count (165 rejected, 91 conservatively admitted in a 256-candidate batch).

No Millennium Prize problem or full Erdős 1052 conjecture has been solved here. All eight listed Titan-MP PRs are merged; no Titan-MP point total or prize-payout amount is independently confirmed.
