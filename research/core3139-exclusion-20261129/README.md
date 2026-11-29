# Computer-assisted exclusion of the core 3^7 · 139^2

The [proof](proof.md) and exact Python verifier exclude unitary-perfect numbers with this particular odd powerful core. All eight interval cases completed in the original audited implementation (11,437,908 nodes total), and an independent replay checked every remaining exponent from 0 through 170. Two independent reviews found no unsound pruning.

**Scope:** this is a computer-assisted mathematical argument, not a complete Lean proof and not a solution of the full Erdős 1052 conjecture. The clean packaged driver has now replayed all eight interval cases, matching every reported node count and cutoff exactly. The eighth replay completed at 06:06 UTC on 2026-11-29; see [the final receipt](receipts/clean-final-row.log). The earlier equivalent driver's receipt is also preserved. The project cannot accept the full target as a formal proof until a Lean certificate and soundness theorem are supplied.

Run from this directory with Python 3 (without `-O`) and SymPy 1.14.0 for the finite-exponent check:

```sh
PYTHONPATH=prior python fixed_core_42255027.py
python small_exponents.py
```

[Independent review](independent-review.md), frozen before the final clean replay finished, describes the exact checks, conservative bounds, source hashes and remaining formalization work. The seven modules in `prior/` are unmodified source from @ubuwaits, pinned and documented in [the provenance manifest](prior/README.md). The argument also credits @jakubkrcmar's upstream R8 reduction, @sanchan's prime-shift work and @ptc-prover-bot's narrowed descendant.

The research and exact verification here were contributed under @Titan-MP with Codex / gpt-6.2-astra. Separately kernel-checked height-four, 72-height and terminal lemmas support this work; only completed formal lemmas and the reduction have been submitted through the normal proof workflow. PR #62540 and the seven later submissions #65947, #65968, #65985, #66008, #66186, #66200 and #66290 all passed official checks and were merged on 2026-11-29. The fixed-core exclusion has not been accepted as a complete Lean proof, and no point total or prize-payout amount is claimed.

## Kernel-checked components

[FormalBridges.lean](FormalBridges.lean) is a standalone Mathlib module covering terminal existence/reservation, exact prefix and capacity updates, terminal exhaustion, refined path-loss bounds, canonical forest partition, donor thresholds, integer cutoffs, far-tail rounding, and soundness of the prime screen. It was independently compiled under Lean 4.33.1. All 17 audited declarations use only `propext`, `Classical.choice`, `Quot.sound`; see [the audit receipt](receipts/formal-bridges.log).

Run it within the project's pinned Mathlib environment:

```sh
lake env lean FormalBridges.lean
```

[FormalBridgesAppendix.lean](FormalBridgesAppendix.lean) adds 12 audited entrypoints: complete bounded stock/divisor enumeration, exact candidate coverage, conditional per-node loss and ledger rejection, and three concrete search initializations (31 absent and the high-height cases with/without 61). The root session independently compiled it against `FormalBridges.lean`; all 12 audited entrypoints use only the same standard axioms. See [its audit receipt](receipts/formal-appendix.log). Together, these two modules have 29 audited entrypoints.

[Enumerator.lean](Enumerator.lean) verifies the exact quotient/bit-length exponent interval used by the search and proves complete root coverage with the true factorization, donor debit and remaining stock. Both entrypoints passed an independent root-session replay and standard-axiom audit; see [the receipt](receipts/enumerator.log). The three published modules now have **31 audited entrypoints**.

[StockInvariant.lean](StockInvariant.lean), [PrefixBranch.lean](PrefixBranch.lean), [SearchChecker.lean](SearchChecker.lean) and [SmallRows.lean](SmallRows.lean) connect the exact candidate list to a fuel-bounded recursive checker. They prove stock preservation, one-step branch soundness at the integer cutoff, soundness of the recursive Boolean search, and kernel-evaluate two complete numerical rows (height 4 at depth 3 and height 5 at depth 5). Fourteen new declarations passed an independent root replay with standard axioms only; see [the audit](receipts/search-checker.log).

[SeedRows.lean](SeedRows.lean) derives those two concrete initial models directly from the residual R8 Euler balance, proves the target lies inside each checked interval, forces and cancels the 65537 and 641 prime blocks, and connects the kernel evaluations to the actual exponent cases `41 ≤ a ∧ a % 32 = 16` and `71 ≤ a ∧ a % 64 = 32`. Its six audited outputs passed a second independent replay; see [the receipt](receipts/seed-rows.log). These exponent classes had earlier proofs; the new result validates the recursive checker end to end against two actual rows.

[LowSeedModels.lean](LowSeedModels.lean) derives the exact residual models for the odd-with-31, height-2 and height-3-with-31 rows and packages the implication from any checked search. Its two public entrypoints passed an independent replay; see [the receipt](receipts/low-seed-models.log).

[ExponentCover.lean](ExponentCover.lean) and [ExponentCoverRows.lean](ExponentCoverRows.lean) now supply the missing registered-target glue: they derive the residual balance from the literal original R8 test, rule out heights 1, 6 and 7, cover every exponent class, and prove `finite_original_R8 (done : RemainingRows)`, where `RemainingRows` is exactly the six numerical interval exclusions still missing. Five audited entrypoints passed an independent replay; see [the receipt](receipts/exponent-cover.log).

[MandatoryFactors.lean](MandatoryFactors.lean) and [OriginalMandatoryFactors.lean](OriginalMandatoryFactors.lean) prove that every admissible residual support contains 7 once `a ≥ 5` and 11 once `a ≥ 16`, and transfer those facts to the literal original R8 support. Eight audited entrypoints passed independent root replays; see the [residual](receipts/mandatory-factors.log) and [original-support](receipts/original-mandatory-factors.log) receipts.

[LowSeedThirteen.lean](LowSeedThirteen.lean) kernel-evaluates two additional recursive exclusions and proves that 13 is mandatory in the height-2 row for `a ≥ 8` and the height-3-with-31 row for `a ≥ 7`. Its four audited entrypoints use only the standard axioms; see [the receipt](receipts/low-seed-thirteen.log).

[LowSeedSquares.lean](LowSeedSquares.lean), [LowSeedFives.lean](LowSeedFives.lean) and [TernaryObstruction.lean](TernaryObstruction.lean) exclude eight infinite exponent progressions by square-demand and ternary-capacity contradictions. The last module also proves general residual-support filters and transfers two exclusions to the literal original test. Nine audited entrypoints passed independent root replays; see the [square](receipts/low-seed-squares.log), [five-adic](receipts/low-seed-fives.log) and [ternary](receipts/ternary-obstruction.log) receipts.

[SuffixBound.lean](SuffixBound.lean) is the first executable sound suffix-loss callback for the recursive checker. A kernel comparison proves that it closes the missing-7 check at depth 5 while the unsharpened checker returns false at that same depth. [SupportChoices.lean](SupportChoices.lean) removes mandatory 7 and 11, then proves every residual support at `a ≥ 16` contains at least two of 13, 17 and 31, and contains 13 or 43. Their eight audited entrypoints passed independent replay; see the [suffix](receipts/suffix-bound.log) and [support-choice](receipts/support-choices.log) receipts.

The Astra frontier modules ([AstraLowRows.lean](AstraLowRows.lean) and [AstraNo31Rows.lean](AstraNo31Rows.lean)) replace the three low rows by 21 exact five-prime leaves and the without-31 row by five exact two-prime frontier states after cancelling 7, 11, 13 and 17. These are bidirectional or sound reductions, not completed exclusions. Seventeen audited entrypoints passed independent replay; see the [low-row](receipts/astra-low-frontier.log) and [no-31](receipts/astra-no31.log) receipts.

[AstraSuffixPacking.lean](AstraSuffixPacking.lean) strengthens the executable loss callback with stock-constrained root packing. On the same no-7 benchmark it closes the public checker at depth 1; disabling packing leaves the root open. [AstraCongruence.lean](AstraCongruence.lean) and [AstraCongruenceOdd.lean](AstraCongruenceOdd.lean) exclude 32 recorded height-two progressions and half of the odd residue classes in the without-31 branch. Twelve audited entrypoints passed independent replay; see the [packing](receipts/astra-suffix-packing.log) and [congruence](receipts/astra-congruence.log) receipts.

[AstraBridgeDemand.lean](AstraBridgeDemand.lean) proves that every one of the six remaining rows must satisfy `139^2 ∣ ∏ q∈R, (q+1)`, hence has a residual donor prime `q ≥ 1667` with `139 ∣ q+1`. [AstraHighTransfer.lean](AstraHighTransfer.lean), [AstraHighFactors.lean](AstraHighFactors.lean), [AstraHighThirteen.lean](AstraHighThirteen.lean) and [AstraHighSmall.lean](AstraHighSmall.lean) force 7, 11 and 13 in both high rows, make 13 compulsory in original supports for `a ≥ 71`, and reduce high-with-31 heights at least 150 to the odd-with-31 row. Twenty-five audited entrypoints passed independent replay; see the [bridge](receipts/astra-bridge.log) and [high-row](receipts/astra-high-rows.log) receipts. 

The current frontier checkpoint adds 50 distinct audited entrypoints. [LeafOddRows.lean](LeafOddRows.lean) excludes the complete `[7,11,13,47,61]` and `[7,11,13,61,103]` subtrees and reduces the other six odd-with-31 leaves to 19 explicit sixth-prime prefixes. [LeafH3ComponentAudit.lean](LeafH3ComponentAudit.lean) audits eight height-three next-prime covers plus two exclusions, leaving seven open five-prime leaves represented by 28 sixth-prime prefixes. [LeafNo31Audit.lean](LeafNo31Audit.lean) reduces the without-31 row to three structural cases. [PackingRowReserveAudit.lean](PackingRowReserveAudit.lean) forces a donor at least 26,687 on `[7,13,47,61,103]`. [HighDonorAudit.lean](HighDonorAudit.lean) proves the 471,041 terminal, 618,271 double-donor and 15,239,681 terminal-donor bounds for both high rows. Finally, [LeafH2NumericAudit.lean](LeafH2NumericAudit.lean) certifies all 370 states below the numeral `⟨47,507620633,17179869184,8629550761,false⟩`; the symbolic `[7,11,13,43,47]` wrapper is not yet verified and is not claimed. See the [odd](receipts/leaf-odd31.log), [height-three](receipts/leaf-h3-components.log), [without-31](receipts/leaf-no31.log), [packing](receipts/packing-row.log), [high-donor](receipts/high-donor.log) and [height-two](receipts/leaf-h2.log) receipts. The published fixed-core modules now have **191 audited entrypoints**.

A subsequent kernel checkpoint adds **52 distinct audited entrypoints**, bringing the published total to **243**. [H2After4347.lean](H2After4347.lean) closes the symbolic height-two prefix `[7,11,13,43,47]`, leaving four registered leaves. [OddNextFrontier17.lean](OddNextFrontier17.lean) closes two more sixth-prime prefixes and leaves an exact 17-prefix odd-with-31 frontier. [H3NextFrontier.lean](H3NextFrontier.lean) closes four sixth-prime prefixes and proves an exact equivalence with a 24-prefix height-three frontier. [No31NextThree.lean](No31NextThree.lean) reduces the no-31 alternative exactly to `(43,67,103)`, `(43,67,127)`, or `(43,103,127)`. The `HighClosure*` modules prove the two-/three-way least-prime reductions, terminal and packing bounds, and exclude the with-61 `47 → 127` child; the corresponding `47 → 103` child remains open. See the [height-two](receipts/frontier-h2-4347.log), [odd](receipts/frontier-odd17.log), [height-three](receipts/frontier-h3-24.log), [no-31](receipts/frontier-no31-three.log), and [high-row](receipts/frontier-high.log) receipts.

The second frontier checkpoint adds **52 distinct audited declarations**, bringing the published total to **295**. [H2NextAstraFour.lean](H2NextAstraFour.lean) gives a target-preserving exact four-child reduction of the remaining `[7,11,13,43,103]` height-two leaf; [H2NextAstraAudit.lean](H2NextAstraAudit.lean) makes the whole row exactly equivalent to seven residual obligations. [OddAfterAstra2.lean](OddAfterAstra2.lean) leaves exactly 14 odd-with-31 sixth-prime prefixes. [H3Astra2Frontier.lean](H3Astra2Frontier.lean) leaves exactly 16 height-three prefixes with an exact row equivalence. [No31After4367127.lean](No31After4367127.lean) excludes `(43,67,127)`, leaving two support triples, while [No31Astra43103127Frontier.lean](No31Astra43103127Frontier.lean) reduces `(43,103,127)` to five ordered extensions with explicit residual divisibility and donor data. Finally, [HighAstra47103Closure.lean](HighAstra47103Closure.lean) checks 474 certificate nodes, excludes the complete 47-first high branch, and proves the exact disjoint least-prime alternatives 17-first or 43-first. See the [integration receipt](receipts/frontier-next-1207.log) and the frozen source manifests.

The third frontier checkpoint adds **58 distinct audited declarations**, bringing the published total to **353**. [H2Astra3Frontier3.lean](H2Astra3Frontier3.lean) checks 5,174 certificate nodes, closes the entire `[7,11,13,43,103]` leaf, and reduces height two exactly to the three paths `[7,11,13,31,q]` for `q∈{61,103,127}`. [OddAstra3Frontier9.lean](OddAstra3Frontier9.lean) leaves exactly nine odd-with-31 sixth-prime prefixes. [H3Astra3Thirteen.lean](H3Astra3Thirteen.lean) leaves exactly thirteen height-three prefixes. The two `No31Astra3*` certificate families exclude both final no-31 support triples; [No31Astra3Closed.lean](No31Astra3Closed.lean) proves the genuine large-exponent no-31 case impossible. [HighAstra3Frontier.lean](HighAstra3Frontier.lean) gives exact high-row equivalences with four residual prefixes without 61 and nine with 61. Finally, [ExponentCoverFiveRows.lean](ExponentCoverFiveRows.lean) proves the literal R8.H2 finiteness target from five numerical interval rows instead of six. See [the integration receipt](receipts/frontier-third-1311.log).

The fourth frontier checkpoint adds **66 interface/public declarations**, bringing the comparable published total to **419**; the height-two audit also checks 1,056 exported certificate-node helpers individually. [H2Astra4Thirteen.lean](H2Astra4Thirteen.lean) replaces the three height-two five-prime paths by exactly thirteen six-prime obligations. [OddAstra4Stage6.lean](OddAstra4Stage6.lean) reduces odd-with-31 from nine to six prefixes, and [H3Astra4Twelve.lean](H3Astra4Twelve.lean) reduces height three from thirteen to twelve. [Astra4Wout61Frontier5.lean](Astra4Wout61Frontier5.lean) refines the high row without 61 to five deeper prefixes; [Astra4With61Frontier7.lean](Astra4With61Frontier7.lean) reduces the high row with 61 from nine to seven. The five certificate families contain 4,132 checked nodes. [Astra4StrategyCombined.lean](Astra4StrategyCombined.lean) gives a new literal R8.H2 implication from the three low rows plus finiteness at 68 explicit binary heights in `[8,140)`, with neither unrestricted high interval row as a premise. Finally, [Astra4IntegratedReduction.lean](Astra4IntegratedReduction.lean) replaces those low rows by 31 explicit prefix obligations (6 odd, 13 height-two, 12 height-three). See [the fourth integration receipt](receipts/frontier-fourth-1411.log) and [the 93-source manifest](Astra4FinalSourcesVerified.sha256).

Compile dependencies first, with this directory on `LEAN_PATH`:

```sh
lake env lean -o FormalBridges.olean FormalBridges.lean
lake env lean -o FormalBridgesAppendix.olean FormalBridgesAppendix.lean
lake env lean -o Enumerator.olean Enumerator.lean
lake env lean -o StockInvariant.olean StockInvariant.lean
lake env lean -o PrefixBranch.olean PrefixBranch.lean
lake env lean -o SearchChecker.olean SearchChecker.lean
lake env lean -o SmallRows.olean SmallRows.lean
lake env lean -o SeedRows.olean SeedRows.lean
lake env lean -o LowSeedModels.olean LowSeedModels.lean
lake env lean -o ExponentCover.olean ExponentCover.lean
lake env lean -o MandatoryFactors.olean MandatoryFactors.lean
lake env lean -o OriginalMandatoryFactors.olean OriginalMandatoryFactors.lean
lake env lean -o LowSeedThirteen.olean LowSeedThirteen.lean
lake env lean -o LowSeedSquares.olean LowSeedSquares.lean
lake env lean -o LowSeedFives.olean LowSeedFives.lean
lake env lean -o TernaryObstruction.olean TernaryObstruction.lean
lake env lean -o SuffixBound.olean SuffixBound.lean
lake env lean -o SupportChoices.olean SupportChoices.lean
lake env lean ExponentCoverRows.lean

# Current refinement audits compile their dependency chains:
lake env lean AstraLowAudit.lean
lake env lean AstraNo31Audit.lean
lake env lean AstraSuffixPackingAudit.lean
lake env lean AstraCongruenceAudit.lean
lake env lean AstraBridgeAudit.lean
lake env lean AstraHighTransferAudit.lean
lake env lean AstraHighFactorsAudit.lean
lake env lean AstraHighThirteenAudit.lean
lake env lean AstraHighSmallAudit.lean
lake env lean LeafOddRows.lean
lake env lean PackingRowOddAudit.lean
lake env lean PackingRowReserveAudit.lean
lake env lean LeafNo31Audit.lean
lake env lean HighDonorAudit.lean
lake env lean LeafH3ComponentAudit.lean
lake env lean LeafH2WitnessAudit.lean
lake env lean LeafH2NumericAudit.lean
```

The strongest current literal bridge is `finite_R8_of_frontiers_and_68_heights`: it proves the registered R8.H2 statement from 31 explicit low-prefix exclusions and finiteness at 68 listed intermediate binary heights. The earlier five-row bridge remains available, but the new implication no longer assumes either unrestricted high interval row. Height two has thirteen six-prime paths, odd-with-31 six, and height-three twelve. No low row and none of the 68 fixed-height arithmetic sets is yet completely discharged, so this remains a substantive checked reduction rather than a solution. [The measured kernel feasibility report](kernel-feasibility.md) includes a checked proper-factor alternative to repeated Fermat screens; it does not claim a complete certificate fits the project's limits.
