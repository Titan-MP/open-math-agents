# Independent review of the core 42,255,027 exclusion

Review frozen: 2026-11-29T05:59:57Z.
Reviewer attribution: `/root/review_project` (independent code and mathematical review; this attribution is not a cryptographic signature).

## Verdict and scope

No mathematical or implementation soundness gap was found in the reviewed argument. The eight case computations now have successful receipts, with the last case completed by the audited `terminal.py` / `gap_terminal.py` implementation. An independent replay of the final `certificate/small_exponents.py` succeeded for every exponent 0 through 170.

The clean final-driver replay of `high_with61` was still pending when this review was frozen. Do not describe that final packaged driver as fully replayed until its own successful receipt is available. The completed earlier implementation is equivalent to the final terminal search on successful runs: its additional node/bit limits can only make a run inconclusive; its progress output does not affect arithmetic; the clean driver adds an exact-divisibility assertion.

The full exclusion is a computer-assisted mathematical proof candidate using exact Python arithmetic and the written infinite-tail argument. It is not a fully kernel-checked Lean proof. The reviewed `Terminal.lean` states the key prime-existence/reservation lemmas; this review read its source but did not independently rerun Lean. The bridge from unitary-perfect numbers to the searched states, path bounds, enumeration, complete case split, and finite cancellation have not all been combined into one kernel-checked exclusion theorem.

## Mathematical checks

1. **Initial forcing and reservation.** Descending cancellation in `forced` is valid because every odd prime factor of an odd prime's successor is smaller. A seed divisor reserves genuine demands; ignoring the rest of the binary seed enlarges the candidate class. Forcing 31 first adds its denominator token without odd demand. Forcing 61 then consumes exactly the 31 token and supplies 61. This preorder therefore preserves every support in the relevant cases.

2. **Increasing enumeration.** After a prefix, the next prime has `q+1=2^j d` with `d` dividing the remaining stock. The update consumes the multiplicities of `d` and adds one `q`. The initial scaling makes the represented denominator divisible by the stock, and this property survives the update. Core/fixed primes are excluded, and increasing order prevents reuse. The primality filter only discards proved composites. Pseudoprimes can add branches but cannot remove genuine solutions.

3. **Infinite tails and sharpening.** Choosing one suffix predecessor where available partitions a genuine suffix into increasing paths. Each ordinary prime is usable once. A path beginning at `q` has reciprocal loss at most `2/(q+1)`. The refined coefficient recurrence is `lambda=1+lambda'/m` for an even successor multiplier `m`; the code treats `m=2,4` explicitly and bounds all `m>=6` by `1/3`. The cutoff uses the upper loss `(2*copies+4)/(ceiling+1)`. Beyond the larger cutoff, the Mersenne geometric tail and the per-copy bounds are conservative. The capacity heap retains the largest available individual charges; actual roots use disjoint copies, including multiplicity when one root consumes several copies. All fixed-point charges round upward. No off-by-one or reversed interval inequality was found.

4. **Mandatory terminal.** For `t=v2(a)>=8`, the Fermat number `F_t` divides the binary seed and is 2 modulo 3. It has an odd prime divisor `q=2 mod 3`, with `ord_q(2)=2^(t+1)`, hence `q=1 mod 512`. The checked fixed/core/31/61 set contains no such prime. Thus this prime occurs in the remaining ordinary support and consumes a factor of 3 through `q+1`. Once the stock of 3 is exhausted, no future 3 token can appear: 3 itself is forbidden, and all new tokens are selected primes. Pruning a state with no eligible prior prime and no 3 stock is valid. An eligible prior prime need not actually divide `F_t`; accepting such a false witness retains extra branches and is conservative. Initial `seen=False` is valid because no initially forced prime is eligible.

5. **All exponent classes.** The case without 31 covers every height when 31 is absent. With 31 present, height 0 uses seed 3; heights 1 and 6 have inconsistent forced closure from seeds 5 and 274177; heights 2,3,4,5 use 17,257,65537,641. The height-7 certified chain `59649589127497217 -> 733 -> 367 -> 23` forces an extra copy of the already spent simple prime 23. Heights at least 8 split according to presence of 61 and use the mandatory-terminal argument. These cases exhaust positive exponents. Each precision-k exclusion covers `a>=k+1`; the largest precision is 170.

6. **Finite exponents.** In signed factor cancellation, the largest nonzero odd valuation must be exactly +1 at an allowed ordinary prime. A larger remaining support prime would itself produce an uncancelled largest denominator prime; smaller support primes cannot repair the current largest valuation. After selecting the forced prime, its successor introduces only smaller odd primes. Thus the greedy descent is complete. The `a=0` special case correctly omits the nonexistent binary prime-power factor. Every proposed SymPy factorization is checked by exact multiplication and recursive full-factorization Lucas certificates. No SymPy primality decision is trusted by itself.

## Observed receipts

| Case | Precision | Nodes | Largest cutoff |
|---|---:|---:|---:|
| without31 | 80 | 162956 | 11646076360157714911 |
| odd_with31 | 150 | 4578183 | 4583529094233742713413425 |
| height2 | 70 | 93048 | 928990344412549014 |
| height3_with31 | 120 | 408816 | 337642281779617647879 |
| height4 | 40 | 1 | 53 |
| height5 | 70 | 1 | 25 |
| high_without61 | 170 | 82404 | 7221670689850880452 |
| high_with61 (earlier equivalent driver) | 170 | 6112499 | 5041882003657116984754363 |

The last receipt in `term-0.log` reports 578.9811272369998 seconds. Its header has forced `(31,61)`, seed 1, precision 170, stock 95465061, ratio 134217728/95465061, and no extra forbidden primes.

The reviewer independently executed the clean `check_basics()` with exit 0 and independently executed `PYTHONDONTWRITEBYTECODE=1 python certificate/small_exponents.py` with exit 0. The latter reported: all 171 exponents verified; factor cache 1684 hits / 3174 misses; primality cache 9793 hits / 1933 misses. The reviewer did not duplicate the expensive last-row replay.

## Exact sources and hashes

All seven imported local modules matched their Git blob hashes in the untruncated tree recorded at upstream commit `3956165ebdbbe5920bf147a1d571025cce305579`: `core_bounds_1052`, `search_1052`, and `erdos1052_{fixed_core_gaps,fermat_bases,spectrum,group_bounds,sparse_parents}`. The review also read the original argument's relevant sections, including sections 10 and 12, at:

https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt

SHA-256 hashes at review freeze:

| File | SHA-256 |
|---|---|
| certificate/fixed_core_42255027.py | `0c09b04c6f8449eddc173028ab4e91fc5e5a5ceb91d919ad600bc31ffdf0af50` |
| certificate/argument-draft.md | `80026305abae7bdc82f2d49b900f363e0b6ec1de5cf923284332d952031f5d52` |
| certificate/small_exponents.py | `419ca57d105ac2e50fa28c554baebc60db7cc542f261599360a9f38533143298` |
| gap_terminal.py | `250a8cdc23513f19268bf763007c3271b21587989519d9c37d7a72d5ea0ca600` |
| terminal.py | `35bf7bbeda4d7f2c0211cec5a27361bc1d2506f34fbd25eb5d17de0773a29388` |
| term-0.log | `151050865e629105f481e582ab31c20b1588115defa5e2fcf9469fb141e25ef5` |
| verified-easy.log | `84be17fba2381c868ef07d619f0f0f8ba4de9c6f9d27b0e7fc67564e8934989a` |
| verified-odd.log | `c77d4ddb18408c56e4edd6fed1ee038c22c997f98c4d3d2e1336a0a5ad24bd6c` |
| ../core3139-independent/Terminal.lean | `34b9184a4ed8bf76255b380a1fab86a14c82b55de06456110f3c207e1cd06f56` |

No external publication or modification of proof/search sources was performed by this reviewer.
