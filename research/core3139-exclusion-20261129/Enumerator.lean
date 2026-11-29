import FormalBridgesAppendix

/- The exact quotient-based finite exponent interval in the fixed-core search.
Credit for the stock allocation and residual-capacity lemmas belongs to the
authors of FormalBridgesAppendix and the upstream R8 reduction. -/
namespace Core3139Gap
open Core3139Candidates

/-- Number of binary digits of a natural number, including the zero case. -/
def bitLength (n : ℕ) : ℕ := if n=0 then 0 else n.log2+1

private theorem bitLength_le_iff (n j : ℕ) : bitLength n ≤ j ↔ n < 2^j := by
  by_cases h : n = 0
  · simp [bitLength,h]
  · simpa only [bitLength,if_neg h,Nat.succ_le_iff] using Nat.log2_lt (k:=j) h

/-- The start skips exactly the powers that produce an earlier prime. The
exclusive end is the first exponent that exceeds the upper cutoff. -/
def exponentScan (previous ceiling d : ℕ) : List ℕ :=
  let first := max 1 (bitLength ((previous+1)/d))
  let last := bitLength ((ceiling+1)/d)
  List.range' first (last-first)

theorem exponentScan_iff {previous ceiling d j : ℕ} (hd : 0 < d) :
    j ∈ exponentScan previous ceiling d ↔
    0 < j ∧ previous+1 < 2^j*d ∧ 2^j*d ≤ ceiling+1 := by
  unfold exponentScan
  rw [List.mem_range'_1]
  have h : ∀ a b : ℕ, a ≤ j ∧ j < a+(b-a) ↔ a ≤ j ∧ j < b := by intro a b; omega
  have hlast (n : ℕ) : j < bitLength n ↔ 2^j ≤ n := by
    rw [← Nat.not_le, bitLength_le_iff, Nat.not_lt]
  rw [h, max_le_iff, bitLength_le_iff, hlast, Nat.div_lt_iff_lt_mul hd,
    Nat.le_div_iff_mul_le hd]
  omega

/-- Use the previously verified compressed stock split, with the tighter
divisor cap and quotient-derived exponent range of the interval search. -/
def tightRows (stock : Stock) (previous ceiling : ℕ) (allowed : ℕ → Bool) :
    List Candidate :=
  (boundedSplits stock ((ceiling+1)/2)).flatMap fun a =>
    ((exponentScan previous ceiling a.divisor).map fun j =>
      Candidate.mk (2^j*a.divisor-1) j a).filter fun hit => allowed hit.q

/-- Every actual root in the scan interval occurs, with the true factorization
of its shift and the exact allocation of stock donors. -/
theorem tightRows_root_cover {R : Finset ℕ} {stock : Stock} {q previous ceiling : ℕ}
    (allowed : ℕ → Bool) (hp : ∀ e ∈ stock, e.1.Prime)
    (hcap : (∏ r ∈ R, ordCompl[2] (r+1)) ∣ stockValue stock * ∏ r ∈ R, r)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬r ∣ q+1)
    (hlo : previous < q) (hhi : q ≤ ceiling) (hallowed : allowed q = true) :
    ∃ a : Allocation,
      ⟨q,(q+1).factorization 2,a⟩ ∈ tightRows stock previous ceiling allowed ∧
      a.divisor=ordCompl[2] (q+1) ∧ Splits stock a ∧
      stockValue a.debit=ordCompl[2] (q+1) ∧
      ordCompl[2] (q+1)*stockValue a.remaining=stockValue stock := by
  let j := (q+1).factorization 2
  let d := ordCompl[2] (q+1)
  obtain ⟨hj,hd,hform⟩ := Core19181Capacity.root_form hcap hR hq hroot
  change 1 ≤ j at hj
  change d ∣ stockValue stock at hd
  change q+1 = 2^j*d at hform
  have hdpos : 0 < d := Nat.ordCompl_pos 2 (by omega : q+1≠0)
  have htwo : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj
  have hfit : 2*d ≤ ceiling+1 := (Nat.mul_le_mul_right d htwo).trans (by omega)
  obtain ⟨a,ha,hval⟩ := boundedSplits_cover stock hp hd
    ((Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by simpa [Nat.mul_comm] using hfit))
  have hs := boundedSplits_sound ha
  have hscan : j ∈ exponentScan previous ceiling a.divisor := by
    rw [hval, exponentScan_iff hdpos]
    exact ⟨hj, by omega, by omega⟩
  have heq : 2^j*a.divisor-1 = q := by rw [hval, ← hform]; omega
  refine ⟨a, List.mem_flatMap.mpr ⟨a,ha,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨j,hscan,?_⟩,hallowed⟩⟩,hval,hs,hs.values.1.trans hval,?_⟩
  · rw [heq]
  · change d*stockValue a.remaining=stockValue stock
    rw [← hval]
    exact hs.values.2

end Core3139Gap
