import Astra4StrategyModel
import OddAstra3Frontier9
import No31Astra3Closed

/-! Use the odd-row certificate on a high binary exponent after removing its
large Fermat prime. Restoring that prime leaves the six least residual primes
unchanged. -/
namespace Core3139Astra4Strategy
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139LowSeed Core3139LowFrontier
open Core3139ExponentCover Core3139LeafOdd

def highPrefixes (has61 : Bool) : List (List ℕ) :=
  if has61 then
    [[7,11,13,17,61,2287],[7,11,13,17,61,3613],
     [7,11,13,17,61,4447],[7,11,13,43,47,61]]
  else
    [[7,11,13,17,67,991],[7,11,13,17,103,271],[7,11,13,17,103,277],
     [7,11,13,17,127,271],[7,11,13,43,47,103]]

private theorem restore_prefix {R : Finset ℕ} {z : ℕ} {path : List ℕ}
    (h : Prefix (R.erase z) path) (bound : ∀ q ∈ path, q ≤ z) : Prefix R path := by
  induction path generalizing R with
  | nil => trivial
  | cons q tail ih =>
    obtain ⟨mem,least,rest⟩ := h
    refine ⟨Finset.mem_of_mem_erase mem,?_,ih ?_ (fun r hr => bound _ (List.mem_cons_of_mem _ hr))⟩
    · intro p hp
      by_cases e : p = z
      · exact e ▸ bound q (List.mem_cons_self ..)
      · exact least p (Finset.mem_erase.mpr ⟨e,hp⟩)
    · rwa [Finset.erase_right_comm]

private theorem prefix_subset {R : Finset ℕ} {path : List ℕ} (h : Prefix R path) :
    ∀ p ∈ path, p ∈ R := by
  induction path generalizing R with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨hm,_,rest⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm
    · exact Finset.mem_of_mem_erase (ih rest p hp)

private theorem in_prefix_or_larger {R : Finset ℕ} {path : List ℕ} {z : ℕ}
    (h : Prefix R path) (hz : z ∈ R) : z ∈ path ∨ ∀ q ∈ path, q < z := by
  induction path generalizing R with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨_,least,rest⟩ := h
    by_cases e : z=q
    · exact Or.inl (List.mem_cons.mpr (Or.inl e))
    rcases ih rest (Finset.mem_erase.mpr ⟨e,hz⟩) with mem | bound
    · exact Or.inl (List.mem_cons_of_mem _ mem)
    · exact Or.inr (fun r hr => (List.mem_cons.mp hr).elim
        (fun eq => eq ▸ lt_of_le_of_ne (least z hz) (Ne.symm e)) (bound r))

private theorem decode (c : Case) {q : ℕ} (hq : q ∈ Core3139OddNext.Astra3.remaining9 c) :
    let p := c.prefix ++ [q]
    (∀ r ∈ p, r ≤ 4447) ∧
    (61 ∈ p ∨ (∀ r ∈ p, r < 61)) → p ∈ highPrefixes true := by
  cases c <;> simp only [Core3139OddNext.Astra3.remaining9,Finset.mem_insert,
    Finset.mem_singleton,Finset.notMem_empty] at hq
  all_goals first | contradiction | (rcases hq with rfl|rfl|rfl <;> decide)

private theorem decode_absent (c : Case) {q : ℕ} (hq : q ∈ Core3139OddNext.Astra3.remaining9 c) :
    61 ∉ c.prefix ++ [q] → c.prefix ++ [q] ∈ highPrefixes false := by
  cases c <;> simp only [Core3139OddNext.Astra3.remaining9,Finset.mem_insert,
    Finset.mem_singleton,Finset.notMem_empty] at hq
  all_goals first | contradiction | (rcases hq with rfl|rfl|rfl <;> decide)

private theorem prefix_bound (c : Case) {q : ℕ} (hq : q ∈ Core3139OddNext.Astra3.remaining9 c) :
    ∀ r ∈ c.prefix ++ [q], r ≤ 4447 := by
  cases c <;> simp only [Core3139OddNext.Astra3.remaining9,Finset.mem_insert,
    Finset.mem_singleton,Finset.notMem_empty] at hq
  all_goals first | contradiction | (rcases hq with rfl|rfl|rfl <;> decide)

/-- At binary height at least 140, the original residual support, with only
31 removed, starts with one of four prefixes if 61 is present and with one
of five prefixes otherwise. -/
theorem high_prefix {a t k : ℕ} {P : Finset ℕ} (ht : 140 ≤ t) (hk : Odd k)
    (ha : a = 2^t*k) (reg : a%6≠3) (hp : admissible P) (E : Balance a P) :
    ∃ p ∈ highPrefixes (decide (61∈P)), Prefix (P.erase 31) p := by
  have kpos : 1≤k := by obtain ⟨j,h⟩ := hk; omega
  have siz : (2:ℕ)^140 ≤ a := by
    rw [ha]
    exact (Nat.pow_le_pow_right (by decide : 0<2) ht).trans (by
      simpa using Nat.mul_le_mul_left (2^t) kpos)
  have h31 : 31∈P := by
    by_contra absent
    exact Core3139LeafNo31.impossible_no31 (by omega) reg hp E absent
  obtain ⟨z,zbig,M⟩ := high_odd_model ht hk ha hp E h31
  obtain ⟨lo,hi⟩ := deletion_150 (by omega : 304≤a) zbig
  obtain ⟨c,q,hq,pref⟩ := Core3139OddNext.Astra3.six_of_9 lo hi M
  rw [Finset.erase_right_comm] at pref
  have bound := prefix_bound c hq
  have restored := restore_prefix pref (fun r hr => (bound r hr).trans (by omega : 4447≤z))
  refine ⟨_,?_,restored⟩
  by_cases hm : 61∈P
  · simp only [hm,decide_true]
    exact decode c hq ⟨bound,in_prefix_or_larger restored (Finset.mem_erase.mpr ⟨by decide,hm⟩)⟩
  · simp only [hm,decide_false]
    apply decode_absent c hq
    exact fun h => hm (Finset.mem_of_mem_erase (prefix_subset restored 61 h))

#print axioms high_prefix
end Core3139Astra4Strategy
