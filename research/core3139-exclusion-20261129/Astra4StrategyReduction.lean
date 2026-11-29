import Astra4StrategyHigh

namespace Core3139Astra4Strategy
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139Prefix Core3139LowSeed
open Core3139ExponentCover

/-- Actual large residual balances with one fixed binary height. -/
def exponentsAt (t : ℕ) : Set ℕ :=
  {a | 170<a ∧ a%6≠3 ∧ ∃ k : ℕ, Odd k ∧ a=2^t*k ∧
    ∃ P : Finset ℕ, admissible P ∧ Balance a P}

/-- Closing the three low numerical rows leaves only fixed-height arithmetic
finiteness problems below 140. In particular, the two unrestricted high
numerical rows are not needed by this implication. -/
theorem finite_R8_of_fixed_heights
    (low : ∀ r : Row, excludes false r.forbidden r.precision r.state)
    (middle : ∀ t∈Finset.Ico 8 140, (exponentsAt t).Finite) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  let I : Finset ℕ := Finset.Ico 8 140
  have finiteMid := I.finite_toSet.biUnion (t:=exponentsAt) (fun t h => middle t h)
  apply ((Set.finite_Iic 170).union finiteMid).subset
  rintro a ⟨reg,h5,S,_,_,hS,orig⟩
  by_cases small : a≤170
  · exact Or.inl small
  right
  obtain ⟨P,hp,E⟩ := residual_of_original (by omega : 0<a) hS orig
  have pos : 0<a := by omega
  have h31 : 31∈P := by
    by_contra absent
    exact Core3139LeafNo31.impossible_no31 (by omega) reg hp E absent
  obtain ⟨t,k,hk,ha⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases largeHeight : 140≤t
  · obtain ⟨z,big,M⟩ := high_odd_model largeHeight hk ha hp E h31
    have kpos : 1≤k := by obtain ⟨m,h⟩ := hk; omega
    have size : 2^140≤a := by
      rw [ha]
      exact (Nat.pow_le_pow_right (by decide : 0<2) largeHeight).trans
        (by simpa using Nat.mul_le_mul_left (2^t) kpos)
    obtain ⟨lo,hi⟩ := deletion_150 (by omega : 304≤a) big
    exact (low .odd31 lo hi M).elim
  by_cases high : 8≤t
  · apply Set.mem_iUnion.mpr
    refine ⟨t,Set.mem_iUnion.mpr ⟨?_,?right⟩⟩
    · exact Finset.mem_Ico.mpr ⟨high,by omega⟩
    case right => exact ⟨by omega,reg,k,hk,ha,P,hp,E⟩
  exfalso
  have reject (r : Row) (hr : r.applies a P) : False := by
    have prec : r.precision+1≤a := by cases r <;> simp [Row.precision] <;> omega
    obtain ⟨lo,hi⟩ := target_in_interval prec
    exact low r lo hi (r.model pos hp E hr)
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject .odd31 ⟨by simpa [ha] using hk,h31⟩
  · exact forbidden_heights hp E hk ha (Or.inl rfl)
  · apply reject .height2
    change a%8=4
    obtain ⟨j,hj⟩ := hk
    norm_num at ha
    omega
  · apply reject .height3with31
    refine ⟨?_,h31⟩
    obtain ⟨j,hj⟩ := hk
    norm_num at ha
    omega
  · exact no_65537_seed (by omega) hp E (seed_dvd ha hk)
  · exact no_641_seed (by omega) hp E ((by decide : 641 ∣ (2:ℕ)^(2^5)+1).trans (seed_dvd ha hk))
  · exact forbidden_heights hp E hk ha (Or.inr (Or.inl rfl))
  · exact forbidden_heights hp E hk ha (Or.inr (Or.inr rfl))

#print axioms finite_R8_of_fixed_heights
end Core3139Astra4Strategy
