import ExponentCover
import LowSeedModels

namespace Core3139ExponentCover
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139Prefix Core3139LowSeed

/-- A numerical interval row has no model in its stated target interval. -/
def excludes (track : Bool) (F : Finset ℕ) (precision : ℕ) (s : State) : Prop :=
  ∀ {T : ℚ} {R : Finset ℕ}, ((numerator precision : ℕ):ℚ)/(2^precision:ℕ) ≤ T →
    T < 2 → Model track F T s R → False

/-- The six interval exclusions left after the height-four and height-five
kernel evaluations. The first field quantifies over exactly three row tags. -/
structure RemainingRows : Prop where
  low : ∀ r : Row, excludes false r.forbidden r.precision r.state
  without31 : excludes false (insert 31 spent) 80 baseState
  highWithout61 : excludes true (insert 31 (insert 61 spent)) 170 with31
  highWith61 : excludes true (insert 61 (insert 31 spent)) 170 with31and61

theorem bound_of_balance (done : RemainingRows) {a : ℕ} {P : Finset ℕ}
    (hp : admissible P) (E : Balance a P) : a ≤ 170 := by
  by_contra! large
  have pos : 0 < a := by omega
  have hpr : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 ∧ q∉spent := by
    intro q hm
    obtain ⟨pr,h2,hF⟩ := hp q hm
    refine ⟨pr,h2,fun he => hF (he ▸ (by decide : 3∈spent)),?_,hF⟩
    exact fun he => hF (he ▸ (by decide : 139∈spent))
  by_cases h31 : 31∈P
  case neg =>
    obtain ⟨lo,hi⟩ := target_in_interval (p:=80) (a:=a) (by omega)
    exact done.without31 lo hi (row_without31 pos hpr h31 E)
  have low (r : Row) (hr : r.applies a P) : False := by
    have prec : r.precision+1≤a := by cases r <;> simp [Row.precision] <;> omega
    obtain ⟨lo,hi⟩ := target_in_interval prec
    exact done.low r lo hi (r.model pos hp E hr)
  obtain ⟨t,k,hk,ha⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases high : 8≤t
  · obtain ⟨lo,hi⟩ := target_in_interval (p:=170) (a:=a) (by omega)
    rcases rows_high pos high hk ha hpr h31 E with ⟨_,M⟩ | ⟨_,M⟩
    · exact done.highWithout61 lo hi M
    · exact done.highWith61 lo hi M
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply low .odd31
    exact ⟨by simpa [ha] using hk,h31⟩
  · exact forbidden_heights hp E hk ha (Or.inl rfl)
  · apply low .height2
    change a%8=4
    obtain ⟨j,hj⟩ := hk
    norm_num at ha
    omega
  · apply low .height3with31
    refine ⟨?_,h31⟩
    obtain ⟨j,hj⟩ := hk
    norm_num at ha
    omega
  · apply no_65537_seed (by omega) hp E
    exact seed_dvd ha hk
  · apply no_641_seed (by omega) hp E
    exact (by decide : 641 ∣ (2:ℕ)^(2^5)+1).trans (seed_dvd ha hk)
  · exact forbidden_heights hp E hk ha (Or.inr (Or.inl rfl))
  · exact forbidden_heights hp E hk ha (Or.inr (Or.inr rfl))

theorem bound_of_original (done : RemainingRows) {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    a≤170 := by
  obtain ⟨P,hP,B⟩ := residual_of_original ha hp E
  exact bound_of_balance done hP B

/-- The literal R8.H2 finiteness statement follows from the six
remaining interval rows alone. Its proof does not require a separate
check of any finite exponent. -/
theorem finite_original_R8 (done : RemainingRows) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  apply (Set.finite_Iic 170).subset
  rintro a ⟨_,h5,S,_,_,hp,E⟩
  exact bound_of_original done (by omega) hp E

end Core3139ExponentCover
