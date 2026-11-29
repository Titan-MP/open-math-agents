import AstraHighFactors
import LowSeedThirteen
import SupportChoices
import OriginalMandatoryFactors

/-! Thirteen is compulsory in the original fixed-core equation for every
exponent at least 71. -/
namespace Core3139HighThirteen

open Core3139Prefix Core3139Rows Core3139SeedRows Core3139Search
open Core3139LowSeed Core3139ExponentCover Core3139SmallRows Core3139HighFactors

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem odd_omission_checked :
    check false (insert 13 Row.odd31.forbidden) (numerator 5) (2^5)
      (fun _ _ => false) (fun _ _ _ => false) 19 Row.odd31.stock Row.odd31.state = true := by
  decide +kernel

theorem odd_mem {a : ℕ} {P : Finset ℕ} (large : 6≤a)
    (odd : Odd a) (hp : admissible P) (E : Balance a P) (h31 : 31∈P) : 13∈P := by
  by_contra absent
  have M := Row.model (r:=.odd31) (by omega) hp E (show Row.odd31.applies a P from ⟨odd,h31⟩)
  have M' : Model false (insert 13 Row.odd31.forbidden) (target a) Row.odd31.state
      (P\Row.odd31.block) := by
    refine {M with members := ?_}
    intro p h
    obtain ⟨pr,h2,h3,nd,nf,lb⟩ := M.members p h
    have ne : p≠13 := fun e => absent (e ▸ (Finset.mem_sdiff.mp h).1)
    exact ⟨pr,h2,h3,nd,by simp [ne,nf],lb⟩
  obtain ⟨lo,hi⟩ := target_in_interval (p:=5) large
  have h := check_sound (by decide : 0<numerator 5) (by decide) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    19 (stock:=Row.odd31.stock) rfl (by decide +kernel) M'
  rw [odd_omission_checked] at h
  contradiction

theorem high_mem {a t k : ℕ} {P : Finset ℕ} (ht : 8≤t)
    (hk : Odd k) (ha : a=2^t*k) (hp : admissible P) (E : Balance a P)
    (h31 : 31∈P) : 13∈P := by
  have kpos : 1≤k := by obtain ⟨j,h⟩ := hk; omega
  have acol : 2^t≤a := by
    rw [ha]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^t) kpos
  have ha' := (Nat.pow_le_pow_right (by decide : 0<2) ht).trans acol
  obtain ⟨lo,hi⟩ := target_in_interval (p:=170) (by omega : 170+1≤a)
  have hpr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 ∧ p∉spent := by
    intro p hm
    obtain ⟨pr,h2,nf⟩ := hp p hm
    exact ⟨pr,h2,fun e => nf (e ▸ (by decide : 3∈spent)),
      fun e => nf (e ▸ (by decide : 139∈spent)),nf⟩
  rcases rows_high (by omega) ht hk ha hpr h31 E with ⟨_,M⟩|⟨_,M⟩
  · exact Finset.mem_of_mem_erase (necessary false lo hi M (by decide))
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (necessary true lo hi M (by decide)))

theorem thirteen_mem {a : ℕ} {P : Finset ℕ} (large : 71≤a)
    (hp : admissible P) (E : Balance a P) : 13∈P := by
  by_cases h31 : 31∈P
  · obtain ⟨t,k,hk,ha⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
    by_cases h8 : 8≤t
    · exact high_mem h8 hk ha hp E h31
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact odd_mem (by omega) (by simpa [ha] using hk) hp E h31
    · exact (forbidden_heights hp E hk ha (Or.inl rfl)).elim
    · apply height2_thirteen (by omega) hp E
      obtain ⟨j,hj⟩ := hk
      norm_num at ha
      omega
    · apply height3_thirteen (by omega) hp E _ h31
      obtain ⟨j,hj⟩ := hk
      norm_num at ha
      omega
    · exact (no_65537_seed (by omega) hp E (seed_dvd ha hk)).elim
    · exact (no_641_seed large hp E ((by decide : 641∣(2:ℕ)^(2^5)+1).trans (seed_dvd ha hk))).elim
    · exact (forbidden_heights hp E hk ha (Or.inr (Or.inl rfl))).elim
    · exact (forbidden_heights hp E hk ha (Or.inr (Or.inr rfl))).elim
  · have h := (Core3139SupportChoices.forced_choices (by omega) hp E).1
    tauto

theorem thirteen_mem_original {a : ℕ} {S : Finset ℕ} (large : 71≤a)
    (hp : ∀ p∈S, p.Prime ∧ ¬p∣2^a*(3^7*139^2:ℕ)) (E : Original a S) : 13∈S := by
  obtain ⟨P,sub,hP,B⟩ := Core3139OriginalMandatory.residual_subset_of_original (by omega) hp E
  exact sub (thirteen_mem large hP B)

end Core3139HighThirteen
