import LeafNo31Ternary
import AstraNo31Rows
import AstraBridgeDemand

namespace Core3139LeafNo31
set_option maxRecDepth 16384
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139LowFrontier Core3139LowSeed

/-- Two different support primes cannot both demand the same odd factor
outside the fixed core. -/
private theorem no_shared_shift {a x y p : ℕ} {P : Finset ℕ} (hp : admissible P)
    (E : Balance a P) (px : x∈P) (py : y∈P) (ne : x≠y)
    (pr : p.Prime) (p2 : p≠2) (pD : ¬p∣D) (dx : p∣x+1) (dy : p∣y+1) : False := by
  apply Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E pr p2 pD
  have sub : ({x,y}:Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro px py
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) sub
  rw [Finset.prod_pair ne] at div
  exact ((mul_dvd_mul dx dy).trans div).mul_left _

/-- Whenever 67 is present the donor 1667 is impossible. Whenever 103
is present the donor 3613 is impossible since both shifts require 13. -/
theorem compulsory_donor {a : ℕ} {P : Finset ℕ} (ha : 0<a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) :
    ∃ q∈P, 139∣q+1 ∧ 1667≤q ∧ (67∈P → 3613≤q) ∧
      (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) := by
  obtain ⟨q,hq,lb,hd⟩ := Core3139Preloaded.large_139_donor (fun p h => (hp p h).1)
    (Core3139Preloaded.shifted_product_139 reg E)
  have alt : q=1667 ∨ q=3613 ∨ 4447≤q := by
    by_contra! n
    obtain ⟨k,hk⟩ := hd
    have tab : ∀ k : Fin 32, 1667≤139*k.val-1 → (139*k.val-1).Prime →
      139*k.val-1=1667 ∨ 139*k.val-1=3613 := by decide +kernel
    have eq : 139*k-1=q := by omega
    have v := tab ⟨k,by omega⟩ (eq.symm ▸ lb) (eq.symm ▸ (hp q hq).1)
    change 139*k-1=1667 ∨ 139*k-1=3613 at v
    rw [eq] at v
    tauto
  have notFirst (h67 : 67∈P) : q≠1667 := by
    intro h; subst q
    have := no_donor_class_of_67 ha hp E h11 h17 h67 1667 hq (by decide)
    omega
  have notSecond (h103 : 103∈P) : q≠3613 := by
    intro h; subst q
    exact no_shared_shift hp E h103 hq (by decide) (by decide : Nat.Prime 13)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨q,hq,hd,lb,fun h => ?_,notSecond,fun h1 h2 => ?_⟩
  · have := notFirst h
    omega
  · have := notFirst h1
    have := notSecond h2
    omega

def tail (P : Finset ℕ) (i : Pair) := ((Core3139AstraNo31.residual P).erase i.first).erase i.second

/-- The only numerical exclusions needed for a genuine no-31 balance are
one seed-reserved height-two leaf and two general interval leaves. The
remaining donor bound is conditional on the exact support prefix. -/
theorem no31_alternatives {a : ℕ} {P : Finset ℕ} (large : 81≤a)
    (reg : a%6≠3) (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    Model false Row.height2.forbidden (target a) (after Row.height2.state [7,11,13,43,47])
      (remainder (P\Row.height2.block) [7,11,13,43,47]) ∨
    ∃ i : Pair, (i=.p43_67 ∨ i=.p43_103) ∧ 47∉P ∧
      Model false blocked (target a) i.state (tail P i) ∧
      ∃ q∈tail P i, 139∣q+1 ∧ 1667≤q ∧ (67∈P → 3613≤q) ∧
        (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) := by
  by_cases h47 : 47∈P
  · exact .inl (height_leaf_of_47 large hp E h31 h47)
  right
  have hpr : ∀ q∈P,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 ∧ q∉spent := by
    intro q h
    obtain ⟨pr,h2,nF⟩ := hp q h
    exact ⟨pr,h2,fun e => nF (e ▸ (by decide : 3∈spent)),
      fun e => nF (e ▸ (by decide : 139∈spent)),nF⟩
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  obtain ⟨i,first,second,M⟩ := five_models lo hi (row_without31 (by omega) hpr h31 E)
  have incl : Core3139AstraNo31.residual P ⊆ P := by
    intro q h
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase h)))
  have fi := incl first
  have se := incl (Finset.mem_of_mem_erase second)
  have good : i=.p43_67 ∨ i=.p43_103 := by
    cases i <;> simp_all [Pair.first,Pair.second]
  have h11 := Core3139Mandatory.eleven_mem (by omega) hp E
  have hs := (Core3139SupportChoices.forced_choices (by omega) hp E).1
  have h17 : 17∈P := by tauto
  obtain ⟨q,hq,hd,lb,others⟩ := compulsory_donor (by omega) reg hp E h11 h17
  refine ⟨i,good,h47,M,q,?_,hd,lb,others⟩
  have neq (z : ℕ) (h : z≤103) : q≠z := by omega
  cases i <;> simp [tail,Core3139AstraNo31.residual,Pair.first,Pair.second,hq,
    neq 7 (by decide),neq 11 (by decide),neq 13 (by decide),neq 17 (by decide),
    neq 43 (by decide),neq 47 (by decide),neq 67 (by decide),neq 103 (by decide)]

end Core3139LeafNo31
