import No31Astra3BRule
import H2Astra3Q823
import H2Astra3Q4111
import H2Astra3Q4447

namespace Core3139LeafNo31.Astra3B.Height
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139ExponentCover
open Core3139SmallRows Core3139LowFrontier Core3139HeightTwoLeaves Core3139HeightTwoLeaves.NextDeep
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Cancel the reserved seed from the remaining stock. Both representations use
the same unreduced mass, ordered floor and residual support. -/
theorem transfer {s t : State} {T : ℚ} {R : Finset ℕ}
    (M : Model false blocked T s R) (free : ∀ p∈R, ¬17∣p+1)
    (stk : s.stock=17*t.stock) (num : s.num=t.num) (den : s.den=t.den)
    (prev : s.previous=t.previous) : Model false F T t R := by
  have small : t.stock∣s.stock := stk ▸ dvd_mul_left _ _
  have cop : Nat.Coprime 17 (∏ p∈R, oddShift p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr
      (fun h => free p hp (h.trans (Nat.ordCompl_dvd _ _)))
  have cap := M.capacity
  change (∏ p∈R, oddShift p) ∣ s.stock*(∏ p∈R,p) at cap
  rw [stk,Nat.mul_assoc] at cap
  refine ⟨?_,den ▸ M.den_pos,small.trans (den ▸ M.stock_dvd_den),
    cop.symm.dvd_of_dvd_mul_left cap,?_,by simpa only [←num,←den] using M.mass,by simp⟩
  · have := M.stock_pos
    omega
  · intro p h
    obtain ⟨pr,n2,n3,ns,nf,fl⟩ := M.members p h
    exact ⟨pr,n2,n3,fun d => ns (d.trans small),fun h => nf ((by decide : F ⊆ blocked) h),prev ▸ fl⟩

theorem pair_height {a q x : ℕ} {P : Finset ℕ} {t : State} (hp : admissible P)
    (E : Balance a P) (seed : 17∣2^a+1)
    (M : Model false blocked (target a) (pairState q x) (remPair P q x))
    (stk : (pairState q x).stock=17*t.stock) (num : (pairState q x).num=t.num)
    (den : (pairState q x).den=t.den) (prev : (pairState q x).previous=t.previous) :
    Model false F (target a) t (remPair P q x) :=
  transfer M (fun p h => free_shift_of_seed hp E (by decide : Nat.Prime 17) (by decide) (by decide) seed
    (member43103127 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))) stk num den prev

theorem left {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (seed : 17∣2^a+1)
    (M : Model false blocked (target a) (pairState 257 277) (remPair P 257 277)) : False := by
  have N := pair_height (t:=after base [127,257,277]) hp E seed M
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨lo,hi⟩ := target_in_interval (p:=70) (a:=a) (by omega)
  obtain ⟨q,h,pref⟩ := NextLeft.step lo hi N
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Astra3Q4111.closed lo hi (advance (s:=after base [127,257,277]) (path:=[4111]) N pref)
  · exact Astra3Q4447.closed lo hi (advance (s:=after base [127,257,277]) (path:=[4447]) N pref)

theorem right {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (hx : 383∈P)
    (M : Model false blocked (target a) (pairState 277 383) (remPair P 277 383)) :
    Prefix (remPair P 277 383) [1531] ∧
    Model false F (target a) (after base [127,277,383,1531]) ((remPair P 277 383).erase 1531) := by
  have seed := (saturated_height_of_shift (by omega) hp E (sub (by decide)) (sub (by decide)) hx
    (by decide) (by decide)).2
  have N := pair_height (t:=after base [127,277,383]) hp E seed M
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨lo,hi⟩ := target_in_interval (p:=70) (a:=a) (by omega)
  obtain ⟨q,h,pref⟩ := NextRight.step lo hi N
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (Astra3Q823.closed lo hi (advance (s:=after base [127,277,383]) (path:=[823]) N pref)).elim
  · exact ⟨pref,advance (s:=after base [127,277,383]) (path:=[1531]) N pref⟩

#print axioms left
#print axioms right
end Core3139LeafNo31.Astra3B.Height
