import LeafNo31Demand
import LeafNo31Next4367
import LeafNo31Next43103
import H2Wrap4347

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139LowFrontier Core3139LowSeed

/-- Every large genuine no-31 balance omits 47, including before the
registered congruence on the exponent is imposed. -/
theorem absent47 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (h31 : 31∉P) : 47∉P := by
  intro h47
  obtain ⟨lo,hi⟩ := target_in_interval (p:=70) (a:=a) (by omega)
  exact Core3139HeightTwoLeaves.leaf_43_47 lo hi (height_leaf_of_47 large hp E h31 h47)

/-- Genuine balances allow four choices in each pair. The extra interval
candidate 191 after 67 would force 17 to divide both seed and successor. -/
def triples (i : Pair) : Finset ℕ :=
  match i with
  | .p43_67 => {103,127,257,277}
  | .p43_103 => {127,191,257,271}
  | _ => ∅

private theorem tail_sub (P : Finset ℕ) (i : Pair) : tail P i ⊆ P := by
  intro q h
  simp only [tail,Core3139AstraNo31.residual,Finset.mem_erase] at h
  tauto

theorem triple_support {a : ℕ} {P : Finset ℕ} (large : 81≤a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h31 : 31∉P) :
    47∉P ∧ ∃ (i : Pair) (x : ℕ), (i=.p43_67 ∨ i=.p43_103) ∧
      i.first∈P ∧ i.second∈P ∧ x∈triples i ∧ x∈tail P i ∧
      Model false blocked (target a) (take i.state x) ((tail P i).erase x) ∧
      ∃ q∈(tail P i).erase x, 139∣q+1 ∧ 1667≤q ∧
        (67∈P → 3613≤q) ∧ (103∈P → q≠3613) ∧ (67∈P → 103∈P → 4447≤q) := by
  have h47 := absent47 large hp E h31
  refine ⟨h47,?_⟩
  have hpr : ∀ q∈P,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 ∧ q∉spent := by
    intro q h
    obtain ⟨pr,h2,nF⟩ := hp q h
    exact ⟨pr,h2,fun e => nF (e ▸ (by decide : 3∈spent)),
      fun e => nF (e ▸ (by decide : 139∈spent)),nF⟩
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  obtain ⟨i,hf,hs,M⟩ := five_models lo hi (row_without31 (by omega) hpr h31 E)
  have inc : Core3139AstraNo31.residual P ⊆ P := by
    intro q h
    simp only [Core3139AstraNo31.residual,Finset.mem_erase] at h
    tauto
  have p1 := inc hf
  have p2 := inc (Finset.mem_of_mem_erase hs)
  have good : i=.p43_67 ∨ i=.p43_103 := by cases i <;> simp_all [Pair.first,Pair.second]
  have h11 := Core3139Mandatory.eleven_mem (by omega) hp E
  have forced := (Core3139SupportChoices.forced_choices (by omega) hp E).1
  have h17 : 17∈P := by tauto
  have three : ∃ x∈triples i, x∈tail P i ∧
      Model false blocked (target a) (take i.state x) ((tail P i).erase x) := by
    rcases good with rfl|rfl
    · obtain ⟨x,mem,hx,model⟩ := next_43_67 lo hi M
      have ne : x≠191 := by
        intro e; subst x
        have h := no_donor_class_of_67 (by omega) hp E h11 h17 p2 191
          (tail_sub P .p43_67 hx) (by decide)
        omega
      exact ⟨x,by simpa [triples,third_43_67,ne] using mem,hx,model⟩
    · exact next_43_103 lo hi M
  obtain ⟨x,hx,xt,model⟩ := three
  obtain ⟨q,hq,div,lb,other⟩ := compulsory_donor (by omega) reg hp E h11 h17
  have xsmall : x≤277 := by
    cases i <;> simp [triples] at hx <;> omega
  have qt : q∈tail P i := by
    have neq (z : ℕ) (h : z≤103) : q≠z := by omega
    cases i <;> simp [tail,Core3139AstraNo31.residual,Pair.first,Pair.second,hq,
      neq 7 (by decide),neq 11 (by decide),neq 13 (by decide),neq 17 (by decide),
      neq 43 (by decide),neq 47 (by decide),neq 67 (by decide),neq 103 (by decide)]
  exact ⟨i,x,good,p1,p2,hx,xt,model,q,Finset.mem_erase.mpr ⟨by omega,qt⟩,div,lb,other⟩

#print axioms absent47
#print axioms triple_support
end Core3139LeafNo31
