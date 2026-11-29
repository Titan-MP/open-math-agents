import H2Astra3Pack
namespace Core3139HeightTwoLeaves.Astra4Root103
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
def base : State := after Row.height2.state [7,11,13,31,103]
def root : Point := ⟨⟨103,2035834449,68719476736,34609185633,false⟩,[(3,1),(139,2),(11,1),(31,1),(103,1)]⟩
theorem base_eq : base = root.state := by
  simp only [base,after]
  rw [take_by_shift _ 7 3 1 (by decide) (by decide), take_by_shift _ 11 2 3 (by decide) (by decide), take_by_shift _ 13 1 7 (by decide) (by decide), take_by_shift _ 31 5 1 (by decide) (by decide), take_by_shift _ 103 3 13 (by decide) (by decide)]
  rfl
def keep : List ℕ := [191,263,277,383]
private def p191 : Point := ⟨⟨191,129614793253,4398046511104,2203451485301,false⟩,[(139,2),(11,1),(31,1),(103,1),(191,1)]⟩
private def p263 : Point := ⟨⟨263,16224983639,549755813888,275824721863,false⟩,[(139,2),(31,1),(103,1),(263,1)]⟩
private def p277 : Point := ⟨⟨277,4057022607,137438953472,68969384319,false⟩,[(3,1),(139,1),(11,1),(31,1),(103,1),(277,1)]⟩
private def p383 : Point := ⟨⟨383,259908197989,8796093022208,4418439365813,false⟩,[(139,2),(11,1),(31,1),(103,1),(383,1)]⟩
private theorem beyond : Valid (Astra3Pack.beyond root 616) := Astra3Pack.reject _ ⟨[(617,309),(743,93),(823,103),(991,31),(1487,93),(1667,417),(2111,33),(3967,31),(4091,1023),(4447,139),(4943,309),(6143,3),(8191,1),(8447,33),(9173,4587),(9887,309),(11903,93),(13183,103)],[3,23,3,0,3,0,3,5,3,0,0,3,0,3,59,5,3,19,3,5,3,7,3,23,3,3,29,3,5,3,11,3,0,3,7,3,3,5,3,13,5,37,0,11,0,5,7,0,0,0,0,5,11,0,5,0,41,0,5,7,5,5,0,7,13,7,0,5,7,11,0],17768,2,549755813888,5⟩ (by decide +kernel)
theorem root_iff : Empty base ↔ ∀ r∈keep, Empty (take base r) := by
  rw [base_eq]
  constructor
  · intro h r hr
    have legalSteps : ∀ n∈keep, legal F root.state [n] = true := by decide +kernel
    exact @exclusion_at_leaf _ _ _ [r] (legalSteps r hr) (@h)
  · intro rem
    have h191 : Valid p191 := by
      intro _
      have eq : take root.state 191 = p191.state := by rw [take_by_shift _ 191 6 3 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 191 (by decide)
    have h263 : Valid p263 := by
      intro _
      have eq : take root.state 263 = p263.state := by rw [take_by_shift _ 263 3 33 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 263 (by decide)
    have h277 : Valid p277 := by
      intro _
      have eq : take root.state 277 = p277.state := by rw [take_by_shift _ 277 1 139 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 277 (by decide)
    have h383 : Valid p383 := by
      intro _
      have eq : take root.state 383 = p383.state := by rw [take_by_shift _ 383 7 3 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 383 (by decide)
    exact @Astra3Pack.cut root 616 [⟨191,6,3,p191⟩,⟨263,3,33,p263⟩,⟨277,1,139,p277⟩,⟨383,7,3,p383⟩] [3,7,5,3,13,3,5,3,0,3,0,0,5,7,0,17] (by decide +kernel) beyond ⟨h191,h263,h277,h383,trivial⟩ (by decide +kernel)
#print axioms base_eq
#print axioms root_iff
end Core3139HeightTwoLeaves.Astra4Root103
