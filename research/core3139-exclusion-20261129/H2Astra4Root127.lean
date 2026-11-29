import H2Astra3Pack
namespace Core3139HeightTwoLeaves.Astra4Root127
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
def base : State := after Row.height2.state [7,11,13,31,127]
def root : Point := ⟨⟨127,32632647333,1099511627776,554755004661,false⟩,[(3,1),(139,2),(11,1),(13,1),(31,1),(127,1)]⟩
theorem base_eq : base = root.state := by
  simp only [base,after]
  rw [take_by_shift _ 7 3 1 (by decide) (by decide), take_by_shift _ 11 2 3 (by decide) (by decide), take_by_shift _ 13 1 7 (by decide) (by decide), take_by_shift _ 31 5 1 (by decide) (by decide), take_by_shift _ 127 7 1 (by decide) (by decide)]
  rfl
def keep : List ℕ := [131,191,263,277]
private def p131 : Point := ⟨⟨131,129541721231,4398046511104,2202209260927,false⟩,[(139,2),(13,1),(31,1),(127,1),(131,1)]⟩
private def p191 : Point := ⟨⟨191,2077611880201,70368744177664,35319401963417,false⟩,[(139,2),(11,1),(13,1),(31,1),(127,1),(191,1)]⟩
private def p263 : Point := ⟨⟨263,260072310563,8796093022208,4421229279571,false⟩,[(139,2),(13,1),(31,1),(127,1),(263,1)]⟩
private def p277 : Point := ⟨⟨277,65030527419,2199023255552,1105518966123,false⟩,[(3,1),(139,1),(11,1),(13,1),(31,1),(127,1),(277,1)]⟩
private theorem beyond : Valid (Astra3Pack.beyond root 310) := Astra3Pack.reject _ ⟨[(311,39),(383,3),(571,143),(743,93),(761,381),(857,429),(991,31),(1487,93),(1523,381),(1663,13),(1667,417),(2111,33),(2287,143),(2417,1209),(3301,1651),(3613,1807),(3967,31),(4091,1023),(4447,139),(6143,3),(6863,429),(7873,3937),(8191,1),(8447,33),(9151,143),(9173,4587),(11903,93),(16763,4191),(17791,139),(21683,5421),(26597,13299),(26687,417)],[7,3,23,3,0,3,3,5,3,17,3,5,3,0,3,0,3,59,3,0,3,5,5,3,0,3,5,3,79,0,3,47,3,5,3,11,3,5,3,3,19,3,5,3,7,3,3,37,3,7,3,29,3,5,3,139,0,3,0,3,0,3,3,7,3,11,3,0,3,0,7,3,0,3,5,3,3,5,3,17,0,13,5,37,0,11,5,0,0,11,5,73,37,7,0,0,5,11,0,7,13,0,7,29,5,7,67,41,5,11,0,5,19,23,17,5,0,41,0,5,17,0,5,0,7,13,0,5,47,0,7,5,0,7,0,5,7,11,0,103,37,0,0,7],31984,2,549755813888,10⟩ (by decide +kernel)
theorem root_iff : Empty base ↔ ∀ r∈keep, Empty (take base r) := by
  rw [base_eq]
  constructor
  · intro h r hr
    have legalSteps : ∀ n∈keep, legal F root.state [n] = true := by decide +kernel
    exact @exclusion_at_leaf _ _ _ [r] (legalSteps r hr) (@h)
  · intro rem
    have h131 : Valid p131 := by
      intro _
      have eq : take root.state 131 = p131.state := by rw [take_by_shift _ 131 2 33 (by decide) (by decide)]; rfl
      rw [←eq]
      exact @rem 131 (by decide)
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
    exact @Astra3Pack.cut root 310 [⟨131,2,33,p131⟩,⟨191,6,3,p191⟩,⟨263,3,33,p263⟩,⟨277,1,139,p277⟩] [3,11,13,3,5,3,0,0,5,5,0,0] (by decide +kernel) beyond ⟨h131,h191,h263,h277,trivial⟩ (by decide +kernel)
#print axioms base_eq
#print axioms root_iff
end Core3139HeightTwoLeaves.Astra4Root127
