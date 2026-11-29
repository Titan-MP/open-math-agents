import No31NextThree

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Candidates

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

private def s := take Pair.p43_67.state 127
private def st : Stock := [(3,1),(13,1),(139,2),(43,1),(67,1),(127,1)]
private def keep : Finset ℕ := {191,311,383,401,761,1031,1523,1607,1667,2063,4127}

private theorem checked : branches blocked keep 30 12 st s = true := by decide +kernel

/-- A genuine 43, 67, 127 prefix must next use either 401 or 761. -/
theorem next_43_67_127 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P)
    (M : Model false blocked (target a) (take Pair.p43_67.state 127) ((tail P .p43_67).erase 127)) :
    ∃ q∈({401,761}:Finset ℕ), q∈(tail P .p43_67).erase 127 := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=30) (a:=a) (by omega)
  obtain ⟨q,hq,mem,_⟩ := branches_sound lo hi (by decide +kernel) (by decide +kernel)
    (by decide +kernel) checked M
  have incl : q∈P := by
    simp only [tail,Core3139AstraNo31.residual,Finset.mem_erase] at mem
    tauto
  have bound := no_donor_class_of_67 (by omega) hp E h11 h17 h67 q incl
  refine ⟨q,?_,mem⟩
  simp only [keep,Finset.mem_insert,Finset.mem_singleton] at hq ⊢
  omega

#print axioms next_43_67_127
end Core3139LeafNo31
