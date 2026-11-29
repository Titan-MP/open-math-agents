import AstraNo31Rows
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139Candidates Core3139AstraNo31
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def third_43_67 : Finset ℕ := {103,127,191,257,277}

theorem next_43_67 {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 80:ℕ):ℚ)/(2^80:ℕ)≤T) (hi : T<2)
    (M : Model false blocked T Pair.p43_67.state R) :
    ∃ q∈third_43_67, q∈R ∧ Model false blocked T (take Pair.p43_67.state q) (R.erase q) := by
  let st : Stock := [(3,1),(13,1),(139,2),(43,1),(67,1)]
  have run : branches blocked third_43_67 80 12 st Pair.p43_67.state = true := by decide +kernel
  exact branches_sound lo hi (by decide +kernel) (by decide +kernel) (by decide +kernel) run M
end Core3139LeafNo31
