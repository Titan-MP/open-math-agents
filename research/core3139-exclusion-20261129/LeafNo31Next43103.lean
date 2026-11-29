import AstraNo31Rows
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139Candidates Core3139AstraNo31
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def third_43_103 : Finset ℕ := {127,191,257,271}

theorem next_43_103 {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 80:ℕ):ℚ)/(2^80:ℕ)≤T) (hi : T<2)
    (M : Model false blocked T Pair.p43_103.state R) :
    ∃ q∈third_43_103, q∈R ∧ Model false blocked T (take Pair.p43_103.state q) (R.erase q) := by
  let st : Stock := [(3,1),(17,1),(139,2),(43,1),(103,1)]
  have run : branches blocked third_43_103 80 12 st Pair.p43_103.state = true := by decide +kernel
  exact branches_sound lo hi (by decide +kernel) (by decide +kernel) (by decide +kernel) run M
end Core3139LeafNo31
