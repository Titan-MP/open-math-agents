import No31NextThree

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SmallRows Core3139Candidates Core3139AstraNo31
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def state43103127 := take Pair.p43_103.state 127
def fourth43103127 : Finset ℕ := {191,257,271,277}

/-- Every increasing completion of 43,103,127 has one of four fourth primes. -/
theorem four_after_43_103_127 {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 80:ℕ):ℚ)/(2^80:ℕ)≤T) (hi : T<2)
    (M : Model false blocked T state43103127 R) :
    ∃ q∈fourth43103127, q∈R ∧ Model false blocked T (take state43103127 q) (R.erase q) := by
  let st : Stock := [(3,1),(17,1),(139,2),(43,1),(103,1),(127,1)]
  have run : branches blocked fourth43103127 80 12 st state43103127 = true := by decide +kernel
  exact branches_sound lo hi (by decide +kernel) (by decide +kernel) (by decide +kernel) run M

#print axioms four_after_43_103_127
end Core3139LeafNo31
