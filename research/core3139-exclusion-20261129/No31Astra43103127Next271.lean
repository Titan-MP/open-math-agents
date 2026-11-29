import No31Astra43103127
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SmallRows Core3139Candidates Core3139AstraNo31
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

def fifth43103127_271 : Finset ℕ := {277,383,541}
theorem next_43_103_127_271 {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 80:ℕ):ℚ)/(2^80:ℕ)≤T) (hi : T<2)
    (M : Model false blocked T (take state43103127 271) R) :
    ∃ x∈fifth43103127_271, x∈R ∧ Model false blocked T (take (take state43103127 271) x) (R.erase x) := by
  let st : Stock := [(3,1),(139,2),(43,1),(103,1),(127,1),(271,1)]
  have run : branches blocked fifth43103127_271 80 12 st (take state43103127 271) = true := by
    decide +kernel
  exact branches_sound lo hi (by decide +kernel) (by decide +kernel) (by decide +kernel) run M

#print axioms next_43_103_127_271
end Core3139LeafNo31
