import No31NextSupports
import AstraSuffixPacking

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139Candidates Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def stock_43_67_277 : Stock := [(3,1),(13,1),(43,1),(67,1),(139,1),(277,1)]
def state_43_67_277 := take Pair.p43_67.state 277

private theorem packed_277 : Core3139Packing.reject blocked (numerator 18) (2^18)
    2 12 6 stock_43_67_277 state_43_67_277 = true := by decide +kernel

/-- The interval after 43, 67 and 277 excludes all residual supports,
without any restrictions on the seed or the mandatory 139 donors. -/
theorem excludes_43_67_277 : excludes false blocked 80 state_43_67_277 := by
  intro T R lo _ M
  have lower : ((numerator 18:ℕ):ℚ)/(2^18:ℕ) ≤ T := le_trans (by decide +kernel) lo
  have no := Core3139Packing.reject_sound (by decide : 0<numerator 18)
    (by decide : 0<2^18) lower 2 12 6 stock_43_67_277 state_43_67_277 R
    (by decide +kernel) (by decide +kernel) M
  exact Bool.noConfusion (no.symm.trans packed_277)

#print axioms excludes_43_67_277
end Core3139LeafNo31
