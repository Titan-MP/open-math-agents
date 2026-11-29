import No31NextSupports

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139Candidates Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139Search

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private def s := take Pair.p43_103.state 257
private def st : Stock := [(17,1),(103,1),(139,2),(257,1)]

private theorem checked : check false blocked (numerator 30) (2^30)
    (fun _ _ => false) (fun _ _ _ => false) 15 st s = true := by decide +kernel

/-- All increasing support completions of 43, 103, 257 fall outside
the original target interval. -/
theorem excludes_43_103_257 : excludes false blocked 80 (take Pair.p43_103.state 257) := by
  intro T R lo hi M
  have lower : ((numerator 30:ℕ):ℚ)/(2^30:ℕ) ≤ T := le_trans (by decide +kernel) lo
  exact exclude_checked lower hi (by decide +kernel : stockValue st=s.stock)
    (by decide +kernel) M checked

#print axioms excludes_43_103_257
end Core3139LeafNo31
