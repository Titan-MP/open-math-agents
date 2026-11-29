import SuffixBound
import MandatoryFactors

#print axioms Core3139Suffix.charge_sound
#print axioms Core3139Suffix.reject_sound

namespace Core3139SuffixReplay
open Core3139Search Core3139SmallRows Core3139SeedRows Core3139Mandatory Core3139Rows Core3139Suffix

set_option maxRecDepth 16384 in
theorem five_steps_without_seven :
  check false (insert 7 spent) (numerator 4) (2^4)
    (reject (insert 7 spent) (numerator 4) (2^4) 3) (fun _ _ _ => false)
    5 initialStock baseState = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem five_steps_unsharpened :
  check false (insert 7 spent) (numerator 4) (2^4)
    (fun _ _ => false) (fun _ _ _ => false)
    5 initialStock baseState = false := by decide +kernel

#print axioms five_steps_without_seven
#print axioms five_steps_unsharpened
end Core3139SuffixReplay
