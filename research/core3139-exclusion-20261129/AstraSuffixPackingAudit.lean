import AstraSuffixPacking
import MandatoryFactors

/-! Replay on the existing no-seven benchmark. Both root tests use the same
screen, price depth, outer cutoff, scale and search state. -/
namespace Core3139PackingReplay
open Core3139Search Core3139SmallRows Core3139SeedRows Core3139Rows Core3139Mandatory Core3139Packing

set_option Elab.async false
set_option maxRecDepth 16384

#print axioms packed_sound
#print axioms Core3139Packing.charge_sound
#print axioms Core3139Packing.reject_sound

theorem packed_root :
    reject (insert 7 spent) (numerator 4) (2^4) 2 12 3 initialStock baseState = true := by
  decide +kernel

theorem unpacked_root :
    reject (insert 7 spent) (numerator 4) (2^4) 2 12 0 initialStock baseState = false := by
  decide +kernel

theorem one_node : check false (insert 7 spent) (numerator 4) (2^4)
    (reject (insert 7 spent) (numerator 4) (2^4) 2 12 3) (fun _ _ _ => false)
    1 initialStock baseState = true := by
  simp only [check, Bool.false_and, Bool.false_eq_true, if_false]
  rw [if_neg (by decide),packed_root]
  rfl

#print axioms packed_root
#print axioms unpacked_root
#print axioms one_node
end Core3139PackingReplay
