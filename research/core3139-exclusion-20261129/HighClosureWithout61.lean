import HighClosureFirst

namespace Core3139HighClosure.Without61
open Core3139Packing Core3139HighClosure Core3139Prefix Core3139HighFactors Core3139SmallRows
local instance : DecidableEq Item := fun a b => decidable_of_iff (a.q=b.q ∧ a.divisor=b.divisor ∧ a.cost=b.cost)
  (by cases a; cases b; simp [Item.mk.injEq])

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

private def ledger : List Item := [⟨131,33,11106178059⟩,⟨191,3,7635497416⟩,⟨263,33,5553089030⟩,⟨271,17,6737203602⟩,⟨277,139,5273437064⟩,⟨311,39,4698767641⟩,⟨373,187,3919827551⟩,⟨383,3,4294967296⟩,⟨571,143,2562964168⟩,⟨743,93,1970450946⟩,⟨857,429,1708642779⟩,⟨883,221,1658388579⟩,⟨991,31,1477838210⟩,⟨1087,17,1347440721⟩,⟨1487,93,985225473⟩,⟨1663,13,881018933⟩,⟨1667,417,878906178⟩,⟨2111,33,694136129⟩,⟨2243,561,653304592⟩,⟨2287,143,640741042⟩,⟨2417,1209,606292599⟩,⟨3613,1807,405649005⟩,⟨3967,31,461824441⟩,⟨4091,1023,358263809⟩,⟨4447,139,411987271⟩,⟨4861,2431,414597145⟩,⟨5303,663,276398097⟩,⟨6143,3,238609295⟩,⟨6323,1581,231817759⟩,⟨6863,429,213580348⟩,⟨8191,1,223696214⟩,⟨8431,527,173863319⟩,⟨8447,33,173534033⟩,⟨9151,143,200231576⟩,⟨9173,4587,159801124⟩,⟨10607,663,138199049⟩,⟨11593,5797,126446051⟩,⟨11903,93,123153185⟩,⟨12647,1581,123153185⟩,⟨14143,221,103649287⟩,⟨14177,7089,103400727⟩,⟨17791,139,82397455⟩,⟨19447,2431,75381300⟩,⟨21683,5421,67608168⟩,⟨26111,51,56143364⟩,⟨26597,13299,55117509⟩,⟨26687,417,54931637⟩]

private theorem checked_items : items (supply false) (cutoff false) (far false) (block17 false) 3 (2^40)
    = ledger := by decide +kernel

theorem check : test false := by
  unfold test reservedCharge
  rw [checked_items]
  decide +kernel

theorem first_prime {T : ℚ} {R : Finset ℕ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T)
    (hi : T<2) (M : Model true (reducedForbidden false) T (reducedState false) R) (h17 : 17∈R) :
    ∃ q∈options false, q∈R.erase 17 ∧ ∀ r∈R.erase 17,q≤r :=
  forced_of_test false check lo hi M h17

end Core3139HighClosure.Without61
#print axioms Core3139HighClosure.Without61.check
#print axioms Core3139HighClosure.Without61.first_prime
