import HighClosureFirst

namespace Core3139HighClosure.With61
open Core3139Packing Core3139HighClosure Core3139Prefix Core3139HighFactors Core3139SmallRows
local instance : DecidableEq Item := fun a b => decidable_of_iff (a.q=b.q ∧ a.divisor=b.divisor ∧ a.cost=b.cost)
  (by cases a; cases b; simp [Item.mk.injEq])

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

private def ledger : List Item := [⟨5303,663,276398097⟩,⟨6143,3,238609295⟩,⟨6221,3111,235618050⟩,⟨6343,793,231086934⟩,⟨6863,429,213580348⟩,⟨8191,1,223696214⟩,⟨8447,33,173534033⟩,⟨9151,143,200231576⟩,⟨9173,4587,159801124⟩,⟨10607,663,138199049⟩,⟨14143,221,103649287⟩,⟨14177,7089,103400727⟩,⟨16103,2013,91034247⟩,⟨17791,139,82397455⟩,⟨19031,2379,77028978⟩,⟨19447,2431,75381300⟩,⟨21683,5421,67608168⟩,⟨26111,51,56143364⟩,⟨26687,417,54931637⟩,⟨31231,61,46939534⟩,⟨33791,33,43383509⟩,⟨36607,143,40046316⟩,⟨42943,671,34137843⟩,⟨50873,25437,28816596⟩,⟨52223,51,28071682⟩,⟨53923,13481,27186699⟩,⟨56711,7089,25850182⟩,⟨71167,139,20599364⟩,⟨71807,561,20415769⟩,⟨99551,3111,14726129⟩,⟨101503,793,14442934⟩,⟨101747,25437,14408298⟩,⟨106751,417,13732910⟩,⟨116687,7293,12563550⟩,⟨128831,2013,11379281⟩,⟨131071,1,11184811⟩,⟨136883,34221,10709912⟩,⟨161771,40443,9062233⟩,⟨199103,3111,7363065⟩,⟨219647,429,6674386⟩]

private theorem checked_items : items (supply true) (cutoff true) (far true) (block17 true) 3 (2^40)
    = ledger := by decide +kernel

theorem check : test true := by
  unfold test reservedCharge
  rw [checked_items]
  decide +kernel

theorem first_prime {T : ℚ} {R : Finset ℕ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T)
    (hi : T<2) (M : Model true (reducedForbidden true) T (reducedState true) R) (h17 : 17∈R) :
    ∃ q∈options true, q∈R.erase 17 ∧ ∀ r∈R.erase 17,q≤r :=
  forced_of_test true check lo hi M h17

end Core3139HighClosure.With61
#print axioms Core3139HighClosure.With61.check
#print axioms Core3139HighClosure.With61.first_prime
