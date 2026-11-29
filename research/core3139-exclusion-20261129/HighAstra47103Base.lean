import HighClosure47Tree
import HighClosure47Split
import LeafH2Step

/-! Kernel certificates for the ordered 47, 103 branch of the tracked 170-bit row.
Each checkpoint checks its finite children under the interval and stock invariants. -/
namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap
open Tree

theorem leaf {st : Stock} {s : State} {fuel : ℕ}
    (val : stockValue st=s.stock) (pr : ∀ e∈st,e.1.Prime)
    (run : check true F L U (fun _ _ => false) (fun _ _ _ => false) fuel st s = true) :
    Excluded s := by
  intro R T lo hi M
  have no := check_sound (by decide : 0<L) (by decide : 0<U) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    fuel val pr M
  exact Bool.noConfusion (no.symm.trans run)

end Core3139HighClosure.Astra47103
#print axioms Core3139HighClosure.Astra47103.leaf
