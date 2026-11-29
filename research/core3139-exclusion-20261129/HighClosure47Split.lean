import HighClosureTerminal
namespace Core3139HighClosure.FortySeven
open Core3139Prefix Core3139HighFactors Core3139Search Core3139Candidates Core3139SmallRows
open Core3139Branch Core3139Gap

def point := take (reducedState true) 47
def inventory : Stock := [(3,2),(11,1),(13,1),(61,1),(139,2),(47,1)]
def pool := tightRows inventory point.previous (budget inventory point (numerator 170) (2^170))
  (allowed (reducedForbidden true))
def prune (c : Candidate) (depth : ℕ) :=
  check true (reducedForbidden true) (numerator 170) (2^170) (fun _ _ => false) (fun _ _ _ => false)
    depth (c.allocation.remaining++[(c.q,1)]) (nextState point c)

def partialTest : Prop := pool.all (fun c => decide (c.q=103 ∨ c.q=127) || prune c 6) = true
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem two_children : partialTest := by unfold partialTest; decide +kernel

theorem split {R : Finset ℕ} {T : ℚ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (reducedForbidden true) T point R) :
    ∃ q, (q=103 ∨ q=127) ∧ Model true (reducedForbidden true) T (take point q) (R.erase q) := by
  have val : stockValue inventory=point.stock := by decide +kernel
  have pr : ∀ e∈inventory,e.1.Prime := by decide +kernel
  obtain ⟨q,hq,a,mem,spl,div,hval,child⟩ := enumerated_child M (by decide : 0<numerator 170)
    (by decide) (by decide +kernel) lo _ val pr (allowed (reducedForbidden true))
    (fun p h => by simp [allowed,(M.members p h).2.2.2.2.1,prime_passesScreen (M.members p h).1])
  let c : Candidate := ⟨q,twoShift q,a⟩
  have hb : budget inventory point (numerator 170) (2^170) = ceiling point (numerator 170) (2^170) :=
    by simp only [budget,ceiling,copies_eq_factors pr,val]
  have hm : c∈pool := by unfold pool; rw [hb]; exact mem
  have accept := List.all_eq_true.mp two_children c hm
  rw [Bool.or_eq_true] at accept
  refine ⟨q,?_,child⟩
  rcases accept with h|h
  · exact of_decide_eq_true h
  · have eq : nextState point c = take point q := by simp only [nextState,take,c,div]
    unfold prune at h
    rw [eq] at h
    have no := check_sound (by decide : 0<numerator 170) (by decide) lo hi
      (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
      6 hval (spl.next_primes pr (M.members q hq).1) child
    exact Bool.noConfusion (no.symm.trans h)

def branch (q : ℕ) (stock : Stock) (fuel : ℕ) := check true (reducedForbidden true) (numerator 170) (2^170)
  (fun _ _ => false) (fun _ _ _ => false) fuel stock (take point q)

theorem close_branch {q fuel : ℕ} {stock : Stock} (val : stockValue stock=(take point q).stock)
    (pr : ∀ e∈stock,e.1.Prime) (run : branch q stock fuel = true)
    {R : Finset ℕ} {T : ℚ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (reducedForbidden true) T (take point q) R) : False := by
  have h := check_sound (by decide : 0<numerator 170) (by decide) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    fuel val pr M
  exact Bool.noConfusion (h.symm.trans run)
end Core3139HighClosure.FortySeven
#print axioms Core3139HighClosure.FortySeven.two_children
#print axioms Core3139HighClosure.FortySeven.split
