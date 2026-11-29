import HighClosureTerminal

namespace Core3139HighClosure.Tree
open Core3139Prefix Core3139HighFactors Core3139Search Core3139Candidates Core3139SmallRows
open Core3139Branch Core3139Gap
abbrev F := reducedForbidden true
abbrev L := numerator 170
abbrev U := (2:ℕ)^170
def Excluded (s : State) : Prop := ∀ {R : Finset ℕ} {T : ℚ}, (L:ℚ)/U≤T →
  T<2 → Model true F T s R → False

def test (st : Stock) (s : State) (keep : List ℕ) (fuel : ℕ) : Bool :=
  (tightRows st s.previous (budget st s L U) (allowed F)).all fun c =>
    decide (c.q∈keep) || check true F L U (fun _ _ => false) (fun _ _ _ => false)
      fuel (c.allocation.remaining++[(c.q,1)]) (nextState s c)

theorem node {st : Stock} {s : State} {keep : List ℕ} {fuel : ℕ}
    (val : stockValue st=s.stock) (pr : ∀ e∈st,e.1.Prime) (deficit : U*s.num<L*s.den)
    (run : test st s keep fuel=true) (rest : ∀ q∈keep, Excluded (take s q)) : Excluded s := by
  intro R T lo hi M
  obtain ⟨q,hq,a,mem,spl,div,hval,child⟩ := enumerated_child M (by decide : 0<L)
    (by decide) deficit lo _ val pr (allowed F)
    (fun p h => by simp [allowed,(M.members p h).2.2.2.2.1,prime_passesScreen (M.members p h).1])
  let c : Candidate := ⟨q,twoShift q,a⟩
  have hb : budget st s L U = ceiling s L U := by simp only [budget,ceiling,copies_eq_factors pr,val]
  have hm : c∈tightRows st s.previous (budget st s L U) (allowed F) := by rw [hb]; exact mem
  have accept := List.all_eq_true.mp run c hm
  rw [Bool.or_eq_true] at accept
  rcases accept with aok|aok
  · exact rest q (of_decide_eq_true aok) lo hi child
  · have eq : nextState s c = take s q := by simp only [nextState,take,c,div]
    rw [eq] at aok
    have no := check_sound (by decide : 0<L) (by decide) lo hi
      (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
      fuel hval (spl.next_primes pr (M.members q hq).1) child
    exact Bool.noConfusion (no.symm.trans aok)

end Core3139HighClosure.Tree
#print axioms Core3139HighClosure.Tree.node
