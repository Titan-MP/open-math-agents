import AstraLowHeightTwo
import AstraLowReverse

/-!
Split certificates for the height-two interval of @Titan-MP. The certified
least-prime enumerator is from @ubuwaits' interval argument and @jakubkrcmar's
R8 capacity condition. Each node can be checked independently in the kernel.
-/
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap
open Core3139SmallRows Core3139LowFrontier Core3139LowSeed Core3139ExponentCover

abbrev F := Row.height2.forbidden
abbrev l := numerator Row.height2.precision
abbrev u := 2^Row.height2.precision
abbrev Empty (s : State) := excludes false F Row.height2.precision s

theorem coarse_leaf (s : State) (stock : Stock) (fuel : ℕ)
    (value : stockValue stock = s.stock) (pr : ∀ e∈stock,e.1.Prime)
    (run : coarse F l u fuel stock s = true) : Empty s := by
  intro T R lo hi M
  have no := check_sound (by decide : 0<l) (by decide : 0<u) lo hi
    (fun _ _ => false) (fun _ _ _ => false)
    (by intros; rfl) (by intros; rfl) fuel value pr M
  exact Bool.noConfusion (no.symm.trans run)

theorem split_leaf (s : State) (stock : Stock) (children : List ℕ)
    (value : stockValue stock = s.stock) (pr : ∀ e∈stock,e.1.Prime)
    (deficit : u*s.num < l*s.den)
    (cover : (tightRows stock s.previous (budget stock s l u) (allowed F)).all
      (fun c => decide (c.q∈children)) = true)
    (next : ∀ q∈children, Empty (take s q)) : Empty s := by
  intro T R lo hi M
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M (by decide : 0<l)
    (by decide : 0<u) deficit lo stock value pr (allowed F) (fun q h => by
      simp [allowed,(M.members q h).2.2.2.2.1,prime_passesScreen (M.members q h).1])
  have eqB : budget stock s l u = ceiling s l u := by
    simp only [budget,ceiling,copies_eq_factors pr,value]
  rw [←eqB] at mem
  exact next q (of_decide_eq_true (List.all_eq_true.mp cover _ mem)) lo hi model

end Core3139HeightTwoLeaves
