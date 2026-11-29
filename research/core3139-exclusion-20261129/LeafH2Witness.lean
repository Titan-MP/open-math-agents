import LeafH2Core

/-!
A concrete list of proper divisors certifies discarded shifts in the ordered
enumeration. Zero labels mark the listed children or forbidden primes. The
test accepts every prime residual member, independently of how the divisor
witnesses were found.
-/
namespace Core3139HeightTwoLeaves
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap

def witnessCover (children : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | q::qs, w::ws =>
    (if w=0 then decide (q∈children ∨ q∈F) else decide (1<w ∧ w<q ∧ q%w=0)) &&
      witnessCover children qs ws
  | _, _ => false

private theorem witnessCover_ok (children qs ws : List ℕ) (p : ℕ) (hp : p.Prime) (hf : p ∉ F)
    (mem : p∈qs) (check : witnessCover children qs ws = true) : p∈children := by
  induction qs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
      rcases List.mem_cons.mp mem with rfl | h
      · by_cases z : w=0
        · simpa [z,hf] using head
        · have ⟨hw,hq,rem⟩ : 1<w ∧ w<p ∧ p%w=0 := by simpa [z] using head
          exact ((Nat.prime_def_lt'.mp hp).2 _ hw hq (Nat.dvd_of_mod_eq_zero rem)).elim
      · exact ih ws h tail

theorem witness_split (s : State) (stock : Stock) (children ws : List ℕ)
    (value : stockValue stock = s.stock) (pr : ∀ e∈stock,e.1.Prime)
    (deficit : u*s.num < l*s.den)
    (cover : witnessCover children
      ((tightRows stock s.previous (budget stock s l u) (fun _ => true)).map Candidate.q) ws = true)
    (next : ∀ q∈children, Empty (take s q)) : Empty s := by
  intro T R lo hi M
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M (by decide : 0<l)
    (by decide : 0<u) deficit lo stock value pr (fun _ => true) (by intros; rfl)
  have eqB : budget stock s l u = ceiling s l u := by
    simp only [budget,ceiling,copies_eq_factors pr,value]
  rw [←eqB] at mem
  have member : q ∈ (tightRows stock s.previous (budget stock s l u) (fun _ => true)).map Candidate.q := List.mem_map.mpr ⟨_,mem,rfl⟩
  exact next q (witnessCover_ok _ _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1 member cover) lo hi model

theorem above (s : State) (h : 2*s.den ≤ s.num) : Empty s := by
  intro T R lo hi M
  exact reject_upper M hi ((le_div_iff₀ (by exact_mod_cast M.den_pos)).mpr (by exact_mod_cast h))
end Core3139HeightTwoLeaves
