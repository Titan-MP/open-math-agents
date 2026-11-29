import HighAstra47103Base
namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139Candidates Core3139Branch Core3139Gap Core3139Search
open Core3139HighClosure.Tree Core3139PackingRow

theorem no_three {s : State} (unseen : s.seen=false) (three : ¬3∣s.stock) : Excluded s := by
  intro R T lo hi M
  exact terminal_exhaustion M unseen three

def marked (keep : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p::ps, d::ds =>
    (if d=0 then decide (p ∈ keep ∨ p ∈ F) else decide (1<d ∧ d<p ∧ p%d=0)) &&
      marked keep ps ds
  | _, _ => false

private theorem marked_ok (keep ps ds : List ℕ) {p : ℕ} (pr : p.Prime) (free : p ∉ F)
    (mem : p∈ps) (cert : marked keep ps ds = true) : p∈keep := by
  induction ps generalizing ds with
  | nil => simp at mem
  | cons q ps ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
      rcases List.mem_cons.mp mem with rfl | hm
      · by_cases z : d=0
        · simpa [z,free] using head
        · have ⟨hd,hp,rem⟩ : 1<d ∧ d<p ∧ p%d=0 := by simpa [z] using head
          exact ((Nat.prime_def_lt'.mp pr).2 _ hd hp (Nat.dvd_of_mod_eq_zero rem)).elim
      · exact ih ds hm tail

theorem split (s : State) (stk : Stock) (qs ds : List ℕ)
    (v : stockValue stk = s.stock) (pr : ∀ e∈stk,e.1.Prime)
    (deficit : U*s.num < L*s.den)
    (cert : marked qs ((tightRows stk (massFloor s)
      (budget stk {s with previous := massFloor s} L U)
      (fun _ => true)).map Candidate.q) ds = true)
    (next : ∀ q∈qs, q.Prime → Excluded (take s q)) : Excluded s := by
  intro R T lo hi M
  let s' := {s with previous := massFloor s}
  have M' : Model true F T s' R := raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M' (by decide : 0 < L)
    (by decide : 0<U) deficit lo stk v pr (fun _ => true) (by intros; rfl)
  have eqB : budget stk s' L U =
      ceiling s' L U := by
    simp only [budget,ceiling,copies_eq_factors pr,show stockValue stk=s'.stock from v]
  rw [←eqB] at mem
  exact next q (marked_ok _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1
    (List.mem_map.mpr ⟨_,mem,rfl⟩) cert) (M.members q hq).1 lo hi model


end Core3139HighClosure.Astra47103
#print axioms Core3139HighClosure.Astra47103.split
