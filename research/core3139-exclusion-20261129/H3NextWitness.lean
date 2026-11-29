import LeafH3Check
import PackingRowDonor
import LeafH2Step

namespace Core3139LeafH3.NextWitness
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139Candidates Core3139Gap Core3139Branch Core3139Search Core3139PackingRow

abbrev Empty (s : State) := excludes false row.forbidden row.precision s

def marked (keep : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p::ps, d::ds =>
    (if d=0 then decide (p ∈ keep ∨ p ∈ row.forbidden) else decide (1<d ∧ d<p ∧ p%d=0)) &&
      marked keep ps ds
  | _, _ => false

private theorem marked_ok (keep ps ds : List ℕ) {p : ℕ} (pr : p.Prime) (free : p ∉ row.forbidden)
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
    (deficit : (2^row.precision)*s.num < (numerator row.precision)*s.den)
    (cert : marked qs ((tightRows stk (massFloor s)
      (budget stk {s with previous := massFloor s} (numerator row.precision) (2^row.precision))
      (fun _ => true)).map Candidate.q) ds = true)
    (next : ∀ q∈qs, Empty (take s q)) : Empty s := by
  intro T R lo hi M
  let s' := {s with previous := massFloor s}
  have M' : Model false row.forbidden T s' R := raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M' (by decide : 0 < numerator row.precision)
    (Nat.two_pow_pos _) deficit lo stk v pr (fun _ => true) (by intros; rfl)
  have eqB : budget stk s' (numerator row.precision) (2^row.precision) =
      ceiling s' (numerator row.precision) (2^row.precision) := by
    simp only [budget,ceiling,copies_eq_factors pr,show stockValue stk=s'.stock from v]
  rw [←eqB] at mem
  exact next q (marked_ok _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1
    (List.mem_map.mpr ⟨_,mem,rfl⟩) cert) lo hi model

end Core3139LeafH3.NextWitness
