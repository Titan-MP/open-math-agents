import HighClosureRows
import AstraLowReverse

/-! A bounded ordered-prefix cover for the two tracked 170-bit rows.
Every recursive step preserves the terminal condition and raises the lower
prime bound using the strict upper endpoint of the interval. -/
namespace Core3139HighClosure.Next
open Core3139Prefix Core3139Candidates Core3139Search Core3139Gap Core3139Branch
open Core3139PackingRow Core3139LowFrontier Core3139SmallRows

abbrev L := numerator 170
abbrev U := (2:ℕ)^170

def sieve (p : ℕ) : Bool :=
  let g := Nat.gcd p 2305567963945518424753102147331756070
  decide (g=1 ∨ g=p)

private theorem sieve_ok {p : ℕ} (pr : p.Prime) : sieve p = true :=
  decide_eq_true ((Nat.dvd_prime pr).mp (Nat.gcd_dvd_left ..))

def cover (F : Finset ℕ) : ℕ → List (List ℕ) → Stock → State → Bool
  | 0, ps, _, _ => decide ([]∈ps)
  | k+1, ps, st, s =>
    if []∈ps then true
    else if !s.seen && decide (¬3∣s.stock) then true
    else if 2*s.den≤s.num then true
    else if U*s.num<L*s.den then
      let z := {s with previous := massFloor s}
      (tightRows st z.previous (budget st z L U) (fun q => decide (q∉F) && sieve q)).all
        fun c => cover F k (tails c.q ps) (c.allocation.remaining++[(c.q,1)]) (nextState s c)
    else false

private theorem tails_cons {q : ℕ} {t : List ℕ} {ps : List (List ℕ)}
    (h : t ∈ tails q ps) : q::t∈ps := by
  obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp h
  cases v with
  | nil => contradiction
  | cons p u =>
    change (if p=q then some u else none) = some t at he
    split at he
    · rename_i hh
      cases hh; cases he; exact hv
    · contradiction

theorem cover_sound {F R : Finset ℕ} {T : ℚ} (lo : (L:ℚ)/U≤T) (hi : T<2)
    (k : ℕ) {ps : List (List ℕ)} {st : Stock} {s : State}
    (v : stockValue st=s.stock) (pr : ∀ e∈st,e.1.Prime)
    (M : Model true F T s R) (cert : cover F k ps st s = true) : ∃ p∈ps, Prefix R p := by
  induction k generalizing ps st s R with
  | zero => exact ⟨[],of_decide_eq_true cert,True.intro⟩
  | succ k ih =>
    rw [cover] at cert
    split at cert
    · exact ⟨[],by assumption,True.intro⟩
    split at cert
    · rename_i h
      obtain ⟨un,three⟩ := Bool.and_eq_true_iff.mp h
      exact (terminal_exhaustion M (by simpa using un) (of_decide_eq_true three)).elim
    split at cert
    · rename_i over
      apply (reject_upper M hi _).elim
      apply (le_div_iff₀ (by exact_mod_cast M.den_pos)).mpr
      exact_mod_cast over
    split at cert <;> try contradiction
    rename_i deficit
    let z := {s with previous := massFloor s}
    let f := fun q => decide (q∉F) && sieve q
    have N : Model true F T z R := raised_model M hi
    obtain ⟨q,hq,a,mem,spl,div,val,child⟩ := enumerated_child N (by decide : 0<L)
      (by decide : 0<U) deficit lo st v pr f (fun q h => by
        simp [f,(M.members q h).2.2.2.2.1,sieve_ok (M.members q h).1])
    let c : Candidate := ⟨q,twoShift q,a⟩
    have hb : budget st z L U = ceiling z L U := by
      simp only [budget,ceiling,copies_eq_factors pr,show stockValue st=z.stock from v]
    have hm : c∈tightRows st z.previous (budget st z L U) f := hb ▸ mem
    have ok := List.all_eq_true.mp cert c hm
    have eq : nextState s c = take z q := by simp only [nextState,take,c,div,z]
    obtain ⟨u,hu,hp⟩ := ih (eq.symm ▸ val) (spl.next_primes pr (M.members q hq).1)
      (eq.symm ▸ child) ok
    refine ⟨q::u,tails_cons hu,hq,?_,hp⟩
    intro r hr
    by_cases h : r=q
    · omega
    · exact (child.members r (Finset.mem_erase.mpr ⟨h,hr⟩)).2.2.2.2.2.le

end Core3139HighClosure.Next
#print axioms Core3139HighClosure.Next.cover_sound
