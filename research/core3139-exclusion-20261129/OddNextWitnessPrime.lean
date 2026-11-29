import LeafOddSplit
import PackingRowDonor

/-!
A concrete list of proper divisors certifies discarded shifts in the ordered
enumeration. Zero labels mark the listed children or forbidden primes. The
test accepts every prime residual member, independently of how the divisor
witnesses were found.
-/
namespace Core3139OddNext
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap

open Core3139LowSeed Core3139LeafOdd Core3139SmallRows

abbrev F := Row.odd31.forbidden
abbrev l := numerator Row.odd31.precision
abbrev u := 2^Row.odd31.precision
abbrev Empty := Core3139LeafOdd.Excluded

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

theorem witness_split_prime (s : State) (stock : Stock) (children ws : List ℕ)
    (value : stockValue stock = s.stock) (pr : ∀ e∈stock,e.1.Prime)
    (deficit : u*s.num < l*s.den)
    (cover : witnessCover children
      ((tightRows stock (Core3139PackingRow.massFloor s) (budget stock {s with previous := Core3139PackingRow.massFloor s} l u) (fun _ => true)).map Candidate.q) ws = true)
    (next : ∀ q∈children, q.Prime → Empty (take s q)) : Empty s := by
  intro T R lo hi M
  have raised := Core3139PackingRow.raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child raised (by decide : 0<l)
    (by decide : 0<u) deficit lo stock value pr (fun _ => true) (by intros; rfl)
  have eqB : budget stock {s with previous := Core3139PackingRow.massFloor s} l u = ceiling {s with previous := Core3139PackingRow.massFloor s} l u := by
    simp only [budget,ceiling,copies_eq_factors pr,value]
  rw [←eqB] at mem
  have member : q ∈ (tightRows stock (Core3139PackingRow.massFloor s) (budget stock {s with previous := Core3139PackingRow.massFloor s} l u) (fun _ => true)).map Candidate.q := List.mem_map.mpr ⟨_,mem,rfl⟩
  exact next q (witnessCover_ok _ _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1 member cover) (M.members q hq).1 lo hi model

/-- The factor list of a child contains earlier primes and the newly selected prime. -/
theorem extend_primes (before after : Stock) {q : ℕ} (hq : q.Prime)
    (hp : ∀ e ∈ before, e.1.Prime)
    (sub : after.all (fun e => decide (e.1 = q ∨ e.1 ∈ before.map Prod.fst)) = true) :
    ∀ e ∈ after, e.1.Prime := by
  intro e he
  rcases of_decide_eq_true (List.all_eq_true.mp sub e he) with eq | old
  · exact eq ▸ hq
  · obtain ⟨v,hv,eq⟩ := List.mem_map.mp old
    exact eq ▸ hp v hv

theorem take_form (s : State) (q b d : ℕ) (form : q+1=2^b*d) (odd : ¬2 ∣ d) :
    take s q = ⟨q,s.stock/d*q,s.num*2^b,s.den/d*q,s.seen || eligible q⟩ := by
  have nz : d≠0 := fun h => odd (h ▸ dvd_zero 2)
  have exp : twoShift q = b := by
    rw [twoShift,form,Nat.factorization_mul (pow_ne_zero _ (by decide)) nz,
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd odd,Nat.add_zero]
  have prod := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  change 2^twoShift q * oddShift q = q+1 at prod
  rw [exp,form] at prod
  have oddPart := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) prod
  simp only [take,exp,oddPart]

end Core3139OddNext
