import PrefixBranch

/-!
A fuel-bounded interval search using the exact divisor list, integer cutoff
and child stock from the earlier fixed-core formalization. Its structure
follows @ubuwaits' increasing-prime search. A caller can provide additional
certified rejections, including a bound on the loss of all possible suffixes.
The computation returns false whenever it exhausts the supplied depth.
-/
namespace Core3139Search
open Core3139Candidates Core3139Gap Core3139Prefix Core3139Branch

def nextState (s : State) (c : Candidate) : State :=
  ⟨c.q,s.stock/c.allocation.divisor*c.q,s.num*2^c.b,
    s.den/c.allocation.divisor*c.q,s.seen || eligible c.q⟩

def allowed (F : Finset ℕ) (q : ℕ) : Bool := decide (q∉F) && passesScreen q

/-- This computation uses the supplied stock multiplicities and avoids
factoring the scalar stock value at each visit. -/
def budget (stock : Stock) (s : State) (l u : ℕ) : ℕ :=
  max s.previous ((2*copies stock+4)*(l*s.den)/(l*s.den-u*s.num)+1)

/-- The node and edge tests can be independently proved loss-ledger tests.
A successful check covers every retained candidate. -/
def check (track : Bool) (F : Finset ℕ) (l u : ℕ)
    (node : Stock → State → Bool) (edge : Stock → State → Candidate → Bool) :
    ℕ → Stock → State → Bool
  | 0, _, _ => false
  | k+1, stock, s =>
    if track && !s.seen && decide (¬3 ∣ s.stock) then true
    else if 2*s.den ≤ s.num then true
    else if node stock s then true
    else if u*s.num < l*s.den then
      (tightRows stock s.previous (budget stock s l u) (allowed F)).all fun c =>
        edge stock s c || check track F l u node edge k
          (c.allocation.remaining ++ [(c.q,1)]) (nextState s c)
    else false

/-- Soundness for the entire finite recursion. The callback hypotheses
state precisely what a concrete suffix-ledger implementation must prove. -/
theorem check_sound {track : Bool} {F : Finset ℕ} {l u : ℕ} {T : ℚ}
    (hl : 0 < l) (hu : 0 < u) (low : (l:ℚ)/u ≤ T) (upper : T<2)
    (node : Stock → State → Bool) (edge : Stock → State → Candidate → Bool)
    (node_ok : ∀ stock s R, stockValue stock = s.stock → (∀ e ∈ stock,e.1.Prime) →
      Model track F T s R → node stock s = false)
    (edge_ok : ∀ stock s c R, stockValue stock = s.stock → (∀ e ∈ stock,e.1.Prime) →
      Model track F T (nextState s c) R → edge stock s c = false)
    (k : ℕ) {stock : Stock} {s : State} {R : Finset ℕ}
    (value : stockValue stock=s.stock) (primes : ∀ e ∈ stock,e.1.Prime)
    (M : Model track F T s R) :
    check track F l u node edge k stock s = false := by
  induction k generalizing stock s R with
  | zero => rfl
  | succ k ih =>
    rw [check]
    split
    · rename_i ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht
      obtain ⟨⟨tr,hn⟩,h3⟩ := ht
      subst track
      exact (terminal_exhaustion M hn h3).elim
    · split
      · rename_i high
        have over : (2:ℚ) ≤ (s.num:ℚ)/s.den := by
          apply (le_div_iff₀ (by exact_mod_cast M.den_pos)).mpr
          exact_mod_cast high
        exact (reject_upper M upper over).elim
      · rw [node_ok stock s R value primes M]
        simp only [Bool.false_eq_true,if_false]
        split
        · rename_i deficit
          obtain ⟨q,hq,a,mem,split,div,stock',child⟩ := enumerated_child M hl hu deficit low
            stock value primes (allowed F) (fun q h => by
              simp [allowed, (M.members q h).2.2.2.2.1, prime_passesScreen (M.members q h).1])
          let c : Candidate := ⟨q,twoShift q,a⟩
          have eqB : budget stock s l u = ceiling s l u := by
            simp only [budget,ceiling,copies_eq_factors primes,value]
          have eqS : nextState s c = take s q := by
            simp only [nextState,take,c,div]
          have member : c ∈ tightRows stock s.previous (budget stock s l u) (allowed F) := eqB ▸ mem
          apply Bool.eq_false_iff.mpr
          intro allTrue
          have hc := List.all_eq_true.mp allTrue c member
          change (edge stock s c || check track F l u node edge k
            (a.remaining ++ [(q,1)]) (nextState s c)) = true at hc
          have child' : Model track F T (nextState s c) (R.erase q) := eqS.symm ▸ child
          have recur := ih (eqS.symm ▸ stock') (split.next_primes primes (M.members q hq).1) child'
          simp [edge_ok stock s c _ value primes child',recur] at hc
        · rfl

end Core3139Search
