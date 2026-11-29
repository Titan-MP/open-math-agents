import AstraNo31Condition

/-!
A partial interval certificate returns only the candidate primes whose
subtrees still need proofs. For a genuine model the returned prime is the
least remaining prime. The verification uses the original R8 cutoff and
the earlier checkpoint's sound increasing-prime enumerator.
-/
namespace Core3139AstraNo31
open Core3139Gap Core3139Prefix Core3139Candidates Core3139Search Core3139SmallRows Core3139Branch

def branches (F keep : Finset ℕ) (p k : ℕ) (st : Stock) (s : State) : Bool :=
  let l := numerator p
  let u := 2^p
  (tightRows st s.previous (budget st s l u) (allowed F)).all fun c =>
    decide (c.q∈keep) || check false F l u (fun _ _ => false) (fun _ _ _ => false) k
      (c.allocation.remaining ++ [(c.q,1)]) (nextState s c)

theorem branches_sound {F keep R : Finset ℕ} {T : ℚ} {s : State} {st : Stock}
    {p k : ℕ} (lo : ((numerator p : ℕ):ℚ)/(2^p:ℕ) ≤ T) (hi : T<2)
    (deficit : 2^p*s.num < numerator p*s.den)
    (value : stockValue st=s.stock) (primes : ∀ e∈st,e.1.Prime)
    (run : branches F keep p k st s = true) (M : Model false F T s R) :
    ∃ q∈keep, q∈R ∧ Model false F T (take s q) (R.erase q) := by
  have hl : 0<numerator p := by
    have := Nat.two_pow_pos p
    unfold numerator
    omega
  obtain ⟨q,hq,a,mem,sp,div,hval,child⟩ := enumerated_child M hl (Nat.two_pow_pos p)
    deficit lo st value primes (allowed F) (fun q h => by
      simp [allowed,(M.members q h).2.2.2.2.1,prime_passesScreen (M.members q h).1])
  let c : Candidate := ⟨q,twoShift q,a⟩
  have hb : budget st s (numerator p) (2^p) = ceiling s (numerator p) (2^p) := by
    simp only [budget,ceiling,copies_eq_factors primes,value]
  have hc : c∈tightRows st s.previous (budget st s (numerator p) (2^p)) (allowed F) := hb ▸ mem
  have ret := List.all_eq_true.mp run c hc
  change (decide (q∈keep) || check false F (numerator p) (2^p) (fun _ _ => false) (fun _ _ _ => false)
      k (a.remaining ++ [(q,1)]) (nextState s c)) = true at ret
  have eqs : nextState s c = take s q := by simp only [nextState,c,take,div]
  rw [eqs,Bool.or_eq_true] at ret
  refine ⟨q,?_,hq,child⟩
  rcases ret with h | h
  · exact of_decide_eq_true h
  · exact (exclude_checked lo hi hval (sp.next_primes primes (M.members q hq).1) child h).elim

def step43 : State := ⟨43,550822389,1073741824,550822389,false⟩
def step47 : State := ⟨47,2207559497,4294967296,2207559497,false⟩
def supplies43 : Stock := [(3,1),(13,1),(17,1),(43,1),(139,2)]
def supplies47 : Stock := [(11,1),(13,1),(17,1),(47,1),(139,2)]

end Core3139AstraNo31
