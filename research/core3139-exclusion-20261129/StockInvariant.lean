import Enumerator

/-!
The interval verifier of @ubuwaits counts copies by summing compressed stock
exponents and appends one copy of each chosen prime. These lemmas relate both
operations to the verified stock splits and numerical state of the fixed-core
search. The stock representation and its split relation are from
FormalBridgesAppendix.
-/

namespace Core3139Candidates

/-- Number of available prime copies in the compressed list. -/
def copies : Stock → ℕ
  | [] => 0
  | (_,e) :: s => e + copies s

private theorem stock_pos_and_count (s : Stock) (prime : ∀ v ∈ s, v.1.Prime) :
    0 < stockValue s ∧ copies s = (stockValue s).primeFactorsList.length := by
  induction s with
  | nil => simp [stockValue, copies]
  | cons v s ih =>
    rcases v with ⟨p,e⟩
    have hp : p.Prime := prime _ (List.mem_cons_self ..)
    obtain ⟨hs, he⟩ := ih (fun v hv => prime _ (List.mem_cons_of_mem _ hv))
    have hn : 0 < p^e := pow_pos hp.pos _
    refine ⟨Nat.mul_pos hn hs, ?_⟩
    change e + copies s = (p^e * stockValue s).primeFactorsList.length
    rw [(Nat.perm_primeFactorsList_mul hn.ne' hs.ne').length_eq,
      List.length_append, hp.primeFactorsList_pow, List.length_replicate, he]

/-- The cutoff uses the sum of exponents even when stock entries repeat. -/
theorem copies_eq_factors {s : Stock} (prime : ∀ v ∈ s, v.1.Prime) :
    copies s = (stockValue s).primeFactorsList.length :=
  (stock_pos_and_count s prime).2

/-- Every base in an unused part of a verified allocation came from the
original stock, so primality persists when exponents decrease. -/
theorem Splits.remaining_primes {s : Stock} {a : Allocation} (split : Splits s a)
    (prime : ∀ v ∈ s, v.1.Prime) : ∀ v ∈ a.remaining, v.1.Prime := by
  induction split with
  | nil => simp
  | @cons p e j s a hj tail ih =>
    intro v hv
    change v ∈ (if e-j = 0 then a.remaining else (p,e-j)::a.remaining) at hv
    have ht := ih (fun u hu => prime u (List.mem_cons_of_mem _ hu))
    split at hv
    · exact ht v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact prime (p,e) (List.mem_cons_self ..)
      · exact ht v hv

/-- Primality of the next compressed stock after selecting an actual prime. -/
theorem Splits.next_primes {s : Stock} {a : Allocation} (split : Splits s a)
    (prime : ∀ v ∈ s, v.1.Prime) {q : ℕ} (hq : q.Prime) :
    ∀ v ∈ a.remaining ++ [(q,1)], v.1.Prime := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact split.remaining_primes prime v hv
  · obtain rfl := List.mem_singleton.mp hv
    exact hq

private theorem stockValue_append (s t : Stock) :
    stockValue (s ++ t) = stockValue s * stockValue t := by
  induction s with
  | nil => simp [stockValue]
  | cons v s ih =>
    rcases v with ⟨p,e⟩
    simp [stockValue, ih, Nat.mul_assoc]

theorem stockValue_append_one (s : Stock) (q : ℕ) :
    stockValue (s ++ [(q,1)]) = stockValue s * q := by
  simp [stockValue_append, stockValue]

/-- The concrete next stock realizes the numerical division and multiplication
used by the state transition. -/
theorem Splits.next_value {s : Stock} {a : Allocation} (split : Splits s a)
    {q : ℕ} (hpos : 0 < a.divisor) :
    stockValue (a.remaining ++ [(q,1)]) = stockValue s / a.divisor * q := by
  rw [stockValue_append_one, ← split.values.2, Nat.mul_div_cancel_left _ hpos]

end Core3139Candidates
