import StockInvariant

/-!
Correctness of one bounded branch of the fixed-core interval search.
This joins the earlier prefix invariants, forest loss estimate and exact
finite enumerator. The unique-consumer argument is adapted from
@jakubkrcmar's R8 reduction, and the integer cutoff and increasing-prime
search are from @ubuwaits' interval verifier.
-/
namespace Core3139Branch
open Core3139Prefix Core3139Gap Core3139Candidates

/-- Any residual prime supplies at most one shift in the residual support. -/
theorem unique_consumer {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) :
    ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (M.members r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (M.members r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : oddShift p * oddShift q ∣ ∏ v ∈ R, oddShift v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => oddShift x) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ s.stock*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans M.capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (M.members r hR).2.2.2.1 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv)
      ((Nat.prime_dvd_prime_iff_eq hprime (M.members v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm

/-- The integer relative gap is a lower bound for the required inverse-product loss. -/
theorem required_loss {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {l u : ℕ} (hl : 0 < l) (hu : 0 < u)
    (deficit : u*s.num < l*s.den) (lower : (l:ℚ)/u ≤ T) :
    ((l*s.den-u*s.num : ℕ):ℚ)/(l*s.den : ℕ) ≤ 1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) := by
  let S := ∏ p ∈ R, ((p:ℚ)/(p+1))
  let G := ∏ p ∈ R, (1+1/(p:ℚ))
  have inv : G*S = 1 := by
    dsimp only [G,S]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have h : (0:ℚ) < p := by exact_mod_cast (M.members p hp).1.pos
    field_simp
  have need : (l:ℚ)/u ≤ ((s.num:ℚ)/s.den)*G := lower.trans_eq M.mass.symm
  have hs : 0 ≤ S := Finset.prod_nonneg fun _ _ => by positivity
  have h : ((l:ℚ)/u)*S ≤ (s.num:ℚ)/s.den := by
    calc
      _ ≤ (((s.num:ℚ)/s.den)*G)*S := mul_le_mul_of_nonneg_right need hs
      _ = _ := by rw [mul_assoc,inv,mul_one]
  have den : (0:ℚ)<s.den := by exact_mod_cast M.den_pos
  have L : (0:ℚ)<l := by exact_mod_cast hl
  have U : (0:ℚ)<u := by exact_mod_cast hu
  have hx : (l:ℚ)*S*s.den ≤ (s.num:ℚ)*u := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ U den] at h
    exact h
  change _ ≤ 1-S
  push_cast [Nat.cast_sub deficit.le]
  apply (div_le_iff₀ (mul_pos L den)).mpr
  nlinarith only [hx]

/-- The search ceiling computed using the exact integer relative gap. -/
def ceiling (s : State) (l u : ℕ) : ℕ :=
  max s.previous ((2*s.stock.primeFactorsList.length+4)*(l*s.den)/(l*s.den-u*s.num)+1)

/-- Every genuine deficient completion has a prime at or below the computed ceiling. -/
theorem exists_bounded_prime {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {l u : ℕ} (hl : 0 < l) (hu : 0 < u)
    (deficit : u*s.num < l*s.den) (lower : (l:ℚ)/u ≤ T) :
    ∃ q ∈ R, q ≤ ceiling s l u := by
  classical
  let roots := R.filter (fun q => ∀ r ∈ R, ¬r ∣ q+1)
  have hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p h => ⟨(M.members p h).1,(M.members p h).2.1⟩
  have need := required_loss M hl hu deficit lower
  have mass := root_loss R (fun _ => true) 0 hp (unique_consumer M) (fun _ _ => rfl)
  have hb : ∑ q ∈ roots, coefficient (fun _ => true) 0 q / ((q:ℚ)+1) ≤
      ∑ q ∈ roots, 2/((q:ℚ)+1) := by
    apply Finset.sum_le_sum
    intro q _
    exact div_le_div_of_nonneg_right (coefficient_le_two _ _ _) (by positivity)
  have rootSubset : roots ⊆ R := Finset.filter_subset _ _
  obtain ⟨q,hq,hle⟩ := exists_root_below_cutoff (previous := s.previous) M.stock_pos.ne'
    (Nat.sub_pos_of_lt deficit) (Nat.mul_pos hl M.den_pos) M.capacity hp rootSubset
    (fun q h => (Finset.mem_filter.mp h).2) ((need.trans mass).trans hb)
  exact ⟨q,rootSubset hq,hle⟩

/-- Every actual completion appears among the enumerated children, with the true
prime, updated rational state, and exact factored remaining stock. -/
theorem enumerated_child {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {l u : ℕ} (hl : 0 < l) (hu : 0 < u)
    (deficit : u*s.num < l*s.den) (lower : (l:ℚ)/u ≤ T)
    (stock : Stock) (value : stockValue stock = s.stock)
    (primes : ∀ e ∈ stock, e.1.Prime)
    (allowed : ℕ → Bool) (accept : ∀ q ∈ R, allowed q = true) :
    ∃ q ∈ R, ∃ a : Allocation,
      ⟨q,(q+1).factorization 2,a⟩ ∈ tightRows stock s.previous (ceiling s l u) allowed ∧
      Splits stock a ∧ a.divisor=oddShift q ∧
      stockValue (a.remaining ++ [(q,1)]) = (take s q).stock ∧
      Model track F T (take s q) (R.erase q) := by
  obtain ⟨p,hp,hle⟩ := exists_bounded_prime M hl hu deficit lower
  have ne : R.Nonempty := ⟨p,hp⟩
  let q := R.min' ne
  have hq : q ∈ R := Finset.min'_mem _ _
  have hmin : ∀ r ∈ R, q ≤ r := fun r h => Finset.min'_le _ r h
  have hpr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 := fun r h => ⟨(M.members r h).1,(M.members r h).2.1⟩
  obtain ⟨a,ha,hd,hs,_,hv⟩ := tightRows_root_cover allowed primes (value.symm ▸ M.capacity)
    hpr hq (first_root hpr hq hmin) (M.members q hq).2.2.2.2.2 (le_trans (hmin p hp) hle) (accept q hq)
  refine ⟨q,hq,a,ha,hs,hd,?_,(present_child M hq hmin).2.2.2⟩
  have pos : 0 < oddShift q := Nat.ordCompl_pos 2 (by omega)
  change oddShift q * stockValue a.remaining = stockValue stock at hv
  have quo : s.stock / oddShift q = stockValue a.remaining := by
    rw [← value,← hv,Nat.mul_div_cancel_left _ pos]
  simp only [stockValue_append_one,take,quo]

end Core3139Branch
