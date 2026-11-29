import SearchChecker

/-!
An executable upper bound on the inverse-abundancy loss of a residual
completion. Following @ubuwaits' interval method, finite roots are generated
from compressed stock, each path is charged using its screened coefficient,
and all roots beyond an explicit threshold are covered by an infinite-tail
bound. The capacity argument is from @jakubkrcmar's R8 reduction.
-/

namespace Core3139Suffix
open Core3139Prefix Core3139Candidates Core3139Search Core3139Branch Core3139Gap

def starts (stock : Stock) (previous far : ℕ) (F : Finset ℕ) : Finset ℕ :=
  ((tightRows stock previous far (allowed F)).map Candidate.q).toFinset

def price (depth scale q : ℕ) : ℕ :=
  roundedLoss scale (coefficientNum passesScreen depth q) (12^depth*(q+1))

def charge (stock : Stock) (previous far : ℕ) (F : Finset ℕ) (depth scale : ℕ) : ℕ :=
  (∑ q ∈ starts stock previous far F, price depth scale q) +
  roundedLoss scale (2*copies stock+4) (far+1)

private theorem price_bound (depth q : ℕ) {scale : ℕ} (hs : 0<scale) :
    coefficient passesScreen depth q / ((q:ℚ)+1) ≤ (price depth scale q:ℚ)/scale := by
  have h := round_up_sound (coefficientNum passesScreen depth q)
    (12^depth*(q+1)) scale (by positivity) hs
  change _ ≤ (price depth scale q:ℚ)/scale at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    coefficientNum_eq] at h
  exact (le_of_eq (by field_simp : coefficient passesScreen depth q / ((q:ℚ)+1) =
    12^depth * coefficient passesScreen depth q / (12^depth*((q:ℚ)+1)))).trans h

/-- Bound the loss of any model by integer charges for the screened near
roots and by one charge for the total mass of the infinite far tail. -/
theorem charge_sound {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (stock : Stock) (value : stockValue stock = s.stock) (primes : ∀ e∈stock, e.1.Prime)
    (M : Model track F T s R) (far depth scale : ℕ) (hs : 0<scale) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ (charge stock s.previous far F depth scale:ℚ)/scale := by
  classical
  let roots := R.filter fun q => ∀ r∈R, ¬r∣q+1
  let near := roots.filter fun q => q≤far
  let distant := roots.filter fun q => ¬q≤far
  let w := fun q : ℕ => coefficient passesScreen depth q / ((q:ℚ)+1)
  have hp : ∀ p∈R,p.Prime ∧ p≠2 := fun p h => ⟨(M.members p h).1,(M.members p h).2.1⟩
  have top : 1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ ∑ q ∈ roots, w q :=
    root_loss R passesScreen depth hp (unique_consumer M) (fun p h => prime_passesScreen (hp p h).1)
  have sub : near ⊆ starts stock s.previous far F := by
    intro q h
    obtain ⟨hr,hfar⟩ := Finset.mem_filter.mp h
    obtain ⟨hR,hroot⟩ := Finset.mem_filter.mp hr
    have ha : allowed F q = true := by
      simp [allowed,(M.members q hR).2.2.2.2.1,prime_passesScreen (hp q hR).1]
    obtain ⟨a,hmem,_⟩ := tightRows_root_cover _ primes (value.symm ▸ M.capacity) hp
      hR hroot (M.members q hR).2.2.2.2.2 hfar ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  have hn : ∑ q ∈ near, w q ≤ (∑ q ∈ starts stock s.previous far F, (price depth scale q : ℚ))/scale := by
    calc
      _ ≤ ∑ q ∈ near, (price depth scale q:ℚ)/scale :=
        Finset.sum_le_sum fun q _ => price_bound depth q hs
      _ ≤ ∑ q ∈ starts stock s.previous far F, (price depth scale q:ℚ)/scale :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = _ := by rw [Finset.sum_div]
  have rd : distant ⊆ R := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have hf : ∑ q ∈ distant, w q ≤ (roundedLoss scale (2*copies stock+4) (far+1):ℚ)/scale := by
    calc
      _ ≤ ∑ q ∈ distant, 2/((q:ℚ)+1) := by
        exact Finset.sum_le_sum fun q _ => div_le_div_of_nonneg_right
          (coefficient_le_two ..) (by positivity)
      _ ≤ ((2*s.stock.primeFactorsList.length+4:ℕ):ℚ)/((far+1:ℕ):ℚ) :=
        coarse_mass M.stock_pos.ne' (Nat.succ_pos _) M.capacity hp rd
          (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
          (fun q h => by have := (Finset.mem_filter.mp h).2; omega)
      _ ≤ _ := by
        rw [←value,←copies_eq_factors primes]
        exact round_up_sound (2*copies stock+4) (far+1) scale (Nat.succ_pos _) hs
  apply top.trans
  rw [←Finset.sum_filter_add_sum_filter_not roots (fun q => q≤far) w]
  simpa [near,distant,charge,Nat.cast_sum,add_div] using add_le_add hn hf

def reject (F : Finset ℕ) (l u depth : ℕ) (stock : Stock) (s : State) : Bool :=
  let far := 8*(budget stock s l u + 1)
  let scale := 2^(bitLength far+24)
  decide (charge stock s.previous far F depth scale * (l*s.den) < (l*s.den-u*s.num)*scale)

set_option maxHeartbeats 1200000 in
/-- Direct callback for the public search checker. The bound remains valid
when the interval deficit is zero, in which case the callback cannot reject. -/
theorem reject_sound {track : Bool} {F : Finset ℕ} {T : ℚ} {l u : ℕ}
    (hl : 0<l) (hu : 0<u) (lower : (l:ℚ)/u ≤ T) (depth : ℕ)
    (stock : Stock) (s : State) (R : Finset ℕ) (value : stockValue stock=s.stock)
    (primes : ∀ e∈stock, e.1.Prime) (M : Model track F T s R) :
    reject F l u depth stock s = false := by
  let far := 8*(budget stock s l u+1)
  let scale := 2^(bitLength far+24)
  have hs : 0<scale := by dsimp [scale]; positivity
  apply Bool.eq_false_iff.mpr
  intro yes
  change decide (charge stock s.previous far F depth scale * (l*s.den) < (l*s.den-u*s.num)*scale) = true at yes
  have h : charge stock s.previous far F depth scale * (l*s.den) < (l*s.den-u*s.num)*scale :=
    of_decide_eq_true yes
  have pos : 0 < l*s.den-u*s.num := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at h
  have need := required_loss M hl hu (Nat.sub_pos_iff_lt.mp pos) lower
  have bound := charge_sound stock value primes M far depth scale hs
  have opposite := (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hl M.den_pos)
    (by exact_mod_cast hs)).mp (need.trans bound)
  exact (not_le_of_gt h) (by exact_mod_cast opposite)

end Core3139Suffix
