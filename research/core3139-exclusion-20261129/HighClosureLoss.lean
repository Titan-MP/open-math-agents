import HighClosureTerminal

namespace Core3139HighClosure
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap
open Core3139Packing Core3139HighFactors Core3139Suffix Core3139SmallRows

def reservedCharge (stock : Stock) (s : State) (F : Finset ℕ)
    (previous far depth scale fuel : ℕ) :=
  packed (items stock previous far F depth scale) (s.stock / 3) fuel +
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

theorem reserved_loss (b : Bool) {R : Finset ℕ} {T : ℚ}
    (N : Model true (block17 b) T (post17 b) R)
    (stock : Stock) (value : stockValue stock = (post17 b).stock)
    (primes : ∀ e∈stock,e.1.Prime)
    (previous far depth scale fuel : ℕ) (hs : 0<scale)
    (floor : ∀ q∈R, previous<q)
    (reserve : ∀ {A : Finset ℕ}, A⊆R → (∀ q∈A,q≤far) →
      (∀ q∈A,∀ r∈R,¬r∣q+1) → (∏ q∈A,oddShift q)∣(post17 b).stock/3) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤
      (reservedCharge stock (post17 b) (block17 b) previous far depth scale fuel:ℚ)/scale := by
  classical
  let s := post17 b
  let F := block17 b
  have M : Model true F T s R := N
  let roots := R.filter fun q => ∀ r∈R, ¬r∣q+1
  let near := roots.filter fun q => q≤far
  let distant := roots.filter fun q => ¬q≤far
  let w := fun q : ℕ => coefficient passesScreen depth q / ((q:ℚ)+1)
  have hp : ∀ p∈R,p.Prime ∧ p≠2 := fun p h => ⟨(M.members p h).1,(M.members p h).2.1⟩
  have top : 1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ ∑ q ∈ roots, w q :=
    root_loss R passesScreen depth hp (unique_consumer M) (fun p h => prime_passesScreen (hp p h).1)
  have ns : near ⊆ R := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have root_near : ∀ q∈near, ∀ r∈R, ¬r∣q+1 := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have cap := reserve ns (fun q h => (Finset.mem_filter.mp h).2) root_near
  let xs := items stock previous far F depth scale
  have pack : ∑ q ∈ near, price depth scale q ≤ packed xs (s.stock / 3) fuel := by
    apply packed_sound _ _ _ _ _ cap
    intro q h
    have hR := ns h
    have ha : allowed F q = true := by
      simp [allowed,(M.members q hR).2.2.2.2.1,prime_passesScreen (hp q hR).1]
    obtain ⟨a,mem,hd,_⟩ := tightRows_root_cover _ primes (value.symm ▸ M.capacity) hp
      hR (root_near q h) (floor q hR) (Finset.mem_filter.mp h).2 ha
    exact ⟨_,(List.mem_insertionSort _).mpr (List.mem_map.mpr ⟨_,mem,rfl⟩),rfl,hd,rfl⟩
  have hn : ∑ q ∈ near, w q ≤ (packed xs (s.stock / 3) fuel:ℚ)/scale := by
    calc
      _ ≤ ∑ q ∈ near, (price depth scale q:ℚ)/scale :=
        Finset.sum_le_sum fun q _ => price_bound depth q hs
      _ = ((∑ q ∈ near, price depth scale q : ℕ):ℚ)/scale := by simp [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast pack) (by positivity)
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
  simpa [near,distant,reservedCharge,Nat.cast_sum,add_div,xs] using add_le_add hn hf

end Core3139HighClosure
#print axioms Core3139HighClosure.reserved_loss
