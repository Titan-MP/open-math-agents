import SuffixBound
import Mathlib.Data.List.Sort

/-!
The finite root enumerator and screened path weights are due to @ubuwaits.
The joint root-divisibility theorem is from @jakubkrcmar's R8 reduction.
Here that joint divisibility is used directly as an integer packing constraint
on the finite part of the upper bound. The infinite-tail term is the one
in `Core3139Suffix.charge`. The recurrence allows a bounded exact prefix,
followed by a linear sum of individually feasible terms.
-/
namespace Core3139Packing
open Core3139Prefix Core3139Candidates Core3139Search Core3139Branch Core3139Gap
open Core3139Suffix

structure Item where
  q : ℕ
  divisor : ℕ
  cost : ℕ
  deriving Repr

/-- Upper bound on the sum of a set of item costs whose divisors have
product dividing the common resource. Unit divisors take no resource. -/
def packed : List Item → ℕ → ℕ → ℕ
  | [] => fun _ _ => 0
  | i::rest => fun stock fuel =>
    if i.divisor = 1 then i.cost + packed rest stock fuel
    else if i.divisor ∣ stock then
      match fuel with
      | 0 => i.cost + packed rest stock 0
      | k+1 => max (packed rest stock k) (i.cost + packed rest (stock/i.divisor) k)
    else packed rest stock fuel

/-- The exact packing computation tolerates duplicate or extraneous items.
Every real root only needs one occurrence with its correct shift and price. -/
theorem packed_sound (items : List Item) (fuel D : ℕ) (A : Finset ℕ)
    (cost : ℕ → ℕ) (cap : (∏ q ∈ A, oddShift q) ∣ D)
    (cover : ∀ q ∈ A, ∃ i ∈ items, i.q = q ∧ i.divisor = oddShift q ∧ i.cost = cost q) :
    ∑ q ∈ A, cost q ≤ packed items D fuel := by
  classical
  induction items generalizing A D fuel with
  | nil =>
    have h : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      simpa using cover q hq)
    simp [h,packed]
  | cons i items ih =>
    by_cases good : i.q ∈ A ∧ i.divisor = oddShift i.q ∧ i.cost = cost i.q
    · obtain ⟨hq,hd,hc⟩ := good
      have cover' : ∀ q ∈ A.erase i.q, ∃ j ∈ items, j.q=q ∧ j.divisor=oddShift q ∧ j.cost=cost q := by
        intro q h
        obtain ⟨j,mem,matchq,other⟩ := cover q (Finset.mem_of_mem_erase h)
        rcases List.mem_cons.mp mem with rfl | hm
        · exact ((Finset.ne_of_mem_erase h) matchq.symm).elim
        · exact ⟨_,hm,matchq,other⟩
      rw [← Finset.mul_prod_erase A (fun q => oddShift q) hq,←hd] at cap
      rw [← Finset.add_sum_erase A cost hq,←hc]
      have hdvd := (dvd_mul_right i.divisor _).trans cap
      have htail := (dvd_mul_left _ i.divisor).trans cap
      rw [packed]
      dsimp only
      split
      · exact Nat.add_le_add_left (ih fuel D _ htail cover') _
      · try simp only [if_pos hdvd]
        cases fuel with
        | zero => exact Nat.add_le_add_left (ih 0 D _ htail cover') _
        | succ k =>
          apply le_trans _ (le_max_right ..)
          exact Nat.add_le_add_left (ih k (D/i.divisor) _ (by
            obtain ⟨m,hm⟩ := cap
            rw [hm,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by rw [hd]; exact Nat.ordCompl_pos 2 (by omega))]
            exact dvd_mul_right _ _) cover') _
    · have cover' : ∀ q ∈ A, ∃ j ∈ items, j.q=q ∧ j.divisor=oddShift q ∧ j.cost=cost q := by
        intro q h
        obtain ⟨j,mem,matchq,other⟩ := cover q h
        rcases List.mem_cons.mp mem with rfl | hm
        · subst q
          exact (good ⟨h,other⟩).elim
        · exact ⟨_,hm,matchq,other⟩
      rw [packed]
      dsimp only
      split
      · exact (ih fuel D A cap cover').trans (Nat.le_add_left ..)
      · split
        · cases fuel with
          | zero => exact (ih 0 D A cap cover').trans (Nat.le_add_left ..)
          | succ k => exact (ih k D A cap cover').trans (le_max_left ..)
        · exact ih fuel D A cap cover'

/-- Sorting the finite roots puts the largest reciprocal charges near the
start of the exact portion of the computation. -/
def items (stock : Stock) (previous far : ℕ) (F : Finset ℕ) (depth scale : ℕ) : List Item :=
  ((tightRows stock previous far (allowed F)).map fun c =>
    Item.mk c.q c.allocation.divisor (price depth scale c.q)).insertionSort (fun a b => a.q ≤ b.q)

def charge (stock : Stock) (s : State) (far : ℕ) (F : Finset ℕ) (depth scale fuel : ℕ) : ℕ :=
  packed (items stock s.previous far F depth scale) s.stock fuel +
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

theorem charge_sound {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (stock : Stock) (value : stockValue stock = s.stock) (primes : ∀ e∈stock, e.1.Prime)
    (M : Model track F T s R) (far depth scale fuel : ℕ) (hs : 0<scale) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ (charge stock s far F depth scale fuel:ℚ)/scale := by
  classical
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
  have cap := Core19181Capacity.root_family_dvd M.capacity (fun p h => (hp p h).1) ns root_near
  let xs := items stock s.previous far F depth scale
  have pack : ∑ q ∈ near, price depth scale q ≤ packed xs s.stock fuel := by
    apply packed_sound _ _ _ _ _ cap
    intro q h
    have hR := ns h
    have ha : allowed F q = true := by
      simp [allowed,(M.members q hR).2.2.2.2.1,prime_passesScreen (hp q hR).1]
    obtain ⟨a,mem,hd,_⟩ := tightRows_root_cover _ primes (value.symm ▸ M.capacity) hp
      hR (root_near q h) (M.members q hR).2.2.2.2.2 (Finset.mem_filter.mp h).2 ha
    exact ⟨_,(List.mem_insertionSort _).mpr (List.mem_map.mpr ⟨_,mem,rfl⟩),rfl,hd,rfl⟩
  have hn : ∑ q ∈ near, w q ≤ (packed xs s.stock fuel:ℚ)/scale := by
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
  simpa [near,distant,charge,Nat.cast_sum,add_div,xs] using add_le_add hn hf

/-- The user may vary the window multiplier and packing depth independently.
Both change only the amount of search needed for a successful certificate. -/
def reject (F : Finset ℕ) (l u depth mult fuel : ℕ) (stock : Stock) (s : State) : Bool :=
  let far := mult*(budget stock s l u + 1)
  let scale := 2^(bitLength far+24)
  decide (charge stock s far F depth scale fuel * (l*s.den) < (l*s.den-u*s.num)*scale)

theorem reject_sound {track : Bool} {F : Finset ℕ} {T : ℚ} {l u : ℕ}
    (hl : 0<l) (hu : 0<u) (lower : (l:ℚ)/u ≤ T) (depth mult fuel : ℕ)
    (stock : Stock) (s : State) (R : Finset ℕ) (value : stockValue stock=s.stock)
    (primes : ∀ e∈stock, e.1.Prime) (M : Model track F T s R) :
    reject F l u depth mult fuel stock s = false := by
  let far := mult*(budget stock s l u+1)
  let scale := 2^(bitLength far+24)
  have hs : 0<scale := by dsimp [scale]; positivity
  apply Bool.eq_false_iff.mpr
  intro yes
  change decide (charge stock s far F depth scale fuel * (l*s.den) < (l*s.den-u*s.num)*scale) = true at yes
  have h := of_decide_eq_true yes
  have pos : 0 < l*s.den-u*s.num := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at h
  have need := required_loss M hl hu (Nat.sub_pos_iff_lt.mp pos) lower
  have bound := charge_sound stock value primes M far depth scale fuel hs
  have opposite := (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hl M.den_pos)
    (by exact_mod_cast hs)).mp (need.trans bound)
  exact (not_le_of_gt h) (by exact_mod_cast opposite)

end Core3139Packing
