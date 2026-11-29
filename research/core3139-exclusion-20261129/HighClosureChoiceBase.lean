import HighClosureRows

namespace Core3139HighClosure.Choice
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap
open Core3139Packing Core3139HighFactors Core3139Suffix Core3139SmallRows Core3139PackingRow
private theorem price_bound (depth q : ℕ) {scale : ℕ} (hs : 0<scale) :
    coefficient passesScreen depth q / ((q:ℚ)+1) ≤ (price depth scale q:ℚ)/scale := by
  have h := round_up_sound (coefficientNum passesScreen depth q)
    (12^depth*(q+1)) scale (by positivity) hs
  change _ ≤ (price depth scale q:ℚ)/scale at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    coefficientNum_eq] at h
  exact (le_of_eq (by field_simp : coefficient passesScreen depth q / ((q:ℚ)+1) =
    12^depth * coefficient passesScreen depth q / (12^depth*((q:ℚ)+1)))).trans h

private theorem loss {track : Bool} {s : State} {F R : Finset ℕ} {T : ℚ}
    (M : Model track F T s R)
    (stock : Stock) (value : stockValue stock = s.stock)
    (primes : ∀ e∈stock,e.1.Prime)
    (previous far depth scale fuel : ℕ) (hs : 0<scale)
    (floor : ∀ q∈R, previous<q)
    (reserve : ∀ {A : Finset ℕ}, A⊆R → (∀ q∈A,q≤far) →
      (∀ q∈A,∀ r∈R,¬r∣q+1) → (∏ q∈A,oddShift q)∣s.stock/3) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤
      (reservedCharge stock s F previous far depth scale fuel:ℚ)/scale := by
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


def inventory (b : Bool) : Stock := [(3,3),(11,1),(13,1),(if b then 61 else 31,1),(139,2)]
def top (b : Bool) : ℕ := if b then 47 else 43
def first (b : Bool) : List ℕ := if b then [17,43,47] else [17,43]
def choiceTest (b : Bool) : Prop :=
    reservedCharge (inventory b) (reducedState b) (reducedForbidden b) (top b) 15000 3 (2^40) 8 *
      (numerator 170*(reducedState b).den) <
      (numerator 170*(reducedState b).den-2^170*(reducedState b).num)*2^40

private theorem three_reserve (b : Bool) {T : ℚ} {R A : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) (sub : A⊆R)
    (near : ∀ q∈A,q≤15000) (roots : ∀ q∈A,∀ r∈R,¬r∣q+1) :
    (∏ q∈A,oddShift q) ∣ (reducedState b).stock/3 := by
  obtain ⟨t,ht,he⟩ := M.terminal rfl (by cases b <;> decide +kernel)
  have bd := (Core3139HighDonor.member_bounds b M ht).1 he
  have hr : t%3=2 ∧ t%512=1 := of_decide_eq_true he
  apply reserved_family M sub roots ht (fun h => by have z := near t h; omega)
    (Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣t+1 by omega) (by decide)) _ (by decide)
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes Nat.prime_three (M.members q hq).1).mpr (M.members q hq).2.2.1.symm

theorem least_of_test (b : Bool) (check : choiceTest b) {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T)
    (M : Model true (reducedForbidden b) T (reducedState b) R) :
    ∃ q∈first b,q∈R ∧ ∀ r∈R,q≤r := by
  have sc : stockValue (inventory b)=(reducedState b).stock ∧ ∀ e∈inventory b,e.1.Prime := by
    cases b <;> decide +kernel
  have small : ∃ q∈R,q≤top b := by
    by_contra! big
    have bound := loss M _ sc.1 sc.2 (top b) 15000 3 (2^40) 8 (by decide) big
      (fun sub near roots => three_reserve b M sub near roots)
    have deficit : 2^170*(reducedState b).num < numerator 170*(reducedState b).den :=
      by cases b <;> decide +kernel
    have need := required_loss M (by decide : 0<numerator 170) (by decide) deficit lo
    have op := (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos (by decide : 0<numerator 170) M.den_pos)
      (by norm_num)).mp (need.trans bound)
    exact (not_le_of_gt check) (by exact_mod_cast op)
  obtain ⟨x,hx,xb⟩ := small
  have ne : R.Nonempty := ⟨x,hx⟩
  let q := R.min' ne
  have hm : q∈R := Finset.min'_mem _ ne
  have least : ∀ r∈R,q≤r := fun r h => Finset.min'_le _ r h
  have hp := fun p h => And.intro (M.members p h).1 (M.members p h).2.1
  have adm : allowed (reducedForbidden b) q=true := by
    simp [allowed,(M.members q hm).2.2.2.2.1,prime_passesScreen (hp q hm).1]
  obtain ⟨a,mem,_⟩ := tightRows_root_cover _ sc.2 (sc.1.symm ▸ M.capacity) hp hm
    (first_root hp hm least) (M.members q hm).2.2.2.2.2 ((least x hx).trans xb) adm
  have test : (tightRows (inventory b) (reducedState b).previous (top b)
      (allowed (reducedForbidden b))).all (fun c => decide (c.q∈first b)) = true := by
    cases b <;> decide +kernel
  exact ⟨q,of_decide_eq_true ((List.all_eq_true.mp test) _ mem),hm,least⟩

end Core3139HighClosure.Choice
#print axioms Core3139HighClosure.Choice.least_of_test
