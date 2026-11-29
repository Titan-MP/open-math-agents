import Mathlib.Data.Nat.Choose.Factorization

/-!
# Reflection of central binomial valuations at an odd prime power

The two central binomial coefficients at complementary indices split the carries
of their sum. The exact identity controls the full valuation of an Erdős 396
descending window at one of two mirrored endpoints, for one prime at a time.
-/

namespace Erdos396Reflection

private theorem carry_partition {q a b : ℕ} (ho : Odd q) (hd : q ∣ a + b) :
    ((q ≤ a % q + a % q ∨ q ≤ b % q + b % q) ↔ q ≤ a % q + b % q) ∧
    ¬ (q ≤ a % q + a % q ∧ q ≤ b % q + b % q) := by
  obtain ⟨s, hs⟩ := ho
  have hz := Nat.mod_eq_zero_of_dvd hd
  by_cases h : q ≤ a % q + b % q
  · have he := Nat.add_mod_add_of_le_add_mod h
    omega
  · have he := Nat.add_mod_of_add_mod_lt (lt_of_not_ge h)
    omega

/-- Complementary central binomial valuations add to the exponent remaining after
removing the valuation of the first index. -/
theorem centralBinom_reflection {p r m : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hm : 0 < m) (hmP : m < p ^ r) :
    m.centralBinom.factorization p + (p ^ r - m).centralBinom.factorization p =
      r - m.factorization p := by
  let b := p ^ r - m
  have hb : 0 < b := by dsimp [b]; omega
  have hsum : m + b = p ^ r := by dsimp [b]; omega
  have hbound (x : ℕ) (hx : x < p ^ r) : Nat.log p (x+x) < r+1 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    rw [pow_succ]
    have hl : p ^ r * 2 ≤ p ^ r * p := Nat.mul_le_mul_left _ hp.two_le
    omega
  have hKm := Nat.factorization_choose' (n := m) (k := m) hp (hbound _ hmP)
  have hKb := Nat.factorization_choose' (n := b) (k := b) hp
    (hbound _ (by omega : b < p ^ r))
  have hKp := Nat.factorization_choose (k := m) hp hmP.le
    (show Nat.log p (p ^ r) < r+1 by rw [Nat.log_pow hp.one_lt]; omega)
  change m.centralBinom.factorization p + b.centralBinom.factorization p = _
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    two_mul, two_mul, hKm, hKb, ← Nat.factorization_choose_prime_pow hp hmP.le hm.ne', hKp]
  let I := Finset.Ico 1 (r+1)
  let A (j : ℕ) := p^j ≤ m % p^j + m % p^j
  let B (j : ℕ) := p^j ≤ b % p^j + b % p^j
  let C (j : ℕ) := p^j ≤ m % p^j + b % p^j
  change (I.filter A).card + (I.filter B).card = (I.filter C).card
  have part (j : ℕ) (hj : j ∈ I) : (A j ∨ B j ↔ C j) ∧ ¬ (A j ∧ B j) := by
    have hjr := (Finset.mem_Ico.mp hj).2
    apply carry_partition (q := p^j) (hp.odd_of_ne_two hodd).pow
    rw [hsum]
    exact pow_dvd_pow _ (by omega)
  have d : Disjoint (I.filter A) (I.filter B) := by
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact (part j (Finset.mem_filter.mp hja).1).2
      ⟨(Finset.mem_filter.mp hja).2, (Finset.mem_filter.mp hjb).2⟩
  rw [← Finset.card_union_of_disjoint d]
  congr 1
  ext j
  by_cases hj : j ∈ I
  · simpa [Finset.mem_union, Finset.mem_filter, hj] using (part j hj).1
  · simp [hj]

theorem valuation_reflection {p r m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hmP : m < p ^ r) :
    (p^r-m).factorization p = m.factorization p := by
  have h1 := Nat.factorization_choose_prime_pow_add_factorization hp hmP.le hm.ne'
  have h2 := Nat.factorization_choose_prime_pow_add_factorization (n := r) hp
    (Nat.sub_le (p^r) m) (by omega : p^r-m≠0)
  rw [Nat.choose_symm hmP.le] at h2
  omega

theorem one_side_covers {p r m : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hm : 0 < m) (hmP : m < p ^ r) (hdeep : 3 * m.factorization p ≤ r + 1) :
    m.factorization p ≤ m.centralBinom.factorization p ∨
      (p^r-m).factorization p ≤ (p^r-m).centralBinom.factorization p := by
  rw [valuation_reflection hp hm hmP]
  have h := centralBinom_reflection hp hodd hm hmP
  omega

theorem centralBinom_small_shift {p m i : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hd : p ∣ m)
    (hi : 2*i < p) : (m+i).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih' := ih (by omega)
    have unit {a b : ℕ} (ha : p ∣ a) (hb : 0 < b) (hbp : b < p) : ¬p ∣ a+b := by
      intro h
      exact (not_le_of_gt hbp) (Nat.le_of_dvd hb ((Nat.dvd_add_iff_right ha).mpr h))
    have hnext : ¬p ∣ m+i+1 := by
      rw [Nat.add_assoc]
      exact unit hd (by omega) (by omega)
    have hodd' : ¬p ∣ 2*(m+i)+1 := by
      rw [Nat.mul_add, Nat.add_assoc]
      exact unit (dvd_mul_of_dvd_right hd 2) (by omega) (by omega)
    have hcoef : ¬ p ∣ 2*(2*(m+i)+1) :=
      fun h => (hp.dvd_mul.mp h).elim (fun h2 => hodd (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h2)) hodd'
    have eq := congrArg (fun a : ℕ => a.factorization p) (Nat.succ_mul_centralBinom_succ (m+i))
    simp only [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by omega : 2*(2*(m+i)+1) ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnext, Nat.factorization_eq_zero_of_not_dvd hcoef,
      zero_add] at eq
    exact eq.trans ih'

theorem shifted_reflection_cover {p r m i j : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hm : 0 < m) (hmP : m < p^r) (hd : p ∣ m) (hi : 2*i < p) (hj : 2*j < p)
    (hdeep : 3*m.factorization p ≤ r+1) :
    m.factorization p ≤ (m+i).centralBinom.factorization p ∨
    (p^r-m).factorization p ≤ (p^r-m+j).centralBinom.factorization p := by
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp_all
  have hd' : p ∣ p^r-m := Nat.dvd_sub (dvd_pow_self _ (by omega)) hd
  rw [centralBinom_small_shift hp hodd hd hi, centralBinom_small_shift hp hodd hd' hj]
  exact one_side_covers hp hodd hm hmP hdeep

theorem shifted_reflection_sum {p r m i j : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hm : 0 < m) (hmP : m < p^r) (hd : p ∣ m) (hi : 2*i < p) (hj : 2*j < p) :
    (m+i).centralBinom.factorization p + (p^r-m+j).centralBinom.factorization p =
      r - m.factorization p := by
  have hr : r ≠ 0 := by rintro rfl; simp at hmP; omega
  have hd' : p ∣ p^r-m := Nat.dvd_sub (dvd_pow_self _ hr) hd
  rw [centralBinom_small_shift hp hodd hd hi, centralBinom_small_shift hp hodd hd' hj]
  exact centralBinom_reflection hp hodd hm hmP

private theorem descFactorial_valuation {p n l : ℕ} (hl : l ≤ n) :
    (n.descFactorial l).factorization p =
    ∑ t ∈ Finset.range l, (n-t).factorization p := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Finsupp.add_apply, Finset.sum_range_succ,
      ih (by omega), Nat.add_comm]

theorem window_at_unique_row {p n k i : ℕ} (hk : k < n) (hi : i ≤ k) (hkp : k < p)
    (hd : p ∣ n-i) :
    (n.descFactorial (k+1)).factorization p = (n-i).factorization p := by
  rw [descFactorial_valuation (by omega)]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))
  intro j hj hji
  have hjk := Finset.mem_range.mp hj
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdj
  rcases lt_or_gt_of_ne hji with h | h
  · have d := Nat.dvd_sub hdj hd
    rw [show n-j-(n-i)=i-j by omega] at d
    have := Nat.le_of_dvd (by omega : 0 < i-j) d
    omega
  · have d := Nat.dvd_sub hd hdj
    rw [show n-i-(n-j)=j-i by omega] at d
    have := Nat.le_of_dvd (by omega : 0 < j-i) d
    omega

/-- One of the two mirrored endpoints pays all the powers of a given large odd prime
in its entire descending product. The endpoint selected may depend on the prime. -/
theorem reflected_window_cover {p r n k : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hk : k < n) (hn : n < p^r) (hkp : 2*k < p)
    (hr : ∀ i ≤ k, p ∣ n-i → 3*(n-i).factorization p ≤ r+1) :
    (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p ∨
      ((p^r-n+k).descFactorial (k+1)).factorization p ≤ (p^r-n+k).centralBinom.factorization p := by
  by_cases hex : ∃ i ≤ k, p ∣ n-i
  · obtain ⟨i,hi,hd⟩ := hex
    let m := n-i
    have hm : 0 < m := by dsimp [m]; omega
    have hmP : m < p^r := by dsimp [m]; omega
    have hr0 : r ≠ 0 := by rintro rfl; simp at hn; omega
    have hd' : p ∣ p^r-m := Nat.dvd_sub (dvd_pow_self _ hr0) hd
    have hmirror : p^r-n+k-(k-i) = p^r-m := by dsimp [m]; omega
    rw [window_at_unique_row hk hi (by omega) hd,
      window_at_unique_row (by omega : k < p^r-n+k) (show k-i ≤ k by omega)
        (by omega) (hmirror.symm ▸ hd'), hmirror]
    have cov := shifted_reflection_cover hp hodd hm hmP hd
      (by omega : 2*i < p) (by omega : 2*(k-i) < p) (hr i hi hd)
    rwa [show m+i=n by dsimp [m]; omega,
      show p^r-m+(k-i)=p^r-n+k by dsimp [m]; omega] at cov
  · left
    rw [descFactorial_valuation (by omega)]
    have hzero : ∀ i ∈ Finset.range (k+1), (n-i).factorization p = 0 := by
      intro i hi
      exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
        hex ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), h⟩)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _

end Erdos396Reflection
