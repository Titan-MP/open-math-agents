import Mathlib.Data.Nat.Choose.Factorization

/-! Reflected carry counts for complementary windows in Erdős problem 396. -/
namespace ReflectedCarries

/-- The carry out of the lowest digits modulo q on doubling a. -/
def carrySlot (q a : Nat) : Nat := if q ≤ 2 * (a % q) then 1 else 0

/-- Number of carries at positions 1 through r on doubling a in base p. -/
def carries (p a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => carries p a r + carrySlot (p^(r+1)) a

/-- Number of the first r positive powers of p dividing a. -/
def divisibleSlots (p a : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => divisibleSlots p a r + if p^(r+1) ∣ a then 1 else 0

theorem complementarySlot {q a b : Nat} (hq : q % 2 = 1) (hab : q ∣ a + b) :
    carrySlot q a + carrySlot q b + (if q ∣ a then 1 else 0) = 1 := by
  have hq0 : 0 < q := by omega
  have ha := Nat.mod_lt a hq0
  have hb := Nat.mod_lt b hq0
  have hz := Nat.mod_eq_zero_of_dvd hab
  have hs := Nat.mod_add_mod_eq (a:=a) (b:=b) (c:=q)
  rw [hz] at hs
  simp only [Nat.zero_add] at hs
  unfold carrySlot
  simp only [Nat.dvd_iff_mod_eq_zero]
  split at hs <;> split <;> split <;> split <;> omega

private theorem oddPower {p : Nat} (hp : p % 2 = 1) (r : Nat) : p^r % 2 = 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

private theorem powDividesUp (p : Nat) {j r : Nat} (hj : j ≤ r) : p^j ∣ p^r := by
  refine ⟨p^(r-j), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hj]

/-- The truncated reflection identity. The reflection center may be any multiple of p^r. -/
theorem complementaryCarries {p a b r : Nat} (hp : p % 2 = 1) (hab : p^r ∣ a+b) :
    carries p a r + carries p b r + divisibleSlots p a r = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h := ih (Nat.dvd_trans (powDividesUp p (Nat.le_succ r)) hab)
    have hs := complementarySlot (q:=p^(r+1)) (oddPower hp _) hab
    simp only [carries, divisibleSlots]
    omega


/-- Adding a small row offset does not change a carry above the units position of a multiple of p. -/
theorem shiftedSlot {q p a i : Nat} (hq : 0 < q) (hpq : p ∣ q) (hpa : p ∣ a)
    (hi : 2*i < p) : carrySlot q (a+i) = carrySlot q a := by
  have ha := Nat.mod_lt a hq
  have hd : p ∣ a % q := (Nat.dvd_mod_iff hpq).2 hpa
  have hx := Nat.le_of_dvd (show 0 < q - a % q by omega) (Nat.dvd_sub hpq hd)
  have hr : (a+i)%q = a%q+i := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold carrySlot
  rw [hr]
  by_cases hc : q ≤ 2*(a%q)
  · rw [if_pos hc, if_pos (by omega)]
  · have ht := Nat.le_of_dvd (show 0 < q - 2*(a%q) by omega)
        (Nat.dvd_sub hpq (Nat.dvd_mul_left_of_dvd hd 2))
    rw [if_neg hc, if_neg (by omega)]

theorem shiftedCarries {p a i : Nat} (hpa : p ∣ a) (hi : 2*i < p) (r : Nat) :
    carries p (a+i) r = carries p a r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [carries, ih]
    have hd : p ∣ p^(r+1) := by
      rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    rw [shiftedSlot (Nat.pow_pos (by omega)) hd hpa hi]

/-- Along two length-(k+1) windows reflected around a common multiple of p^r,
a row divisible by p contributes to the two endpoint carry counts complementarily. -/
theorem reflectedWindows {p k n z i r : Nat} (hp : p%2=1) (hlength : 2*k < p)
    (hi : i ≤ k) (hn : k ≤ n) (hz : k ≤ z) (hr : 0 < r)
    (hcenter : p^r ∣ n+z-k) (hrow : p ∣ n-i) :
    carries p n r + carries p z r + divisibleSlots p (n-i) r = r := by
  let a := n-i
  let b := z-(k-i)
  have hsum : a+b = n+z-k := by dsimp [a,b]; omega
  have hd : p^r ∣ a+b := hsum ▸ hcenter
  have hpR : p ∣ p^r := by simpa using powDividesUp p (j:=1) (r:=r) hr
  have hpb : p ∣ b := (Nat.dvd_add_iff_right hrow).mpr (Nat.dvd_trans hpR hd)
  have hna : a+i=n := by dsimp [a]; omega
  have hzb : b+(k-i)=z := by dsimp [b]; omega
  have ha := shiftedCarries (a:=a) (i:=i) hrow (by omega) r
  have hb := shiftedCarries (a:=b) (i:=k-i) hpb (by omega) r
  rw [hna] at ha
  rw [hzb] at hb
  rw [ha,hb]
  exact complementaryCarries hp hd


/-- This counts the truncated valuation exactly whenever v is the exact exponent. -/
theorem valuationSlots {p a v : Nat} (hlow : p^v ∣ a) (hhigh : ¬p^(v+1) ∣ a) (r : Nat) :
    divisibleSlots p a r = min v r := by
  induction r with
  | zero => simp [divisibleSlots]
  | succ r ih =>
    simp only [divisibleSlots, ih]
    by_cases h : r+1 ≤ v
    · rw [if_pos (Nat.dvd_trans (powDividesUp p h) hlow)]
      omega
    · have hn : ¬p^(r+1) ∣ a := fun h' =>
        hhigh (Nat.dvd_trans (powDividesUp p (by omega)) h')
      rw [if_neg hn]
      omega

/-- One of the two endpoints pays v carries for this prime when r≥3v−1. -/
theorem oneWindowPays {p k n z i r v : Nat} (hp : p%2=1) (hlength : 2*k < p)
    (hi : i ≤ k) (hn : k ≤ n) (hz : k ≤ z) (hr : 0 < r)
    (hcenter : p^r ∣ n+z-k) (hrow : p ∣ n-i)
    (hlow : p^v ∣ n-i) (hhigh : ¬p^(v+1) ∣ n-i) (henough : 3*v ≤ r+1) :
    v ≤ carries p n r ∨ v ≤ carries p z r := by
  have h := reflectedWindows hp hlength hi hn hz hr hcenter hrow
  rw [valuationSlots hlow hhigh] at h
  omega


theorem carries_eq_card (p n r : Nat) :
    carries p n r = ((Finset.Ico 1 (r+1)).filter
      fun j => p^j ≤ n % p^j + n % p^j).card := by
  induction r with
  | zero => simp [carries]
  | succ r ih =>
    rw [carries, ih, Nat.Ico_succ_right_eq_insert_Ico (by omega : 1≤r+1)]
    by_cases h : p^(r+1) ≤ n % p^(r+1) + n % p^(r+1)
    · rw [Finset.filter_insert]; simp only [h, if_true, carrySlot, two_mul]; rw [Finset.card_insert_of_notMem (by simp)]
    · rw [Finset.filter_insert]; simp only [h, if_false, carrySlot, two_mul, Nat.add_zero]

theorem centralBinom_exact {p n r : Nat} (hp : p.Prime) (hn : n < p^r) :
    n.centralBinom.factorization p = carries p n r := by
  rw [carries_eq_card, Nat.centralBinom_eq_two_mul_choose, two_mul]
  apply Nat.factorization_choose' hp
  apply Nat.log_lt_of_lt_pow' (by omega)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (p^r) hp.two_le
  omega

/-- Exact binomial valuations for mirror endpoints n,z satisfying n+z−k=p^r. -/
theorem reflectedBinomialWindows {p k n z i r : Nat} (hp : p.Prime) (ho : p≠2)
    (hlength : 2*k < p) (hi : i ≤ k) (hn : k < n) (hz : k < z)
    (hcenter : n+z-k = p^r) (hrow : p ∣ n-i) :
    n.centralBinom.factorization p + z.centralBinom.factorization p =
      r - (n-i).factorization p := by
  have hmod : p%2=1 := by obtain ⟨d,hd⟩ := hp.odd_of_ne_two ho; omega
  have hr : 0 < r := by
    by_contra! bad
    have hr0 : r=0 := by omega
    simp [hr0] at hcenter
    have hm : 0 < n-i := by omega
    have hx := Nat.le_of_dvd hm hrow
    have hp2 := hp.two_le
    omega
  rw [centralBinom_exact hp (show n<p^r by omega), centralBinom_exact hp (show z<p^r by omega)]
  have h := reflectedWindows hmod hlength hi (by omega : k≤n) (by omega : k≤z)
      hr (show p^r ∣ n+z-k by rw [hcenter]) hrow
  let v := (n-i).factorization p
  have hnz : n-i ≠ 0 := by omega
  have hl : p^v ∣ n-i := (hp.pow_dvd_iff_le_factorization hnz).mpr le_rfl
  have hh : ¬p^(v+1) ∣ n-i := fun hh => by
    have := (hp.pow_dvd_iff_le_factorization hnz).mp hh
    change v+1 ≤ v at this
    omega
  rw [valuationSlots hl hh] at h
  change carries p n r + carries p z r = r - v
  omega


theorem carries_le_binomial (p n r : Nat) (hp : p.Prime) :
    carries p n r ≤ n.centralBinom.factorization p := by
  let R := max r (Nat.log p (n+n))
  have hR : Nat.log p (n+n) < R+1 := by dsimp [R]; omega
  rw [carries_eq_card, Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hR]
  apply Finset.card_le_card
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hj,hc⟩
  exact Finset.mem_filter.mpr ⟨Finset.Ico_subset_Ico le_rfl (by dsimp [R]; omega) hj, hc⟩

/-- At every odd prime p for which the center is appropriately divisible,
one of the two endpoints has the required prime power in its actual central binomial. -/
theorem reflectedPrimePowerCoverage {p k n z i r v : Nat} (hp : p.Prime) (ho : p≠2)
    (hlength : 2*k < p) (hi : i ≤ k) (hn : k ≤ n) (hz : k ≤ z) (hr : 0 < r)
    (hcenter : p^r ∣ n+z-k) (hrow : p ∣ n-i)
    (hlow : p^v ∣ n-i) (hhigh : ¬p^(v+1) ∣ n-i) (henough : 3*v ≤ r+1) :
    p^v ∣ n.centralBinom ∨ p^v ∣ z.centralBinom := by
  have hmod : p%2=1 := by obtain ⟨d,hd⟩ := hp.odd_of_ne_two ho; omega
  rcases oneWindowPays hmod hlength hi hn hz hr hcenter hrow hlow hhigh henough with h|h
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
      (h.trans (carries_le_binomial p n r hp)))
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero z)).mpr
      (h.trans (carries_le_binomial p z r hp)))


/-- Both primes meet the local threshold at k=1, n=40, z=186, but their successful
endpoints differ. This prevents exchanging the endpoint and prime quantifiers. -/
theorem oppositeEndpointExample :
    40 + 186 - 1 = 3^2 * 5^2 ∧
    (3 ∣ (40-1) ∧ ¬ 3^2 ∣ (40-1)) ∧ (5 ∣ 40 ∧ ¬ 5^2 ∣ 40) ∧
    (¬ 3 ∣ Nat.centralBinom 40 ∧ 5 ∣ Nat.centralBinom 40) ∧
    (3 ∣ Nat.centralBinom 186 ∧ ¬ 5 ∣ Nat.centralBinom 186) := by
  have cert (p n r : Nat) (hp : p.Prime) (hn : n < p^r) :
      p ∣ n.centralBinom ↔ 1 ≤ carries p n r := by
    rw [← centralBinom_exact hp hn]
    simpa using hp.pow_dvd_iff_le_factorization (n:=n.centralBinom)
      (k:=1) (Nat.centralBinom_ne_zero n)
  rw [cert 3 40 4 (by decide) (by decide), cert 5 40 3 (by decide) (by decide),
    cert 3 186 5 (by decide) (by decide), cert 5 186 4 (by decide) (by decide)]
  decide

end ReflectedCarries
