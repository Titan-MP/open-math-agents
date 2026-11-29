import AstraHighTransfer

/-! A finite Fermat-factor sieve and the cost of removing one large terminal. -/
namespace Core3139Astra4Strategy
open Core3139Rows Core3139SmallRows Core3139SeedRows Core3139Prefix Core3139ExponentCover
open Core3139LowSeed

/-- Left-to-right modular squaring specialized to the Fermat exponent. -/
def squareMod (n : ℕ) : ℕ → ℕ
  | 0 => 2%n
  | h+1 => let r := squareMod n h; r*r%n

private theorem squareMod_correct (n t : ℕ) : squareMod n t ≡ 2^(2^t) [MOD n] := by
  induction t with
  | zero => simpa [squareMod] using (Nat.mod_modEq 2 n)
  | succ t ih =>
    rw [squareMod, pow_succ 2 t, pow_mul, sq]
    exact (Nat.mod_modEq _ _).trans (ih.mul ih)

private def rejects (t j : ℕ) : Bool :=
  let n := j*2^(t+2)+1
  decide (n%3=2 → (squareMod n t + 1)%n ≠ 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem sieve : ∀ i : Fin 9, ∀ j : Fin (2^(149-(140+i.val))),
    rejects (140+i.val) j.val = true := by decide +kernel

set_option maxRecDepth 12000 in
/-- Every Fermat terminal of the required residue at height at least 140
has size at least 2^151. The nine finite ranges cover heights 140 to 148. -/
theorem terminal_size {t z : ℕ} (ht : 140≤t) (f : z∣Nat.fermatNumber t)
    (m : z%3=2) (form : ∃ j, z=j*2^(t+2)+1) : 2^151≤z := by
  obtain ⟨j,hj⟩ := form
  have jp : 1≤j := by
    by_contra! h
    have e : j=0 := by omega
    simp [e] at hj
    omega
  by_cases h : 149≤t
  · have lp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 151≤t+2)
    have lb := Nat.mul_le_mul_right (2^(t+2)) jp
    omega
  by_contra! small
  have bound : j < 2^(149-t) := by
    by_contra! bad
    have hh := Nat.mul_le_mul_right (2^(t+2)) bad
    rw [←pow_add,show 149-t+(t+2)=151 by omega] at hh
    omega
  have lookup : ∀ j : Fin (2^(149-t)), rejects t j.val=true := by
    let i : Fin 9 := ⟨t-140, by omega⟩
    have hidx : 140+i.val=t := by dsimp [i]; omega
    rw [←hidx]
    exact sieve i
  have chk := of_decide_eq_true (lookup ⟨j,bound⟩)
  unfold Nat.fermatNumber at f
  have eq := (squareMod_correct z t).add_right 1
  change (squareMod z t + 1)%z = (2^(2^t)+1)%z at eq
  rw [←hj] at chk
  exact chk m (eq.trans (Nat.mod_eq_zero_of_dvd f))

theorem deletion_150 {a z : ℕ} (ha : 304≤a) (hz : 2^151≤z) :
    ((numerator 150:ℕ):ℚ)/(2^150:ℕ) ≤ target a/(1+1/(z:ℚ)) ∧
    target a/(1+1/(z:ℚ)) < 2 := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=303) ha
  have qr : (2:ℚ)^151≤z := by exact_mod_cast hz
  have zp : (0:ℚ)<z := lt_of_lt_of_le (by positivity) qr
  have unit : (0:ℚ)<1+1/(z:ℚ) := by positivity
  constructor
  · apply (le_div_iff₀ unit).mpr
    calc
      _ ≤ ((numerator 150:ℕ):ℚ)/(2^150:ℕ) * (1+1/(2:ℚ)^151) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_right (one_div_le_one_div_of_le (by positivity) qr) _
      _ ≤ ((numerator 303:ℕ):ℚ)/(2^303:ℕ) := by decide +kernel
      _ ≤ target a := lo
  · apply (div_lt_iff₀ unit).mpr
    exact hi.trans_le (by
      have h : (0:ℚ)≤1/(z:ℚ) := by positivity
      linarith)

#print axioms terminal_size
#print axioms deletion_150
end Core3139Astra4Strategy
