import ExponentCoverRows

/-!
For the fixed core, remove the compulsory Fermat terminal before enumerating
support primes. Its successor consumes a factor of three. The adjusted mass
can therefore be tested against the existing odd-seed interval.
-/
namespace Core3139HighTransfer

open Core3139Prefix Core3139Rows Core3139SeedRows Core3139LowSeed
open Core3139SmallRows Core3139ExponentCover

/-- Deleting a prime of size at least 4·2^p costs at most one precision bit
in the normalized target. -/
theorem deletion_interval {a p q : ℕ} (ha : p+2≤a) (hq : 4*2^p≤q) :
    ((numerator p : ℕ):ℚ)/(2^p:ℕ) ≤ target a / (1+1/(q:ℚ)) ∧
    target a / (1+1/(q:ℚ)) < 2 := by
  obtain ⟨lo,hi⟩ := target_in_interval (p:=p+1) ha
  have bpos : (0:ℚ) < 2^p := by positivity
  have qpos : 0<q := lt_of_lt_of_le (by positivity) hq
  have qrat : (0:ℚ)<q := by exact_mod_cast qpos
  have bound : (4:ℚ)*2^p≤q := by exact_mod_cast hq
  have unit : 0<(1:ℚ)+1/q := by positivity
  constructor
  · apply (le_div_iff₀ unit).mpr
    apply le_trans _ lo
    have hn (j : ℕ) : 1≤2*2^j := by have := Nat.two_pow_pos j; omega
    unfold numerator
    rw [Nat.cast_sub (hn p), Nat.cast_sub (hn (p+1))]
    push_cast [pow_succ]
    field_simp
    nlinarith only [bound, bpos, qrat, mul_nonneg bpos.le (sub_nonneg.mpr bound)]
  · apply (div_lt_iff₀ unit).mpr
    exact hi.trans_le (by
      have hnon : 0≤1/(q:ℚ) := by positivity
      linarith)

/-- Remove the Fermat terminal. The stock is precisely the stock for seed 3,
although this argument applies at every binary height greater than one. -/
theorem terminal_model {a t k : ℕ} {P : Finset ℕ} (ht : 1<t) (hk : Odd k)
    (ha : a=2^t*k) (hp : admissible P) (E : Balance a P) :
    ∃ q∈P, 2^(t+2)≤q ∧ q%3=2 ∧
      Model false spent (target a/(1+1/(q:ℚ))) (initial 3 521667 21) (P.erase q) := by
  have hpr := fun p h => (hp p h).1
  obtain ⟨q,hq,_,hq3,⟨j,hj⟩,cap⟩ :=
    Core3139Terminal.erase_fermat_terminal ht hk ha hpr E
  have jpos : 1≤j := by
    by_contra! h
    have hz : j=0 := by omega
    simp [hz] at hj
    omega
  have bound := Nat.mul_le_mul_right (2^(t+2)) jpos
  refine ⟨q,hq,by omega,hq3,by decide,by decide,by decide,cap,?_,?_,by simp⟩
  · intro p hm
    obtain ⟨pr,np,nF⟩ := hp p (Finset.mem_of_mem_erase hm)
    have n3 : p≠3 := fun e => nF (e ▸ (by decide : 3∈spent))
    have n139 : p≠139 := fun e => nF (e ▸ (by decide : 139∈spent))
    refine ⟨pr,np,n3,?_,nF,pr.one_lt⟩
    change ¬p∣521667
    rw [show (521667:ℕ)=3^3*139^2 by decide]
    intro hd
    rcases pr.dvd_mul.mp hd with h|h
    · exact n3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h))
    · exact n139 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow h))
  · have u : (1:ℚ)+1/q ≠ 0 := by positivity
    apply (eq_div_iff u).mpr
    change (2097152:ℚ)/1565001 * _ * _ = _
    rw [mul_right_comm, mul_assoc, Finset.mul_prod_erase P (fun p => 1+1/(p:ℚ)) hq]
    exact base_mass hpr E

/-- A high balance with 31 in the support produces a model of the odd31
row after deleting its Fermat terminal and conditioning on 31. -/
theorem odd31_model {a t k : ℕ} {P : Finset ℕ} (ht : 1<t) (hk : Odd k)
    (ha : a=2^t*k) (hp : admissible P) (E : Balance a P) (h31 : 31∈P) :
    ∃ q∈P, 2^(t+2)≤q ∧ q%3=2 ∧
      Model false Row.odd31.forbidden (target a/(1+1/(q:ℚ)))
        Row.odd31.state ((P.erase q).erase 31) := by
  obtain ⟨q,hq,lower,hmod,M⟩ := terminal_model ht hk ha hp E
  refine ⟨q,hq,lower,hmod,?_⟩
  have hm : 31∈P.erase q := Finset.mem_erase.mpr ⟨by omega,h31⟩
  have hf : Row.odd31.forbidden=insert 31 spent := by decide +kernel
  rw [hf]
  apply condition_present M hm <;> decide +kernel

/-- If the odd31 interval row closes, every supported exponent with
binary height at least 150 and with 31 present is thereby excluded. -/
theorem exclude_large_height (row : excludes false Row.odd31.forbidden
    Row.odd31.precision Row.odd31.state) {a t k : ℕ} {P : Finset ℕ}
    (ht : 150≤t) (hk : Odd k) (ha : a=2^t*k) (hp : admissible P)
    (E : Balance a P) (h31 : 31∈P) : False := by
  obtain ⟨q,_,hq,_,M⟩ := odd31_model (by omega) hk ha hp E h31
  have kpos : 1≤k := by obtain ⟨j,h⟩ := hk; omega
  have acol : 2^t≤a := by
    rw [ha]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^t) kpos
  have ha' := (Nat.pow_le_pow_right (by decide : 0<2) ht).trans acol
  have qbig := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 152≤t+2)).trans hq
  obtain ⟨lo,hi⟩ := deletion_interval (p:=150) (by omega : 150+2≤a) (q:=q) (by omega)
  exact row lo hi M

end Core3139HighTransfer
