import SmallRows

/-!
Bridge from a seed-cancelled fixed-core Euler balance to a numerical row.
The fixed-core balance, forced-shift construction and cancellation at height
four are due to the authors credited in the earlier research checkpoint.
The argument works equally for any divisor of the binary seed.
-/
namespace Core3139SeedRows
open Core3139Prefix Core3139Rows Core3139SmallRows

def initial (seed stock b : ℕ) : State :=
  ⟨1,stock,2^b,seed*stock,false⟩

/-- Once the forced block is removed, a divisor of the binary seed is
cancelled from the capacity, while its mass stays in the denominator. -/
theorem of_cancelled_balance {a seed D b : ℕ} {R F : Finset ℕ}
    (ha : 0<a) (hs : 0<seed) (hD : 0<D)
    (odd : ¬2 ∣ seed*D) (reserved : seed ∣ 2^a+1)
    (hp : ∀ q ∈ R, q.Prime ∧ q≠2 ∧ q≠3 ∧ ¬q ∣ D ∧ q∉F)
    (E : (2^a+1)*2^b*(∏ p ∈ R,(p+1)) = 2^(a+1)*(seed*D)*(∏ p ∈ R,p)) :
    Model false F (target a) (initial seed D b) R := by
  have hd := Nat.mul_pos hs hD
  have prod_odd (P : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ p ∈ P,f p) = ∏ p ∈ P,ordCompl[2] (f p) := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert x P h ih => simp only [Finset.prod_insert h, Nat.ordCompl_mul, ih]
  have binOdd : ordCompl[2] (2^a+1) = 2^a+1 := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    have := dvd_pow_self 2 ha.ne'
    exact Or.inr (by omega)
  have denOdd : ordCompl[2] (seed*D) = seed*D :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr odd)
  have pOdd : (∏ p ∈ R, ordCompl[2] p) = ∏ p ∈ R,p := by
    apply Finset.prod_congr rfl
    intro p hm
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr fun h => (hp p hm).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hm).1).mp h).symm
  have strip : (2^a+1)*(∏ p ∈ R,oddShift p) = (seed*D)*∏ p ∈ R,p := by
    have hx := congrArg (fun x : ℕ => ordCompl[2] x) E
    change ordCompl[2] ((2^a+1)*2^b*(∏ p ∈ R,(p+1))) =
      ordCompl[2] (2^(a+1)*(seed*D)*(∏ p ∈ R,p)) at hx
    rw [Nat.ordCompl_mul, Nat.ordCompl_mul, binOdd, Nat.ordCompl_self_pow Nat.prime_two,
      mul_one, prod_odd R (fun p => p+1), Nat.ordCompl_mul, Nat.ordCompl_mul,
      Nat.ordCompl_self_pow Nat.prime_two, denOdd,one_mul,prod_odd R (fun p => p),pOdd] at hx
    exact hx
  obtain ⟨k,hk⟩ := reserved
  have cap : Capacity R D := by
    rw [hk,Nat.mul_assoc,Nat.mul_assoc] at strip
    exact ⟨k,(Nat.eq_of_mul_eq_mul_left hs strip).symm.trans (Nat.mul_comm ..)⟩
  refine ⟨hD,hd,dvd_mul_left _ _,cap,?_,?_,by simp⟩
  · intro q hq
    obtain ⟨p,h2,h3,nd,nF⟩ := hp q hq
    exact ⟨p,h2,h3,nd,nF,p.one_lt⟩
  · have modmass : ∀ q ∈ R, (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by
      intro q hq
      have h : (q:ℚ)≠0 := by exact_mod_cast (hp q hq).1.ne_zero
      field_simp
    have nprod : 0 < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by
      exact_mod_cast (hp p h).1.pos
    have dpos : (0:ℚ)<seed*D := by exact_mod_cast hd
    have binpos : 0<(2:ℚ)^a+1 := by positivity
    have castE : ((2:ℚ)^a+1)*2^b*(∏ p ∈ R,((p:ℚ)+1)) =
      (2:ℚ)^(a+1)*((seed:ℚ)*D)*(∏ p ∈ R,(p:ℚ)) := by
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
        using congrArg (Nat.cast : ℕ → ℚ) E
    simp only [initial, Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    rw [Finset.prod_congr rfl modmass, Finset.prod_div_distrib,target]
    field_simp
    linear_combination castE

/-- The target from any exponent above the row precision belongs to the
interval certified by the search. -/
theorem target_in_interval {a p : ℕ} (h : p+1 ≤ a) :
    ((numerator p:ℕ):ℚ)/(2^p:ℕ) ≤ target a ∧ target a < 2 := by
  have hp : 0 < (2:ℚ)^p := by positivity
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  have hnum : 1 ≤ 2*2^p := by have := Nat.two_pow_pos p; omega
  have hpow : (2:ℚ)^(p+1) ≤ 2^a := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) h
  rw [pow_succ] at hpow
  unfold numerator target
  push_cast [Nat.cast_sub hnum]
  rw [pow_succ]
  constructor
  · apply (div_le_div_iff₀ hp ha).mpr
    nlinarith only [hpow]
  · apply (div_lt_iff₀ ha).mpr
    linarith

/-- The primes already spent in the residual balance, together with its
two forbidden odd prime-power bases. -/
def spent : Finset ℕ := {3,5,19,23,137,139,151,547,4831,9661}
def block4 : Finset ℕ := {7,11,83,331,65537}
def block5 : Finset ℕ := {107,641}

private theorem member_of_rhs {P : Finset ℕ} {a p : ℕ}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (pr : p.Prime) (h2 : p≠2) (hD : ¬p∣D)
    (h : p ∣ (2^a+1)*2^21*(∏ q∈P,(q+1))) : p∈P := by
  rw [show (2^a+1)*2^21*(∏ q∈P,(q+1)) = _ from E] at h
  rcases pr.dvd_mul.mp h with h | h
  · rcases pr.dvd_mul.mp h with h | h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (hD h).elim
  · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp hd]

private theorem block_mem {a seed : ℕ} {P B : Finset ℕ} (hp : ∀ q∈P,q.Prime)
    (E : Balance a P) (hs : seed ∣ 2^a+1) (pr : seed.Prime) (h2 : seed≠2) (hD : ¬seed∣D)
    (close : seed∈P → (∀ p q : ℕ, p.Prime → p≠2 → ¬p∣D → q∈P → p∣q+1 → p∈P) → B⊆P) :
    B⊆P := by
  apply close (member_of_rhs hp E pr h2 hD ((hs.mul_right _).mul_right _))
  intro p q pr h2 hD hq hd
  exact member_of_rhs hp E pr h2 hD ((hd.trans
    (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hq)).mul_left _)

/-- Force and cancel a whole block, including its reserved seed factor. -/
theorem instantiate {a seed b z : ℕ} {P B : Finset ℕ}
    (positive : 0<a) (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent)
    (E : Balance a P) (hs : seed∣2^a+1) (hspos : 0<seed) (hodd : ¬2∣seed*19321)
    (subset : B⊆P) (hz : 0<z)
    (top : 2^21*(∏ q∈B,(q+1)) = z*2^b)
    (bottom : D*(∏ q∈B,q) = z*(seed*19321)) (F : Finset ℕ) (fset : F=spent∪B) :
    Model false F (target a) (initial seed 19321 b) (P\B) := by
  apply of_cancelled_balance positive hspos (by decide) hodd hs
  · intro q hm
    obtain ⟨hm',nb⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨pr,h2,nsp⟩ := hp q hm'
    have h3 : q≠3 := fun e => nsp (e ▸ (by decide : 3∈spent))
    have h139 : q≠139 := fun e => nsp (e ▸ (by decide : 139∈spent))
    refine ⟨pr,h2,h3,?_,?_⟩
    · rw [show (19321:ℕ) = 139^2 by decide]
      intro h
      exact h139 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 139)).mp (pr.dvd_of_dvd_pow h))
    · simp [fset,nsp,nb]
  · have E' := E
    unfold Balance at E'
    rw [← Finset.prod_sdiff subset (f:=fun q => q+1), ← Finset.prod_sdiff subset (f:=fun q => q)] at E'
    apply Nat.eq_of_mul_eq_mul_left hz
    calc
      z * ((2^a+1)*2^b*(∏ q ∈ P\B,(q+1))) =
          (2^a+1)*(z*2^b)*(∏ q ∈ P\B,(q+1)) := by ring
      _ = (2^a+1)*2^21*((∏ q ∈ P\B,(q+1))*(∏ q ∈ B,(q+1))) := by rw [←top]; ring
      _ = 2^(a+1)*D*((∏ q ∈ P\B,q)*(∏ q ∈ B,q)) := E'
      _ = 2^(a+1)*(D*(∏ q ∈ B,q))*(∏ q ∈ P\B,q) := by ring
      _ = z*(2^(a+1)*(seed*19321)*(∏ q ∈ P\B,q)) := by rw [bottom]; ring

set_option maxRecDepth 4096 in
/-- Numerical row four excludes the residual R8 balance for every large
exponent whose binary seed has divisor 65537. -/
theorem no_65537_seed {a : ℕ} {P : Finset ℕ} (ha : 41≤a)
    (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent) (E : Balance a P) (hs : 65537∣2^a+1) :
    False := by
  have subset : block4 ⊆ P := by
    apply block_mem (fun q h => (hp q h).1) E hs (by norm_num1) (by decide) (by decide)
    intro h65537 shift
    have h331 := shift 331 65537 (by norm_num1) (by decide) (by decide) h65537 (by decide)
    have h11 := shift 11 65537 (by decide) (by decide) (by decide) h65537 (by decide)
    have h83 := shift 83 331 (by decide) (by decide) (by decide) h331 (by decide)
    have h7 := shift 7 83 (by decide) (by decide) (by decide) h83 (by decide)
    simpa only [block4,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro h7 ⟨h11,h83,h331,h65537⟩
  have M := instantiate (b:=31) (z:=171349101) (by omega) hp E hs (by decide) (by decide)
    subset (by decide) (by decide +kernel) (by decide +kernel) forbidden4 (by decide +kernel)
  obtain ⟨low,high⟩ := target_in_interval (p:=40) ha
  exact exclude_height4_row low high M

set_option maxRecDepth 4096 in
/-- Numerical row five excludes the residual R8 balance for every large
exponent whose binary seed has divisor 641. -/
theorem no_641_seed {a : ℕ} {P : Finset ℕ} (ha : 71≤a)
    (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent) (E : Balance a P) (hs : 641∣2^a+1) :
    False := by
  have subset : block5 ⊆ P := by
    apply block_mem (fun q h => (hp q h).1) E hs (by norm_num1) (by decide) (by decide)
    intro h641 shift
    have h107 := shift 107 641 (by decide) (by decide) (by decide) h641 (by decide)
    simpa only [block5,Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h107 h641
  have M := instantiate (b:=24) (z:=8667) (by omega) hp E hs (by decide) (by decide)
    subset (by decide) (by decide +kernel) (by decide +kernel) forbidden5 (by decide +kernel)
  obtain ⟨low,high⟩ := target_in_interval (p:=70) ha
  exact exclude_height5_row low high M

/-- The two branches as stated in terms of the binary exponent. -/
theorem excluded_exponent_rows {a : ℕ} {P : Finset ℕ}
    (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent) (E : Balance a P)
    (row : (41≤a ∧ a%32=16) ∨ (71≤a ∧ a%64=32)) : False := by
  rcases row with ⟨ha,hm⟩ | ⟨ha,hm⟩
  · apply no_65537_seed ha hp E
    have hk : Odd (2*(a/32)+1) := ⟨a/32,by omega⟩
    have h := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^16) 1
    rw [←pow_mul,show 16*(2*(a/32)+1)=a by omega,one_pow] at h
    exact h
  · apply no_641_seed ha hp E
    have hk : Odd (2*(a/64)+1) := ⟨a/64,by omega⟩
    have h := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^32) 1
    rw [←pow_mul,show 32*(2*(a/64)+1)=a by omega,one_pow] at h
    exact (by decide : 641 ∣ (2:ℕ)^32+1).trans h

end Core3139SeedRows
