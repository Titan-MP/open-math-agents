import SeedRows

/-! The fixed-core split and exact cancellation below are from @jakubkrcmar,
using @ubuwaits’s core factorization and the 139-side chain credited to
@sanchan. The extracted Lucas certificate for the height-seven Fermat factor
is from the Fermat sieve checkpoint, based on @asher-lanzone’s reduction. -/
namespace Core3139ExponentCover.UpstreamSplit

/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q)) = ((1+3^7)*(1+139^2) : ℕ) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have h3 : (3:ℕ)^7 ≠ 0 := by decide
  have h139 : (139:ℕ)^2 ≠ 0 := by decide
  have hs : (3^7*139^2 : ℕ).primeFactors = ({3,139} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h139, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p139, Finset.singleton_union]
  have hf : (3^7*139^2 : ℕ).factorization =
      Finsupp.single 3 7 + Finsupp.single 139 2 := by
    rw [Nat.factorization_mul h3 h139,p3.factorization_pow,p139.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠139)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 139), if_neg (by decide : (139:ℕ) ≠ 3), add_zero,zero_add]

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,139} : Finset ℕ)) ∧
    (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^7*139^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,139} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^7*139^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^7*139^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

end Core3139ExponentCover.UpstreamSplit

/- Forced simple primes and exact cancellation for the odd powerful core 3⁷·139².
The 139-side shift chain is also used in @sanchan's sole-139 calculation. -/

namespace Core3139ExponentCover.UpstreamBlock

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p)) :
    ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ ((1+3^7)*(1+139^2) : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^7*139^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h547 := source 547 (by norm_num1) (by decide) (by decide) (by decide)
  have h137 := shift 547 137 h547 (by norm_num1) (by decide) (by decide) (by decide)
  have h23 := shift 137 23 h137 (by norm_num1) (by decide) (by decide) (by decide)
  have h9661 := source 9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h4831 := shift 9661 4831 h9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h151 := shift 4831 151 h4831 (by norm_num1) (by decide) (by decide) (by decide)
  have h19 := shift 151 19 h151 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := shift 19 5 h19 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h19,h23,h137,h151,h547,h4831,h9661⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p))
    (hf : ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S) :
    let P := S \ {5,19,23,137,151,547,4831,9661}
    (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1545573558783836160 by decide,
      show (∏ p ∈ F,p) = 1153972346669178815 by decide] at E
  change (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31157253360067828005)
  calc
    _ = (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*1545573558783836160) := by ring
    _ = 2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*1153972346669178815) := E
    _ = _ := by ring


end Core3139ExponentCover.UpstreamBlock

namespace Core3139ExponentCover
open Core3139Rows Core3139SeedRows FermatShift

theorem lucas {p g : ℕ} (factors : List (ℕ × ℕ))
    (fac : p - 1 = (factors.map (fun f => f.1 ^ f.2)).prod)
    (unit : fastPow g p (p-1) % p = 1 % p)
    (check : ∀ f ∈ factors, f.1.Prime ∧ fastPow g p ((p-1)/f.1) % p ≠ 1 % p) : p.Prime := by
  have criterion (e : ℕ) : (g : ZMod p)^e = 1 ↔ fastPow g p e % p = 1 % p := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    rw [show fastPow g p e % p = g^e % p from fastPow_correct g p e]
  apply lucas_primality p (g : ZMod p) ((criterion _).mpr unit)
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime,hpow⟩ := check f hf
  rw [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]
  exact fun eq => hpow ((criterion _).mp eq)

theorem prime_2 : Nat.Prime 2 := by
  norm_num

theorem prime_3 : Nat.Prime 3 := by
  norm_num

theorem prime_7 : Nat.Prime 7 := by
  norm_num

theorem prime_181 : Nat.Prime 181 := by
  norm_num

theorem prime_449 : Nat.Prime 449 := by
  norm_num

theorem prime_823 : Nat.Prime 823 := by
  norm_num

theorem prime_52673 : Nat.Prime 52673 := by
  apply lucas (g := 3) [(2, 6), (823, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_823, ?_⟩
      decide +kernel

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas (g := 2) [(2, 2), (3, 2), (52673, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_52673, ?_⟩
      decide +kernel

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas (g := 6) [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_181, ?_⟩
      decide +kernel
    · refine ⟨prime_1896229, ?_⟩
      decide +kernel

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas (g := 2) [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_449, ?_⟩
      decide +kernel
    · refine ⟨prime_18533742247, ?_⟩
      decide +kernel

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas (g := 3) [(2, 9), (116503103764643, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_116503103764643, ?_⟩
      decide +kernel

def Original (a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*(3^7*139^2 : ℕ)
  (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
    (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)

def admissible (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ spent

/-- Each support for the registered fixed-core test gives a residual balance
with the two core primes and eight spent simple primes excluded. -/
theorem residual_of_original {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    ∃ P : Finset ℕ, admissible P ∧ Balance a P := by
  obtain ⟨hpr,hout,hE⟩ := UpstreamSplit.balance_of_test ha hp E
  have hB := UpstreamBlock.block_subset (fun p hm => (hpr p hm).1) hE
  refine ⟨_,?_,UpstreamBlock.nat_balance hE hB⟩
  intro q hm
  obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp hm
  refine ⟨(hpr q hS).1,(hpr q hS).2,?_⟩
  have hcore := hout q hS
  simp only [spent,Finset.mem_insert,Finset.mem_singleton,not_or] at hF hcore ⊢
  tauto

private theorem force {a p : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (pr : p.Prime) (np : p≠2) (nd : ¬p∣D)
    (h : p ∣ (2^a+1)*2^21*(∏ q ∈ P,(q+1))) : p∈P := by
  unfold Balance at E
  rw [E] at h
  rcases pr.dvd_mul.mp h with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (np ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (nd h).elim
  · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hd]

theorem seed_dvd {a m k : ℕ} (ha : a=m*k) (hk : Odd k) :
    2^m+1 ∣ (2:ℕ)^a+1 := by
  rw [ha,pow_mul]
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^m) 1

/-- The successor-divisor chains ending at a spent 5 or 23 rule out these
three heights for the entire residual Euler balance. -/
theorem forbidden_heights {a t k : ℕ} {P : Finset ℕ} (hp : admissible P)
    (E : Balance a P) (hk : Odd k) (ha : a=2^t*k) (ht : t=1 ∨ t=6 ∨ t=7) : False := by
  have seed (q : ℕ) (pr : q.Prime) (np : q≠2) (nd : ¬q∣D)
      (dv : q∣2^(2^t)+1) : q∈P := force hp E pr np nd
    (((dv.trans (seed_dvd ha hk)).mul_right _).mul_right _)
  have shift (q r : ℕ) (hq : q∈P) (pr : r.Prime) (np : r≠2) (nd : ¬r∣D)
      (dv : r∣q+1) : r∈P := force hp E pr np nd
    ((dv.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)
  rcases ht with rfl|rfl|rfl
  · exact (hp 5 (seed 5 (by decide) (by decide) (by decide) (by decide))).2.2 (by decide)
  · have h := seed 274177 (by norm_num1) (by decide) (by decide) (by decide)
    have h' := shift 274177 137089 h (by norm_num1) (by decide) (by decide) (by decide)
    exact (hp 5 (shift 137089 5 h' (by decide) (by decide) (by decide) (by decide))).2.2 (by decide)
  · have h := seed 59649589127497217 prime_59649589127497217 (by decide) (by decide) (by decide)
    have h' := shift 59649589127497217 733 h (by norm_num1) (by decide) (by decide) (by decide)
    have h'' := shift 733 367 h' (by norm_num1) (by decide) (by decide) (by decide)
    exact (hp 23 (shift 367 23 h'' (by decide) (by decide) (by decide) (by decide))).2.2 (by decide)

end Core3139ExponentCover
