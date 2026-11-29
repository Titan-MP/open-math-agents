import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
A divisibility sieve for the fixed odd powerful core 3^7·139² in Erdős 1052.

The first namespace reproduces the existing normalization and forced-prime
calculations in the merged reduction Erdos1052.erdos_1052.R2.H2.R8. Its
authors credit @ubuwaits for the core-factor split and @sanchan for the
139-side chain. Source at the revision used for this check:
https://github.com/lefttosolve2/open-math-agents/blob/2d2797e4c31e6f22b9131de00c441f97e8d99ff8/reductions/Erdos1052.erdos_1052.R2.H2.R8.lean

The subsequent section verifies divisor-chain certificates for arbitrary
residual balances and a list of 66 excluded progressions for this core.
-/

namespace UnitaryPerfectShiftSieve.PreviousReduction

namespace Core42255027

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

end Core42255027

/- Forced simple primes and exact cancellation for the odd powerful core 3⁷·139².
The 139-side shift chain is also used in @sanchan's sole-139 calculation. -/

namespace Core3139Seed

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


end Core3139Seed
end UnitaryPerfectShiftSieve.PreviousReduction


namespace UnitaryPerfectShiftSieve

/-- The last prime is forbidden. Each preceding prime supplies the next one. -/
def rejects (D : ℕ) (F : Finset ℕ) (p : ℕ) : List ℕ → Bool
  | [] => decide (p ∈ F)
  | q :: qs => decide (q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ D ∧ q ∣ p + 1) &&
      rejects D F q qs

abbrev Row := ℕ × ℕ × List ℕ

def valid (D : ℕ) (F : Finset ℕ) (r : Row) : Bool :=
  decide (r.2.1.Prime ∧ r.2.1 ≠ 2 ∧ ¬ r.2.1 ∣ D ∧ r.2.1 ∣ 2 ^ r.1 + 1) &&
    rejects D F r.2.1 r.2.2

theorem impossible_of_valid {a b e D : ℕ} {P F : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hf : ∀ p ∈ P, p ∉ F)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) =
      2^e*D*(∏ p ∈ P, p))
    {r : Row} (cert : valid D F r = true) {k : ℕ}
    (hk : Odd k) (ha : a = r.1*k) : False := by
  have member {p : ℕ} (pr : p.Prime) (hne : p ≠ 2) (hd : ¬ p ∣ D)
      (h : p ∣ (2^a+1)*2^b*(∏ s ∈ P, (s+1))) : p ∈ P := by
    rw [balance] at h
    rcases pr.dvd_mul.mp h with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact (hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
          (pr.dvd_of_dvd_pow h))).elim
      · exact (hd h).elim
    · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp hdq]
  have descend (path : List ℕ) (p : ℕ) (hP : p ∈ P)
      (h : rejects D F p path = true) : False := by
    induction path generalizing p with
    | nil => exact hf p hP (of_decide_eq_true h)
    | cons q qs ih =>
      obtain ⟨htail,hqs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨pr,hne,hd,hs⟩ := of_decide_eq_true htail
      have hq := member pr hne hd
        ((hs.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s+1) hP)).mul_left _)
      exact ih q hq hqs
  obtain ⟨hseed, hpath⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨pr,hne,hd,hs⟩ := of_decide_eq_true hseed
  have anchor : 2^r.1+1 ∣ (2:ℕ)^a+1 := by
    rw [ha, pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^r.1) 1
  exact descend r.2.2 r.2.1
    (member pr hne hd (((hs.trans anchor).mul_right _).mul_right _)) hpath

def spent : Finset ℕ := {5,19,23,137,151,547,4831,9661}

def certificates : List Row :=
  [(2, 5, []),
   (9, 19, []),
   (11, 683, [19]),
   (13, 2731, [683, 19]),
   (21, 5419, [5]),
   (29, 59, [5]),
   (36, 38737, [2767, 173, 29, 5]),
   (44, 353, [59, 5]),
   (51, 6529, [5]),
   (56, 5153, [859, 5]),
   (59, 2833, [109, 5]),
   (73, 1753, [877, 439, 5]),
   (76, 1217, [29, 5]),
   (83, 499, [5]),
   (89, 179, [5]),
   (97, 1553, [37, 19]),
   (107, 643, [23]),
   (111, 17539, [5]),
   (112, 449, [5]),
   (113, 227, [19]),
   (115, 691, [173, 29, 5]),
   (123, 739, [5]),
   (131, 1049, [5]),
   (133, 4523, [29, 5]),
   (137, 15619, [5]),
   (144, 6337, [3169, 5]),
   (149, 1193, [199, 5]),
   (155, 11161, [5581, 2791, 349, 5]),
   (157, 15073, [7537, 3769, 5]),
   (173, 347, [29, 5]),
   (181, 1811, [151]),
   (185, 1481, [19]),
   (192, 769, [5]),
   (193, 6563, [547]),
   (196, 7057, [3529, 5]),
   (200, 1601, [89, 5]),
   (201, 9649, [5]),
   (213, 5113, [2557, 1279, 5]),
   (232, 929, [5]),
   (236, 1889, [5]),
   (248, 8929, [5]),
   (263, 1579, [5]),
   (271, 1627, [37, 19]),
   (272, 5441, [907, 227, 19]),
   (283, 1699, [5]),
   (284, 2273, [379, 5]),
   (288, 3457, [19]),
   (293, 26371, [19]),
   (309, 619, [5]),
   (312, 4993, [227, 19]),
   (329, 659, [5]),
   (337, 21569, [5]),
   (340, 1361, [227, 19]),
   (344, 4129, [5]),
   (352, 1409, [5]),
   (367, 2203, [19]),
   (372, 1489, [5]),
   (381, 3049, [5]),
   (397, 13499, [5]),
   (452, 9041, [137]),
   (453, 907, [227, 19]),
   (479, 38321, [2129, 5]),
   (496, 5953, [229, 5]),
   (500, 4001, [23]),
   (505, 8081, [449, 5]),
   (509, 1019, [5])]

-- 66 forbidden progressions.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem table_valid : certificates.all (valid 1565001 spent) = true := by
  simp only [certificates, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals (norm_num [valid, rejects, spent, -Nat.reducePow]; decide)

/-- For the residual balance of the odd powerful core 3^7·139², each table
entry excludes every exponent that is an odd multiple of its first column. -/
theorem exclude_core {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hf : ∀ p ∈ P, p ∉ spent)
    (balance : (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1565001*(∏ p ∈ P, p))
    {r : Row} (hr : r ∈ certificates) {k : ℕ} (hk : Odd k) :
    a ≠ r.1*k :=
  fun ha => impossible_of_valid hp hf balance (List.all_eq_true.mp table_valid r hr) hk ha

end UnitaryPerfectShiftSieve


namespace UnitaryPerfectShiftSieve

/-- A completion of the original fixed-core arithmetic test omits all 66
progressions. The normalization and the eight spent primes are from the
existing R2.H2.R8 reduction, in Core42255027 and Core3139Seed. -/
theorem exclude_original_test {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (balance : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
      (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p))
    {r : Row} (hr : r ∈ certificates) {k : ℕ} (hk : Odd k) :
    a ≠ r.1*k := by
  obtain ⟨_, _, heq⟩ := PreviousReduction.Core42255027.balance_of_test ha hp balance
  have hf := PreviousReduction.Core3139Seed.block_subset (fun p h => (hp p h).1) heq
  have hres := PreviousReduction.Core3139Seed.nat_balance heq hf
  exact exclude_core (P := S \ spent)
    (fun p h => (hp p (Finset.mem_sdiff.mp h).1).1)
    (fun _ h => (Finset.mem_sdiff.mp h).2) hres hr hk

end UnitaryPerfectShiftSieve

