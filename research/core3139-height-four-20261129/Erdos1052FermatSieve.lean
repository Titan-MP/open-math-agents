import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Fermat-number factors for the fixed odd core 3⁷·139²

For each of 72 listed heights t, the proof supplies a prime q dividing F_t,
then a sequence of prime divisors of successive p + 1 ending in a prime
already spent by the fixed core. The main statement is
`FermatShift.exclude_heights` at the end of this file.

@jakubkrcmar supplied the fixed-core residual balance (PR 46273), using
@ubuwaits’s core-factor split and the 139-side shift chain credited to
@sanchan. The residual-balance sieve is the one from the 66-progression
`Erdos1052ShiftSieve.lean` check. The factors were located using Fermat
Search's catalogue and @asher-lanzone’s Erdős 1052 reduction (PR 42231),
R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.
Lean checks every claimed prime by trial division or a complete Lucas
certificate, as well as every modular power and prime-divisor chain.
-/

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

end UnitaryPerfectShiftSieve

namespace FermatShift

def fastPow (b m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let r := fastPow b m (e/2)
    (r * r * (if e%2 = 0 then 1 else b)) % m
termination_by e
decreasing_by omega

theorem fastPow_correct (b m e : ℕ) : fastPow b m e ≡ b^e [MOD m] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [fastPow]
    split
    next h => subst e; simpa using (Nat.mod_modEq 1 m)
    next h =>
      have ih' := ih (e/2) (by omega)
      have eqpow : b^e = b^(e/2) * b^(e/2) * b^(e%2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [eqpow]
      apply (Nat.mod_modEq _ _).trans
      apply (ih'.mul ih').mul
      by_cases hmod : e%2 = 0
      · simp [hmod, Nat.ModEq]
      · have hmod' : e%2 = 1 := by omega
        simp [hmod', Nat.ModEq]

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

theorem fermat_dvd {p e : ℕ} (h : (fastPow 2 p e + 1) % p = 0) : p ∣ 2^e + 1 := by
  apply Nat.modEq_zero_iff_dvd.mp
  exact ((fastPow_correct 2 p e).symm.add_right 1).trans (by simpa [Nat.ModEq] using h)

end FermatShift

namespace FermatShift
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem prime_2 : Nat.Prime 2 := by
  norm_num

theorem prime_3 : Nat.Prime 3 := by
  norm_num

theorem prime_5 : Nat.Prime 5 := by
  norm_num

theorem prime_7 : Nat.Prime 7 := by
  norm_num

theorem prime_11 : Nat.Prime 11 := by
  norm_num

theorem prime_13 : Nat.Prime 13 := by
  norm_num

theorem prime_17 : Nat.Prime 17 := by
  norm_num

theorem prime_19 : Nat.Prime 19 := by
  norm_num

theorem prime_23 : Nat.Prime 23 := by
  norm_num

theorem prime_29 : Nat.Prime 29 := by
  norm_num

theorem prime_31 : Nat.Prime 31 := by
  norm_num

theorem prime_37 : Nat.Prime 37 := by
  norm_num

theorem prime_41 : Nat.Prime 41 := by
  norm_num

theorem prime_43 : Nat.Prime 43 := by
  norm_num

theorem prime_47 : Nat.Prime 47 := by
  norm_num

theorem prime_53 : Nat.Prime 53 := by
  norm_num

theorem prime_59 : Nat.Prime 59 := by
  norm_num

theorem prime_61 : Nat.Prime 61 := by
  norm_num

theorem prime_67 : Nat.Prime 67 := by
  norm_num

theorem prime_71 : Nat.Prime 71 := by
  norm_num

theorem prime_73 : Nat.Prime 73 := by
  norm_num

theorem prime_79 : Nat.Prime 79 := by
  norm_num

theorem prime_83 : Nat.Prime 83 := by
  norm_num

theorem prime_89 : Nat.Prime 89 := by
  norm_num

theorem prime_97 : Nat.Prime 97 := by
  norm_num

theorem prime_101 : Nat.Prime 101 := by
  norm_num

theorem prime_103 : Nat.Prime 103 := by
  norm_num

theorem prime_107 : Nat.Prime 107 := by
  norm_num

theorem prime_109 : Nat.Prime 109 := by
  norm_num

theorem prime_113 : Nat.Prime 113 := by
  norm_num

theorem prime_127 : Nat.Prime 127 := by
  norm_num

theorem prime_131 : Nat.Prime 131 := by
  norm_num

theorem prime_137 : Nat.Prime 137 := by
  norm_num

theorem prime_149 : Nat.Prime 149 := by
  norm_num

theorem prime_151 : Nat.Prime 151 := by
  norm_num

theorem prime_157 : Nat.Prime 157 := by
  norm_num

theorem prime_163 : Nat.Prime 163 := by
  norm_num

theorem prime_167 : Nat.Prime 167 := by
  norm_num

theorem prime_173 : Nat.Prime 173 := by
  norm_num

theorem prime_179 : Nat.Prime 179 := by
  norm_num

theorem prime_181 : Nat.Prime 181 := by
  norm_num

theorem prime_191 : Nat.Prime 191 := by
  norm_num

theorem prime_193 : Nat.Prime 193 := by
  norm_num

theorem prime_197 : Nat.Prime 197 := by
  norm_num

theorem prime_199 : Nat.Prime 199 := by
  norm_num

theorem prime_223 : Nat.Prime 223 := by
  norm_num

theorem prime_227 : Nat.Prime 227 := by
  norm_num

theorem prime_229 : Nat.Prime 229 := by
  norm_num

theorem prime_251 : Nat.Prime 251 := by
  norm_num

theorem prime_263 : Nat.Prime 263 := by
  norm_num

theorem prime_271 : Nat.Prime 271 := by
  norm_num

theorem prime_283 : Nat.Prime 283 := by
  norm_num

theorem prime_293 : Nat.Prime 293 := by
  norm_num

theorem prime_311 : Nat.Prime 311 := by
  norm_num

theorem prime_317 : Nat.Prime 317 := by
  norm_num

theorem prime_331 : Nat.Prime 331 := by
  norm_num

theorem prime_337 : Nat.Prime 337 := by
  norm_num

theorem prime_353 : Nat.Prime 353 := by
  norm_num

theorem prime_367 : Nat.Prime 367 := by
  norm_num

theorem prime_373 : Nat.Prime 373 := by
  norm_num

theorem prime_379 : Nat.Prime 379 := by
  norm_num

theorem prime_389 : Nat.Prime 389 := by
  norm_num

theorem prime_397 : Nat.Prime 397 := by
  norm_num

theorem prime_401 : Nat.Prime 401 := by
  norm_num

theorem prime_409 : Nat.Prime 409 := by
  norm_num

theorem prime_419 : Nat.Prime 419 := by
  norm_num

theorem prime_431 : Nat.Prime 431 := by
  norm_num

theorem prime_439 : Nat.Prime 439 := by
  norm_num

theorem prime_449 : Nat.Prime 449 := by
  norm_num

theorem prime_487 : Nat.Prime 487 := by
  norm_num

theorem prime_499 : Nat.Prime 499 := by
  norm_num

theorem prime_503 : Nat.Prime 503 := by
  norm_num

theorem prime_521 : Nat.Prime 521 := by
  norm_num

theorem prime_541 : Nat.Prime 541 := by
  norm_num

theorem prime_577 : Nat.Prime 577 := by
  norm_num

theorem prime_587 : Nat.Prime 587 := by
  norm_num

theorem prime_601 : Nat.Prime 601 := by
  norm_num

theorem prime_617 : Nat.Prime 617 := by
  norm_num

theorem prime_619 : Nat.Prime 619 := by
  norm_num

theorem prime_643 : Nat.Prime 643 := by
  norm_num

theorem prime_661 : Nat.Prime 661 := by
  norm_num

theorem prime_673 : Nat.Prime 673 := by
  norm_num

theorem prime_683 : Nat.Prime 683 := by
  norm_num

theorem prime_701 : Nat.Prime 701 := by
  norm_num

theorem prime_719 : Nat.Prime 719 := by
  norm_num

theorem prime_727 : Nat.Prime 727 := by
  norm_num

theorem prime_733 : Nat.Prime 733 := by
  norm_num

theorem prime_739 : Nat.Prime 739 := by
  norm_num

theorem prime_757 : Nat.Prime 757 := by
  norm_num

theorem prime_773 : Nat.Prime 773 := by
  norm_num

theorem prime_809 : Nat.Prime 809 := by
  norm_num

theorem prime_823 : Nat.Prime 823 := by
  norm_num

theorem prime_839 : Nat.Prime 839 := by
  norm_num

theorem prime_863 : Nat.Prime 863 := by
  norm_num

theorem prime_877 : Nat.Prime 877 := by
  norm_num

theorem prime_937 : Nat.Prime 937 := by
  norm_num

theorem prime_941 : Nat.Prime 941 := by
  norm_num

theorem prime_983 : Nat.Prime 983 := by
  norm_num

theorem prime_991 : Nat.Prime 991 := by
  norm_num

theorem prime_997 : Nat.Prime 997 := by
  norm_num

theorem prime_1013 : Nat.Prime 1013 := by
  norm_num

theorem prime_1051 : Nat.Prime 1051 := by
  norm_num

theorem prime_1063 : Nat.Prime 1063 := by
  norm_num

theorem prime_1103 : Nat.Prime 1103 := by
  norm_num

theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

theorem prime_1193 : Nat.Prime 1193 := by
  norm_num

theorem prime_1201 : Nat.Prime 1201 := by
  norm_num

theorem prime_1259 : Nat.Prime 1259 := by
  norm_num

theorem prime_1289 : Nat.Prime 1289 := by
  norm_num

theorem prime_1303 : Nat.Prime 1303 := by
  norm_num

theorem prime_1439 : Nat.Prime 1439 := by
  norm_num

theorem prime_1487 : Nat.Prime 1487 := by
  norm_num

theorem prime_1511 : Nat.Prime 1511 := by
  norm_num

theorem prime_1571 : Nat.Prime 1571 := by
  norm_num

theorem prime_1657 : Nat.Prime 1657 := by
  norm_num

theorem prime_1667 : Nat.Prime 1667 := by
  norm_num

theorem prime_1721 : Nat.Prime 1721 := by
  norm_num

theorem prime_1723 : Nat.Prime 1723 := by
  norm_num

theorem prime_1801 : Nat.Prime 1801 := by
  norm_num

theorem prime_1831 : Nat.Prime 1831 := by
  norm_num

theorem prime_1847 : Nat.Prime 1847 := by
  norm_num

theorem prime_1861 : Nat.Prime 1861 := by
  norm_num

theorem prime_2027 : Nat.Prime 2027 := by
  norm_num

theorem prime_2531 : Nat.Prime 2531 := by
  norm_num

theorem prime_2687 : Nat.Prime 2687 := by
  norm_num

theorem prime_2699 : Nat.Prime 2699 := by
  norm_num

theorem prime_2719 : Nat.Prime 2719 := by
  norm_num

theorem prime_2791 : Nat.Prime 2791 := by
  norm_num

theorem prime_2803 : Nat.Prime 2803 := by
  norm_num

theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

theorem prime_2887 : Nat.Prime 2887 := by
  norm_num

theorem prime_2971 : Nat.Prime 2971 := by
  norm_num

theorem prime_3019 : Nat.Prime 3019 := by
  norm_num

theorem prime_3037 : Nat.Prime 3037 := by
  norm_num

theorem prime_3229 : Nat.Prime 3229 := by
  norm_num

theorem prime_3257 : Nat.Prime 3257 := by
  norm_num

theorem prime_3331 : Nat.Prime 3331 := by
  norm_num

theorem prime_3347 : Nat.Prime 3347 := by
  norm_num

theorem prime_3371 : Nat.Prime 3371 := by
  norm_num

theorem prime_3463 : Nat.Prime 3463 := by
  norm_num

theorem prime_3469 : Nat.Prime 3469 := by
  norm_num

theorem prime_3559 : Nat.Prime 3559 := by
  norm_num

theorem prime_3581 : Nat.Prime 3581 := by
  norm_num

theorem prime_3637 : Nat.Prime 3637 := by
  norm_num

theorem prime_3701 : Nat.Prime 3701 := by
  norm_num

theorem prime_4133 : Nat.Prime 4133 := by
  norm_num

theorem prime_4229 : Nat.Prime 4229 := by
  norm_num

theorem prime_4231 : Nat.Prime 4231 := by
  norm_num

theorem prime_4363 : Nat.Prime 4363 := by
  norm_num

theorem prime_4441 : Nat.Prime 4441 := by
  norm_num

theorem prime_4877 : Nat.Prime 4877 := by
  norm_num

theorem prime_5227 : Nat.Prime 5227 := by
  norm_num

theorem prime_5399 : Nat.Prime 5399 := by
  norm_num

theorem prime_6047 : Nat.Prime 6047 := by
  norm_num

theorem prime_6269 : Nat.Prime 6269 := by
  norm_num

theorem prime_6323 : Nat.Prime 6323 := by
  norm_num

theorem prime_6389 : Nat.Prime 6389 := by
  norm_num

theorem prime_6703 : Nat.Prime 6703 := by
  norm_num

theorem prime_6869 : Nat.Prime 6869 := by
  norm_num

theorem prime_7151 : Nat.Prime 7151 := by
  norm_num

theorem prime_7541 : Nat.Prime 7541 := by
  norm_num

theorem prime_8627 : Nat.Prime 8627 := by
  norm_num

theorem prime_9011 : Nat.Prime 9011 := by
  norm_num

theorem prime_9293 : Nat.Prime 9293 := by
  norm_num

theorem prime_10487 : Nat.Prime 10487 := by
  apply lucas (g := 5) [(2, 1), (7, 2), (107, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_107, ?_⟩
      decide +kernel

theorem prime_10799 : Nat.Prime 10799 := by
  apply lucas (g := 19) [(2, 1), (5399, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5399, ?_⟩
      decide +kernel

theorem prime_11131 : Nat.Prime 11131 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel

theorem prime_11621 : Nat.Prime 11621 := by
  apply lucas (g := 2) [(2, 2), (5, 1), (7, 1), (83, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_83, ?_⟩
      decide +kernel

theorem prime_11689 : Nat.Prime 11689 := by
  apply lucas (g := 7) [(2, 3), (3, 1), (487, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_487, ?_⟩
      decide +kernel

theorem prime_11783 : Nat.Prime 11783 := by
  apply lucas (g := 5) [(2, 1), (43, 1), (137, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_43, ?_⟩
      decide +kernel
    · refine ⟨prime_137, ?_⟩
      decide +kernel

theorem prime_11833 : Nat.Prime 11833 := by
  apply lucas (g := 5) [(2, 3), (3, 1), (17, 1), (29, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel

theorem prime_12613 : Nat.Prime 12613 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (1051, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_1051, ?_⟩
      decide +kernel

theorem prime_12647 : Nat.Prime 12647 := by
  apply lucas (g := 5) [(2, 1), (6323, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_6323, ?_⟩
      decide +kernel

theorem prime_12917 : Nat.Prime 12917 := by
  apply lucas (g := 2) [(2, 2), (3229, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3229, ?_⟩
      decide +kernel

theorem prime_13151 : Nat.Prime 13151 := by
  apply lucas (g := 13) [(2, 1), (5, 2), (263, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_263, ?_⟩
      decide +kernel

theorem prime_13421 : Nat.Prime 13421 := by
  apply lucas (g := 10) [(2, 2), (5, 1), (11, 1), (61, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_61, ?_⟩
      decide +kernel

theorem prime_15377 : Nat.Prime 15377 := by
  apply lucas (g := 3) [(2, 4), (31, 2)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel

theorem prime_16363 : Nat.Prime 16363 := by
  apply lucas (g := 2) [(2, 1), (3, 4), (101, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_101, ?_⟩
      decide +kernel

theorem prime_16747 : Nat.Prime 16747 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (2791, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_2791, ?_⟩
      decide +kernel

theorem prime_17449 : Nat.Prime 17449 := by
  apply lucas (g := 14) [(2, 3), (3, 1), (727, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_727, ?_⟩
      decide +kernel

theorem prime_18773 : Nat.Prime 18773 := by
  apply lucas (g := 2) [(2, 2), (13, 1), (19, 2)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel

theorem prime_20071 : Nat.Prime 20071 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (5, 1), (223, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_223, ?_⟩
      decide +kernel

theorem prime_20399 : Nat.Prime 20399 := by
  apply lucas (g := 7) [(2, 1), (7, 1), (31, 1), (47, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_47, ?_⟩
      decide +kernel

theorem prime_21599 : Nat.Prime 21599 := by
  apply lucas (g := 7) [(2, 1), (10799, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_10799, ?_⟩
      decide +kernel

theorem prime_22433 : Nat.Prime 22433 := by
  apply lucas (g := 3) [(2, 5), (701, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_701, ?_⟩
      decide +kernel

theorem prime_22469 : Nat.Prime 22469 := by
  apply lucas (g := 2) [(2, 2), (41, 1), (137, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_41, ?_⟩
      decide +kernel
    · refine ⟨prime_137, ?_⟩
      decide +kernel

theorem prime_23339 : Nat.Prime 23339 := by
  apply lucas (g := 2) [(2, 1), (7, 1), (1667, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_1667, ?_⟩
      decide +kernel

theorem prime_23447 : Nat.Prime 23447 := by
  apply lucas (g := 5) [(2, 1), (19, 1), (617, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_617, ?_⟩
      decide +kernel

theorem prime_24799 : Nat.Prime 24799 := by
  apply lucas (g := 6) [(2, 1), (3, 1), (4133, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_4133, ?_⟩
      decide +kernel

theorem prime_26713 : Nat.Prime 26713 := by
  apply lucas (g := 10) [(2, 3), (3, 2), (7, 1), (53, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel

theorem prime_26777 : Nat.Prime 26777 := by
  apply lucas (g := 3) [(2, 3), (3347, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3347, ?_⟩
      decide +kernel

theorem prime_27271 : Nat.Prime 27271 := by
  apply lucas (g := 6) [(2, 1), (3, 3), (5, 1), (101, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_101, ?_⟩
      decide +kernel

theorem prime_28631 : Nat.Prime 28631 := by
  apply lucas (g := 11) [(2, 1), (5, 1), (7, 1), (409, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_409, ?_⟩
      decide +kernel

theorem prime_29863 : Nat.Prime 29863 := by
  apply lucas (g := 10) [(2, 1), (3, 3), (7, 1), (79, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_79, ?_⟩
      decide +kernel

theorem prime_30223 : Nat.Prime 30223 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (23, 1), (73, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_73, ?_⟩
      decide +kernel

theorem prime_30941 : Nat.Prime 30941 := by
  apply lucas (g := 2) [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_33247 : Nat.Prime 33247 := by
  apply lucas (g := 5) [(2, 1), (3, 2), (1847, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_1847, ?_⟩
      decide +kernel

theorem prime_33629 : Nat.Prime 33629 := by
  apply lucas (g := 2) [(2, 2), (7, 1), (1201, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_1201, ?_⟩
      decide +kernel

theorem prime_35809 : Nat.Prime 35809 := by
  apply lucas (g := 13) [(2, 5), (3, 1), (373, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_373, ?_⟩
      decide +kernel

theorem prime_36229 : Nat.Prime 36229 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (3019, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_3019, ?_⟩
      decide +kernel

theorem prime_39679 : Nat.Prime 39679 := by
  apply lucas (g := 6) [(2, 1), (3, 1), (17, 1), (389, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_389, ?_⟩
      decide +kernel

theorem prime_41681 : Nat.Prime 41681 := by
  apply lucas (g := 3) [(2, 4), (5, 1), (521, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_521, ?_⟩
      decide +kernel

theorem prime_48413 : Nat.Prime 48413 := by
  apply lucas (g := 2) [(2, 2), (7, 2), (13, 1), (19, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel

theorem prime_50153 : Nat.Prime 50153 := by
  apply lucas (g := 3) [(2, 3), (6269, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_6269, ?_⟩
      decide +kernel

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

theorem prime_57223 : Nat.Prime 57223 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (11, 1), (17, 2)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_59281 : Nat.Prime 59281 := by
  apply lucas (g := 7) [(2, 4), (3, 1), (5, 1), (13, 1), (19, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel

theorem prime_59467 : Nat.Prime 59467 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel

theorem prime_61687 : Nat.Prime 61687 := by
  apply lucas (g := 6) [(2, 1), (3, 2), (23, 1), (149, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_149, ?_⟩
      decide +kernel

theorem prime_64063 : Nat.Prime 64063 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (3559, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_3559, ?_⟩
      decide +kernel

theorem prime_64901 : Nat.Prime 64901 := by
  apply lucas (g := 2) [(2, 2), (5, 2), (11, 1), (59, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel

theorem prime_65179 : Nat.Prime 65179 := by
  apply lucas (g := 2) [(2, 1), (3, 3), (17, 1), (71, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_71, ?_⟩
      decide +kernel

theorem prime_68749 : Nat.Prime 68749 := by
  apply lucas (g := 6) [(2, 2), (3, 1), (17, 1), (337, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_337, ?_⟩
      decide +kernel

theorem prime_75403 : Nat.Prime 75403 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (59, 1), (71, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel
    · refine ⟨prime_71, ?_⟩
      decide +kernel

theorem prime_75821 : Nat.Prime 75821 := by
  apply lucas (g := 2) [(2, 2), (5, 1), (17, 1), (223, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_223, ?_⟩
      decide +kernel

theorem prime_75883 : Nat.Prime 75883 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (12647, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_12647, ?_⟩
      decide +kernel

theorem prime_79333 : Nat.Prime 79333 := by
  apply lucas (g := 5) [(2, 2), (3, 1), (11, 1), (601, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_601, ?_⟩
      decide +kernel

theorem prime_80527 : Nat.Prime 80527 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (13421, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_13421, ?_⟩
      decide +kernel

theorem prime_92737 : Nat.Prime 92737 := by
  apply lucas (g := 5) [(2, 6), (3, 2), (7, 1), (23, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel

theorem prime_98179 : Nat.Prime 98179 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (16363, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_16363, ?_⟩
      decide +kernel

theorem prime_114689 : Nat.Prime 114689 := by
  apply lucas (g := 3) [(2, 14), (7, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel

theorem prime_129803 : Nat.Prime 129803 := by
  apply lucas (g := 2) [(2, 1), (64901, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_64901, ?_⟩
      decide +kernel

theorem prime_133993 : Nat.Prime 133993 := by
  apply lucas (g := 5) [(2, 3), (3, 2), (1861, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_1861, ?_⟩
      decide +kernel

theorem prime_137089 : Nat.Prime 137089 := by
  apply lucas (g := 11) [(2, 7), (3, 2), (7, 1), (17, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_139837 : Nat.Prime 139837 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (43, 1), (271, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_43, ?_⟩
      decide +kernel
    · refine ⟨prime_271, ?_⟩
      decide +kernel

theorem prime_148079 : Nat.Prime 148079 := by
  apply lucas (g := 7) [(2, 1), (7, 2), (1511, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_1511, ?_⟩
      decide +kernel

theorem prime_151643 : Nat.Prime 151643 := by
  apply lucas (g := 2) [(2, 1), (75821, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_75821, ?_⟩
      decide +kernel

theorem prime_172541 : Nat.Prime 172541 := by
  apply lucas (g := 7) [(2, 2), (5, 1), (8627, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_8627, ?_⟩
      decide +kernel

theorem prime_188107 : Nat.Prime 188107 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (107, 1), (293, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_107, ?_⟩
      decide +kernel
    · refine ⟨prime_293, ?_⟩
      decide +kernel

theorem prime_216569 : Nat.Prime 216569 := by
  apply lucas (g := 3) [(2, 3), (11, 1), (23, 1), (107, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_107, ?_⟩
      decide +kernel

theorem prime_249811 : Nat.Prime 249811 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (5, 1), (11, 1), (757, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_757, ?_⟩
      decide +kernel

theorem prime_274069 : Nat.Prime 274069 := by
  apply lucas (g := 2) [(2, 2), (3, 2), (23, 1), (331, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_331, ?_⟩
      decide +kernel

theorem prime_274177 : Nat.Prime 274177 := by
  apply lucas (g := 5) [(2, 8), (3, 2), (7, 1), (17, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_276593 : Nat.Prime 276593 := by
  apply lucas (g := 3) [(2, 4), (59, 1), (293, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel
    · refine ⟨prime_293, ?_⟩
      decide +kernel

theorem prime_291271 : Nat.Prime 291271 := by
  apply lucas (g := 15) [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (73, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_73, ?_⟩
      decide +kernel

theorem prime_295319 : Nat.Prime 295319 := by
  apply lucas (g := 13) [(2, 1), (149, 1), (991, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_149, ?_⟩
      decide +kernel
    · refine ⟨prime_991, ?_⟩
      decide +kernel

theorem prime_314063 : Nat.Prime 314063 := by
  apply lucas (g := 5) [(2, 1), (7, 1), (22433, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_22433, ?_⟩
      decide +kernel

theorem prime_319489 : Nat.Prime 319489 := by
  apply lucas (g := 23) [(2, 13), (3, 1), (13, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel

theorem prime_331769 : Nat.Prime 331769 := by
  apply lucas (g := 3) [(2, 3), (113, 1), (367, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_113, ?_⟩
      decide +kernel
    · refine ⟨prime_367, ?_⟩
      decide +kernel

theorem prime_339527 : Nat.Prime 339527 := by
  apply lucas (g := 10) [(2, 1), (11, 2), (23, 1), (61, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_61, ?_⟩
      decide +kernel

theorem prime_367867 : Nat.Prime 367867 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (107, 1), (191, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_107, ?_⟩
      decide +kernel
    · refine ⟨prime_191, ?_⟩
      decide +kernel

theorem prime_411197 : Nat.Prime 411197 := by
  apply lucas (g := 2) [(2, 2), (17, 1), (6047, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_6047, ?_⟩
      decide +kernel

theorem prime_415153 : Nat.Prime 415153 := by
  apply lucas (g := 5) [(2, 4), (3, 3), (31, 2)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel

theorem prime_470881 : Nat.Prime 470881 := by
  apply lucas (g := 7) [(2, 5), (3, 3), (5, 1), (109, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_109, ?_⟩
      decide +kernel

theorem prime_518411 : Nat.Prime 518411 := by
  apply lucas (g := 2) [(2, 1), (5, 1), (47, 1), (1103, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_47, ?_⟩
      decide +kernel
    · refine ⟨prime_1103, ?_⟩
      decide +kernel

theorem prime_536699 : Nat.Prime 536699 := by
  apply lucas (g := 2) [(2, 1), (149, 1), (1801, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_149, ?_⟩
      decide +kernel
    · refine ⟨prime_1801, ?_⟩
      decide +kernel

theorem prime_553309 : Nat.Prime 553309 := by
  apply lucas (g := 6) [(2, 2), (3, 1), (7, 2), (941, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_941, ?_⟩
      decide +kernel

theorem prime_628127 : Nat.Prime 628127 := by
  apply lucas (g := 5) [(2, 1), (314063, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_314063, ?_⟩
      decide +kernel

theorem prime_649657 : Nat.Prime 649657 := by
  apply lucas (g := 5) [(2, 3), (3, 2), (7, 1), (1289, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_1289, ?_⟩
      decide +kernel

theorem prime_778777 : Nat.Prime 778777 := by
  apply lucas (g := 5) [(2, 3), (3, 1), (37, 1), (877, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_877, ?_⟩
      decide +kernel

theorem prime_845309 : Nat.Prime 845309 := by
  apply lucas (g := 2) [(2, 2), (17, 1), (31, 1), (401, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_401, ?_⟩
      decide +kernel

theorem prime_943951 : Nat.Prime 943951 := by
  apply lucas (g := 6) [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (31, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel

theorem prime_1202501 : Nat.Prime 1202501 := by
  apply lucas (g := 2) [(2, 2), (5, 4), (13, 1), (37, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel

theorem prime_1380329 : Nat.Prime 1380329 := by
  apply lucas (g := 3) [(2, 3), (172541, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_172541, ?_⟩
      decide +kernel

theorem prime_1473221 : Nat.Prime 1473221 := by
  apply lucas (g := 2) [(2, 2), (5, 1), (7, 1), (17, 1), (619, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_619, ?_⟩
      decide +kernel

theorem prime_1491521 : Nat.Prime 1491521 := by
  apply lucas (g := 3) [(2, 6), (5, 1), (59, 1), (79, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel
    · refine ⟨prime_79, ?_⟩
      decide +kernel

theorem prime_1527893 : Nat.Prime 1527893 := by
  apply lucas (g := 2) [(2, 2), (17, 1), (22469, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_22469, ?_⟩
      decide +kernel

theorem prime_1715533 : Nat.Prime 1715533 := by
  apply lucas (g := 11) [(2, 2), (3, 1), (7, 1), (13, 1), (1571, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_1571, ?_⟩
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

theorem prime_2084051 : Nat.Prime 2084051 := by
  apply lucas (g := 2) [(2, 1), (5, 2), (41681, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_41681, ?_⟩
      decide +kernel

theorem prime_2252461 : Nat.Prime 2252461 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (173, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_173, ?_⟩
      decide +kernel

theorem prime_2405003 : Nat.Prime 2405003 := by
  apply lucas (g := 2) [(2, 1), (1202501, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_1202501, ?_⟩
      decide +kernel

theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas (g := 3) [(2, 16), (37, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel

theorem prime_3221017 : Nat.Prime 3221017 := by
  apply lucas (g := 5) [(2, 3), (3, 1), (103, 1), (1303, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_103, ?_⟩
      decide +kernel
    · refine ⟨prime_1303, ?_⟩
      decide +kernel

theorem prime_3350209 : Nat.Prime 3350209 := by
  apply lucas (g := 13) [(2, 6), (3, 1), (17449, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17449, ?_⟩
      decide +kernel

theorem prime_3495253 : Nat.Prime 3495253 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (291271, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_291271, ?_⟩
      decide +kernel

theorem prime_4027913 : Nat.Prime 4027913 := by
  apply lucas (g := 3) [(2, 3), (7, 1), (17, 1), (4231, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_4231, ?_⟩
      decide +kernel

theorem prime_4057649 : Nat.Prime 4057649 := by
  apply lucas (g := 3) [(2, 4), (7, 1), (36229, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_36229, ?_⟩
      decide +kernel

theorem prime_4335337 : Nat.Prime 4335337 := by
  apply lucas (g := 11) [(2, 3), (3, 3), (20071, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_20071, ?_⟩
      decide +kernel

theorem prime_5034929 : Nat.Prime 5034929 := by
  apply lucas (g := 6) [(2, 4), (109, 1), (2887, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_109, ?_⟩
      decide +kernel
    · refine ⟨prime_2887, ?_⟩
      decide +kernel

theorem prime_5235749 : Nat.Prime 5235749 := by
  apply lucas (g := 2) [(2, 2), (7, 2), (26713, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_26713, ?_⟩
      decide +kernel

theorem prime_5613799 : Nat.Prime 5613799 := by
  apply lucas (g := 15) [(2, 1), (3, 1), (179, 1), (5227, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_179, ?_⟩
      decide +kernel
    · refine ⟨prime_5227, ?_⟩
      decide +kernel

theorem prime_5736551 : Nat.Prime 5736551 := by
  apply lucas (g := 7) [(2, 1), (5, 2), (31, 1), (3701, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_3701, ?_⟩
      decide +kernel

theorem prime_6220567 : Nat.Prime 6220567 := by
  apply lucas (g := 5) [(2, 1), (3, 2), (11, 1), (89, 1), (353, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_89, ?_⟩
      decide +kernel
    · refine ⟨prime_353, ?_⟩
      decide +kernel

theorem prime_6700417 : Nat.Prime 6700417 := by
  apply lucas (g := 5) [(2, 7), (3, 1), (17449, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17449, ?_⟩
      decide +kernel

theorem prime_6922169 : Nat.Prime 6922169 := by
  apply lucas (g := 3) [(2, 3), (11, 2), (7151, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_7151, ?_⟩
      decide +kernel

theorem prime_7855009 : Nat.Prime 7855009 := by
  apply lucas (g := 11) [(2, 5), (3, 1), (7, 1), (11689, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_11689, ?_⟩
      decide +kernel

theorem prime_9318347 : Nat.Prime 9318347 := by
  apply lucas (g := 2) [(2, 1), (17, 1), (274069, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_274069, ?_⟩
      decide +kernel

theorem prime_9920257 : Nat.Prime 9920257 := by
  apply lucas (g := 11) [(2, 8), (3, 1), (12917, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_12917, ?_⟩
      decide +kernel

theorem prime_9959563 : Nat.Prime 9959563 := by
  apply lucas (g := 2) [(2, 1), (3, 2), (553309, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_553309, ?_⟩
      decide +kernel

theorem prime_13631489 : Nat.Prime 13631489 := by
  apply lucas (g := 15) [(2, 20), (13, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel

theorem prime_13981013 : Nat.Prime 13981013 := by
  apply lucas (g := 2) [(2, 2), (3495253, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3495253, ?_⟩
      decide +kernel

theorem prime_16679177 : Nat.Prime 16679177 := by
  apply lucas (g := 3) [(2, 3), (17, 1), (29, 1), (4229, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel
    · refine ⟨prime_4229, ?_⟩
      decide +kernel

theorem prime_20335849 : Nat.Prime 20335849 := by
  apply lucas (g := 37) [(2, 3), (3, 1), (13, 1), (65179, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_65179, ?_⟩
      decide +kernel

theorem prime_21534899 : Nat.Prime 21534899 := by
  apply lucas (g := 2) [(2, 1), (7, 1), (11, 1), (139837, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_139837, ?_⟩
      decide +kernel

theorem prime_24870017 : Nat.Prime 24870017 := by
  apply lucas (g := 3) [(2, 7), (331, 1), (587, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_331, ?_⟩
      decide +kernel
    · refine ⟨prime_587, ?_⟩
      decide +kernel

theorem prime_26114321 : Nat.Prime 26114321 := by
  apply lucas (g := 3) [(2, 4), (5, 1), (197, 1), (1657, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_197, ?_⟩
      decide +kernel
    · refine ⟨prime_1657, ?_⟩
      decide +kernel

theorem prime_27536591 : Nat.Prime 27536591 := by
  apply lucas (g := 11) [(2, 1), (5, 1), (431, 1), (6389, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_431, ?_⟩
      decide +kernel
    · refine ⟨prime_6389, ?_⟩
      decide +kernel

theorem prime_27962027 : Nat.Prime 27962027 := by
  apply lucas (g := 2) [(2, 1), (13981013, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13981013, ?_⟩
      decide +kernel

theorem prime_31078147 : Nat.Prime 31078147 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (11, 1), (470881, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_470881, ?_⟩
      decide +kernel

theorem prime_43069799 : Nat.Prime 43069799 := by
  apply lucas (g := 11) [(2, 1), (21534899, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_21534899, ?_⟩
      decide +kernel

theorem prime_45592577 : Nat.Prime 45592577 := by
  apply lucas (g := 3) [(2, 12), (11131, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11131, ?_⟩
      decide +kernel

theorem prime_49765687 : Nat.Prime 49765687 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (103, 1), (80527, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_103, ?_⟩
      decide +kernel
    · refine ⟨prime_80527, ?_⟩
      decide +kernel

theorem prime_60034763 : Nat.Prime 60034763 := by
  apply lucas (g := 2) [(2, 1), (73, 1), (411197, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_73, ?_⟩
      decide +kernel
    · refine ⟨prime_411197, ?_⟩
      decide +kernel

theorem prime_72133969 : Nat.Prime 72133969 := by
  apply lucas (g := 17) [(2, 4), (3, 1), (127, 1), (11833, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_127, ?_⟩
      decide +kernel
    · refine ⟨prime_11833, ?_⟩
      decide +kernel

theorem prime_75025837 : Nat.Prime 75025837 := by
  apply lucas (g := 2) [(2, 2), (3, 2), (2084051, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_2084051, ?_⟩
      decide +kernel

theorem prime_86074189 : Nat.Prime 86074189 := by
  apply lucas (g := 10) [(2, 2), (3, 1), (23, 1), (181, 1), (1723, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_181, ?_⟩
      decide +kernel
    · refine ⟨prime_1723, ?_⟩
      decide +kernel

theorem prime_100710959 : Nat.Prime 100710959 := by
  apply lucas (g := 13) [(2, 1), (17, 1), (997, 1), (2971, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_997, ?_⟩
      decide +kernel
    · refine ⟨prime_2971, ?_⟩
      decide +kernel

theorem prime_101055959 : Nat.Prime 101055959 := by
  apply lucas (g := 7) [(2, 1), (97, 1), (193, 1), (2699, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_97, ?_⟩
      decide +kernel
    · refine ⟨prime_193, ?_⟩
      decide +kernel
    · refine ⟨prime_2699, ?_⟩
      decide +kernel

theorem prime_149388689 : Nat.Prime 149388689 := by
  apply lucas (g := 3) [(2, 4), (2803, 1), (3331, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_2803, ?_⟩
      decide +kernel
    · refine ⟨prime_3331, ?_⟩
      decide +kernel

theorem prime_158881973 : Nat.Prime 158881973 := by
  apply lucas (g := 2) [(2, 2), (3371, 1), (11783, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3371, ?_⟩
      decide +kernel
    · refine ⟨prime_11783, ?_⟩
      decide +kernel

theorem prime_161084269 : Nat.Prime 161084269 := by
  apply lucas (g := 7) [(2, 2), (3, 3), (1491521, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_1491521, ?_⟩
      decide +kernel

theorem prime_161117729 : Nat.Prime 161117729 := by
  apply lucas (g := 3) [(2, 5), (5034929, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5034929, ?_⟩
      decide +kernel

theorem prime_167772161 : Nat.Prime 167772161 := by
  apply lucas (g := 3) [(2, 25), (5, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel

theorem prime_181456507 : Nat.Prime 181456507 := by
  apply lucas (g := 3) [(2, 1), (3, 2), (7, 2), (11, 1), (59, 1), (317, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel
    · refine ⟨prime_317, ?_⟩
      decide +kernel

theorem prime_201421919 : Nat.Prime 201421919 := by
  apply lucas (g := 17) [(2, 1), (100710959, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_100710959, ?_⟩
      decide +kernel

theorem prime_256035433 : Nat.Prime 256035433 := by
  apply lucas (g := 5) [(2, 3), (3, 1), (29, 1), (367867, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel
    · refine ⟨prime_367867, ?_⟩
      decide +kernel

theorem prime_281778433 : Nat.Prime 281778433 := by
  apply lucas (g := 5) [(2, 8), (3, 1), (13, 3), (167, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_167, ?_⟩
      decide +kernel

theorem prime_298777379 : Nat.Prime 298777379 := by
  apply lucas (g := 2) [(2, 1), (149388689, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_149388689, ?_⟩
      decide +kernel

theorem prime_333583541 : Nat.Prime 333583541 := by
  apply lucas (g := 2) [(2, 2), (5, 1), (16679177, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_16679177, ?_⟩
      decide +kernel

theorem prime_525050549 : Nat.Prime 525050549 := by
  apply lucas (g := 3) [(2, 2), (11, 1), (2687, 1), (4441, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_2687, ?_⟩
      decide +kernel
    · refine ⟨prime_4441, ?_⟩
      decide +kernel

theorem prime_557205791 : Nat.Prime 557205791 := by
  apply lucas (g := 7) [(2, 1), (5, 1), (937, 1), (59467, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_937, ?_⟩
      decide +kernel
    · refine ⟨prime_59467, ?_⟩
      decide +kernel

theorem prime_603867617 : Nat.Prime 603867617 := by
  apply lucas (g := 3) [(2, 5), (11, 1), (1715533, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_1715533, ?_⟩
      decide +kernel

theorem prime_611065913 : Nat.Prime 611065913 := by
  apply lucas (g := 3) [(2, 3), (1013, 1), (75403, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_1013, ?_⟩
      decide +kernel
    · refine ⟨prime_75403, ?_⟩
      decide +kernel

theorem prime_825753601 : Nat.Prime 825753601 := by
  apply lucas (g := 23) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel

theorem prime_927570647 : Nat.Prime 927570647 := by
  apply lucas (g := 5) [(2, 1), (67, 1), (6922169, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_67, ?_⟩
      decide +kernel
    · refine ⟨prime_6922169, ?_⟩
      decide +kernel

theorem prime_1009632977 : Nat.Prime 1009632977 := by
  apply lucas (g := 3) [(2, 4), (11, 1), (5736551, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_5736551, ?_⟩
      decide +kernel

theorem prime_1045429261 : Nat.Prime 1045429261 := by
  apply lucas (g := 6) [(2, 2), (3, 1), (5, 1), (59, 1), (295319, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel
    · refine ⟨prime_295319, ?_⟩
      decide +kernel

theorem prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas (g := 7) [(2, 21), (3, 1), (193, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_193, ?_⟩
      decide +kernel

theorem prime_1288941833 : Nat.Prime 1288941833 := by
  apply lucas (g := 3) [(2, 3), (161117729, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_161117729, ?_⟩
      decide +kernel

theorem prime_1933011229 : Nat.Prime 1933011229 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (161084269, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_161084269, ?_⟩
      decide +kernel

theorem prime_2937316727 : Nat.Prime 2937316727 := by
  apply lucas (g := 5) [(2, 1), (2833, 1), (518411, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_2833, ?_⟩
      decide +kernel
    · refine ⟨prime_518411, ?_⟩
      decide +kernel

theorem prime_3750803489 : Nat.Prime 3750803489 := by
  apply lucas (g := 3) [(2, 5), (9293, 1), (12613, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_9293, ?_⟩
      decide +kernel
    · refine ⟨prime_12613, ?_⟩
      decide +kernel

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas (g := 6) [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_719, ?_⟩
      decide +kernel
    · refine ⟨prime_16747, ?_⟩
      decide +kernel

theorem prime_5687413157 : Nat.Prime 5687413157 := by
  apply lucas (g := 2) [(2, 2), (353, 1), (4027913, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_353, ?_⟩
      decide +kernel
    · refine ⟨prime_4027913, ?_⟩
      decide +kernel

theorem prime_7420565177 : Nat.Prime 7420565177 := by
  apply lucas (g := 3) [(2, 3), (927570647, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_927570647, ?_⟩
      decide +kernel

theorem prime_9661881871 : Nat.Prime 9661881871 := by
  apply lucas (g := 11) [(2, 1), (3, 2), (5, 1), (127, 1), (845309, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_127, ?_⟩
      decide +kernel
    · refine ⟨prime_845309, ?_⟩
      decide +kernel

theorem prime_14433470273 : Nat.Prime 14433470273 := by
  apply lucas (g := 3) [(2, 6), (13, 1), (149, 1), (173, 1), (673, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_149, ?_⟩
      decide +kernel
    · refine ⟨prime_173, ?_⟩
      decide +kernel
    · refine ⟨prime_673, ?_⟩
      decide +kernel

theorem prime_18000928877 : Nat.Prime 18000928877 := by
  apply lucas (g := 5) [(2, 2), (7, 1), (173, 1), (541, 1), (6869, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_173, ?_⟩
      decide +kernel
    · refine ⟨prime_541, ?_⟩
      decide +kernel
    · refine ⟨prime_6869, ?_⟩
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

theorem prime_19614248183 : Nat.Prime 19614248183 := by
  apply lucas (g := 5) [(2, 1), (103, 1), (643, 1), (148079, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_103, ?_⟩
      decide +kernel
    · refine ⟨prime_643, ?_⟩
      decide +kernel
    · refine ⟨prime_148079, ?_⟩
      decide +kernel

theorem prime_38222840587 : Nat.Prime 38222840587 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (7, 1), (67, 1), (439, 1), (30941, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_67, ?_⟩
      decide +kernel
    · refine ⟨prime_439, ?_⟩
      decide +kernel
    · refine ⟨prime_30941, ?_⟩
      decide +kernel

theorem prime_52795084261 : Nat.Prime 52795084261 := by
  apply lucas (g := 11) [(2, 2), (3, 1), (5, 1), (15377, 1), (57223, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_15377, ?_⟩
      decide +kernel
    · refine ⟨prime_57223, ?_⟩
      decide +kernel

theorem prime_70525124609 : Nat.Prime 70525124609 := by
  apply lucas (g := 3) [(2, 21), (33629, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_33629, ?_⟩
      decide +kernel

theorem prime_122758743089 : Nat.Prime 122758743089 := by
  apply lucas (g := 3) [(2, 4), (23, 1), (333583541, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_333583541, ?_⟩
      decide +kernel

theorem prime_136210850357 : Nat.Prime 136210850357 := by
  apply lucas (g := 5) [(2, 2), (7, 1), (19, 1), (256035433, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_256035433, ?_⟩
      decide +kernel

theorem prime_140091319777 : Nat.Prime 140091319777 := by
  apply lucas (g := 10) [(2, 5), (3, 1), (2719, 1), (536699, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_2719, ?_⟩
      decide +kernel
    · refine ⟨prime_536699, ?_⟩
      decide +kernel

theorem prime_144007431017 : Nat.Prime 144007431017 := by
  apply lucas (g := 3) [(2, 3), (18000928877, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_18000928877, ?_⟩
      decide +kernel

theorem prime_159526159847 : Nat.Prime 159526159847 := by
  apply lucas (g := 5) [(2, 1), (397, 1), (3257, 1), (61687, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_397, ?_⟩
      decide +kernel
    · refine ⟨prime_3257, ?_⟩
      decide +kernel
    · refine ⟨prime_61687, ?_⟩
      decide +kernel

theorem prime_341852523707 : Nat.Prime 341852523707 := by
  apply lucas (g := 2) [(2, 1), (809, 1), (9011, 1), (23447, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_809, ?_⟩
      decide +kernel
    · refine ⟨prime_9011, ?_⟩
      decide +kernel
    · refine ⟨prime_23447, ?_⟩
      decide +kernel

theorem prime_391945459069 : Nat.Prime 391945459069 := by
  apply lucas (g := 2) [(2, 2), (3, 6), (19, 1), (23, 2), (43, 1), (311, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_43, ?_⟩
      decide +kernel
    · refine ⟨prime_311, ?_⟩
      decide +kernel

theorem prime_549121823099 : Nat.Prime 549121823099 := by
  apply lucas (g := 2) [(2, 1), (37, 1), (7420565177, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_7420565177, ?_⟩
      decide +kernel

theorem prime_733985329951 : Nat.Prime 733985329951 := by
  apply lucas (g := 3) [(2, 1), (3, 3), (5, 2), (23, 1), (37, 1), (131, 1), (4877, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_131, ?_⟩
      decide +kernel
    · refine ⟨prime_4877, ?_⟩
      decide +kernel

theorem prime_860444447189 : Nat.Prime 860444447189 := by
  apply lucas (g := 2) [(2, 2), (19, 1), (27271, 1), (415153, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_27271, ?_⟩
      decide +kernel
    · refine ⟨prime_415153, ?_⟩
      decide +kernel

theorem prime_864044586103 : Nat.Prime 864044586103 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (144007431017, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_144007431017, ?_⟩
      decide +kernel

theorem prime_1702556205293 : Nat.Prime 1702556205293 := by
  apply lucas (g := 2) [(2, 2), (98179, 1), (4335337, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_98179, ?_⟩
      decide +kernel
    · refine ⟨prime_4335337, ?_⟩
      decide +kernel

theorem prime_2297714915429 : Nat.Prime 2297714915429 := by
  apply lucas (g := 2) [(2, 2), (101, 1), (5687413157, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_101, ?_⟩
      decide +kernel
    · refine ⟨prime_5687413157, ?_⟩
      decide +kernel

theorem prime_2472278649937 : Nat.Prime 2472278649937 := by
  apply lucas (g := 5) [(2, 4), (3, 1), (19, 1), (109, 1), (24870017, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_109, ?_⟩
      decide +kernel
    · refine ⟨prime_24870017, ?_⟩
      decide +kernel

theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  apply lucas (g := 3) [(2, 39), (5, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  apply lucas (g := 3) [(2, 23), (503, 1), (1063, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_503, ?_⟩
      decide +kernel
    · refine ⟨prime_1063, ?_⟩
      decide +kernel

theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  apply lucas (g := 11) [(2, 33), (3, 1), (17, 1), (29, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel

theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  apply lucas (g := 2) [(2, 1), (7, 2), (47, 1), (101, 1), (27536591, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_47, ?_⟩
      decide +kernel
    · refine ⟨prime_101, ?_⟩
      decide +kernel
    · refine ⟨prime_27536591, ?_⟩
      decide +kernel

theorem prime_20756044900397 : Nat.Prime 20756044900397 := by
  apply lucas (g := 2) [(2, 2), (13, 1), (151, 1), (877, 1), (1487, 1), (2027, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_151, ?_⟩
      decide +kernel
    · refine ⟨prime_877, ?_⟩
      decide +kernel
    · refine ⟨prime_1487, ?_⟩
      decide +kernel
    · refine ⟨prime_2027, ?_⟩
      decide +kernel

theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  apply lucas (g := 5) [(2, 34), (3, 1), (17, 1), (29, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel

theorem prime_25991531462657 : Nat.Prime 25991531462657 := by
  apply lucas (g := 3) [(2, 29), (48413, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_48413, ?_⟩
      decide +kernel

theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  apply lucas (g := 7) [(2, 29), (5, 1), (11, 1), (19, 1), (137, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_137, ?_⟩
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

theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  apply lucas (g := 3) [(2, 3), (19, 1), (23, 1), (38222840587, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_23, ?_⟩
      decide +kernel
    · refine ⟨prime_38222840587, ?_⟩
      decide +kernel

theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  apply lucas (g := 33) [(2, 30), (3, 1), (5, 1), (7, 1), (17, 1), (79, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_79, ?_⟩
      decide +kernel

theorem prime_151977745250209 : Nat.Prime 151977745250209 := by
  apply lucas (g := 17) [(2, 5), (3, 2), (37, 1), (163, 1), (577, 1), (151643, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_163, ?_⟩
      decide +kernel
    · refine ⟨prime_577, ?_⟩
      decide +kernel
    · refine ⟨prime_151643, ?_⟩
      decide +kernel

theorem prime_157562074545739 : Nat.Prime 157562074545739 := by
  apply lucas (g := 2) [(2, 1), (3, 1), (67, 1), (391945459069, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_67, ?_⟩
      decide +kernel
    · refine ⟨prime_391945459069, ?_⟩
      decide +kernel

theorem prime_171080828048393 : Nat.Prime 171080828048393 := by
  apply lucas (g := 3) [(2, 3), (157, 1), (136210850357, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_157, ?_⟩
      decide +kernel
    · refine ⟨prime_136210850357, ?_⟩
      decide +kernel

theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  apply lucas (g := 2) [(2, 1), (3, 2), (18773, 1), (611065913, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_18773, ?_⟩
      decide +kernel
    · refine ⟨prime_611065913, ?_⟩
      decide +kernel

theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply lucas (g := 2) [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_127, ?_⟩
      decide +kernel
    · refine ⟨prime_50153, ?_⟩
      decide +kernel
    · refine ⟨prime_5613799, ?_⟩
      decide +kernel

theorem prime_1095981164658689 : Nat.Prime 1095981164658689 := by
  apply lucas (g := 3) [(2, 33), (7, 1), (11, 1), (1657, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_1657, ?_⟩
      decide +kernel

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas (g := 3) [(2, 11), (157, 1), (3853149761, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_157, ?_⟩
      decide +kernel
    · refine ⟨prime_3853149761, ?_⟩
      decide +kernel

theorem prime_1310674813532927 : Nat.Prime 1310674813532927 := by
  apply lucas (g := 5) [(2, 1), (37, 1), (59281, 1), (298777379, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_59281, ?_⟩
      decide +kernel
    · refine ⟨prime_298777379, ?_⟩
      decide +kernel

theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  apply lucas (g := 3) [(2, 31), (7, 1), (53, 1), (3019, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel
    · refine ⟨prime_3019, ?_⟩
      decide +kernel

theorem prime_2917004348489729 : Nat.Prime 2917004348489729 := by
  apply lucas (g := 3) [(2, 40), (7, 1), (379, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_379, ?_⟩
      decide +kernel

theorem prime_4335470026183321 : Nat.Prime 4335470026183321 := by
  apply lucas (g := 29) [(2, 3), (3, 1), (5, 1), (263, 1), (1831, 1), (75025837, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_263, ?_⟩
      decide +kernel
    · refine ⟨prime_1831, ?_⟩
      decide +kernel
    · refine ⟨prime_75025837, ?_⟩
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

theorem prime_69545110012857251 : Nat.Prime 69545110012857251 := by
  apply lucas (g := 2) [(2, 1), (5, 3), (379, 1), (733985329951, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_379, ?_⟩
      decide +kernel
    · refine ⟨prime_733985329951, ?_⟩
      decide +kernel

theorem prime_597714242805701377 : Nat.Prime 597714242805701377 := by
  apply lucas (g := 5) [(2, 8), (3, 1), (39679, 1), (19614248183, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_39679, ?_⟩
      decide +kernel
    · refine ⟨prime_19614248183, ?_⟩
      decide +kernel

theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply lucas (g := 2) [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_1439, ?_⟩
      decide +kernel
    · refine ⟨prime_3463, ?_⟩
      decide +kernel
    · refine ⟨prime_2937316727, ?_⟩
      decide +kernel

theorem prime_1529992420282859521 : Nat.Prime 1529992420282859521 := by
  apply lucas (g := 11) [(2, 45), (3, 1), (5, 1), (13, 1), (223, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_223, ?_⟩
      decide +kernel

theorem prime_2925414054537594563 : Nat.Prime 2925414054537594563 := by
  apply lucas (g := 2) [(2, 1), (53, 1), (24799, 1), (35809, 1), (31078147, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel
    · refine ⟨prime_24799, ?_⟩
      decide +kernel
    · refine ⟨prime_35809, ?_⟩
      decide +kernel
    · refine ⟨prime_31078147, ?_⟩
      decide +kernel

theorem prime_3603109844542291969 : Nat.Prime 3603109844542291969 := by
  apply lucas (g := 11) [(2, 19), (3, 1), (4363, 1), (525050549, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_4363, ?_⟩
      decide +kernel
    · refine ⟨prime_525050549, ?_⟩
      decide +kernel

theorem prime_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  apply lucas (g := 3) [(2, 57), (29, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel

theorem prime_6936765608574196933 : Nat.Prime 6936765608574196933 := by
  apply lucas (g := 2) [(2, 2), (3, 1), (339527, 1), (1702556205293, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_339527, ?_⟩
      decide +kernel
    · refine ⟨prime_1702556205293, ?_⟩
      decide +kernel

theorem prime_9097024474706080249 : Nat.Prime 9097024474706080249 := by
  apply lucas (g := 22) [(2, 3), (3, 2), (7, 2), (127, 1), (337, 1), (92737, 1), (649657, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_127, ?_⟩
      decide +kernel
    · refine ⟨prime_337, ?_⟩
      decide +kernel
    · refine ⟨prime_92737, ?_⟩
      decide +kernel
    · refine ⟨prime_649657, ?_⟩
      decide +kernel

theorem prime_39444871068016097947 : Nat.Prime 39444871068016097947 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (79333, 1), (1380329, 1), (60034763, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_79333, ?_⟩
      decide +kernel
    · refine ⟨prime_1380329, ?_⟩
      decide +kernel
    · refine ⟨prime_60034763, ?_⟩
      decide +kernel

theorem prime_69367656085741969331 : Nat.Prime 69367656085741969331 := by
  apply lucas (g := 2) [(2, 1), (5, 1), (6936765608574196933, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_6936765608574196933, ?_⟩
      decide +kernel

theorem prime_138735312171483938663 : Nat.Prime 138735312171483938663 := by
  apply lucas (g := 5) [(2, 1), (69367656085741969331, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_69367656085741969331, ?_⟩
      decide +kernel

theorem prime_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  apply lucas (g := 3) [(2, 61), (5, 1), (19, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel

theorem prime_701179711390136401921 : Nat.Prime 701179711390136401921 := by
  apply lucas (g := 37) [(2, 39), (3, 2), (5, 1), (7, 1), (67, 1), (223, 1), (271, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_67, ?_⟩
      decide +kernel
    · refine ⟨prime_223, ?_⟩
      decide +kernel
    · refine ⟨prime_271, ?_⟩
      decide +kernel

theorem prime_1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  apply lucas (g := 7) [(2, 67), (3, 2)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel

theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  apply lucas (g := 11) [(2, 36), (31, 1), (89, 1), (9318347, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_89, ?_⟩
      decide +kernel
    · refine ⟨prime_9318347, ?_⟩
      decide +kernel

theorem prime_3352259691276003929527 : Nat.Prime 3352259691276003929527 := by
  apply lucas (g := 3) [(2, 1), (3, 1), (7, 1), (127, 1), (991, 1), (628127, 1), (1009632977, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_127, ?_⟩
      decide +kernel
    · refine ⟨prime_991, ?_⟩
      decide +kernel
    · refine ⟨prime_628127, ?_⟩
      decide +kernel
    · refine ⟨prime_1009632977, ?_⟩
      decide +kernel

theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply lucas (g := 10) [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_188107, ?_⟩
      decide +kernel
    · refine ⟨prime_643620696810643, ?_⟩
      decide +kernel

theorem prime_12857380619375557476353 : Nat.Prime 12857380619375557476353 := by
  apply lucas (g := 3) [(2, 64), (17, 1), (41, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_41, ?_⟩
      decide +kernel

theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  apply lucas (g := 5) [(2, 33), (3, 1), (13, 1), (140091319777, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_140091319777, ?_⟩
      decide +kernel

theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  apply lucas (g := 3) [(2, 75), (5, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel

theorem prime_389591181597081096683521 : Nat.Prime 389591181597081096683521 := by
  apply lucas (g := 23) [(2, 54), (3, 1), (5, 1), (19, 1), (75883, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_75883, ?_⟩
      decide +kernel

theorem prime_2098175645990165400503737 : Nat.Prime 2098175645990165400503737 := by
  apply lucas (g := 10) [(2, 3), (3, 1), (47, 1), (53, 1), (26777, 1), (1310674813532927, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_47, ?_⟩
      decide +kernel
    · refine ⟨prime_53, ?_⟩
      decide +kernel
    · refine ⟨prime_26777, ?_⟩
      decide +kernel
    · refine ⟨prime_1310674813532927, ?_⟩
      decide +kernel

theorem prime_3398104303570002922938883 : Nat.Prime 3398104303570002922938883 := by
  apply lucas (g := 2) [(2, 1), (3, 2), (7, 1), (6220567, 1), (4335470026183321, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_6220567, ?_⟩
      decide +kernel
    · refine ⟨prime_4335470026183321, ?_⟩
      decide +kernel

theorem prime_4457323664018586376077313 : Nat.Prime 4457323664018586376077313 := by
  apply lucas (g := 5) [(2, 69), (3, 2), (839, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_839, ?_⟩
      decide +kernel

theorem prime_6450752615599935361908737 : Nat.Prime 6450752615599935361908737 := by
  apply lucas (g := 3) [(2, 73), (683, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_683, ?_⟩
      decide +kernel

theorem prime_7482850493766970889994241 : Nat.Prime 7482850493766970889994241 := by
  apply lucas (g := 21) [(2, 45), (3, 1), (5, 1), (11, 1), (1288941833, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_1288941833, ?_⟩
      decide +kernel

theorem prime_148716485470349179146170873 : Nat.Prime 148716485470349179146170873 := by
  apply lucas (g := 3) [(2, 3), (133993, 1), (138735312171483938663, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_133993, ?_⟩
      decide +kernel
    · refine ⟨prime_138735312171483938663, ?_⟩
      decide +kernel

theorem prime_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  apply lucas (g := 3) [(2, 79), (5, 2), (17, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_1204455993476722797657980929 : Nat.Prime 1204455993476722797657980929 := by
  apply lucas (g := 7) [(2, 49), (3, 1), (2531, 1), (281778433, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_2531, ?_⟩
      decide +kernel
    · refine ⟨prime_281778433, ?_⟩
      decide +kernel

theorem prime_2408911986953445595315961857 : Nat.Prime 2408911986953445595315961857 := by
  apply lucas (g := 11) [(2, 50), (3, 1), (2531, 1), (281778433, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_2531, ?_⟩
      decide +kernel
    · refine ⟨prime_281778433, ?_⟩
      decide +kernel

theorem prime_2634732075339197803231444993 : Nat.Prime 2634732075339197803231444993 := by
  apply lucas (g := 11) [(2, 67), (3, 1), (179, 1), (33247, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_179, ?_⟩
      decide +kernel
    · refine ⟨prime_33247, ?_⟩
      decide +kernel

theorem prime_4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 := by
  apply lucas (g := 3) [(2, 66), (7, 1), (7855009, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_7855009, ?_⟩
      decide +kernel

theorem prime_5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 := by
  apply lucas (g := 3) [(2, 84), (271, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_271, ?_⟩
      decide +kernel

theorem prime_6300047635658008393597059073 : Nat.Prime 6300047635658008393597059073 := by
  apply lucas (g := 11) [(2, 41), (3, 1), (37, 2), (216569, 1), (3221017, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_216569, ?_⟩
      decide +kernel
    · refine ⟨prime_3221017, ?_⟩
      decide +kernel

theorem prime_326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 := by
  apply lucas (g := 3) [(2, 42), (3581, 1), (20756044900397, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3581, ?_⟩
      decide +kernel
    · refine ⟨prime_20756044900397, ?_⟩
      decide +kernel

theorem prime_418871393262892659894964039733 : Nat.Prime 418871393262892659894964039733 := by
  apply lucas (g := 2) [(2, 2), (29, 1), (1721, 1), (2098175645990165400503737, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel
    · refine ⟨prime_1721, ?_⟩
      decide +kernel
    · refine ⟨prime_2098175645990165400503737, ?_⟩
      decide +kernel

theorem prime_520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 := by
  apply lucas (g := 3) [(2, 77), (13, 2), (20399, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_20399, ?_⟩
      decide +kernel

theorem prime_1443765874709062348345951911937 : Nat.Prime 1443765874709062348345951911937 := by
  apply lucas (g := 15) [(2, 74), (3, 4), (31, 1), (61, 1), (499, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_61, ?_⟩
      decide +kernel
    · refine ⟨prime_499, ?_⟩
      decide +kernel

theorem prime_14072902366596202965053244178433 : Nat.Prime 14072902366596202965053244178433 := by
  apply lucas (g := 3) [(2, 93), (7, 2), (29, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel

theorem prime_7316007754729683197725441917976577 : Nat.Prime 7316007754729683197725441917976577 := by
  apply lucas (g := 3) [(2, 96), (107, 1), (863, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_107, ?_⟩
      decide +kernel
    · refine ⟨prime_863, ?_⟩
      decide +kernel

theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  apply lucas (g := 3) [(2, 24), (31, 1), (2252461, 1), (1045429261, 1), (52795084261, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_2252461, ?_⟩
      decide +kernel
    · refine ⟨prime_1045429261, ?_⟩
      decide +kernel
    · refine ⟨prime_52795084261, ?_⟩
      decide +kernel

theorem prime_329244355096077565991935730125897729 : Nat.Prime 329244355096077565991935730125897729 := by
  apply lucas (g := 29) [(2, 104), (3, 1), (7, 1), (773, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_773, ?_⟩
      decide +kernel

theorem prime_357393347081793620781479724788482049 : Nat.Prime 357393347081793620781479724788482049 := by
  apply lucas (g := 3) [(2, 68), (17, 1), (31, 1), (2297714915429, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_31, ?_⟩
      decide +kernel
    · refine ⟨prime_2297714915429, ?_⟩
      decide +kernel

theorem prime_957162559180652779147348458365534081 : Nat.Prime 957162559180652779147348458365534081 := by
  apply lucas (g := 6) [(2, 7), (5, 1), (7, 2), (19, 1), (549121823099, 1), (2925414054537594563, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_549121823099, ?_⟩
      decide +kernel
    · refine ⟨prime_2925414054537594563, ?_⟩
      decide +kernel

theorem prime_9304595970494411110326649421962412033 : Nat.Prime 9304595970494411110326649421962412033 := by
  apply lucas (g := 3) [(2, 120), (7, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel

theorem prime_148481934042154969241780501829489000449 : Nat.Prime 148481934042154969241780501829489000449 := by
  apply lucas (g := 3) [(2, 90), (661, 1), (181456507, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_661, ?_⟩
      decide +kernel
    · refine ⟨prime_181456507, ?_⟩
      decide +kernel

theorem prime_246947940268608417020015902258307792897 : Nat.Prime 246947940268608417020015902258307792897 := by
  apply lucas (g := 3) [(2, 87), (13, 1), (122758743089, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_122758743089, ?_⟩
      decide +kernel

theorem prime_850705917302346158658436518579420528641 : Nat.Prime 850705917302346158658436518579420528641 := by
  apply lucas (g := 17) [(2, 127), (5, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel

theorem prime_985016348367230226078056532654006730753 : Nat.Prime 985016348367230226078056532654006730753 := by
  apply lucas (g := 5) [(2, 92), (3, 1), (7, 1), (17, 1), (557205791, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_557205791, ?_⟩
      decide +kernel

theorem prime_6195449970597928748332522715641578258433 : Nat.Prime 6195449970597928748332522715641578258433 := by
  apply lucas (g := 5) [(2, 88), (3, 3), (17, 1), (19, 1), (43, 1), (193, 1), (276593, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_43, ?_⟩
      decide +kernel
    · refine ⟨prime_193, ?_⟩
      decide +kernel
    · refine ⟨prime_276593, ?_⟩
      decide +kernel

theorem prime_76459067246115642538831634131564386844673 : Nat.Prime 76459067246115642538831634131564386844673 := by
  apply lucas (g := 3) [(2, 97), (3037, 1), (158881973, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3037, ?_⟩
      decide +kernel
    · refine ⟨prime_158881973, ?_⟩
      decide +kernel

theorem prime_3346902437331832346018436558958369334886401 : Nat.Prime 3346902437331832346018436558958369334886401 := by
  apply lucas (g := 3) [(2, 111), (5, 2), (11, 1), (19, 1), (251, 1), (983, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_251, ?_⟩
      decide +kernel
    · refine ⟨prime_983, ?_⟩
      decide +kernel

theorem prime_8453027931784477309850388309101819121893377 : Nat.Prime 8453027931784477309850388309101819121893377 := by
  apply lucas (g := 5) [(2, 101), (3, 1), (7, 1), (11, 1), (14433470273, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_14433470273, ?_⟩
      decide +kernel

theorem prime_111331351706159727817280425663664652445286401 : Nat.Prime 111331351706159727817280425663664652445286401 := by
  apply lucas (g := 31) [(2, 124), (3, 1), (5, 2), (7, 1), (13, 2), (59, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_59, ?_⟩
      decide +kernel

theorem prime_3032901347000164747248857685080177164813336577 : Nat.Prime 3032901347000164747248857685080177164813336577 := by
  apply lucas (g := 3) [(2, 147), (17, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_17, ?_⟩
      decide +kernel

theorem prime_4563438810603420826872624280490561141381005313 : Nat.Prime 4563438810603420826872624280490561141381005313 := by
  apply lucas (g := 3) [(2, 120), (3637, 1), (943951, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3637, ?_⟩
      decide +kernel
    · refine ⟨prime_943951, ?_⟩
      decide +kernel

theorem prime_308096120572890968848095925369777111595921440769 : Nat.Prime 308096120572890968848095925369777111595921440769 := by
  apply lucas (g := 3) [(2, 105), (67, 1), (30223, 1), (3750803489, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_67, ?_⟩
      decide +kernel
    · refine ⟨prime_30223, ?_⟩
      decide +kernel
    · refine ⟨prime_3750803489, ?_⟩
      decide +kernel

theorem prime_2230074519853062314153571827264836150598041600001 : Nat.Prime 2230074519853062314153571827264836150598041600001 := by
  apply lucas (g := 7) [(2, 149), (5, 5)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel

theorem prime_7751061099802522589358967058392886922693580423169 : Nat.Prime 7751061099802522589358967058392886922693580423169 := by
  apply lucas (g := 3) [(2, 19), (229, 1), (9920257, 1), (49765687, 1), (860444447189, 1), (151977745250209, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_229, ?_⟩
      decide +kernel
    · refine ⟨prime_9920257, ?_⟩
      decide +kernel
    · refine ⟨prime_49765687, ?_⟩
      decide +kernel
    · refine ⟨prime_860444447189, ?_⟩
      decide +kernel
    · refine ⟨prime_151977745250209, ?_⟩
      decide +kernel

theorem prime_287733134849521512021350451441018219494761719398401 : Nat.Prime 287733134849521512021350451441018219494761719398401 := by
  apply lucas (g := 13) [(2, 157), (3, 2), (5, 2), (7, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel

theorem prime_363618066009591119386121910507749518730588867002369 : Nat.Prime 363618066009591119386121910507749518730588867002369 := by
  apply lucas (g := 31) [(2, 145), (3, 1), (7, 1), (13, 1), (29863, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_13, ?_⟩
      decide +kernel
    · refine ⟨prime_29863, ?_⟩
      decide +kernel

theorem prime_2030912570882086247957711831528946513898296129355777 : Nat.Prime 2030912570882086247957711831528946513898296129355777 := by
  apply lucas (g := 13) [(2, 120), (3, 1), (7, 2), (19, 1), (283, 1), (1933011229, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_7, ?_⟩
      decide +kernel
    · refine ⟨prime_19, ?_⟩
      decide +kernel
    · refine ⟨prime_283, ?_⟩
      decide +kernel
    · refine ⟨prime_1933011229, ?_⟩
      decide +kernel

theorem prime_3836232386548105510567872577199319351015739156856833 : Nat.Prime 3836232386548105510567872577199319351015739156856833 := by
  apply lucas (g := 5) [(2, 135), (3, 1), (11, 1), (37, 1), (72133969, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_11, ?_⟩
      decide +kernel
    · refine ⟨prime_37, ?_⟩
      decide +kernel
    · refine ⟨prime_72133969, ?_⟩
      decide +kernel

theorem prime_13235038053749721162769301995307025251972223086886913 : Nat.Prime 13235038053749721162769301995307025251972223086886913 := by
  apply lucas (g := 7) [(2, 148), (3, 1), (193, 1), (64063, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_193, ?_⟩
      decide +kernel
    · refine ⟨prime_64063, ?_⟩
      decide +kernel

theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply lucas (g := 5) [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_9959563, ?_⟩
      decide +kernel
    · refine ⟨prime_761145015334071629, ?_⟩
      decide +kernel
    · refine ⟨prime_8717008205877092841673, ?_⟩
      decide +kernel

theorem prime_46842071212744845599962218807393559947324348854918184961 : Nat.Prime 46842071212744845599962218807393559947324348854918184961 := by
  apply lucas (g := 7) [(2, 135), (3, 1), (5, 1), (29, 1), (2472278649937, 1)] (by decide)
  · decide +kernel
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      decide +kernel
    · refine ⟨prime_3, ?_⟩
      decide +kernel
    · refine ⟨prime_5, ?_⟩
      decide +kernel
    · refine ⟨prime_29, ?_⟩
      decide +kernel
    · refine ⟨prime_2472278649937, ?_⟩
      decide +kernel

open UnitaryPerfectShiftSieve

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem valid_cons {m p q : ℕ} {F : Finset ℕ} {qs : List ℕ}
    (prime : q.Prime) (hne : q ≠ 2) (hd : ¬q ∣ m) (hs : q ∣ p+1)
    (cont : rejects m F q qs = true) : rejects m F p (q::qs) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨prime,hne,hd,hs⟩,cont⟩
theorem row_valid {m p e : ℕ} {F : Finset ℕ} {qs : List ℕ}
    (prime : p.Prime) (hne : p ≠ 2) (hd : ¬p ∣ m) (hs : p ∣ 2^e+1)
    (cont : rejects m F p qs = true) : valid m F (e,p,qs) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨prime,hne,hd,hs⟩,cont⟩

theorem row_5 : valid 1565001 spent (32, 6700417, [3350209, 5]) = true := by
  apply row_valid prime_6700417 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_3350209 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_6 : valid 1565001 spent (64, 274177, [137089, 5]) = true := by
  apply row_valid prime_274177 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_137089 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_7 : valid 1565001 spent (128, 59649589127497217, [733, 367, 23]) = true := by
  apply row_valid prime_59649589127497217 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_733 (by decide) (by decide) (by decide)
    apply valid_cons prime_367 (by decide) (by decide) (by decide)
    apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_8 : valid 1565001 spent (256, 1238926361552897, [206487726925483, 11621, 149, 5]) = true := by
  apply row_valid prime_1238926361552897 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_206487726925483 (by decide) (by decide) (by decide)
    apply valid_cons prime_11621 (by decide) (by decide) (by decide)
    apply valid_cons prime_149 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_9 : valid 1565001 spent (512, 2424833, [1259, 5]) = true := by
  apply row_valid prime_2424833 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_1259 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_10 : valid 1565001 spent (1024, 45592577, [23]) = true := by
  apply row_valid prime_45592577 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_11 : valid 1565001 spent (2048, 319489, [5]) = true := by
  apply row_valid prime_319489 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_12 : valid 1565001 spent (4096, 114689, [5]) = true := by
  apply row_valid prime_114689 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_13 : valid 1565001 spent (8192, 3603109844542291969, [5]) = true := by
  apply row_valid prime_3603109844542291969 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_14 : valid 1565001 spent (16384, 116928085873074369829035993834596371340386703423373313, [9661881871, 603867617, 13151, 137]) = true := by
  apply row_valid prime_116928085873074369829035993834596371340386703423373313 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_9661881871 (by decide) (by decide) (by decide)
    apply valid_cons prime_603867617 (by decide) (by decide) (by decide)
    apply valid_cons prime_13151 (by decide) (by decide) (by decide)
    apply valid_cons prime_137 (by decide) (by decide) (by decide)
    decide

theorem row_15 : valid 1565001 spent (32768, 1214251009, [5]) = true := by
  apply row_valid prime_1214251009 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_16 : valid 1565001 spent (65536, 825753601, [113, 19]) = true := by
  apply row_valid prime_825753601 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_113 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_17 : valid 1565001 spent (131072, 7751061099802522589358967058392886922693580423169, [5]) = true := by
  apply row_valid prime_7751061099802522589358967058392886922693580423169 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_18 : valid 1565001 spent (262144, 13631489, [5]) = true := by
  apply row_valid prime_13631489 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_19 : valid 1565001 spent (524288, 70525124609, [5]) = true := by
  apply row_valid prime_70525124609 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_21 : valid 1565001 spent (2097152, 4485296422913, [10487, 19]) = true := by
  apply row_valid prime_4485296422913 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_10487 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_22 : valid 1565001 spent (4194304, 64658705994591851009055774868504577, [227, 19]) = true := by
  apply row_valid prime_64658705994591851009055774868504577 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_227 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_23 : valid 1565001 spent (8388608, 167772161, [27962027, 7541, 419, 5]) = true := by
  apply row_valid prime_167772161 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_27962027 (by decide) (by decide) (by decide)
    apply valid_cons prime_7541 (by decide) (by decide) (by decide)
    apply valid_cons prime_419 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_25 : valid 1565001 spent (33554432, 25991531462657, [26114321, 19]) = true := by
  apply row_valid prime_25991531462657 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_26114321 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_26 : valid 1565001 spent (67108864, 76861124116481, [12810187352747, 37, 19]) = true := by
  apply row_valid prime_76861124116481 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_12810187352747 (by decide) (by decide) (by decide)
    apply valid_cons prime_37 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_27 : valid 1565001 spent (134217728, 151413703311361, [179, 5]) = true := by
  apply row_valid prime_151413703311361 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_179 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_28 : valid 1565001 spent (268435456, 1766730974551267606529, [5]) = true := by
  apply row_valid prime_1766730974551267606529 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_29 : valid 1565001 spent (536870912, 2405286912458753, [133627050692153, 199, 5]) = true := by
  apply row_valid prime_2405286912458753 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_133627050692153 (by decide) (by decide) (by decide)
    apply valid_cons prime_199 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_30 : valid 1565001 spent (1073741824, 1095981164658689, [5]) = true := by
  apply row_valid prime_1095981164658689 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_31 : valid 1565001 spent (2147483648, 46931635677864055013377, [3352259691276003929527, 159526159847, 201421919, 5]) = true := by
  apply row_valid prime_46931635677864055013377 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_3352259691276003929527 (by decide) (by decide) (by decide)
    apply valid_cons prime_159526159847 (by decide) (by decide) (by decide)
    apply valid_cons prime_201421919 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_32 : valid 1565001 spent (4294967296, 25409026523137, [12704513261569, 5]) = true := by
  apply row_valid prime_25409026523137 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_12704513261569 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_36 : valid 1565001 spent (68719476736, 2748779069441, [23]) = true := by
  apply row_valid prime_2748779069441 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_37 : valid 1565001 spent (137438953472, 701179711390136401921, [43069799, 5]) = true := by
  apply row_valid prime_701179711390136401921 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_43069799 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_38 : valid 1565001 spent (274877906944, 2917004348489729, [5]) = true := by
  apply row_valid prime_2917004348489729 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_39 : valid 1565001 spent (549755813888, 6300047635658008393597059073, [20335849, 5]) = true := by
  apply row_valid prime_6300047635658008393597059073 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_20335849 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_40 : valid 1565001 spent (1099511627776, 326895348124320718380574179329, [5]) = true := by
  apply row_valid prime_326895348124320718380574179329 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_42 : valid 1565001 spent (4398046511104, 1529992420282859521, [69545110012857251, 341852523707, 5235749, 5]) = true := by
  apply row_valid prime_1529992420282859521 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_69545110012857251 (by decide) (by decide) (by decide)
    apply valid_cons prime_341852523707 (by decide) (by decide) (by decide)
    apply valid_cons prime_5235749 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_43 : valid 1565001 spent (8796093022208, 7482850493766970889994241, [23339, 5]) = true := by
  apply row_valid prime_7482850493766970889994241 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23339 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_48 : valid 1565001 spent (281474976710656, 2408911986953445595315961857, [1204455993476722797657980929, 5]) = true := by
  apply row_valid prime_2408911986953445595315961857 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_1204455993476722797657980929 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_52 : valid 1565001 spent (4503599627370496, 389591181597081096683521, [29, 5]) = true := by
  apply row_valid prime_389591181597081096683521 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_29 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_55 : valid 1565001 spent (36028797018963968, 4179340454199820289, [5]) = true := by
  apply row_valid prime_4179340454199820289 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_58 : valid 1565001 spent (288230376151711744, 219055085875300925441, [157562074545739, 5]) = true := by
  apply row_valid prime_219055085875300925441 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_157562074545739 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_61 : valid 1565001 spent (2305843009213693952, 4057181540151185357230047233, [23]) = true := by
  apply row_valid prime_4057181540151185357230047233 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_62 : valid 1565001 spent (4611686018427387904, 12857380619375557476353, [101055959, 5]) = true := by
  apply row_valid prime_12857380619375557476353 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_101055959 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_63 : valid 1565001 spent (9223372036854775808, 1328165573307087716353, [9097024474706080249, 5]) = true := by
  apply row_valid prime_1328165573307087716353 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_9097024474706080249 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_64 : valid 1565001 spent (18446744073709551616, 2634732075339197803231444993, [39444871068016097947, 23]) = true := by
  apply row_valid prime_2634732075339197803231444993 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_39444871068016097947 (by decide) (by decide) (by decide)
    apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_65 : valid 1565001 spent (36893488147419103232, 357393347081793620781479724788482049, [5]) = true := by
  apply row_valid prime_357393347081793620781479724788482049 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_66 : valid 1565001 spent (73786976294838206464, 4457323664018586376077313, [597714242805701377, 21599, 5]) = true := by
  apply row_valid prime_4457323664018586376077313 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_597714242805701377 (by decide) (by decide) (by decide)
    apply valid_cons prime_21599 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_71 : valid 1565001 spent (2361183241434822606848, 6450752615599935361908737, [19]) = true := by
  apply row_valid prime_6450752615599935361908737 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_72 : valid 1565001 spent (4722366482869645213696, 1443765874709062348345951911937, [129803, 29, 5]) = true := by
  apply row_valid prime_1443765874709062348345951911937 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_129803 (by decide) (by decide) (by decide)
    apply valid_cons prime_29 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_73 : valid 1565001 spent (9444732965739290427392, 188894659314785808547841, [1473221, 19]) = true := by
  apply row_valid prime_188894659314785808547841 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_1473221 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_75 : valid 1565001 spent (37778931862957161709568, 520961043404985083798310879233, [37, 19]) = true := by
  apply row_valid prime_520961043404985083798310879233 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_37 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_77 : valid 1565001 spent (151115727451828646838272, 256896736668108699625062401, [23]) = true := by
  apply row_valid prime_256896736668108699625062401 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_81 : valid 1565001 spent (2417851639229258349412352, 5241902353849032101525979137, [19]) = true := by
  apply row_valid prime_5241902353849032101525979137 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_83 : valid 1565001 spent (9671406556917033397649408, 246947940268608417020015902258307792897, [957162559180652779147348458365534081, 331769, 5]) = true := by
  apply row_valid prime_246947940268608417020015902258307792897 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_957162559180652779147348458365534081 (by decide) (by decide) (by decide)
    apply valid_cons prime_331769 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_86 : valid 1565001 spent (77371252455336267181195264, 6195449970597928748332522715641578258433, [1109, 5]) = true := by
  apply row_valid prime_6195449970597928748332522715641578258433 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_1109 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_88 : valid 1565001 spent (309485009821345068724781056, 148481934042154969241780501829489000449, [5]) = true := by
  apply row_valid prime_148481934042154969241780501829489000449 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_90 : valid 1565001 spent (1237940039285380274899124224, 985016348367230226078056532654006730753, [23]) = true := by
  apply row_valid prime_985016348367230226078056532654006730753 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_91 : valid 1565001 spent (2475880078570760549798248448, 14072902366596202965053244178433, [3398104303570002922938883, 79, 5]) = true := by
  apply row_valid prime_14072902366596202965053244178433 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_3398104303570002922938883 (by decide) (by decide) (by decide)
    apply valid_cons prime_79 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_93 : valid 1565001 spent (9903520314283042199192993792, 7316007754729683197725441917976577, [418871393262892659894964039733, 59, 5]) = true := by
  apply row_valid prime_7316007754729683197725441917976577 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_418871393262892659894964039733 (by decide) (by decide) (by decide)
    apply valid_cons prime_59 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_94 : valid 1565001 spent (19807040628566084398385987584, 76459067246115642538831634131564386844673, [4057649, 5]) = true := by
  apply row_valid prime_76459067246115642538831634131564386844673 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_4057649 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_96 : valid 1565001 spent (79228162514264337593543950336, 8453027931784477309850388309101819121893377, [778777, 389, 5]) = true := by
  apply row_valid prime_8453027931784477309850388309101819121893377 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_778777 (by decide) (by decide) (by decide)
    apply valid_cons prime_389 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_99 : valid 1565001 spent (633825300114114700748351602688, 329244355096077565991935730125897729, [5]) = true := by
  apply row_valid prime_329244355096077565991935730125897729 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_103 : valid 1565001 spent (10141204801825835211973625643008, 308096120572890968848095925369777111595921440769, [5]) = true := by
  apply row_valid prime_308096120572890968848095925369777111595921440769 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_107 : valid 1565001 spent (162259276829213363391578010288128, 3346902437331832346018436558958369334886401, [6703, 419, 5]) = true := by
  apply row_valid prime_3346902437331832346018436558958369334886401 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_6703 (by decide) (by decide) (by decide)
    apply valid_cons prime_419 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_116 : valid 1565001 spent (83076749736557242056487941267521536, 4563438810603420826872624280490561141381005313, [29, 5]) = true := by
  apply row_valid prime_4563438810603420826872624280490561141381005313 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_29 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_117 : valid 1565001 spent (166153499473114484112975882535043072, 9304595970494411110326649421962412033, [157, 79, 5]) = true := by
  apply row_valid prime_9304595970494411110326649421962412033 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_157 (by decide) (by decide) (by decide)
    apply valid_cons prime_79 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_118 : valid 1565001 spent (332306998946228968225951765070086144, 2030912570882086247957711831528946513898296129355777, [1527893, 29, 5]) = true := by
  apply row_valid prime_2030912570882086247957711831528946513898296129355777 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_1527893 (by decide) (by decide) (by decide)
    apply valid_cons prime_29 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_122 : valid 1565001 spent (5316911983139663491615228241121378304, 111331351706159727817280425663664652445286401, [171080828048393, 864044586103, 89, 5]) = true := by
  apply row_valid prime_111331351706159727817280425663664652445286401 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_171080828048393 (by decide) (by decide) (by decide)
    apply valid_cons prime_864044586103 (by decide) (by decide) (by decide)
    apply valid_cons prime_89 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_125 : valid 1565001 spent (42535295865117307932921825928971026432, 850705917302346158658436518579420528641, [23]) = true := by
  apply row_valid prime_850705917302346158658436518579420528641 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_23 (by decide) (by decide) (by decide)
    decide

theorem row_132 : valid 1565001 spent (5444517870735015415413993718908291383296, 46842071212744845599962218807393559947324348854918184961, [739, 5]) = true := by
  apply row_valid prime_46842071212744845599962218807393559947324348854918184961 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_739 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_133 : valid 1565001 spent (10889035741470030830827987437816582766592, 3836232386548105510567872577199319351015739156856833, [86074189, 5]) = true := by
  apply row_valid prime_3836232386548105510567872577199319351015739156856833 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_86074189 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_142 : valid 1565001 spent (5575186299632655785383929568162090376495104, 363618066009591119386121910507749518730588867002369, [5]) = true := by
  apply row_valid prime_363618066009591119386121910507749518730588867002369 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_144 : valid 1565001 spent (22300745198530623141535718272648361505980416, 3032901347000164747248857685080177164813336577, [148716485470349179146170873, 2405003, 28631, 1193, 199, 5]) = true := by
  apply row_valid prime_3032901347000164747248857685080177164813336577 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_148716485470349179146170873 (by decide) (by decide) (by decide)
    apply valid_cons prime_2405003 (by decide) (by decide) (by decide)
    apply valid_cons prime_28631 (by decide) (by decide) (by decide)
    apply valid_cons prime_1193 (by decide) (by decide) (by decide)
    apply valid_cons prime_199 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_146 : valid 1565001 spent (89202980794122492566142873090593446023921664, 13235038053749721162769301995307025251972223086886913, [249811, 19]) = true := by
  apply row_valid prime_13235038053749721162769301995307025251972223086886913 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_249811 (by decide) (by decide) (by decide)
    apply valid_cons prime_19 (by decide) (by decide) (by decide)
    decide

theorem row_147 : valid 1565001 spent (178405961588244985132285746181186892047843328, 2230074519853062314153571827264836150598041600001, [3469, 5]) = true := by
  apply row_valid prime_2230074519853062314153571827264836150598041600001 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_3469 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

theorem row_150 : valid 1565001 spent (1427247692705959881058285969449495136382746624, 287733134849521512021350451441018219494761719398401, [68749, 5]) = true := by
  apply row_valid prime_287733134849521512021350451441018219494761719398401 (by decide) (by decide)
  · exact fermat_dvd (by decide +kernel)
  · apply valid_cons prime_68749 (by decide) (by decide) (by decide)
    apply valid_cons prime_5 (by decide) (by decide) (by decide)
    decide

open UnitaryPerfectShiftSieve

/-- Heights with an explicit Fermat-prime factor and a successor-divisor path
ending at one of the eight simple primes spent by the fixed core. -/
def excludedHeights : List ℕ := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90, 91, 93, 94, 96, 99, 103, 107, 116, 117, 118, 122, 125, 132, 133, 142, 144, 146, 147, 150]

/-- The prime shifts exclude every odd multiple of any corresponding power of two. -/
theorem exclude_heights {a b e k t : ℕ} {P : Finset ℕ} (ht : t ∈ excludedHeights)
    (hp : ∀ p ∈ P, p.Prime) (hf : ∀ p ∈ P, p ∉ spent)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*1565001*(∏ p ∈ P,p))
    (hk : Odd k) (ha : a = 2^t*k) : False := by
  have reject {p : ℕ} {qs : List ℕ} (hc : valid 1565001 spent (2^t,p,qs) = true) : False :=
    impossible_of_valid hp hf balance hc hk ha
  simp only [excludedHeights, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject row_5
  · exact reject row_6
  · exact reject row_7
  · exact reject row_8
  · exact reject row_9
  · exact reject row_10
  · exact reject row_11
  · exact reject row_12
  · exact reject row_13
  · exact reject row_14
  · exact reject row_15
  · exact reject row_16
  · exact reject row_17
  · exact reject row_18
  · exact reject row_19
  · exact reject row_21
  · exact reject row_22
  · exact reject row_23
  · exact reject row_25
  · exact reject row_26
  · exact reject row_27
  · exact reject row_28
  · exact reject row_29
  · exact reject row_30
  · exact reject row_31
  · exact reject row_32
  · exact reject row_36
  · exact reject row_37
  · exact reject row_38
  · exact reject row_39
  · exact reject row_40
  · exact reject row_42
  · exact reject row_43
  · exact reject row_48
  · exact reject row_52
  · exact reject row_55
  · exact reject row_58
  · exact reject row_61
  · exact reject row_62
  · exact reject row_63
  · exact reject row_64
  · exact reject row_65
  · exact reject row_66
  · exact reject row_71
  · exact reject row_72
  · exact reject row_73
  · exact reject row_75
  · exact reject row_77
  · exact reject row_81
  · exact reject row_83
  · exact reject row_86
  · exact reject row_88
  · exact reject row_90
  · exact reject row_91
  · exact reject row_93
  · exact reject row_94
  · exact reject row_96
  · exact reject row_99
  · exact reject row_103
  · exact reject row_107
  · exact reject row_116
  · exact reject row_117
  · exact reject row_118
  · exact reject row_122
  · exact reject row_125
  · exact reject row_132
  · exact reject row_133
  · exact reject row_142
  · exact reject row_144
  · exact reject row_146
  · exact reject row_147
  · exact reject row_150

end FermatShift
