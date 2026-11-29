import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Fermat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-!
Supporting lemmas for the computer-assisted exclusion of the odd powerful core
3^7 * 139^2 in Erdős problem 1052.

The first capacity declarations are reproduced from the upstream R8 reduction
at revision 4918c4f814ff3ec4767a43c27972d403a508dab4. The increasing-prefix
and suffix analysis follows @ubuwaits' interval method in §§12–14 of the
fixed-core notes at revision 3956165ebdbbe5920bf147a1d571025cce305579.

These are mathematical components of the interval verifier. This file does
not evaluate the eight finite search trees or declare the full exclusion.
-/


namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd


end Core19181Capacity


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


end FermatShift


/-!
# A compulsory terminal prime for the fixed core 3⁷·139²

For t > 1 and a = 2^t k with k odd, a prime divisor of the t-th Fermat
number consumes a factor of 3 in its successor. Its multiplicative order
and congruence restrict which nodes may serve as this prime. Its supply in
the binary seed prevents every prime in the residual set from using it in
a successor. The result holds for every remaining squarefree balance.
-/

namespace Core3139Terminal

-- The factor lemma is reproduced from the Erdős 1052 reduction
-- R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R3.
private theorem exists_prime_dvd_mod3_two : ∀ M : ℕ, M % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    have hM2 : 2 ≤ M := by omega
    by_cases hp : M.Prime
    · exact ⟨M, hp, dvd_refl M, hM⟩
    · obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 hM2 hp
      obtain ⟨b, rfl⟩ := ha
      have hb1 : 1 < b := by nlinarith
      have hbM : b < a * b := by nlinarith
      have hmul : (a % 3 * (b % 3)) % 3 = 2 := by rw [← Nat.mul_mod]; exact hM
      have ha3 : a % 3 = 2 ∨ b % 3 = 2 := by
        have htab : ∀ x y : Fin 3, (x.val * y.val) % 3 = 2 → x.val = 2 ∨ y.val = 2 := by decide
        exact htab ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ hmul
      rcases ha3 with ha2 | hb2
      · obtain ⟨q, hqp, hqa, hq2⟩ := ih a haM ha2
        exact ⟨q, hqp, hqa.trans (dvd_mul_right a b), hq2⟩
      · obtain ⟨q, hqp, hqb, hq2⟩ := ih b hbM hb2
        exact ⟨q, hqp, hqb.trans (dvd_mul_left b a), hq2⟩


private theorem not_dvd_residual {q : ℕ} (hq : q.Prime) (hq3 : q%3 = 2) : ¬q ∣ 1565001 := by
  rw [show (1565001:ℕ) = 3^4 * 139^2 by decide]
  intro h
  rcases hq.dvd_mul.mp h with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 139)).mp (hq.dvd_of_dvd_pow h)
    omega

/-- A terminal seed prime in the residual squarefree set, with its exact
multiplicative order, a full Fermat congruence, and an obligatory 3-charge. -/
theorem terminal_root {a b e t k : ℕ} {P : Finset ℕ}
    (ht : 1 < t) (hk : Odd k) (ha : a = 2^t*k)
    (hp : ∀ p ∈ P, p.Prime)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*1565001*(∏ p ∈ P,p)) :
    ∃ q ∈ P, q.Prime ∧ q ∣ Nat.fermatNumber t ∧ q ∣ 2^a+1 ∧ q%3=2 ∧
      3 ∣ q+1 ∧ orderOf (2 : ZMod q) = 2^(t+1) ∧ ∃ j, q = j*2^(t+2)+1 := by
  have hmod : Nat.fermatNumber t % 3 = 2 := by
    rw [Nat.fermatNumber_eq_prod_add_two]
    have d : 3 ∣ ∏ k ∈ Finset.range t, Nat.fermatNumber k :=
      Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr (by omega : 0 < t))
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d]
  obtain ⟨q,hq,hd,hq3⟩ := exists_prime_dvd_mod3_two _ hmod
  have hnb : q ≠ 2 := (Nat.odd_fermatNumber t).ne_two_of_dvd_nat hd
  have hD := not_dvd_residual hq hq3
  have anchor : Nat.fermatNumber t ∣ 2^a+1 := by
    rw [ha,pow_mul,Nat.fermatNumber]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^t)) 1
  have dseed := hd.trans anchor
  have d := ((dseed.mul_right (2^b)).mul_right (∏ p ∈ P, (p+1)))
  rw [balance] at d
  have member : q ∈ P := by
    rcases hq.dvd_mul.mp d with hx|hx
    · rcases hq.dvd_mul.mp hx with h2|hc
      · exact (hnb ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))).elim
      · exact (hD hc).elim
    · obtain ⟨p,hpP,hdp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hx
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hpP)).mp hdp]
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le hnb.symm⟩
  have : Fact q.Prime := ⟨hq⟩
  have ha1 : (2 : ZMod q)^(2^t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^t)+1) q).mpr hd
  have ho : orderOf (2 : ZMod q) = 2^(t+1) := by
    apply orderOf_eq_prime_pow
    · rw [ha1]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, ha1, neg_one_sq]
  exact ⟨q,member,hq,hd,dseed,hq3,by omega,ho,Nat.fermat_primeFactors_one_lt _ _ ht hq hd⟩

/-- A simple prime supplied by the binary seed cannot also divide any successor. -/
theorem seed_reserved {a b e D q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*D*(∏ p ∈ P,p))
    (hm : q ∈ P) (hne : q ≠ 2) (hD : ¬q ∣ D) (hseed : q ∣ 2^a+1) :
    ∀ p ∈ P, ¬q ∣ p+1 := by
  intro p hpm hd
  have qq := hp q hm
  have dx : q*q ∣ (2^a+1)*2^b*(∏ p ∈ P, (p+1)) :=
    Nat.mul_dvd_mul (hseed.mul_right _) (hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hpm))
  rw [balance] at dx
  have hprod : ∏ p ∈ P,p = q*(∏ p ∈ P.erase q,p) := (Finset.mul_prod_erase P _ hm).symm
  rw [hprod, ← mul_assoc, mul_comm (2^e*D) q, mul_assoc] at dx
  have dh : q ∣ (2^e*D)*(∏ p ∈ P.erase q,p) := Nat.dvd_of_mul_dvd_mul_left qq.pos dx
  rcases qq.dvd_mul.mp dh with h|h
  · rcases qq.dvd_mul.mp h with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq qq Nat.prime_two).mp (qq.dvd_of_dvd_pow h))
    · exact hD h
  · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff qq.prime _).mp h
    obtain ⟨hne',hr'⟩ := Finset.mem_erase.mp hr
    exact hne' ((Nat.prime_dvd_prime_iff_eq qq (hp r hr')).mp hdq).symm

/-- The prime of exact Fermat order has no remaining consumer in the shift forest. -/
theorem terminal_root_reserved {a b e t k : ℕ} {P : Finset ℕ}
    (ht : 1 < t) (hk : Odd k) (ha : a = 2^t*k)
    (hp : ∀ p ∈ P, p.Prime)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*1565001*(∏ p ∈ P,p)) :
    ∃ q ∈ P, q.Prime ∧ q ∣ Nat.fermatNumber t ∧ q ∣ 2^a+1 ∧ q%3=2 ∧
      3 ∣ q+1 ∧ orderOf (2 : ZMod q) = 2^(t+1) ∧
      (∃ j, q = j*2^(t+2)+1) ∧ ∀ p ∈ P, ¬q ∣ p+1 := by
  obtain ⟨q,hm,hq,hd,hseed,hq3,hcharge,hord,hform⟩ := terminal_root ht hk ha hp balance
  have hne : q ≠ 2 := (Nat.odd_fermatNumber t).ne_two_of_dvd_nat hd
  have hD := not_dvd_residual hq hq3
  exact ⟨q,hm,hq,hd,hseed,hq3,hcharge,hord,hform,seed_reserved hp balance hm hne hD hseed⟩

end Core3139Terminal


namespace Core3139Terminal

/-- Deleting a seed terminal removes its charge from the initial stock.
Since no other factor uses its prime, its copy on the right also cancels. -/
theorem erase_reserved {q c D : ℕ} {P : Finset ℕ} {weight : ℕ → ℕ}
    (hq : q.Prime) (hm : q ∈ P) (hc : 0 < c) (hcharge : c ∣ weight q)
    (reserved : ∀ p ∈ P.erase q, ¬q ∣ weight p)
    (stock : (∏ p ∈ P, weight p) ∣ (c*D)*(∏ p ∈ P,p)) :
    (∏ p ∈ P.erase q, weight p) ∣ D*(∏ p ∈ P.erase q,p) := by
  let L := ∏ p ∈ P.erase q, weight p
  let R := ∏ p ∈ P.erase q,p
  have hL : (∏ p ∈ P,weight p) = weight q * L := (Finset.mul_prod_erase P _ hm).symm
  have hR : (∏ p ∈ P,p) = q*R := (Finset.mul_prod_erase P _ hm).symm
  rw [hL,hR] at stock
  have d : c*L ∣ c*(q*(D*R)) := by
    rw [show c*(q*(D*R)) = (c*D)*(q*R) by ac_rfl]
    exact (Nat.mul_dvd_mul_right hcharge L).trans stock
  have div := Nat.dvd_of_mul_dvd_mul_left hc d
  have cop : Nat.Coprime L q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hq.prime weight).mp (show q ∣ ∏ p ∈ P.erase q,weight p from h)
    exact reserved p hp hd
  exact cop.dvd_of_dvd_mul_left div

/-- Stripping powers of two gives the odd capacity for every residual balance. -/
theorem odd_stock {a b e D : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*D*(∏ p ∈ P,p)) :
    (∏ p ∈ P, ordCompl[2] (p+1)) ∣ D*(∏ p ∈ P,p) := by
  have weight (A : Finset ℕ) : ordCompl[2] (∏ p ∈ A, (p+1)) = ∏ p ∈ A,ordCompl[2] (p+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hm ih => simp only [Finset.prod_insert hm, Nat.ordCompl_mul, ih]
  have incoming : (∏ p ∈ P,(p+1)) ∣ 2^e*(D*(∏ p ∈ P,p)) := by
    rw [← mul_assoc, ← balance]
    exact dvd_mul_left _ _
  have cap := Nat.ordCompl_dvd_ordCompl_of_dvd incoming 2
  rw [weight, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two] at cap
  exact cap.trans (Nat.ordCompl_dvd _ _)

/-- The other residual primes fit the original capacity with one copy of 3 deleted. -/
theorem erase_fermat_terminal {a b e t k : ℕ} {P : Finset ℕ}
    (ht : 1 < t) (hk : Odd k) (ha : a = 2^t*k)
    (hp : ∀ p ∈ P, p.Prime)
    (balance : (2^a+1)*2^b*(∏ p ∈ P, (p+1)) = 2^e*1565001*(∏ p ∈ P,p)) :
    ∃ q ∈ P, q ∣ Nat.fermatNumber t ∧ q % 3 = 2 ∧
      (∃ j, q = j*2^(t+2)+1) ∧
      (∏ p ∈ P.erase q,ordCompl[2] (p+1)) ∣ 521667*(∏ p ∈ P.erase q,p) := by
  obtain ⟨q,hm,hq,hd,_,hq3,hcharge,_,hform,hres⟩ := terminal_root_reserved ht hk ha hp balance
  refine ⟨q,hm,hd,hq3,hform,erase_reserved (c := 3) hq hm (by decide) ?_ ?_ ?_⟩
  · exact Nat.dvd_ordCompl_of_dvd_not_dvd hcharge (by decide)
  · intro p hpm h
    exact hres p (Finset.mem_of_mem_erase hpm) (h.trans (Nat.ordCompl_dvd _ _))
  · exact odd_stock balance

end Core3139Terminal


namespace Core3139Prefix

def eligible (q : ℕ) : Bool := decide (q % 3 = 2 ∧ q % 512 = 1)

structure State where
  previous : ℕ
  stock : ℕ
  num : ℕ
  den : ℕ
  seen : Bool

abbrev oddShift (q : ℕ) := ordCompl[2] (q+1)
abbrev twoShift (q : ℕ) := (q+1).factorization 2
abbrev Capacity (R : Finset ℕ) (D : ℕ) :=
  (∏ p ∈ R, oddShift p) ∣ D * ∏ p ∈ R, p

def take (s : State) (q : ℕ) : State :=
  ⟨q, s.stock / oddShift q * q, s.num * 2^twoShift q, s.den / oddShift q * q,
    s.seen || eligible q⟩

/-- Semantic invariant for an actual residual completion. The represented
ratio is allowed to be unreduced, just as it is in the exact interval code. -/
structure Model (track : Bool) (forbidden : Finset ℕ) (target : ℚ) (s : State)
    (R : Finset ℕ) : Prop where
  stock_pos : 0 < s.stock
  den_pos : 0 < s.den
  stock_dvd_den : s.stock ∣ s.den
  capacity : Capacity R s.stock
  members : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ ¬r ∣ s.stock ∧ r ∉ forbidden ∧ s.previous < r
  mass : (s.num : ℚ) / s.den * (∏ p ∈ R, (1 + 1 / (p : ℚ))) = target
  terminal : track = true → s.seen = false → ∃ r ∈ R, eligible r = true

/-- The new terminal early-return is valid for every prefix, including
interior prefixes whose stock already contains previously selected primes. -/
theorem terminal_exhaustion {F : Finset ℕ} {T : ℚ} {s : State} {R : Finset ℕ}
    (M : Model true F T s R) (hseen : s.seen = false) (h3 : ¬3 ∣ s.stock) : False := by
  obtain ⟨q,hq,he⟩ := M.terminal rfl hseen
  have residues : q % 3 = 2 ∧ q % 512 = 1 := of_decide_eq_true he
  have hcharge : 3 ∣ q+1 := by omega
  have hpart := Nat.dvd_ordCompl_of_dvd_not_dvd hcharge (by decide : ¬2 ∣ 3)
  have htotal : 3 ∣ s.stock * ∏ p ∈ R, p :=
    (hpart.trans (Finset.dvd_prod_of_mem (fun p : ℕ => oddShift p) hq)).trans M.capacity
  rcases Nat.prime_three.dvd_mul.mp htotal with h | h
  · exact h3 h
  · obtain ⟨r,hm,hr⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    exact (M.members r hm).2.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (M.members r hm).1).mp hr).symm

/-- The least element is a root in the sense of the R8 capacity theorem. -/
theorem first_root {R : Finset ℕ} {q : ℕ}
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R) (hle : ∀ r ∈ R,q ≤ r) :
    ∀ r ∈ R, ¬r ∣ q+1 := by
  have ho := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have h2 : 2 ∣ q+1 := by omega
  intro r hr hd
  have hc := (Nat.coprime_primes Nat.prime_two (hR r hr).1).mpr (hR r hr).2.symm
  have hb := Nat.le_of_dvd (by omega : 0 < q+1) (hc.mul_dvd_of_dvd_of_dvd h2 hd)
  have hm := hle r hr
  have hp := (hR q hq).1.two_le
  omega

/-- Exact natural-division split for both the stock and the program's
unreduced denominator. -/
theorem split_stock {d D n : ℕ} (hd : d ∣ D) (hD : D ∣ n) :
    D / d ∣ n / d := by
  obtain ⟨k,hk⟩ := hD
  obtain ⟨u,hu⟩ := hd
  by_cases h : d = 0
  · simp [h]
  · rw [hk,hu,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h),Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]
    exact dvd_mul_right _ _

private theorem mass_update {n den q : ℕ} (hden : 0 < den) (hq : 0 < q)
    (hd : oddShift q ∣ den) (hf : q+1 = 2^twoShift q * oddShift q) :
    ((n * 2^twoShift q : ℕ) : ℚ) / ((den / oddShift q * q : ℕ) : ℚ) =
      (n : ℚ)/den * (1+1/(q : ℚ)) := by
  have hdo : 0 < oddShift q := Nat.ordCompl_pos 2 (by omega : q+1≠0)
  have hpart : den / oddShift q * oddShift q = den := Nat.div_mul_cancel hd
  have hquot : 0 < den / oddShift q := Nat.div_pos (Nat.le_of_dvd hden hd) hdo
  have hdq : (0:ℚ) < (den / oddShift q : ℕ) := by exact_mod_cast hquot
  have hqq : (0:ℚ) < q := by exact_mod_cast hq
  have hdd : (0:ℚ) < den := by exact_mod_cast hden
  have he : ((den / oddShift q : ℕ) : ℚ) * oddShift q = den := by exact_mod_cast hpart
  have hs : (q:ℚ)+1 = (2:ℚ)^twoShift q * oddShift q := by exact_mod_cast hf
  push_cast
  field_simp
  rw [← he, hs]
  ring

/-- Every real completion has a child in increasing order, with the same
target abundancy, exact new stock, denominator, and terminal state. -/
theorem present_child {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State} {q : ℕ}
    (M : Model track F T s R) (hq : q ∈ R) (hle : ∀ r ∈ R, q ≤ r) :
    1 ≤ twoShift q ∧ oddShift q ∣ s.stock ∧ q+1 = 2^twoShift q * oddShift q ∧
    Model track F T (take s q) (R.erase q) := by
  have hp : ∀ r ∈ R, r.Prime ∧ r ≠ 2 := fun r hr => ⟨(M.members r hr).1,(M.members r hr).2.1⟩
  obtain ⟨hj,hd,hform⟩ := Core19181Capacity.root_form M.capacity hp hq (first_root hp hq hle)
  have hdDen := hd.trans M.stock_dvd_den
  have dq := (hp q hq).1.pos
  have dd := Nat.ordCompl_pos 2 (by omega : q+1≠0)
  have dS := Nat.div_pos (Nat.le_of_dvd M.stock_pos hd) dd
  have dN := Nat.div_pos (Nat.le_of_dvd M.den_pos hdDen) dd
  refine ⟨hj,hd,hform, ?_⟩
  constructor
  · exact Nat.mul_pos dS dq
  · exact Nat.mul_pos dN dq
  · exact Nat.mul_dvd_mul (split_stock hd M.stock_dvd_den) (dvd_refl q)
  · apply Core19181Capacity.take_root M.capacity hq
    exact (Nat.mul_div_cancel' hd).symm
  · intro r hr
    obtain ⟨hrq,hrR⟩ := Finset.mem_erase.mp hr
    obtain ⟨pr,p2,p3,nd,nF,_⟩ := M.members r hrR
    refine ⟨pr,p2,p3,?_,nF,lt_of_le_of_ne (hle r hrR) hrq.symm⟩
    change ¬r ∣ s.stock / oddShift q * q
    intro hx
    rcases pr.dvd_mul.mp hx with hc | hc
    · exact nd (hc.trans (Nat.div_dvd_of_dvd hd))
    · exact hrq ((Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hc)
  · change ((s.num * 2^twoShift q : ℕ):ℚ) / ((s.den / oddShift q*q : ℕ):ℚ) * _ = _
    rw [mass_update M.den_pos dq hdDen hform, mul_assoc,
      Finset.mul_prod_erase R (fun p : ℕ => 1+1/(p:ℚ)) hq]
    exact M.mass
  · intro htrack hseen
    change (s.seen || eligible q) = false at hseen
    have hs : s.seen = false := Bool.or_eq_false_iff.mp hseen |>.1
    have heq : eligible q = false := Bool.or_eq_false_iff.mp hseen |>.2
    obtain ⟨r,hr,hre⟩ := M.terminal htrack hs
    refine ⟨r,Finset.mem_erase.mpr ⟨?_,hr⟩,hre⟩
    rintro rfl
    simp [heq] at hre

/-- The integer rescaling at the beginning of interval_gap. -/
def start (D n den : ℕ) : State :=
  let s := D / D.gcd den
  ⟨1, D, n*s, den*s, false⟩

theorem start_model {track : Bool} {F R : Finset ℕ} {T : ℚ} {D n den : ℕ}
    (hD : 0<D) (hden : 0<den) (hcap : Capacity R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ ¬r ∣ D ∧ r ∉ F)
    (hmass : (n:ℚ)/den*(∏ p ∈ R, (1 + 1 / (p:ℚ))) = T)
    (hterm : track = true → ∃ r ∈ R, eligible r = true) : Model track F T (start D n den) R := by
  have hg : 0 < D.gcd den := Nat.gcd_pos_of_pos_left _ hD
  have hgD := Nat.gcd_dvd_left D den
  have hs : 0 < D / D.gcd den := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
  have rescaled : D ∣ den * (D / D.gcd den) := by
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right D den
    refine ⟨k,?_⟩
    calc
      den * (D / D.gcd den) = ((D.gcd den) * k) * (D / D.gcd den) := congrArg (· * _) hk
      _ = ((D.gcd den) * (D / D.gcd den)) * k := by ring
      _ = D*k := by rw [Nat.mul_div_cancel' hgD]
  refine ⟨hD,Nat.mul_pos hden hs,rescaled,hcap,?_,?_,fun h _ => hterm h⟩
  · intro r hr
    obtain ⟨pr,h2,h3,hdiv,hF⟩ := hR r hr
    exact ⟨pr,h2,h3,hdiv,hF,pr.one_lt⟩
  · change ((n * (D / D.gcd den) : ℕ):ℚ) / ((den * (D / D.gcd den) : ℕ):ℚ) * _ = T
    have hs' : ((D / D.gcd den : ℕ):ℚ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    rwa [mul_div_mul_right _ _ hs']

/-- A true nonempty completion generates one of the increasing prime-root
forms queried by the finite enumerator, before the suffix cutoff is applied. -/
theorem actual_step {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) (hne : R.Nonempty) :
    ∃ q ∈ R, s.previous < q ∧ q ∉ F ∧ q.Prime ∧
      1 ≤ twoShift q ∧ oddShift q ∣ s.stock ∧ q = 2^twoShift q * oddShift q - 1 ∧
      Model track F T (take s q) (R.erase q) := by
  let q := R.min' hne
  have hm : q ∈ R := Finset.min'_mem _ _
  obtain ⟨hj,hd,he,hchild⟩ := present_child M hm (fun r h => Finset.min'_le _ r h)
  obtain ⟨pr,_,_,_,nf,hl⟩ := M.members q hm
  exact ⟨q,hm,hl,nf,pr,hj,hd,by omega,hchild⟩

/-- Nonnegative remaining Euler factors justify the inclusive upper cutoff. -/
theorem reject_upper {track : Bool} {F R : Finset ℕ} {T H : ℚ} {s : State}
    (M : Model track F T s R) (hT : T < H) (hupper : H ≤ (s.num:ℚ)/s.den) : False := by
  have hprod : (1:ℚ) ≤ ∏ q ∈ R, (1+1/(q:ℚ)) := by
    apply Finset.one_le_prod
    intro q hq
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have nonneg : 0 ≤ (s.num:ℚ)/s.den := by positivity
  have hm := mul_le_mul_of_nonneg_left hprod nonneg
  rw [mul_one,M.mass] at hm
  linarith

/-- If the current prefix is deficient, an actual in-range completion is
nonempty, so the next-prime semantics applies. -/
theorem nonempty_of_deficient {track : Bool} {F R : Finset ℕ} {T L : ℚ} {s : State}
    (M : Model track F T s R) (hL : L ≤ T) (hdef : (s.num:ℚ)/s.den < L) : R.Nonempty := by
  by_contra hn
  have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have h := M.mass
  rw [he,Finset.prod_empty,mul_one] at h
  linarith

end Core3139Prefix



namespace Core3139Gap

def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
def fermatBases : List ℕ := [2,3,5]

/-- The weak screen may retain composites. Its only mathematical obligation
for completeness of the search is that no prime is discarded. -/
def passesScreen (n : ℕ) : Bool :=
  decide (n ∈ trialPrimes) ||
    (decide (2 ≤ n) && trialPrimes.all (fun p => decide (¬p ∣ n)) &&
      fermatBases.all (fun b => decide (FermatShift.fastPow b n (n-1) % n = 1)))

theorem prime_passesScreen {n : ℕ} (hn : n.Prime) : passesScreen n = true := by
  by_cases hm : n ∈ trialPrimes
  · simp [passesScreen,hm]
  have hsmall : ∀ p ∈ trialPrimes, Nat.Prime p := by decide
  have hbase : ∀ b ∈ fermatBases, b ∈ trialPrimes := by decide
  have nd {p : ℕ} (hp : p ∈ trialPrimes) : ¬p ∣ n := by
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq (hsmall p hp) hn).mp d
    exact hm (eq ▸ hp)
  simp only [passesScreen,hm,decide_false,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨hn.two_le,fun p hp => nd hp⟩,?_⟩
  intro b hb
  have hp := hbase b hb
  have hcop := (hsmall b hp).coprime_iff_not_dvd.mpr (nd hp)
  have f := Nat.ModEq.pow_card_sub_one_eq_one hn hcop
  have r := (FermatShift.fastPow_correct b n (n-1)).trans f
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn.one_lt] using r

end Core3139Gap


namespace Core3139Gap

/-- Fraction left after applying the inverse abundancy of the given nodes. -/
def survival : List ℕ → ℚ
  | [] => 1
  | q :: rest => (q : ℚ) / (q+1) * survival rest

def loss (path : List ℕ) : ℚ := 1 - survival path

/-- A chain follows one selected donor. The successor's shift is an even
multiple of its predecessor. A positive screen may accept extra composites. -/
inductive Path (screen : ℕ → Bool) : ℕ → List ℕ → Prop
  | nil (q : ℕ) : Path screen q []
  | cons {q p k : ℕ} {rest : List ℕ} (hp : screen p = true) (hk : 0 < k)
      (edge : p+1 = 2*k*q) (tail : Path screen p rest) : Path screen q (p::rest)

/-- Normalized coefficient used by the search at a root of size q. -/
def coefficient (screen : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0, _ => 2
  | d+1, q =>
    1 + max (1/3) (max
      (if screen (2*q-1) then coefficient screen d (2*q-1)/2 else 0)
      (if screen (4*q-1) then coefficient screen d (4*q-1)/4 else 0))

private theorem loss_cons (q : ℕ) (xs : List ℕ) :
    ((q:ℚ)+1) * loss (q::xs) = 1+(q:ℚ)*loss xs := by
  simp only [loss, survival]
  have h : (q:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem transfer {q p k : ℕ} {rest : List ℕ} {C : ℚ}
    (hk : 0 < k) (edge : p+1=2*k*q) (h : ((p:ℚ)+1)*loss (p::rest) ≤ C) :
    (q:ℚ)*loss (p::rest) ≤ C/(2*k) := by
  have he : ((p:ℚ)+1) = 2*(k:ℚ)*q := by exact_mod_cast edge
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((p:ℚ)+1)*loss (p::rest) := by rw [he]; ring
    _ ≤ C := h

theorem path_loss_two {screen : ℕ → Bool} {q : ℕ} {rest : List ℕ}
    (hp : Path screen q rest) : ((q:ℚ)+1)*loss (q::rest) ≤ 2 := by
  induction hp with
  | nil q => rw [loss_cons]; simp [loss,survival]
  | @cons q p k rest _ hk he _ ih =>
    rw [loss_cons]
    have h := transfer hk he ih
    have h' : (2:ℚ)/(2*k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      have : (1:ℚ) ≤ k := by exact_mod_cast hk
      linarith)
    linarith

/-- The path loss is bounded by the exact depth-dependent coefficient used
in the Python interval calculation. The depth may be any natural number. -/
theorem path_loss_coefficient {screen : ℕ → Bool} (d : ℕ) {q : ℕ} {rest : List ℕ}
    (hp : Path screen q rest) : ((q:ℚ)+1)*loss (q::rest) ≤ coefficient screen d q := by
  induction d generalizing q rest with
  | zero => exact path_loss_two hp
  | succ d ih =>
    rw [coefficient,loss_cons]
    apply add_le_add_right
    cases hp with
    | nil q =>
      simp only [loss, survival, sub_self, mul_zero]
      exact (by norm_num : (0:ℚ) ≤ 1/3).trans (le_max_left ..)
    | @cons q p k rest acc hk edge tail =>
      have step := transfer hk edge (ih tail)
      by_cases k1 : k=1
      · subst k
        have hq : 2*q-1 = p := by omega
        rw [hq,if_pos acc]
        apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
        simpa using step
      by_cases k2 : k=2
      · subst k
        have hq : 4*q-1 = p := by omega
        rw [hq,if_pos acc]
        apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
        norm_num at step ⊢
        exact step
      · have hn : 3 ≤ k := by omega
        have h := transfer hk edge (path_loss_two tail)
        apply (h.trans _).trans (le_max_left ..)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (by omega : 2*3 ≤ 1*(2*k))

end Core3139Gap

namespace Core3139Gap

/-- Exact integer numerator for a coefficient with denominator 12^d. -/
def coefficientNum (screen : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 2
  | d+1, q =>
    12^(d+1) + max (4 * 12^d) (max
      (if screen (2*q-1) then 6 * coefficientNum screen d (2*q-1) else 0)
      (if screen (4*q-1) then 3 * coefficientNum screen d (4*q-1) else 0))

theorem coefficientNum_eq (screen : ℕ → Bool) (d q : ℕ) :
    (coefficientNum screen d q : ℚ) = 12^d * coefficient screen d q := by
  induction d generalizing q with
  | zero => simp [coefficientNum, coefficient]
  | succ d ih =>
    have pos : 0 ≤ (12 : ℚ)^(d+1) := by positivity
    simp only [coefficientNum, coefficient, Nat.cast_add, Nat.cast_max,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_add, mul_one, mul_max_of_nonneg _ _ pos, mul_max_of_nonneg _ _ pos]
    congr 1
    apply congrArg₂ max
    · rw [pow_succ]; ring
    · apply congrArg₂ max
      · split <;> simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
          ih, pow_succ] <;> ring
      · split <;> simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
          ih, pow_succ] <;> ring

theorem coefficient_le_two (screen : ℕ → Bool) (d q : ℕ) :
    coefficient screen d q ≤ 2 := by
  induction d generalizing q with
  | zero => simp [coefficient]
  | succ d ih =>
    rw [coefficient]
    suffices max (1/3:ℚ) (max
        (if screen (2*q-1) then coefficient screen d (2*q-1)/2 else 0)
        (if screen (4*q-1) then coefficient screen d (4*q-1)/4 else 0)) ≤ 1 by linarith
    apply max_le (by norm_num)
    apply max_le
    · split
      · linarith [ih (2*q-1)]
      · norm_num
    · split
      · linarith [ih (4*q-1)]
      · norm_num

/-- A union bound for finite packs of disjoint paths. The inverse-abundancy
product of the forest is the product of the path survivals. -/
theorem survival_nonneg (xs : List ℕ) : 0 ≤ survival xs := by
  induction xs with
  | nil => simp [survival]
  | cons q xs ih => simp only [survival]; positivity

theorem survival_le_one (xs : List ℕ) : survival xs ≤ 1 := by
  induction xs with
  | nil => simp [survival]
  | cons q xs ih =>
    rw [survival]
    calc
      _ ≤ (q:ℚ)/(q+1)*1 := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 1 := by rw [mul_one, div_le_iff₀ (by positivity)]; linarith

theorem loss_append_le (xs ys : List ℕ) : loss (xs++ys) ≤ loss xs + loss ys := by
  have prod (X : List ℕ) : survival (X++ys) = survival X * survival ys := by
    induction X with
    | nil => simp [survival]
    | cons q X ih => simp [survival,ih,mul_assoc]
  simp only [loss,prod]
  nlinarith [mul_nonneg (sub_nonneg.mpr (survival_le_one xs)) (sub_nonneg.mpr (survival_le_one ys))]

theorem forest_loss_le (paths : List (List ℕ)) :
    loss paths.flatten ≤ (paths.map loss).sum := by
  induction paths with
  | nil => simp [loss,survival]
  | cons path paths ih =>
    simpa using (loss_append_le path paths.flatten).trans (add_le_add_right ih (loss path))

end Core3139Gap


namespace Core3139Gap

/-- A root has no selected predecessor inside the current set. -/
def forestRoots (g : ℕ → ℕ) (R : Finset ℕ) : Finset ℕ :=
  R.filter fun q => g q ∉ R

private theorem mem_roots {g : ℕ → ℕ} {R : Finset ℕ} {q : ℕ} :
    q ∈ forestRoots g R ↔ q ∈ R ∧ g q ∉ R := Finset.mem_filter

private theorem partition_aux (g : ℕ → ℕ) (Path : ℕ → List ℕ → Prop)
    (nil : ∀ q, Path q []) : ∀ (n : ℕ) (R : Finset ℕ), R.card = n →
    (∀ p ∈ R, g p ∈ R → g p < p) →
    (∀ p ∈ R, ∀ x ∈ R, g p ∈ R → g p = g x → p = x) →
    (∀ p ∈ R, g p ∈ R → ∀ xs, Path p xs → Path (g p) (p :: xs)) →
    ∃ tails : ℕ → List ℕ,
      (∀ q ∈ forestRoots g R, Path q (tails q)) ∧
      ∀ {M : Type} [CommMonoid M] (w : ℕ → M),
        ∏ p ∈ R, w p = ∏ q ∈ forestRoots g R, ((q :: tails q).map w).prod := by
  classical
  intro n
  induction n with
  | zero =>
    intro R hR _ _ _
    rw [Finset.card_eq_zero.mp hR]
    exact ⟨fun _ => [], by simp [forestRoots], by simp [forestRoots]⟩
  | succ n ih =>
    intro R hcard hlt hinj hstep
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    let q := R.min' hne
    have hq : q ∈ R := Finset.min'_mem _ _
    have hgq : g q ∉ R := fun h =>
      (not_lt_of_ge (Finset.min'_le _ _ h)) (hlt q hq h)
    have hqr : q ∈ forestRoots g R := mem_roots.mpr ⟨hq,hgq⟩
    let A := (forestRoots g R).erase q
    obtain ⟨t, hpath, hprod⟩ := ih (R.erase q)
      (by rw [Finset.card_erase_of_mem hq,hcard]; rfl)
      (fun p hp hg => hlt p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hg))
      (fun p hp x hx hg he => hinj p (Finset.mem_of_mem_erase hp)
        x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hg) he)
      (fun p hp hg => hstep p (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hg))
    have old {x : ℕ} (hx : x ∈ A) : x ∈ forestRoots g (R.erase q) := by
      obtain ⟨hxq,hroot⟩ := Finset.mem_erase.mp hx
      obtain ⟨hR, hg⟩ := mem_roots.mp hroot
      exact mem_roots.mpr ⟨Finset.mem_erase.mpr ⟨hxq,hR⟩, fun h => hg (Finset.mem_of_mem_erase h)⟩
    by_cases child : ∃ p ∈ R, g p = q
    · obtain ⟨p,hp,hgp⟩ := child
      have hgpR : g p ∈ R := hgp ▸ hq
      have hpq : p ≠ q := by
        have := hlt p hp hgpR
        omega
      have hpr : p ∈ forestRoots g (R.erase q) := mem_roots.mpr
        ⟨Finset.mem_erase.mpr ⟨hpq,hp⟩, fun h => (Finset.ne_of_mem_erase h) hgp⟩
      have hnot : p ∉ A := fun h => (mem_roots.mp (Finset.mem_of_mem_erase h)).2 hgpR
      have hset : forestRoots g (R.erase q) = insert p A := by
        ext x
        constructor
        · intro hx
          obtain ⟨he,hg⟩ := mem_roots.mp hx
          obtain ⟨hxq,hR⟩ := Finset.mem_erase.mp he
          by_cases hgx : g x = q
          · exact Finset.mem_insert.mpr (Or.inl (hinj x hR p hp (hgx ▸ hq) (hgx.trans hgp.symm)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
              ⟨hxq,mem_roots.mpr ⟨hR,fun h => hg (Finset.mem_erase.mpr ⟨hgx,h⟩)⟩⟩))
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hpr
          · exact old hx
      let t' (x : ℕ) := if x = q then p :: t p else t x
      refine ⟨t', ?_, ?_⟩
      · intro x hx
        by_cases h : x = q
        · subst x
          simpa [t',hgp] using hstep p hp hgpR (t p) (hpath p hpr)
        · simpa [t',h] using hpath x (old (Finset.mem_erase.mpr ⟨h,hx⟩))
      · intro M inst w
        have hA : ∏ x ∈ A, ((x :: t x).map w).prod =
            ∏ x ∈ A, ((x :: t' x).map w).prod := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [t',Finset.ne_of_mem_erase hx]
        rw [← Finset.mul_prod_erase R w hq, hprod w, hset, Finset.prod_insert hnot,
          ← Finset.mul_prod_erase (forestRoots g R) (fun x => ((x :: t' x).map w).prod) hqr]
        change w q * (((p :: t p).map w).prod * _) = ((q :: t' q).map w).prod * _
        rw [hA]
        simp [t',A,mul_assoc]
    · have hset : forestRoots g (R.erase q) = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨he,hg⟩ := mem_roots.mp hx
          obtain ⟨hxq,hR⟩ := Finset.mem_erase.mp he
          exact Finset.mem_erase.mpr ⟨hxq,mem_roots.mpr ⟨hR,fun h =>
            hg (Finset.mem_erase.mpr ⟨fun eq => child ⟨x,hR,eq⟩,h⟩)⟩⟩
        · exact old
      let t' (x : ℕ) := if x = q then [] else t x
      refine ⟨t', ?_, ?_⟩
      · intro x hx
        by_cases h : x = q
        · subst x
          simpa [t'] using nil q
        · simpa [t',h] using hpath x (old (Finset.mem_erase.mpr ⟨h,hx⟩))
      · intro M inst w
        have hA : ∏ x ∈ A, ((x :: t x).map w).prod =
            ∏ x ∈ A, ((x :: t' x).map w).prod := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [t',Finset.ne_of_mem_erase hx]
        rw [← Finset.mul_prod_erase R w hq, hprod w, hset, hA,
          ← Finset.mul_prod_erase (forestRoots g R) (fun x => ((x :: t' x).map w).prod) hqr]
        simp [t',A]

/-- The unique-child property partitions the finite forest into paths starting at
its roots. Their lists factor the product of any commutative-monoid weight. -/
theorem forest_partition (g : ℕ → ℕ) (R : Finset ℕ) (Path : ℕ → List ℕ → Prop)
    (nil : ∀ q, Path q [])
    (strict : ∀ p ∈ R, g p ∈ R → g p < p)
    (unique : ∀ p ∈ R, ∀ x ∈ R, g p ∈ R → g p = g x → p = x)
    (step : ∀ p ∈ R, g p ∈ R → ∀ xs, Path p xs → Path (g p) (p :: xs)) :
    ∃ tails : ℕ → List ℕ,
      (∀ q ∈ forestRoots g R, Path q (tails q)) ∧
      ∀ {M : Type} [CommMonoid M] (w : ℕ → M),
        ∏ p ∈ R, w p = ∏ q ∈ forestRoots g R, ((q :: tails q).map w).prod :=
  partition_aux g Path nil R.card R rfl strict unique step

end Core3139Gap


namespace Core3139Gap

private theorem survival_unit (xs : List ℕ) : 0 ≤ survival xs ∧ survival xs ≤ 1 := by
  induction xs with
  | nil => simp [survival]
  | cons q xs ih =>
    have hq : 0 ≤ (q:ℚ) / (q+1) := by positivity
    have hu : (q:ℚ)/(q+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨mul_nonneg hq ih.1, (mul_le_mul_of_nonneg_right hu ih.1).trans (by simpa using ih.2)⟩

private theorem survival_eq_product (xs : List ℕ) :
    survival xs = (xs.map (fun p : ℕ => (p:ℚ)/(p+1))).prod := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [survival,ih]

private theorem loss_product (s : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) :
    1 - ∏ q ∈ s, w q ≤ ∑ q ∈ s, (1 - w q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    have hP : ∏ p ∈ s, w p ≤ 1 := Finset.prod_le_one
      (fun p _ => (hw p).1) (fun p _ => (hw p).2)
    have H := mul_nonneg (sub_nonneg.mpr (hw q).2) (sub_nonneg.mpr hP)
    linarith

/-- A predecessor map with at most one child at each vertex bounds the total
loss of inverse abundancy by the sum of the individual root charges. -/
theorem forest_loss (R : Finset ℕ) (g : ℕ → ℕ) (screen : ℕ → Bool) (d : ℕ)
    (strict : ∀ p ∈ R, g p ∈ R → g p < p)
    (unique : ∀ p ∈ R, ∀ x ∈ R, g p ∈ R → g p = g x → p = x)
    (accept : ∀ p ∈ R, screen p = true)
    (edge : ∀ p ∈ R, g p ∈ R → ∃ k : ℕ, 0 < k ∧ p+1 = 2*k*(g p)) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤
      ∑ q ∈ forestRoots g R, coefficient screen d q / ((q:ℚ)+1) := by
  have step (p : ℕ) (hp : p ∈ R) (hg : g p ∈ R) (xs : List ℕ)
      (tail : Path screen p xs) : Path screen (g p) (p::xs) := by
    obtain ⟨k, hk, he⟩ := edge p hp hg
    exact .cons (accept p hp) hk he tail
  obtain ⟨tails,paths,weights⟩ := forest_partition g R (Path screen)
    (Path.nil (screen := screen)) strict unique step
  calc
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) =
        1 - ∏ q ∈ forestRoots g R, survival (q::tails q) := by
      rw [weights (fun p : ℕ => (p:ℚ)/(p+1))]
      simp_rw [survival_eq_product]
    _ ≤ ∑ q ∈ forestRoots g R, (1 - survival (q::tails q)) :=
      loss_product _ _ (fun q => survival_unit _)
    _ ≤ ∑ q ∈ forestRoots g R, coefficient screen d q / ((q:ℚ)+1) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      change loss (q::tails q) ≤ _
      apply (le_div_iff₀ (by positivity)).mpr
      simpa only [mul_comm] using path_loss_coefficient d (paths q hq)

/-- Canonical roots are exactly the nodes whose shift has no prime donor in
the residual set. The donor selection follows the construction in reduction
Erdos1052.erdos_1052.R2.H2.R8. -/
theorem root_loss (R : Finset ℕ) (screen : ℕ → Bool) (d : ℕ)
    (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (unique : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    (accept : ∀ p ∈ R, screen p = true) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤
      ∑ q ∈ R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1),
        coefficient screen d q / ((q:ℚ)+1) := by
  classical
  let g (q : ℕ) := if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g,dif_pos h] using Classical.choose_spec h
  have dvd {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g,dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have edge (p : ℕ) (h : p ∈ R) (hg : g p ∈ R) : ∃ k : ℕ, 0 < k ∧ p+1 = 2*k*g p := by
    have hd : 2 ∣ p+1 := by
      rcases (hp p h).1.eq_two_or_odd with he | ho
      · exact ((hp p h).2 he).elim
      · omega
    have hcop := (Nat.coprime_primes Nat.prime_two (hp _ hg).1).mpr (hp _ hg).2.symm
    obtain ⟨k,hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd (dvd hg)
    refine ⟨k, ?_, ?_⟩
    · by_contra! z
      simp [Nat.eq_zero_of_le_zero z] at hk
    · rw [hk]
      ac_rfl
  have strict (p : ℕ) (h : p ∈ R) (hg : g p ∈ R) : g p < p := by
    obtain ⟨k,hk,he⟩ := edge p h hg
    have H : 2 * g p ≤ p+1 := by
      rw [he, Nat.mul_right_comm 2 k (g p)]
      exact Nat.le_mul_of_pos_right _ hk
    have := (hp _ hg).1.two_le
    omega
  have hu (p : ℕ) (h : p ∈ R) (x : ℕ) (hx : x ∈ R) (hg : g p ∈ R)
      (he : g p = g x) : p = x :=
    unique _ hg p h x hx (dvd hg) (by rw [he]; exact dvd (he ▸ hg))
  have roots : forestRoots g R = R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q+1) := by
    ext q
    simp only [forestRoots,Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun h => hg (g q) h (dvd h)⟩
  simpa only [roots] using forest_loss R g screen d strict hu accept edge

end Core3139Gap


namespace Core3139Gap

/-- A cap-m donor bag can be bounded without trusting a heap implementation.
A candidate costs one copy of its unit amount for each unit of its charge.
Candidates outside the enumerated window cost at most the threshold. -/
theorem threshold_bound {actual window : Finset ℕ} {m θ : ℕ}
    (used unit : ℕ → ℕ) (capacity : (∑ q ∈ actual, used q) ≤ m)
    (outside : ∀ q ∈ actual, q ∉ window → unit q ≤ θ) :
    (∑ q ∈ actual, used q * unit q) ≤
      m*θ + ∑ q ∈ window, used q * (unit q - θ) := by
  classical
  have cover : actual.filter (fun q => θ < unit q) ⊆ window := by
    intro q hq
    obtain ⟨ha,hpos⟩ := Finset.mem_filter.mp hq
    by_contra h
    exact hpos.not_ge (outside q ha h)
  have trunc : (∑ q ∈ actual, used q * (unit q-θ)) =
      ∑ q ∈ actual.filter (fun q => θ < unit q), used q * (unit q-θ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : θ < unit q
    · simp [h]
    · simp [h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
  calc
    _ ≤ ∑ q ∈ actual, used q * (θ + (unit q-θ)) := by
      apply Finset.sum_le_sum
      intro q _
      exact Nat.mul_le_mul_left _ (by omega)
    _ = (∑ q ∈ actual, used q)*θ + (∑ q ∈ actual, used q*(unit q-θ)) := by
      simp only [Nat.mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      rw [trunc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ capacity)
        (Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => Nat.zero_le _))

/-- Exact count of consumed copies of a donor, including repeated factors
within a single root. -/
theorem donor_usage {R : Finset ℕ} {weight : ℕ → ℕ} {D : ℕ} (p : ℕ)
    (hD : D ≠ 0) (hw : ∀ q ∈ R, weight q ≠ 0)
    (used : (∏ q ∈ R, weight q) ∣ D) :
    (∑ q ∈ R, (weight q).factorization p) ≤ D.factorization p := by
  have hn : (∏ q ∈ R, weight q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hw
  have bound := ((Nat.factorization_le_iff_dvd hn hD).mpr used) p
  simpa only [Nat.factorization_prod hw, Finset.sum_apply'] using bound

/-- Aggregate the threshold certificate over all distinct donor labels. -/
theorem donor_threshold_bound {actual donors : Finset ℕ}
    (assign used unit cap threshold : ℕ → ℕ) (window : ℕ → Finset ℕ)
    (labels : ∀ q ∈ actual, assign q ∈ donors)
    (capacity : ∀ p ∈ donors, (∑ q ∈ actual.filter (fun q => assign q=p), used q) ≤ cap p)
    (outside : ∀ p ∈ donors, ∀ q ∈ actual, assign q=p → q ∉ window p → unit q ≤ threshold p) :
    (∑ q ∈ actual, used q*unit q) ≤
      ∑ p ∈ donors, (cap p*threshold p + ∑ q ∈ window p, used q*(unit q-threshold p)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := donors) labels]
  apply Finset.sum_le_sum
  intro p hp
  apply threshold_bound used unit (capacity p hp)
  intro q hq
  have h := Finset.mem_filter.mp hq
  exact outside p hp q h.1 h.2

/-- The rational loss of charged roots is bounded by their integer ledger
after scaling. Each rounded unit may account for several copies of one donor. -/
theorem rounded_root_loss {actual donors : Finset ℕ} {scale : ℕ}
    (cost : ℕ → ℚ) (assign used unit cap threshold : ℕ → ℕ) (window : ℕ → Finset ℕ)
    (labels : ∀ q ∈ actual, assign q ∈ donors)
    (capacity : ∀ p ∈ donors, (∑ q ∈ actual.filter (fun q => assign q=p), used q) ≤ cap p)
    (outside : ∀ p ∈ donors, ∀ q ∈ actual, assign q=p → q ∉ window p → unit q ≤ threshold p)
    (rounding : ∀ q ∈ actual, cost q * scale ≤ (used q*unit q : ℕ)) :
    (∑ q ∈ actual, cost q) * (scale:ℚ) ≤
      ((∑ p ∈ donors, (cap p*threshold p + ∑ q ∈ window p, used q*(unit q-threshold p))) : ℕ) := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ q ∈ actual, ((used q*unit q : ℕ) : ℚ) := Finset.sum_le_sum rounding
    _ = ((∑ q ∈ actual, used q*unit q : ℕ) : ℚ) := by simp
    _ ≤ _ := by exact_mod_cast donor_threshold_bound assign used unit cap threshold window labels capacity outside

end Core3139Gap


/- The cutoff below is for inverse abundancy loss. The stock capacity theorem
comes from the published reduction Erdos1052.erdos_1052.R2.H2.R8. -/
namespace Core3139Gap

private theorem mersenne_separated {q r : ℕ} (hlt : q < r)
    (hq : ∃ j : ℕ, q + 1 = 2 ^ j) (hr : ∃ j : ℕ, r + 1 = 2 ^ j) :
    2 * (q+1) ≤ r+1 := by
  obtain ⟨j, hj⟩ := hq
  obtain ⟨k, hk⟩ := hr
  have hjk : j < k := by
    by_contra! hn
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k by omega)
  rw [pow_succ, ← hj, ← hk] at h
  omega

/-- Pure roots are Mersenne numbers. Their path losses form a geometric tail. -/
theorem mersenne_loss_tail (S : Finset ℕ) (x : ℕ) (hx : 0 < x)
    (hlo : ∀ q ∈ S, x ≤ q+1) (hp : ∀ q ∈ S, ∃ j : ℕ, q+1=2^j) :
    ∑ q ∈ S, 2 / ((q:ℚ)+1) ≤ 4/(x:ℚ) := by
  suffices h : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 0 < y →
      (∀ q ∈ T, y ≤ q+1) → (∀ q ∈ T, ∃ j : ℕ, q+1=2^j) →
      ∑ q ∈ T, 2 / ((q:ℚ)+1) ≤ 4/(y:ℚ) from h _ S x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T y hcard hy hlo hp
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hn : (T.erase q).card = n := by rw [Finset.card_erase_of_mem hq, hcard]; rfl
    have he : ∀ r ∈ T.erase q, 2*(q+1) ≤ r+1 := by
      intro r hr
      have hle := Finset.min'_le T r (Finset.mem_of_mem_erase hr)
      exact mersenne_separated (lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm)
        (hp q hq) (hp r (Finset.mem_of_mem_erase hr))
    have htail := ih (T.erase q) (2*(q+1)) hn (by omega) he
      (fun r hr => hp r (Finset.mem_of_mem_erase hr))
    have hscale : 4 / (((2*(q+1):ℕ):ℚ)) = 2/((q:ℚ)+1) := by
      push_cast
      field_simp
      ring
    rw [hscale] at htail
    have htop : 4 / ((q:ℚ)+1) ≤ 4/(y:ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hlo q hq
    rw [← Finset.add_sum_erase T _ hq]
    calc
      _ ≤ 2/((q:ℚ)+1) + 2/((q:ℚ)+1) := add_le_add le_rfl htail
      _ = 4/((q:ℚ)+1) := by ring
      _ ≤ _ := htop

/-- Each root with a nontrivial odd part consumes at least one prime token. -/
theorem charged_root_card {T : Finset ℕ} {D : ℕ} (d : ℕ → ℕ)
    (hD : D ≠ 0) (hd : ∀ q ∈ T, 1 < d q) (hdiv : (∏ q ∈ T, d q) ∣ D) :
    T.card ≤ D.primeFactorsList.length := by
  have h : ∀ S : Finset ℕ, (∀ q ∈ S, 1 < d q) →
      S.card ≤ (∏ q ∈ S, d q).primeFactorsList.length := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      intro hd
      have hdq := hd q (Finset.mem_insert_self ..)
      have hS (r) (hr : r ∈ S) := hd r (Finset.mem_insert_of_mem hr)
      have hpos : (∏ r ∈ S, d r) ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun r hr => by have := hS r hr; omega)
      have hlen := (Nat.perm_primeFactorsList_mul (by omega : d q ≠ 0) hpos).length_eq
      rw [List.length_append] at hlen
      have hnon : 0 < (d q).primeFactorsList.length :=
        List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hdq)
      rw [Finset.card_insert_of_notMem hq, Finset.prod_insert hq, hlen]
      have := ih hS
      omega
  exact (h T hd).trans (Nat.primeFactorsList_sublist_of_dvd hdiv hD).length_le

/-- Divide roots into free Mersenne roots and paid roots and bound both tails. -/
theorem coarse_mass {R L : Finset ℕ} {D x : ℕ}
    (hD : D ≠ 0) (hx : 0 < x)
    (hcap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ D * ∏ q ∈ R, q)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1)
    (hlo : ∀ q ∈ L, x ≤ q+1) :
    ∑ q ∈ L, 2 / ((q:ℚ)+1) ≤ ((2*D.primeFactorsList.length+4:ℕ):ℚ)/(x:ℚ) := by
  classical
  let pure := fun q : ℕ => ordCompl[2] (q+1) = 1
  let T := L.filter fun q => ¬ pure q
  have hT : T ⊆ L := Finset.filter_subset _ _
  have hRT : T ⊆ R := hT.trans hL
  have hd (q) (hq : q ∈ T) : 1 < ordCompl[2] (q+1) := by
    have hne := (Finset.mem_filter.mp hq).2
    change ordCompl[2] (q+1) ≠ 1 at hne
    have := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    omega
  have hcard := charged_root_card (fun q => ordCompl[2] (q+1)) hD hd
    (Core19181Capacity.root_family_dvd hcap (fun p hp => (hR p hp).1) hRT
      (fun q hq => hroot q (hT hq)))
  have hcharged : ∑ q ∈ T, 2/((q:ℚ)+1) ≤ T.card * (2/(x:ℚ)) := by
    calc
      _ ≤ ∑ _q ∈ T, 2/(x:ℚ) := by
        apply Finset.sum_le_sum
        intro q hq
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast hlo q (hT hq)
      _ = _ := by simp
  have hfree := mersenne_loss_tail (L.filter pure) x hx
    (fun q hq => hlo q (Finset.mem_filter.mp hq).1) (by
      intro q hq
      obtain ⟨hLq, h1⟩ := Finset.mem_filter.mp hq
      change ordCompl[2] (q+1) = 1 at h1
      obtain ⟨_, _, h⟩ := Core19181Capacity.root_form hcap hR (hL hLq) (hroot q hLq)
      change q+1 = 2^(q+1).factorization 2 * ordCompl[2] (q+1) at h
      rw [h1, mul_one] at h
      exact ⟨_,h⟩)
  rw [← Finset.sum_filter_add_sum_filter_not L pure (fun q => 2/((q:ℚ)+1))]
  have hcard' : (T.card:ℚ) ≤ D.primeFactorsList.length := by exact_mod_cast hcard
  calc
    _ ≤ 4/(x:ℚ) + T.card*(2/(x:ℚ)) := add_le_add hfree hcharged
    _ ≤ 4/(x:ℚ) + D.primeFactorsList.length*(2/(x:ℚ)) := by gcongr
    _ = _ := by push_cast; ring

/-- This strict comparison is the integer division cutoff used by the checker. -/
theorem cutoff_strict {copies target gap x : ℕ} (hgap : 0 < gap) (ht : 0 < target)
    (hcut : (2*copies+4)*target/gap + 1 ≤ x) :
    ((2*copies+4:ℕ):ℚ)/(x:ℚ) < (gap:ℚ)/(target:ℚ) := by
  have hcut' : (2*copies+4)*target/gap < x := hcut
  have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hcut'
  have h := (Nat.div_lt_iff_lt_mul hgap).mp hcut'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by simpa only [Nat.mul_comm x gap] using h :
    (2*copies+4)*target < gap*x)

/-- The geometric sum beyond `far` starts at the first power of two larger than
`far+1`. For `far+1>0`, its exponent is the integer bit-length. -/
theorem mersenne_loss_after (S : Finset ℕ) (far : ℕ) (hfar : ∀ q ∈ S, far < q)
    (hp : ∀ q ∈ S, ∃ j : ℕ, q+1=2^j) :
    ∑ q ∈ S, 2/((q:ℚ)+1) ≤ 4/(2:ℚ)^(Nat.log 2 (far+1)+1) := by
  have h := mersenne_loss_tail S (2^(Nat.log 2 (far+1)+1)) (by positivity) (by
    intro q hq
    obtain ⟨j, hj⟩ := hp q hq
    rw [hj]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.log_lt_of_lt_pow (by omega : far+1 ≠ 0)
    rw [← hj]
    exact Nat.add_lt_add_right (hfar q hq) 1) hp
  exact_mod_cast h

/-- The integer formula in the checker rounds every positive-denominator
fraction upwards after multiplying by `scale`. -/
theorem round_up_sound (n d scale : ℕ) (hd : 0 < d) (hs : 0 < scale) :
    (n:ℚ)/(d:ℚ) ≤ (((n*scale+d-1)/d:ℕ):ℚ)/(scale:ℚ) := by
  let a := n*scale+d-1
  have ha := Nat.mod_add_div a d
  have hr := Nat.mod_lt a hd
  have hadd : a+1 = n*scale+d := by dsimp [a]; omega
  have h : n*scale ≤ d*(a/d) := by omega
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (by simpa [a,Nat.mul_comm d] using h :
    n*scale ≤ (n*scale+d-1)/d*d)

/-- The length of a list of certified stock tokens equals their total prime
multiplicity. Repetition records the available number of copies. -/
theorem stock_copy_count (tokens : List ℕ) (hp : ∀ p ∈ tokens, p.Prime) :
    tokens.prod.primeFactorsList.length = tokens.length :=
  (Nat.primeFactorsList_unique rfl hp).length_eq.symm

/-- If a completion needs the indicated positive loss, the bounded search
must contain a root. The cutoff in the Python code also takes a maximum with
the previous prime, which can only enlarge the range. -/
theorem exists_root_below_cutoff {R L : Finset ℕ} {D gap target previous : ℕ}
    (hD : D ≠ 0) (hg : 0 < gap) (ht : 0 < target)
    (hcap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ D * ∏ q ∈ R, q)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1)
    (hneed : (gap:ℚ)/(target:ℚ) ≤ ∑ q ∈ L, 2/((q:ℚ)+1)) :
    ∃ q ∈ L, q ≤ max previous ((2*D.primeFactorsList.length+4)*target/gap+1) := by
  by_contra! h
  let x := max previous ((2*D.primeFactorsList.length+4)*target/gap+1) + 1
  have hx : 0 < x := Nat.zero_lt_succ _
  have hcut : (2*D.primeFactorsList.length+4)*target/gap+1 ≤ x :=
    (le_max_right ..).trans (Nat.le_succ _)
  have hlo (q) (hq : q ∈ L) : x ≤ q+1 := by
    dsimp [x]
    exact Nat.add_le_add_right (h q hq).le 1
  exact (not_lt_of_ge hneed) ((coarse_mass hD hx hcap hR hL hroot hlo).trans_lt
    (cutoff_strict hg ht hcut))

/-- Integer units of an upper bound, with the scale supplied by the verifier. -/
def roundedLoss (scale n d : ℕ) : ℕ := (n*scale+d-1)/d

/-- First power of two strictly beyond `far+1`. -/
def firstMersennePower (far : ℕ) : ℕ := 2^(Nat.log 2 (far+1)+1)

theorem far_unit_bound {q far scale : ℕ} (hq : far < q) (hs : 0 < scale) :
    2/((q:ℚ)+1) ≤ (roundedLoss scale 2 (far+1):ℚ)/(scale:ℚ) := by
  calc
    _ ≤ (2:ℚ)/((far+1:ℕ):ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast Nat.add_le_add_right hq.le 1
    _ ≤ _ := round_up_sound 2 _ _ (Nat.zero_lt_succ far) hs

/-- The two integer charges initialized before the finite suffix scan bound
the entire unenumerated pure tail and any `copies` paid roots. A paid root's
unused copy may later be replaced by a larger explicit candidate cost. -/
theorem rounded_far_loss (pure paid : Finset ℕ) (far scale copies : ℕ)
    (hs : 0 < scale) (hM : ∀ q ∈ pure, ∃ j : ℕ, q+1=2^j)
    (hfree : ∀ q ∈ pure, far < q) (hpaid : ∀ q ∈ paid, far < q)
    (hcard : paid.card ≤ copies) :
    (∑ q ∈ pure, 2/((q:ℚ)+1)) + (∑ q ∈ paid, 2/((q:ℚ)+1)) ≤
      ((roundedLoss scale 4 (firstMersennePower far) +
        copies*roundedLoss scale 2 (far+1):ℕ):ℚ)/(scale:ℚ) := by
  have hm := mersenne_loss_after pure far hfree hM
  have hm' : ∑ q ∈ pure, 2/((q:ℚ)+1) ≤
      (roundedLoss scale 4 (firstMersennePower far):ℚ)/(scale:ℚ) := by
    apply hm.trans
    have hround := round_up_sound 4 (firstMersennePower far) scale
      (by dsimp [firstMersennePower]; positivity) hs
    change 4/(firstMersennePower far:ℚ) ≤
      (roundedLoss scale 4 (firstMersennePower far):ℚ)/(scale:ℚ) at hround
    have hx : (firstMersennePower far:ℚ) = 2^(Nat.log 2 (far+1)+1) := by
      simp [firstMersennePower]
    rw [hx] at hround
    exact hround
  let c := roundedLoss scale 2 (far+1)
  have hf : ∑ q ∈ paid, 2/((q:ℚ)+1) ≤ (copies:ℚ)*((c:ℚ)/(scale:ℚ)) := by
    calc
      _ ≤ ∑ _q ∈ paid, (c:ℚ)/(scale:ℚ) :=
        Finset.sum_le_sum fun q hq => far_unit_bound (hpaid q hq) hs
      _ = (paid.card:ℚ)*((c:ℚ)/(scale:ℚ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc
    _ ≤ _ := add_le_add hm' hf
    _ = _ := by dsimp [c]; push_cast; ring

end Core3139Gap

#print axioms Core3139Terminal.terminal_root_reserved
#print axioms Core3139Terminal.erase_fermat_terminal
#print axioms Core3139Prefix.terminal_exhaustion
#print axioms Core3139Prefix.start_model
#print axioms Core3139Prefix.present_child
#print axioms Core3139Prefix.actual_step
#print axioms Core3139Prefix.reject_upper
#print axioms Core3139Prefix.nonempty_of_deficient
#print axioms Core3139Gap.path_loss_coefficient
#print axioms Core3139Gap.coefficientNum_eq
#print axioms Core3139Gap.forest_loss
#print axioms Core3139Gap.root_loss
#print axioms Core3139Gap.donor_threshold_bound
#print axioms Core3139Gap.rounded_root_loss
#print axioms Core3139Gap.exists_root_below_cutoff
#print axioms Core3139Gap.rounded_far_loss
#print axioms Core3139Gap.prime_passesScreen
