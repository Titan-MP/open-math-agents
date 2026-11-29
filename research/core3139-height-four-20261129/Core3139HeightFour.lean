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
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
An exponent-valuation obstruction for the Erdős 1052 odd core 3^7 * 139^2.
The prerequisite reflection, capacity, Mersenne-tail and fixed-core seed lemmas
come from @jakubkrcmar's R8 reduction (open-math-agents PR 46273, as of
revision 4918c4f8). The core-factor split comes from @ubuwaits's R2.H2.R3
reduction. @ptc-prover-bot narrowed the fixed-core finiteness target to
exponents at least 20 and supports of size at least 14 in PR 58365.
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

/- The update can also be expressed by exact natural division. -/
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))
end Core19181Capacity

namespace Core19181Reflection
private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
theorem reject_node {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    {W M : ℚ} (hW : 0 ≤ W) (hbal : 2 ≤ W * ∏ p ∈ R, (1+1/(p:ℚ)))
    (hcost : (∑ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ M) (hM : M < 1)
    (checked : W < 2*(1-M)) : False := by
  have hmass (q : ℕ) (hq : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) : 0 ≤ (fun q : ℕ => 2 / ((q:ℚ)-1)) q := by
    have hh : (1:ℚ) < q := by exact_mod_cast (hp q (Finset.mem_filter.mp hq).1).1.one_lt
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)
  have hnprod : 0 ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hmass q hq])
  have hprod : (∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q))*(1-M) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost 1) hnprod).trans
      (product_times_gap ((fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) (fun q : ℕ => 2 / ((q:ℚ)-1)) hmass)
  have htwo := hbal.trans (mul_le_mul_of_nonneg_left (root_product hp uniq) hW)
  have h2 := mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hM.le)
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h2.trans (by simpa using mul_le_mul_of_nonneg_left hprod hW))) checked
end Core19181Reflection

namespace Core19181MersenneTail
private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/- `E` enumerates a superset of the pure roots in the closed interval
`[N,H]`. Extra candidates, for instance pseudoprimes, may only increase
the mass if they are at least two. -/
theorem mersenne_interval_tail_of_cutoff (R E : Finset ℕ) {N H x : ℕ}
    (hx : 2 < x) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E)
    (cutoff : ∀ q ∈ R, H < q → x ≤ q + 1) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((x : ℚ) - 2) := by
  have hsub : R.filter (fun q => q ≤ H) ⊆ E := by
    intro q hq
    obtain ⟨hr, hhi⟩ := Finset.mem_filter.mp hq
    exact cover q hr (hN q hr) hhi
  have hsmall : ∑ q ∈ R.filter (fun q => q ≤ H), 2 / ((q : ℚ) - 1) ≤
      ∑ q ∈ E, 2 / ((q : ℚ) - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hE q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hlarge := mersenne_tail (R.filter (fun q => ¬q ≤ H)) hx
    (fun q hq => cutoff q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    (fun q hq => hp q (Finset.mem_filter.mp hq).1)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun q => q ≤ H)
    (fun q => 2 / ((q : ℚ) - 1))]
  exact add_le_add hsmall hlarge

/- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
Only the lower bracket `2^j ≤ H+1` is needed for an upper bound. -/
theorem mersenne_interval_tail (R E : Finset ℕ) {N H j : ℕ}
    (hj : 1 ≤ j) (hprev : 2 ^ j ≤ H + 1) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((2 : ℚ) ^ (j + 1) - 2) := by
  have hx : 2 < 2 ^ (j + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcut : ∀ q ∈ R, H < q → 2 ^ (j + 1) ≤ q + 1 := by
    intro q hq hH
    obtain ⟨b, hb⟩ := hp q hq
    have hjb : j < b := by
      by_contra h
      have : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hb]
    exact Nat.pow_le_pow_right (by norm_num) hjb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mersenne_interval_tail_of_cutoff R E hx hN hp hE cover hcut
end Core19181MersenneTail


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

/-!
The capacity, reflection and Mersenne tail lemmas are from reduction
Erdos1052.erdos_1052.R2.H2.R8. The unique-consumer argument below is the
corresponding argument in that reduction, exposed here for the residual set.
-/
namespace Core3139Forest

section

private theorem unique_consumers {D : ℕ} {R : Finset ℕ}
    (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ D * ∏ q ∈ R, q) :
    ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : ordCompl[2] (p+1)*ordCompl[2] (q+1) ∣ ∏ v ∈ R, ordCompl[2] (v+1) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => ordCompl[2] (x+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm

theorem reject_139_sq {R : Finset ℕ}
    (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 139)
    (hcap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ (139^2:ℕ) * ∏ q ∈ R,q)
    (hbal : 2 ≤ (17/10:ℚ) * ∏ q ∈ R,(1+1/(q:ℚ))) : False := by
  classical
  have prime139 : Nat.Prime 139 := by norm_num
  have hp' : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have huniq := unique_consumers (D := 139^2) (R := R) (fun p h =>
    ⟨(hp p h).1,(hp p h).2.1,fun hd => (hp p h).2.2.2.2
      ((Nat.prime_dvd_prime_iff_eq (hp p h).1 prime139).mp ((hp p h).1.dvd_of_dvd_pow hd))⟩) hcap
  apply Core19181Reflection.reject_node hp' huniq (M := 17/115) (by norm_num) hbal _ (by norm_num) (by norm_num)
  let roots := R.filter (fun q => ∀ r ∈ R, ¬r ∣ q+1)
  let pure (q : ℕ) := ordCompl[2] (q+1) = 1
  let M := roots.filter pure
  let T := roots.filter (fun q => ¬pure q)
  have info {q : ℕ} (hq : q ∈ roots) : 1 ≤ (q+1).factorization 2 ∧
      ordCompl[2] (q+1) ∣ 139^2 ∧ q+1 = 2^(q+1).factorization 2 * ordCompl[2] (q+1) :=
    Core19181Capacity.root_form hcap hp' (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hM {q : ℕ} (hq : q ∈ M) : ∃ b : ℕ, 5 ≤ b ∧ q+1 = 2^b := by
    obtain ⟨hqR,hpure⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,_,hform⟩ := info hqR
    change ordCompl[2] (q+1) = 1 at hpure
    rw [hpure, mul_one] at hform
    let b := (q+1).factorization 2
    change q+1 = 2^b at hform
    refine ⟨b,?_,hform⟩
    have h := hp q (Finset.mem_filter.mp hqR).1
    have smallprime := h.1.two_le
    have h15 : q ≠ 15 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 15) h.1
    by_contra! small
    interval_cases b <;> norm_num at hform <;> omega
  have mcost : ∑ q ∈ M, 2 / ((q:ℚ)-1) ≤ 4 / ((32:ℚ)-2) := by
    apply Core19181MersenneTail.mersenne_tail M (x := 32) (by decide)
    · intro q hq
      obtain ⟨b, hb, he⟩ := hM hq
      rw [he]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hb
    · intro q hq
      obtain ⟨b, _, he⟩ := hM hq
      exact ⟨b,he⟩
  have tsub : T ⊆ R := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have tcharge {q : ℕ} (hq : q ∈ T) : 139 ∣ ordCompl[2] (q+1) := by
    obtain ⟨hqR, hu⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hd, _⟩ := info hqR
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow prime139).mp hd
    change ¬ ordCompl[2] (q+1) = 1 at hu
    rcases j with _|j
    · simp [he] at hu
    · rw [he]
      exact dvd_pow_self _ (by omega)
  have tcard : T.card ≤ 2 := by
    have h := Core19181Capacity.charge_card hcap (by decide) prime139
      (fun p hpR => (hp p hpR).1) tsub
      (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2) (fun _ h => tcharge h)
    rwa [Nat.factorization_pow_self prime139] at h
  have tcost : ∑ q ∈ T, 2 / ((q:ℚ)-1) ≤ 4 / ((277:ℚ)-1) := by
    calc
      (∑ q ∈ T, 2 / ((q:ℚ)-1)) ≤ ∑ _q ∈ T, 2 / ((277:ℚ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hb,_,he⟩ := info (Finset.mem_filter.mp hq).1
        have hpos := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
        have hd := Nat.le_of_dvd hpos (tcharge hq)
        have he' := Nat.pow_le_pow_right (by decide : 0<2) hb
        have hmul : 2*139 ≤ 2^(q+1).factorization 2 * ordCompl[2] (q+1) := Nat.mul_le_mul he' hd
        have hq0 : 277 ≤ q := by omega
        have hq' : (277:ℚ) ≤ q := by exact_mod_cast hq0
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 4 / ((277:ℚ)-1) := by
        have hcardQ : (T.card:ℚ) ≤ 2 := by exact_mod_cast tcard
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith
  change (∑ q ∈ roots, 2 / ((q:ℚ)-1)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not roots pure]
  change (∑ q ∈ M, _) + (∑ q ∈ T, _) ≤ _
  linarith

end
end Core3139Forest


namespace Core3139FermatFour

def forced : Finset ℕ := {7,11,83,331,65537}

theorem force_block {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hm : a % 32 = 16)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    65537 ∣ 2^a+1 ∧ forced ⊆ P := by
  have hk : Odd (2*(a/32)+1) := ⟨a/32, by omega⟩
  have hsum := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^16) 1
  have hex : 16*(2*(a/32)+1) = a := by omega
  rw [← pow_mul, hex, one_pow] at hsum
  have hseed : 65537 ∣ 2^a+1 := by simpa only [show (2:ℕ)^16+1 = 65537 by decide] using hsum
  have member {p : ℕ} (pr : p.Prime) (hne : p ≠ 2) (hd : ¬p ∣ 1565001)
      (h : p ∣ (2^a+1)*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    rw [E] at h
    rcases pr.dvd_mul.mp h with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact (hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
      · exact (hd h).elim
    · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp hdq]
  have shift {p q : ℕ} (pr : p.Prime) (hne : p ≠ 2) (hd : ¬p ∣ 1565001)
      (hq : q ∈ P) (hs : p ∣ q+1) : p ∈ P :=
    member pr hne hd ((hs.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hq)).mul_left _)
  have hF := member (p:=65537) (by norm_num1) (by decide) (by decide) ((hseed.mul_right _).mul_right _)
  have h331 := shift (p:=331) (by norm_num1) (by decide) (by decide) hF (by decide)
  have h11 := shift (p:=11) (by norm_num1) (by decide) (by decide) hF (by decide)
  have h83 := shift (p:=83) (by norm_num1) (by decide) (by decide) h331 (by decide)
  have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h83 (by decide)
  exact ⟨hseed, by simpa only [forced, Finset.insert_subset_iff, Finset.singleton_subset_iff]
                    using And.intro h7 ⟨h11,h83,h331,hF⟩⟩

theorem cancel_block {a : ℕ} {P : Finset ℕ} (hf : forced ⊆ P)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    (2^a+1)*2^31*(∏ q ∈ P \ forced, (q+1)) =
      2^(a+1)*1266240377*(∏ q ∈ P \ forced, q) := by
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
    ← Finset.prod_sdiff hf (f := fun p => p)] at E
  rw [show (∏ p ∈ forced, (p+1)) = 175461479424 by decide,
    show (∏ p ∈ forced, p) = 138638346077 by decide] at E
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 171349101)
  calc
    _ = (2^a+1)*2^21*((∏ q ∈ P \ forced,(q+1))*175461479424) := by ring
    _ = 2^(a+1)*1565001*((∏ q ∈ P \ forced,q)*138638346077) := E
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem remaining_capacity {a : ℕ} {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hm : a % 32 = 16) (hs : 65537 ∣ 2^a+1)
    (E : (2^a+1)*2^31*(∏ q ∈ R,(q+1)) = 2^(a+1)*1266240377*(∏ q ∈ R,q)) :
    (∏ q ∈ R, ordCompl[2] (q+1)) ∣ (139^2:ℕ)*(∏ q ∈ R,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have ha : 0 < a := by omega
  have hd : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have seedodd : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have codd : ordCompl[2] (1266240377:ℕ) = 1266240377 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have prododd : (∏ p ∈ R,ordCompl[2] p) = ∏ p ∈ R,p := by
    apply Finset.prod_congr rfl
    intro p h
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  have oddE : (2^a+1)*(∏ p ∈ R, ordCompl[2] (p+1)) = 1266240377 * ∏ p ∈ R,p := by
    simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two,
      seedodd, codd, odd_map, prododd, mul_one, one_mul] using
      congrArg (fun x : ℕ => ordCompl[2] x) E
  obtain ⟨k,hk⟩ := hs
  rw [hk, show (1266240377:ℕ) = 65537*139^2 by decide, Nat.mul_assoc, Nat.mul_assoc] at oddE
  exact ⟨k, (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 65537) oddE).symm.trans (Nat.mul_comm _ _)⟩

theorem remaining_mass {a : ℕ} {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime) (hm : a % 32 = 16)
    (E : (2^a+1)*2^31*(∏ q ∈ R,(q+1)) = 2^(a+1)*1266240377*(∏ q ∈ R,q)) :
    2 ≤ (17/10:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
  have g : (∏ q ∈ R,(1+1/(q:ℚ))) = (2*1266240377/((2:ℚ)^31))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    have hcast : ((2:ℚ)^a+1)*2^31*(∏ q ∈ R,((q:ℚ)+1)) =
        (2:ℚ)^(a+1)*1266240377*(∏ q ∈ R,(q:ℚ)) := by
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
        using congrArg (Nat.cast : ℕ → ℚ) E
    have hprod : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast (hp q h).pos
    have hc (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by
      have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q hq).ne_zero
      field_simp
    rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib]
    rw [pow_succ (2:ℚ) a] at hcast
    have hapos : 0 < (2:ℚ)^a+1 := by positivity
    field_simp [hprod.ne',hapos.ne']
    linear_combination hcast / 2
  rw [g]
  have ha : (2:ℚ)^16 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ a)
  have low : (65536 / 65537 : ℚ) ≤ (2:ℚ)^a / ((2:ℚ)^a+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num at ha
    linarith
  calc
    2 ≤ (17/10:ℚ) * ((2*1266240377/(2:ℚ)^31)*(65536/65537)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low (by positivity)) (by positivity)

end Core3139FermatFour


namespace Core3139HeightFour

/-- The fixed-core arithmetic test of Erdos1052.erdos_1052.R2.H2.R8
cannot hold when the 2-adic valuation of the exponent is four. -/
theorem no_height_four_original_test {a : ℕ} {S : Finset ℕ}
    (hm : a % 32 = 16)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) : False := by
  obtain ⟨hpr,hout,hE⟩ := Core42255027.balance_of_test (by omega : 0<a) hp E
  have hblock := Core3139Seed.block_subset (fun q h => (hp q h).1) hE
  let P := S \ {5,19,23,137,151,547,4831,9661}
  have hP : ∀ p ∈ P, p ∈ S := fun _ h => (Finset.mem_sdiff.mp h).1
  have eP := Core3139Seed.nat_balance hE hblock
  obtain ⟨hseed,hF⟩ := Core3139FermatFour.force_block (P:=P)
    (fun p h => (hp p (hP p h)).1) hm eP
  have eR := Core3139FermatFour.cancel_block hF eP
  let R := P \ Core3139FermatFour.forced
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 139 := by
    intro p h
    obtain ⟨hInP,hOutF⟩ := Finset.mem_sdiff.mp h
    have hS := hP p hInP
    have ht := hout p hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨(hpr p hS).1,(hpr p hS).2,ht.1,
      fun eq => hOutF (eq ▸ (by decide : 7 ∈ Core3139FermatFour.forced)),ht.2⟩
  exact Core3139Forest.reject_139_sq hR
    (Core3139FermatFour.remaining_capacity (R:=R) (fun p h => ⟨(hR p h).1,(hR p h).2.1⟩)
      hm hseed eR)
    (Core3139FermatFour.remaining_mass (R:=R) (fun p h => (hR p h).1) hm eR)

end Core3139HeightFour

#print axioms Core3139HeightFour.no_height_four_original_test
