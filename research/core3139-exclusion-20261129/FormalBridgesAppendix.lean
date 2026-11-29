import FormalBridges
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.List.Basic
import Mathlib.Tactic.LinearCombination

/-! Exact candidate enumeration, numerical node rejection and three concrete fixed-core initialization bridges for the interval search. -/

/-!
# Executable candidate coverage and a single-node rejection theorem

This supplement uses the canonical path-loss and donor-accounting theorems
of FormalBridges. It proves soundness of the exact integer inequality used
to reject a single search node and constructs all bounded candidates from
prime-power stocks. Whole-tree coverage and evaluation remain separate.
-/


namespace Core3139Gap

/-- The multiplicative ratio needed from the suffix is incompatible with the
certified upper bound on loss. All inputs here are exact rational numbers. -/
theorem reject_loss {R : Finset ℕ} {low ratio : ℚ} {scale charge : ℕ}
    (hp : ∀ p ∈ R, 0 < p) (hl : 0 < low)
    (need : low ≤ ratio * ∏ p ∈ R, (1+1/(p:ℚ)))
    (loss : (1 - ∏ p ∈ R, ((p:ℚ)/(p+1))) * scale ≤ charge)
    (check : (charge:ℚ)*low < (low-ratio)*scale) : False := by
  let S := ∏ p ∈ R, ((p:ℚ)/(p+1))
  let G := ∏ p ∈ R, (1+1/(p:ℚ))
  have inv : G*S = 1 := by
    dsimp only [G,S]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hm
    have h : (0:ℚ) < p := by exact_mod_cast hp p hm
    field_simp
  have hs : 0 ≤ S := Finset.prod_nonneg fun _ _ => by positivity
  have L : low*S ≤ ratio := by
    calc
      _ ≤ (ratio*G)*S := mul_le_mul_of_nonneg_right need hs
      _ = ratio := by rw [mul_assoc,inv,mul_one]
  change (1-S)*scale ≤ charge at loss
  have cross : (low-ratio)*scale ≤ (charge:ℚ)*low := by
    calc
      _ ≤ (low*(1-S))*scale := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ((1-S)*scale)*low := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right loss hl.le
  exact check.not_ge cross

/-- Integer test used by the search with low=l/u and ratio=n/d. -/
theorem check_cross {l u n d scale charge : ℕ} (hu : 0 < u) (hd : 0 < d)
    (check : charge * (l*d) < (l*d-u*n)*scale) :
    (charge:ℚ)*((l:ℚ)/u) < ((l:ℚ)/u-(n:ℚ)/d)*scale := by
  have gap : u*n ≤ l*d := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega)] at check
    simp at check
  have c := (show ((charge * (l*d) : ℕ):ℚ) < (((l*d-u*n)*scale : ℕ):ℚ) by exact_mod_cast check)
  push_cast [Nat.cast_sub gap] at c
  have hU : (0:ℚ) < u := by exact_mod_cast hu
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  field_simp
  nlinarith

end Core3139Gap


namespace Core3139Gap

/-- The numerical test at a deficient search node follows from a checked
Mersenne allowance and one threshold entry for each paid donor. -/
theorem reject_from_ledger {R free paid donors : Finset ℕ} (screen : ℕ → Bool) (depth : ℕ)
    (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (unique : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    (accept : ∀ p ∈ R, screen p = true)
    (split : R.filter (fun q => ∀ r ∈ R, ¬r ∣ q+1) = free ∪ paid)
    (disjoint : Disjoint free paid)
    (assign used unit cap threshold : ℕ → ℕ) (window : ℕ → Finset ℕ)
    {l u n d scale freeCharge : ℕ} (hl : 0 < l) (hu : 0 < u) (hd : 0 < d)
    (need : (l:ℚ)/u ≤ (n:ℚ)/d * ∏ p ∈ R,(1+1/(p:ℚ)))
    (freeMass : (∑ q ∈ free, coefficient screen depth q / ((q:ℚ)+1))* scale ≤ freeCharge)
    (labels : ∀ q ∈ paid, assign q ∈ donors)
    (capacity : ∀ p ∈ donors, (∑ q ∈ paid.filter (fun q => assign q=p), used q) ≤ cap p)
    (outside : ∀ p ∈ donors, ∀ q ∈ paid, assign q=p → q ∉ window p → unit q ≤ threshold p)
    (rounding : ∀ q ∈ paid, (coefficient screen depth q / ((q:ℚ)+1))*scale ≤ (used q*unit q : ℕ))
    (check : (freeCharge + ∑ p ∈ donors,
        (cap p*threshold p + ∑ q ∈ window p, used q*(unit q-threshold p))) * (l*d) <
      (l*d-u*n)*scale) : False := by
  have mass := root_loss R screen depth hp unique accept
  rw [split, Finset.sum_union disjoint] at mass
  have paidMass := rounded_root_loss (scale := scale)
    (fun q => coefficient screen depth q / ((q:ℚ)+1)) assign used unit cap threshold window
    labels capacity outside rounding
  apply reject_loss (fun q h => (hp q h).1.pos) (by positivity) need _ (check_cross hu hd check)
  rw [Nat.cast_add]
  calc
    _ ≤ ((∑ q ∈ free, coefficient screen depth q / ((q:ℚ)+1))+
         (∑ q ∈ paid, coefficient screen depth q / ((q:ℚ)+1)))*scale :=
      mul_le_mul_of_nonneg_right mass (by positivity)
    _ ≤ _ := by rw [add_mul]; exact add_le_add freeMass paidMass

end Core3139Gap


namespace Core3139Candidates

abbrev Stock := List (ℕ × ℕ)

def stockValue : Stock → ℕ
  | [] => 1
  | (p,e)::s => p^e * stockValue s

private def positiveCons (p e : ℕ) (s : Stock) : Stock :=
  if e = 0 then s else (p,e)::s

private theorem value_positiveCons (p e : ℕ) (s : Stock) :
    stockValue (positiveCons p e s) = p^e * stockValue s := by
  by_cases h : e = 0 <;> simp [positiveCons,h,stockValue]

structure Allocation where
  divisor : ℕ
  debit : Stock
  remaining : Stock
deriving Repr, DecidableEq

private def extend (p e j : ℕ) (a : Allocation) : Allocation :=
  ⟨p^j*a.divisor, positiveCons p j a.debit, positiveCons p (e-j) a.remaining⟩

/-- Stock entries split in input order. Exponents zero are omitted from both
output lists. This also specifies the first debited base unambiguously. -/
inductive Splits : Stock → Allocation → Prop
  | nil : Splits [] ⟨1,[],[]⟩
  | cons {p e j : ℕ} {s : Stock} {a : Allocation}
      (le : j ≤ e) (tail : Splits s a) : Splits ((p,e)::s) (extend p e j a)

theorem Splits.values {s : Stock} {a : Allocation} (h : Splits s a) :
    stockValue a.debit = a.divisor ∧ a.divisor * stockValue a.remaining = stockValue s := by
  induction h with
  | nil => simp [stockValue]
  | @cons p e j s a hj tail ih =>
    change stockValue (positiveCons p j a.debit) = p^j*a.divisor ∧
      p^j*a.divisor*stockValue (positiveCons p (e-j) a.remaining) = p^e*stockValue s
    simp only [value_positiveCons,ih.1,true_and]
    calc
      _ = (p^j*p^(e-j)) * (a.divisor*stockValue a.remaining) := by ac_rfl
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hj,ih.2]

/-- Total available multiplicity at one base, also defined for repeated
entries in the stock list. -/
def degree : Stock → ℕ → ℕ
  | [], _ => 0
  | (p,e)::s, x => (if x=p then e else 0) + degree s x

private theorem degree_positiveCons (p e : ℕ) (s : Stock) (x : ℕ) :
    degree (positiveCons p e s) x = (if x=p then e else 0) + degree s x := by
  by_cases h : e = 0 <;> simp [positiveCons,h,degree]

theorem Splits.degrees {s : Stock} {a : Allocation} (h : Splits s a) (x : ℕ) :
    degree a.debit x + degree a.remaining x = degree s x := by
  induction h with
  | nil => rfl
  | @cons p e j s a hj tail ih =>
    change degree (positiveCons p j a.debit) x + degree (positiveCons p (e-j) a.remaining) x =
      (if x=p then e else 0) + degree s x
    rw [degree_positiveCons,degree_positiveCons]
    by_cases he : x=p
    · subst x
      simp
      omega
    · simpa only [if_neg he,zero_add] using ih

private theorem stock_dvd {s : Stock} {v : ℕ×ℕ} (h : v ∈ s) :
    v.1^v.2 ∣ stockValue s := by
  induction s with
  | nil => simp at h
  | cons u s ih =>
    obtain ⟨p,e⟩ := u
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact (ih h).mul_left _

theorem Splits.debit_source {s : Stock} {a : Allocation} (h : Splits s a)
    {v : ℕ×ℕ} (hv : v ∈ a.debit) :
    0 < v.2 ∧ (∃ e, (v.1,e) ∈ s ∧ v.2 ≤ e) ∧ v.1^v.2 ∣ a.divisor := by
  have hd : v.1^v.2 ∣ a.divisor := h.values.1 ▸ stock_dvd hv
  refine ⟨?_,?_,hd⟩ <;> clear hd
  · induction h with
    | nil => simp at hv
    | @cons p e j s a hj tail ih =>
      change v ∈ positiveCons p j a.debit at hv
      by_cases hz : j=0
      · exact ih (by simpa [positiveCons,hz] using hv)
      · simp only [positiveCons,if_neg hz,List.mem_cons] at hv
        rcases hv with rfl | h
        · exact Nat.pos_of_ne_zero hz
        · exact ih h
  · induction h with
    | nil => simp at hv
    | @cons p e j s a hj tail ih =>
      change v ∈ positiveCons p j a.debit at hv
      by_cases hz : j=0
      · obtain ⟨e',he',hle⟩ := ih (by simpa [positiveCons,hz] using hv)
        exact ⟨e',List.mem_cons_of_mem _ he',hle⟩
      · simp only [positiveCons,if_neg hz,List.mem_cons] at hv
        rcases hv with rfl | h
        · exact ⟨e,List.mem_cons_self,hj⟩
        · obtain ⟨e',he',hle⟩ := ih h
          exact ⟨e',List.mem_cons_of_mem _ he',hle⟩

/-- Generate divisors without recursing once the partial divisor exceeds the
threshold. The quotient threshold applies to all remaining bases. -/
def boundedSplits : Stock → ℕ → List Allocation
  | [], cap => if 0 < cap then [⟨1,[],[]⟩] else []
  | (p,e)::s, cap =>
    (List.range (e+1)).flatMap fun j =>
      if p^j ≤ cap then (boundedSplits s (cap / p^j)).map (extend p e j) else []

theorem boundedSplits_sound {s : Stock} {cap : ℕ} {a : Allocation}
    (h : a ∈ boundedSplits s cap) : Splits s a := by
  induction s generalizing cap a with
  | nil =>
    simp only [boundedSplits] at h
    split at h
    · have := List.mem_singleton.mp h
      subst a
      exact .nil
    · simp at h
  | cons entry s ih =>
    obtain ⟨p,e⟩ := entry
    obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp h
    have hj' : j ≤ e := by simpa only [List.mem_range,Nat.lt_succ_iff] using hj
    split at hr
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
      exact .cons hj' (ih hb)
    · simp at hr

private theorem value_pos {s : Stock} (primes : ∀ u ∈ s, Nat.Prime u.1) : 0 < stockValue s := by
  induction s with
  | nil => decide
  | cons u s ih =>
    obtain ⟨p,e⟩ := u
    exact Nat.mul_pos (Nat.pow_pos (primes (p,e) (by simp)).pos) (ih (fun v h => primes v (by simp [h])))

theorem boundedSplits_cover (s : Stock) (primes : ∀ u ∈ s, Nat.Prime u.1)
    {d cap : ℕ} (hd : d ∣ stockValue s) (hc : d ≤ cap) :
    ∃ a ∈ boundedSplits s cap, a.divisor = d := by
  induction s generalizing d cap with
  | nil =>
    have hd1 : d = 1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨⟨1,[],[]⟩,by simp [boundedSplits,show 0 < cap by omega],rfl⟩
  | cons u s ih =>
    obtain ⟨p,e⟩ := u
    have hp : Nat.Prime p := primes (p,e) (by simp)
    have hs : ∀ u ∈ s, Nat.Prime u.1 := fun v h => primes v (by simp [h])
    change d ∣ p^e * stockValue s at hd
    obtain ⟨a,b,ha,hb,hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hpos : 0 < b := Nat.pos_of_dvd_of_pos hb (value_pos hs)
    have hpj : 0 < p^j := Nat.pow_pos hp.pos
    have hl : p^j ≤ cap := (Nat.le_mul_of_pos_right _ hpos).trans (hprod ▸ hc)
    have hcap : b ≤ cap / p^j := (Nat.le_div_iff_mul_le hpj).mpr (by simpa [Nat.mul_comm,hprod] using hc)
    obtain ⟨rest,hm,he⟩ := ih hs hb hcap
    refine ⟨extend p e j rest, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · simp only [if_pos hl]
      exact List.mem_map.mpr ⟨rest,hm,rfl⟩
    · simpa only [extend,he] using hprod.symm

structure Candidate where
  q : ℕ
  b : ℕ
  allocation : Allocation
deriving Repr, DecidableEq

/-- Enumerate the filtered candidates, with the exact donor debit recorded.
The exponent cap is logarithmic in the ceiling. -/
def rows (s : Stock) (lo C : ℕ) (screen : ℕ → Bool) : List Candidate :=
  (boundedSplits s (C+1)).flatMap fun a =>
    (List.range ((C+1).log2+1)).filterMap fun b =>
      let q := 2^b*a.divisor-1
      if 0 < b ∧ lo < q ∧ q ≤ C ∧ screen q = true then some ⟨q,b,a⟩ else none

theorem rows_cover (s : Stock) (primes : ∀ u ∈ s, Nat.Prime u.1)
    (lo C : ℕ) (screen : ℕ → Bool) {q b d : ℕ}
    (hd : d ∣ stockValue s) (hb : 0 < b) (shift : q+1 = 2^b*d)
    (lower : lo < q) (upper : q ≤ C) (accept : screen q = true) :
    ∃ a : Allocation, ⟨q,b,a⟩ ∈ rows s lo C screen ∧ a.divisor = d ∧ Splits s a ∧
      stockValue a.debit = d ∧ d * stockValue a.remaining = stockValue s := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (value_pos primes)
  have hlim : 2^b*d ≤ C+1 := shift ▸ Nat.succ_le_succ upper
  have hpow : 2^b ≤ C+1 := (Nat.le_mul_of_pos_right _ hp).trans hlim
  have hcap : d ≤ C+1 := (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0<2))).trans hlim
  obtain ⟨a,ha,hdv⟩ := boundedSplits_cover s primes hd hcap
  have valid := boundedSplits_sound ha
  refine ⟨a, List.mem_flatMap.mpr ⟨a,ha,?_⟩,hdv,valid,hdv ▸ valid.values.1,hdv ▸ valid.values.2⟩
  have hbnd : b ≤ (C+1).log2 := (Nat.le_log2 (by omega : C+1 ≠ 0)).mpr hpow
  refine List.mem_filterMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  have hq : 2^b*a.divisor-1 = q := by rw [hdv,←shift]; omega
  simp [hq,hb,lower,upper,accept]

end Core3139Candidates

namespace Core3139Rows
open Core3139Prefix

def D : ℕ := 1565001
def baseState : State := ⟨1,D,2097152,1565001,false⟩
def with31 : State := ⟨1,48515031,67108864,48515031,false⟩
def with31and61 : State := ⟨1,95465061,134217728,95465061,false⟩
def target (a : ℕ) : ℚ := (2:ℚ)^(a+1)/((2:ℚ)^a+1)
def Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*D*(∏ p ∈ P,p)

private theorem map_odd (A : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]

theorem base_capacity {a : ℕ} {P : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈P, p.Prime ∧ p≠2) (E : Balance a P) : Capacity P D := by
  have hd : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have seedodd : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have codd : ordCompl[2] D = D :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have prododd : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr fun h2 => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp h2).symm
  have oddE : (2^a+1)*(∏ p ∈ P, ordCompl[2] (p+1)) = D * ∏ p ∈ P,p := by
    simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two,
      seedodd, codd, map_odd, prododd, mul_one, one_mul] using
      congrArg (fun x : ℕ => ordCompl[2] x) E
  exact ⟨2^a+1,oddE.symm.trans (Nat.mul_comm _ _)⟩

theorem base_mass {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime) (E : Balance a P) :
    (2097152:ℚ)/1565001*(∏ p∈P, (1+1/(p:ℚ))) = target a := by
  have castE : ((2:ℚ)^a+1)*2^21*(∏ q ∈ P,((q:ℚ)+1)) =
        (2:ℚ)^(a+1)*1565001*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [D,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
        using congrArg (Nat.cast : ℕ → ℚ) E
  have pos : (0:ℚ) < ∏ p∈P,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast (hp p h).pos
  have hc (q : ℕ) (hq : q ∈ P) : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by
    have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q hq).ne_zero
    field_simp
  rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, target]
  have hpow : 0 < (2:ℚ)^a+1 := by positivity
  field_simp
  linear_combination castE

theorem base_model {a : ℕ} {P F : Finset ℕ} {track : Bool} (ha : 0<a)
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 ∧ p∉F)
    (ht : track = true → ∃ r∈P, eligible r=true) (E : Balance a P) :
    Model track F (target a) baseState P := by
  refine ⟨by decide,by decide,dvd_refl _,base_capacity ha (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) E,
    ?_,base_mass (fun p h => (hp p h).1) E,fun t _ => ht t⟩
  intro r hr
  obtain ⟨pr,h2,h3,h139,hF⟩ := hp r hr
  refine ⟨pr,h2,h3,?_,hF,pr.one_lt⟩
  change ¬r ∣ D
  rw [show D=3^4*139^2 by decide]
  intro hx
  rcases pr.dvd_mul.mp hx with h | h
  · exact h3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h))
  · exact h139 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 139)).mp (pr.dvd_of_dvd_pow h))

/-- Initial conditioning on a known support prime need not respect the later
increasing enumeration. It augments the forbidden set and keeps its old floor. -/
theorem condition_present {track : Bool} {P F : Finset ℕ} {s s' : State} {T : ℚ} {q : ℕ}
    (M : Model track F T s P) (hq : q∈P) (hd : oddShift q∣s.stock)
    (stock : s'.stock = s.stock / oddShift q * q)
    (prev : s'.previous = s.previous) (dpos : 0<s'.den) (sden : s'.stock∣s'.den)
    (mass : (s'.num:ℚ)/s'.den = (s.num:ℚ)/s.den * (1+1/(q:ℚ)))
    (seen : s'.seen = (s.seen || eligible q)) :
    Model track (insert q F) T s' (P.erase q) := by
  have split := (Nat.mul_div_cancel' hd).symm
  have qpos := (M.members q hq).1.pos
  refine ⟨?_,dpos,sden,?_,?_,?_,?_⟩
  · rw [stock]
    exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd M.stock_pos hd) (Nat.ordCompl_pos 2 (by omega))) qpos
  · rw [stock]
    exact Core19181Capacity.take_root M.capacity hq split
  · intro r hr
    obtain ⟨hne,hrP⟩:=Finset.mem_erase.mp hr
    obtain ⟨pr,h2,h3,nd,nF,hl⟩ := M.members r hrP
    refine ⟨pr,h2,h3,?_,by simp [hne,nF],prev ▸ hl⟩
    rw [stock]
    intro h
    rcases pr.dvd_mul.mp h with hh | hh
    · exact nd (hh.trans (Nat.div_dvd_of_dvd hd))
    · exact hne ((Nat.prime_dvd_prime_iff_eq pr (M.members q hq).1).mp hh)
  · rw [mass,mul_assoc,Finset.mul_prod_erase P (fun p : ℕ => 1+1/(p:ℚ)) hq]
    exact M.mass
  · intro ht hs
    rw [seen] at hs
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp hs
    obtain ⟨r,hm,he⟩ := M.terminal ht h1
    refine ⟨r,Finset.mem_erase.mpr ⟨?_,hm⟩,he⟩
    rintro rfl
    simp [h2] at he

private theorem odd31 : oddShift 31 = 1 := by
  change ordCompl[2] ((2:ℕ)^5) = 1
  exact Nat.ordCompl_self_pow Nat.prime_two

private theorem odd61 : oddShift 61 = 31 := by
  change ordCompl[2] ((2:ℕ)^1 * 31) = 31
  rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,one_mul]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 31 Nat.prime_two).mpr (Or.inr (by decide))

theorem force31 {track : Bool} {P F : Finset ℕ} {a : ℕ}
    (M : Model track F (target a) baseState P) (hq : 31∈P) :
    Model track (insert 31 F) (target a) with31 (P.erase 31) := by
  apply condition_present M hq <;> first | decide | norm_num [baseState,with31,D,odd31]

theorem force61 {track : Bool} {P F : Finset ℕ} {a : ℕ}
    (M : Model track F (target a) with31 P) (hq : 61∈P) :
    Model track (insert 61 F) (target a) with31and61 (P.erase 61) := by
  apply condition_present M hq <;> first | decide | norm_num [with31,with31and61,odd61]

theorem high_terminal {a t k : ℕ} {P : Finset ℕ} (ht : 8≤t) (hk : Odd k)
    (ha : a=2^t*k) (hp : ∀ p∈P,p.Prime) (E : Balance a P) : ∃ q∈P,eligible q=true := by
  obtain ⟨q,hm,_,_,_,hq3,_,_,⟨j,hj⟩,_⟩ :=
    Core3139Terminal.terminal_root_reserved (by omega : 1<t) hk ha hp E
  have hpow : 512 ∣ 2^(t+2) := by
    change 2^9 ∣ (2:ℕ)^(t+2)
    exact pow_dvd_pow 2 (by omega)
  have hx := hpow.mul_left j
  exact ⟨q,hm,decide_eq_true ⟨hq3,by omega⟩⟩


theorem row_without31 {a : ℕ} {P F : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 ∧ p∉F)
    (h31 : 31∉P) (E : Balance a P) :
    Model false (insert 31 F) (target a) baseState P := by
  apply base_model ha _ (by simp) E
  intro p hm
  obtain ⟨pr,h2,h3,h139,nf⟩:=hp p hm
  have ne : p≠31 := fun h => h31 (h ▸ hm)
  exact ⟨pr,h2,h3,h139,by simp [ne,nf]⟩

/-- The remaining two large-height rows start at precisely the numerical
states used by the interval driver, with the appropriate conditioned primes
removed from the actual support. -/
theorem rows_high {a t k : ℕ} {P F : Finset ℕ} (ha0 : 0<a) (ht : 8≤t)
    (hk : Odd k) (ha : a=2^t*k) (hp : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 ∧ p∉F)
    (h31 : 31∈P) (E : Balance a P) :
    (61∉P ∧ Model true (insert 31 (insert 61 F)) (target a) with31 (P.erase 31)) ∨
    (61∈P ∧ Model true (insert 61 (insert 31 F)) (target a) with31and61 ((P.erase 31).erase 61)) := by
  have witness := high_terminal ht hk ha (fun p h => (hp p h).1) E
  by_cases h61 : 61∈P
  · refine Or.inr ⟨h61,?_⟩
    have M := base_model (track:=true) ha0 hp (fun _ => witness) E
    exact force61 (force31 M h31) (Finset.mem_erase.mpr ⟨by decide,h61⟩)
  · refine Or.inl ⟨h61,?_⟩
    apply force31 _ h31
    apply base_model ha0 _ (fun _ => witness) E
    intro p hm
    obtain ⟨pr,h2,h3,h139,nf⟩ := hp p hm
    have ne : p≠61 := fun he => h61 (he ▸ hm)
    exact ⟨pr,h2,h3,h139,by simp [ne,nf]⟩

end Core3139Rows

#print axioms Core3139Rows.base_model
#print axioms Core3139Rows.force31
#print axioms Core3139Rows.force61
#print axioms Core3139Rows.high_terminal
#print axioms Core3139Rows.row_without31
#print axioms Core3139Rows.rows_high
#print axioms Core3139Candidates.boundedSplits_sound
#print axioms Core3139Candidates.boundedSplits_cover
#print axioms Core3139Candidates.rows_cover
#print axioms Core3139Gap.reject_loss
#print axioms Core3139Gap.check_cross
#print axioms Core3139Gap.reject_from_ledger
