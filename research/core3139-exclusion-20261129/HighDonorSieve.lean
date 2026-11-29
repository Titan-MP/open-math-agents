import AstraHighFactors
import AstraBridgeDemand

/-! Forced divisors of prime successors in the two tracked fixed-core rows. -/
namespace Core3139HighDonor
open Core3139Prefix Core3139Rows Core3139SmallRows Core3139HighFactors

/-- A numerical certificate assumes membership of one candidate, follows forced
odd prime divisors of successors, and detects an exhausted or forbidden prime. -/
inductive Witness
  | composite (factor : ℕ)
  | forbidden (edges : List (ℕ × ℕ)) (p : ℕ)
  | overload (edges : List (ℕ × ℕ)) (p e : ℕ)
  deriving Repr

private def listedPrimes : List ℕ :=
  [5,7,17,19,23,29,37,41,47,53,59,83,89,97,107,113,137,151,251,293,331,337,349,373,439,449,563,569,677,1009,1013,2017,2251,2711,4729,6301,6827,6961,7993,8363,11617,12601,12641,13921,16427,16481,16993,17761,18859,22699,23609,26539,36779,53419,54443,56747,61099,65707,71339]

set_option maxRecDepth 8192 in
private theorem listed_prime {p : ℕ} (hp : p∈listedPrimes) : p.Prime := by
  simp only [listedPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

def extend (D : ℕ) : List (ℕ × ℕ) → Finset ℕ → Option (Finset ℕ)
  | [], A => some A
  | (q,p)::rest, A =>
    if q ∈ A ∧ p∈listedPrimes ∧ ¬ 2 ∣ p ∧ ¬ p ∣ D ∧ p ∣ q+1 then
      extend D rest (insert p A)
    else none

def verdict (D : ℕ) (F : Finset ℕ) (q : ℕ) : Witness → Bool
  | .composite d => decide (1 < d ∧ d < q ∧ d ∣ q)
  | .forbidden edges p => ((extend D edges {q}).map fun A => decide (p ∈ A ∧ p ∈ F)).getD false
  | .overload edges p e => ((extend D edges {q}).map fun A =>
      decide (p.Prime ∧ p ∣ D ∧ ¬2∣p ∧ p^e ∣ ∏ v ∈ A, (v+1) ∧ ¬p^e ∣ D)).getD false

private theorem member_of_shift {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {p q : ℕ} (hq : q∈R) (pr : p.Prime)
    (odd : ¬ 2∣p) (nd : ¬p∣s.stock) (d : p∣q+1) : p∈R := by
  have full := ((Nat.dvd_ordCompl_of_dvd_not_dvd d odd).trans
    (Finset.dvd_prod_of_mem (fun x : ℕ => oddShift x) hq)).trans M.capacity
  have dv := (pr.dvd_mul.mp full).resolve_left nd
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp dv
  rwa [(Nat.prime_dvd_prime_iff_eq pr (M.members r hr).1).mp hd]

private theorem extend_sound {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {D : ℕ} (ds : s.stock ∣ D) (edges : List (ℕ × ℕ))
    {A B : Finset ℕ} (sub : A ⊆ R) (ev : extend D edges A = some B) : B ⊆ R := by
  induction edges generalizing A with
  | nil =>
    simp only [extend,Option.some.injEq] at ev
    exact ev ▸ sub
  | cons edge rest ih =>
    obtain ⟨q,p⟩ := edge
    simp only [extend] at ev
    split at ev
    · rename_i valid
      obtain ⟨hq,pr,odd,nd,d⟩ := valid
      exact ih (Finset.insert_subset_iff.mpr ⟨member_of_shift M (sub hq) (listed_prime pr) odd
        (fun x => nd (x.trans ds)) d,sub⟩) ev
    · contradiction

private theorem strip_product (A : Finset ℕ) :
    ordCompl[2] (∏ v∈A,(v+1)) = ∏ v∈A,oddShift v := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert v U hv ih => simp only [Finset.prod_insert hv,Nat.ordCompl_mul,ih]

theorem verdict_sound {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) {D : ℕ} (ds : s.stock ∣ D)
    (unavailable : ∀ p ∈ R, ¬ p ∣ D) {q : ℕ} (hq : q ∈ R) (w : Witness) :
    verdict D F q w = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  cases w with
  | composite d =>
    obtain ⟨lo,hi,div⟩ := of_decide_eq_true yes
    rcases ((M.members q hq).1.eq_one_or_self_of_dvd d div) with h|h <;> omega
  | forbidden edges p =>
    simp only [verdict] at yes
    cases ev : extend D edges {q} with
    | none => simp [ev] at yes
    | some A =>
      simp only [ev, Option.map_some, Option.getD_some,decide_eq_true_eq] at yes
      have sub := extend_sound M ds edges (Finset.singleton_subset_iff.mpr hq) ev
      exact (M.members p (sub yes.1)).2.2.2.2.1 yes.2
  | overload edges p e =>
    simp only [verdict] at yes
    cases ev : extend D edges {q} with
    | none => simp [ev] at yes
    | some A =>
      simp only [ev, Option.map_some,Option.getD_some,decide_eq_true_eq] at yes
      obtain ⟨pr,div,odd,pay,excess⟩ := yes
      have sub := extend_sound M ds edges (Finset.singleton_subset_iff.mpr hq) ev
      have oddPow : ¬ 2∣p^e := fun d => odd (Nat.prime_two.dvd_of_dvd_pow d)
      have divShift := Nat.dvd_ordCompl_of_dvd_not_dvd pay oddPow
      rw [strip_product] at divShift
      have full := (divShift.trans (Finset.prod_dvd_prod_of_subset _ _ (fun v : ℕ => oddShift v) sub)).trans M.capacity
      have cop : Nat.Coprime p (∏ v ∈ R, v) := by
        apply Nat.Coprime.prod_right
        intro v hv
        apply pr.coprime_iff_not_dvd.mpr
        intro dv
        have h := (Nat.prime_dvd_prime_iff_eq pr (M.members v hv).1).mp dv
        exact unavailable v hv (h ▸ div)
      exact excess (((cop.pow_left e).dvd_of_dvd_mul_right full).trans ds)

/-- A common enlargement of the two high-row stocks. Both 31 and 61 are
already unavailable as residual primes in both rows. -/
def pool : ℕ := 3^3*11*13*31*61*139^2

private theorem pool_sound (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) :
    (reducedState b).stock ∣ pool ∧ ∀ p∈R, ¬p∣pool := by
  constructor
  · cases b <;> decide +kernel
  intro p hp d
  have pr := (M.members p hp).1
  have gave := Nat.mem_primeFactors.mpr ⟨pr,d,(by decide : pool≠0)⟩
  have fact : pool.primeFactors = {3,11,13,31,61,139} := by decide +kernel
  rw [fact] at gave
  simp only [Finset.mem_insert,Finset.mem_singleton] at gave
  have no := (M.members p hp).2.2.2.2.1
  rcases gave with rfl|rfl|rfl|rfl|rfl|rfl <;> apply no <;> cases b <;> decide +kernel

def banned : Finset ℕ := {3,5,7,11,13,19,23,31,61,137,139,151,547,4831,9661}

theorem impossible (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) {q : ℕ} (hq : q∈R)
    (w : Witness) : verdict pool banned q w = false := by
  have adm := pool_sound b M
  have sub : banned ⊆ reducedForbidden b := by cases b <;> decide +kernel
  have N : Model true banned T (reducedState b) R := by
    refine {M with members := ?_}
    intro p hp
    obtain ⟨pr,h2,h3,div,nf,lb⟩ := M.members p hp
    exact ⟨pr,h2,h3,div,fun h => nf (sub h),lb⟩
  exact verdict_sound N adm.1 adm.2 hq w

/-- Verify consecutive members of one arithmetic progression. -/
def table (first step : ℕ) : List Witness → Bool
  | [] => true
  | w::ws => verdict pool banned first w && table (first+step) step ws

theorem table_excludes (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R)
    {first step i : ℕ} {ws : List Witness}
    (checked : table first step ws = true) (bound : i < ws.length) :
    first+step*i ∉ R := by
  induction ws generalizing first i with
  | nil => simp at bound
  | cons w ws ih =>
    simp only [table, Bool.and_eq_true] at checked
    obtain ⟨yes,rest⟩ := checked
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      exact fun h => Bool.noConfusion ((impossible b M h w).symm.trans yes)
    | succ j =>
      have h := ih rest (by simpa using bound : j<ws.length)
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end Core3139HighDonor
