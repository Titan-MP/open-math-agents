import HighDonorBounds
import PackingRowReserve

/-! In either high row, 17 consumes two of the three residual factors of 3.
The compulsory terminal consumes the last one. -/
namespace Core3139HighClosure
open Core3139Prefix Core3139Rows Core3139SmallRows Core3139HighFactors
open Core3139HighDonor Core3139PackingRow

def post17 (b : Bool) : State :=
  {take (reducedState b) 17 with previous := (reducedState b).previous}

def block17 (b : Bool) := insert 17 (reducedForbidden b)

theorem condition17 (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h : 17∈R) :
    Model true (block17 b) T (post17 b) (R.erase 17) := by
  apply Core3139Rows.condition_present M h <;> cases b <;> decide +kernel

private theorem three_cop {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) : Nat.Coprime 3 (∏ q∈R,q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes Nat.prime_three (M.members q hq).1).mpr (M.members q hq).2.2.1.symm

/-- The terminal is the unique residual prime congruent to two modulo three.
Its successor contains exactly one factor of three. -/
theorem terminal_unique (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R) :
    ∃ t∈R.erase 17, eligible t=true ∧ 471041≤t ∧ ¬9∣t+1 ∧
      ∀ q∈R.erase 17, q≠t → q%3=1 := by
  have N := condition17 b M h17
  obtain ⟨t,ht,he⟩ := N.terminal rfl (by cases b <;> decide +kernel)
  have ht3 : t%3=2 ∧ t%512=1 := of_decide_eq_true he
  have vt := Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣t+1 by omega) (by decide : ¬2∣3)
  have no : ¬9∣∏ q∈R.erase 17,oddShift q := by
    intro hv
    have v := ((three_cop N).pow_left 2).dvd_of_dvd_mul_right (hv.trans N.capacity)
    exact (by cases b <;> decide +kernel : ¬9∣(post17 b).stock) v
  refine ⟨t,ht,he,(member_bounds b M (Finset.mem_of_mem_erase ht)).1 he,?_,?_⟩
  · intro hv
    exact no ((Nat.dvd_ordCompl_of_dvd_not_dvd hv (by decide : ¬2∣9)).trans
      (Finset.dvd_prod_of_mem (fun q : ℕ => oddShift q) ht))
  · intro q hq ne
    have nq3 := (N.members q hq).2.2.1
    have pr := (N.members q hq).1
    have nz : ¬3∣q := fun d => nq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
    by_contra notOne
    have vq := Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣q+1 by omega) (by decide : ¬2∣3)
    have mem := Finset.mem_erase.mpr ⟨ne,hq⟩
    apply no
    rw [←Finset.mul_prod_erase (R.erase 17) (fun q : ℕ => oddShift q) ht]
    exact Nat.mul_dvd_mul vt (vq.trans (Finset.dvd_prod_of_mem (fun q : ℕ => oddShift q) mem))

/-- Every root family below the terminal threshold packs into the stock
with the last factor of three removed. -/
theorem terminal_packing (b : Bool) {T : ℚ} {R A : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R)
    (sub : A ⊆ R.erase 17) (near : ∀ q∈A,q<471041)
    (roots : ∀ q∈A, ∀ r∈R.erase 17, ¬r∣q+1) :
    (∏ q∈A,oddShift q) ∣ (post17 b).stock / 3 := by
  have N := condition17 b M h17
  obtain ⟨t,ht,he,lb,_,_⟩ := terminal_unique b M h17
  have ht3 : t%3=2 ∧ t%512=1 := of_decide_eq_true he
  exact reserved_family N sub roots ht (fun h => (not_lt_of_ge lb) (near t h))
    (Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣t+1 by omega) (by decide)) (three_cop N) (by decide)

end Core3139HighClosure
#print axioms Core3139HighClosure.condition17
#print axioms Core3139HighClosure.terminal_unique
#print axioms Core3139HighClosure.terminal_packing
