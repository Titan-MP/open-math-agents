import HighClosureWith61
import HighClosureWithout61
import HighClosureDonors

namespace Core3139HighClosure
open Core3139Prefix Core3139HighFactors Core3139Rows Core3139SmallRows

def residual (R : Finset ℕ) := (((R.erase 7).erase 11).erase 13).erase 17

private theorem erase139 {q : ℕ} {R : Finset ℕ} (cop : Nat.Coprime 19321 (q+1))
    (need : 19321∣∏ p∈R,(p+1)) : 19321∣∏ p∈R.erase q,(p+1) := by
  by_cases h : q∈R
  · rw [←Finset.mul_prod_erase R (fun p : ℕ => p+1) h] at need
    exact cop.dvd_of_dvd_mul_left need
  · simpa [Finset.erase_eq_of_notMem h] using need

/-- Apply the numerical first-prime bounds directly to either original
tracked row, before removing the fixed primes. The two 139 factors give
the additional donor lower bound shown for each row. -/
theorem high_row17 (b : Bool) {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R)
    (h17 : 17∈R) (need : 19321∣∏ p∈R,(p+1)) :
    (∃ q∈options b,q∈residual R ∧ ∀ r∈residual R,q≤r) ∧
    (∃ t∈residual R, eligible t=true ∧ 471041≤t ∧ ¬9∣t+1 ∧
      ∀ q∈residual R, q≠t → q%3=1) ∧
    ∃ d∈residual R, donorFloor b≤d ∧ 139∣d+1 := by
  have N := conditioned b lo hi M
  have h : 17∈((R.erase 7).erase 11).erase 13 := by simp [h17]
  have d := erase139 (q:=13) (by decide) (erase139 (q:=11) (by decide)
    (erase139 (q:=7) (by decide) need))
  refine ⟨forced_of_test b ?_ lo hi N h, terminal_unique b N h, donor17 b hi N h d⟩
  cases b
  · exact Without61.check
  · exact With61.check

end Core3139HighClosure
#print axioms Core3139HighClosure.high_row17
