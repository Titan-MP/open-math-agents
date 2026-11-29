import Astra4StrategyReduction
import Astra4StrategyHeights

namespace Core3139Astra4Strategy
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139LowSeed Core3139ExponentCover

/-- For the fixed core, the original R8.H2 follows from the three low
interval rows and arithmetic finiteness at each of the 68 indicated heights. -/
theorem finite_R8_of_68_heights
    (low : ∀ r : Row, excludes false r.forbidden r.precision r.state)
    (middle : ∀ t∈intermediateHeights, (exponentsAt t).Finite) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S,(1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  apply finite_R8_of_fixed_heights low
  intro t range
  by_cases mem : t∈intermediateHeights
  · exact middle t mem
  apply Set.finite_empty.subset
  rintro a ⟨_,_,k,hk,ha,P,hp,E⟩
  have inputs := Finset.mem_Ico.mp range
  have sub : UnitaryPerfectShiftSieve.spent ⊆ Core3139SeedRows.spent := by decide
  have choice := intermediate_or_high inputs.1 hk ha (fun p hm => (hp p hm).1)
    (fun p hm hf => (hp p hm).2.2 (sub hf)) E
  exact (choice.elim mem (Nat.not_le.mpr inputs.2)).elim

#print axioms finite_R8_of_68_heights
end Core3139Astra4Strategy
