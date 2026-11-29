import Astra4StrategyFermatTable

namespace Core3139Astra4Strategy
/-- Possible high binary heights below the transfer threshold. -/
def intermediateHeights : List ℕ :=
  (List.range 140).filter (fun t => decide (8≤t ∧ t∉FermatShift.excludedHeights))

theorem intermediate_length : intermediateHeights.length = 68 ∧ intermediateHeights.Nodup := by
  decide +kernel

theorem intermediate_or_high {a t k : ℕ} {P : Finset ℕ} (ht : 8 ≤ t) (hk : Odd k)
    (ha : a = 2^t*k) (prime : ∀ p ∈ P, p.Prime)
    (outside : ∀ p∈P, p∉UnitaryPerfectShiftSieve.spent)
    (E : (2^a+1)*2^21*(∏ p∈P,(p+1)) = 2^(a+1)*1565001*(∏ p∈P,p)) :
    t∈intermediateHeights ∨ 140≤t := by
  by_cases h : 140≤t
  · exact Or.inr h
  left
  have notExcluded : t∉FermatShift.excludedHeights := fun mem =>
    FermatShift.exclude_heights (b:=21) (e:=a+1) mem prime outside E hk ha
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨ht,notExcluded⟩⟩

#print axioms intermediate_length
#print axioms intermediate_or_high
end Core3139Astra4Strategy
