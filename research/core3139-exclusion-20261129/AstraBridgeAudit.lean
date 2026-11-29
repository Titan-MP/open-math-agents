import AstraBridgeDemand
#print axioms Core3139Preloaded.Branch.stock_spec
#print axioms Core3139Preloaded.preload
#print axioms Core3139Preloaded.cover_support
#print axioms Core3139Preloaded.seed_free_139
#print axioms Core3139Preloaded.shifted_product_139
#print axioms Core3139Preloaded.large_139_donor
#print axioms Core3139Preloaded.row_demand_139
#print axioms Core3139Preloaded.bound_of_original_with139
#print axioms Core3139Preloaded.finite_original_R8_with139

namespace AstraBridgeRegistryAudit

def H2 : Prop :=
  let c : ℕ := 3^7*139^2
  {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite

theorem exact_registered : Core3139Preloaded.RemainingWith139 → H2 :=
  Core3139Preloaded.finite_original_R8_with139
#print axioms exact_registered

end AstraBridgeRegistryAudit
