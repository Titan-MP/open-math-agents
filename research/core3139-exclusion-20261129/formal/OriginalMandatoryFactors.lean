import ExponentCover
import MandatoryFactors

/-! Mandatory simple prime divisors in the original fixed-core R8 test. -/
namespace Core3139OriginalMandatory
open Core3139ExponentCover Core3139SeedRows Core3139Rows

/-- Retain the inclusion of the residual support in the ordinary prime support
when cancelling the forced block. -/
theorem residual_subset_of_original {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    ∃ P ⊆ S, admissible P ∧ Balance a P := by
  obtain ⟨hpr,hout,hE⟩ := UpstreamSplit.balance_of_test ha hp E
  have hB := UpstreamBlock.block_subset (fun p hm => (hpr p hm).1) hE
  refine ⟨_,Finset.sdiff_subset,?_,UpstreamBlock.nat_balance hE hB⟩
  intro q hm
  obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp hm
  refine ⟨(hpr q hS).1,(hpr q hS).2,?_⟩
  have hcore := hout q hS
  simp only [spent,Finset.mem_insert,Finset.mem_singleton,not_or] at hF hcore ⊢
  tauto

/-- Every support passing the R8 Euler test at exponent at least five contains seven. -/
theorem seven_mem_original {a : ℕ} {S : Finset ℕ} (ha : 5≤a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) : 7∈S := by
  obtain ⟨P,sub,hP,B⟩ := residual_subset_of_original (by omega) hp E
  exact sub (Core3139Mandatory.seven_mem ha hP B)

/-- Every support passing the R8 Euler test at exponent at least sixteen contains eleven. -/
theorem eleven_mem_original {a : ℕ} {S : Finset ℕ} (ha : 16≤a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) : 11∈S := by
  obtain ⟨P,sub,hP,B⟩ := residual_subset_of_original (by omega) hp E
  exact sub (Core3139Mandatory.eleven_mem ha hP B)

end Core3139OriginalMandatory
