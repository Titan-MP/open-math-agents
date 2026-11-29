import HighAstra47103Combine
import HighAstra47103W015

/-! The tracked 170-bit rows have two possible least residual primes.
The search certificates discharge the final 47, 103 alternative. -/
namespace Core3139HighClosure.Astra47103
open Core3139Prefix Core3139HighFactors Core3139SmallRows

/-- The ordered 47, 103 prefix has no completion in the specified interval. -/
theorem exclude103 : Core3139HighClosure.Tree.Excluded (take FortySeven.point 103) := by
  have ext (s t : State) (a : s.previous=t.previous) (b : s.stock=t.stock)
      (c : s.num=t.num) (d : s.den=t.den) (e : s.seen=t.seen) : s=t := by
    cases s; cases t; simp_all
  rw [show take FortySeven.point 103=⟨103,564845551479,1099511627776,564845551479,false⟩ by
    apply ext <;> decide +kernel]
  exact @whole

/-- No tracked model survives the least-prime choice 47 in the row with 61. -/
theorem exclude47 {R : Finset ℕ} {T : ℚ} (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (reducedForbidden true) T FortySeven.point R) : False := exclude47_of (@exclude103) lo hi M

/-- Both original 170-bit tracked rows force 17 or 43 as the least
prime remaining after 7, 11, and 13. The two alternatives are disjoint. -/
theorem exclusive_least (b : Bool) {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R) :
    let U := ((R.erase 7).erase 11).erase 13
    (17∈U ∧ 43∉U ∧ ∀ r∈U,17≤r) ∨ (43∈U ∧ 17∉U ∧ ∀ r∈U,43≤r) := exclusive_of (@exclude103) b lo hi M

end Core3139HighClosure.Astra47103

#print axioms Core3139HighClosure.Astra47103.exclude103
#print axioms Core3139HighClosure.Astra47103.exclude47
#print axioms Core3139HighClosure.Astra47103.exclusive_least
