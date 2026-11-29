import LeafH2Primes
namespace Core3139HeightTwoLeaves
open Core3139Prefix

/-- Decoding a shift from an explicit power of two and an odd cofactor
avoids recomputing the factorization during each child reconstruction. -/
theorem take_by_shift (s : State) (q b d : ℕ) (eq : q+1=2^b*d) (odd : ¬2∣d) :
    take s q = ⟨q,s.stock/d*q,s.num*2^b,s.den/d*q,s.seen || eligible q⟩ := by
  have hn : d≠0 := by intro z; simp [z] at odd
  have hd : oddShift q=d := by
    change ordCompl[2] (q+1)=d
    rw [eq,Nat.ordCompl_pow_mul_of_not_dvd b Nat.prime_two odd]
  have hb : twoShift q=b := by
    change (q+1).factorization 2 = b
    rw [eq,Nat.factorization_mul (pow_ne_zero _ (by decide)) hn, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd,Nat.add_zero]
  simp only [take,hd,hb]
end Core3139HeightTwoLeaves
