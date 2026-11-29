import Astra4StrategyTerminal

namespace Core3139Astra4Strategy
open Core3139Rows Core3139SmallRows Core3139SeedRows Core3139Prefix Core3139ExponentCover
open Core3139LowSeed

/-- The prime removed from the actual balance also satisfies the finite sieve. -/
theorem high_odd_model {a t k : ℕ} {P : Finset ℕ} (ht : 140≤t) (hk : Odd k)
    (ha : a=2^t*k) (hp : admissible P) (E : Balance a P) (h31 : 31∈P) :
    ∃ z : ℕ, 2^151≤z ∧ Model false Row.odd31.forbidden (target a/(1+1/(z:ℚ)))
      Row.odd31.state ((P.erase z).erase 31) := by
  have hpr := fun p h => (hp p h).1
  obtain ⟨q,hq,f,hmod,form,cap⟩ :=
    Core3139Terminal.erase_fermat_terminal (by omega : 1<t) hk ha hpr E
  have big := terminal_size ht f hmod form
  have M : Model false spent (target a/(1+1/(q:ℚ))) (initial 3 521667 21) (P.erase q) := by
    refine ⟨by decide,by decide,by decide,cap,?_,?_,by simp⟩
    · intro p hm
      obtain ⟨pr,np,nF⟩ := hp p (Finset.mem_of_mem_erase hm)
      have n3 : p≠3 := fun e => nF (e ▸ (by decide : 3∈spent))
      have n139 : p≠139 := fun e => nF (e ▸ (by decide : 139∈spent))
      refine ⟨pr,np,n3,?_,nF,pr.one_lt⟩
      change ¬p∣521667
      rw [show (521667:ℕ)=3^3*139^2 by decide]
      intro hd
      rcases pr.dvd_mul.mp hd with h|h
      · exact n3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h))
      · exact n139 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow h))
    · have u : (1:ℚ)+1/q ≠ 0 := by positivity
      apply (eq_div_iff u).mpr
      change (2097152:ℚ)/1565001 * _ * _ = _
      rw [mul_right_comm, mul_assoc, Finset.mul_prod_erase P (fun p => 1+1/(p:ℚ)) hq]
      exact base_mass hpr E
  refine ⟨q,big,?_⟩
  have hm : 31∈P.erase q := Finset.mem_erase.mpr ⟨by omega,h31⟩
  rw [show Row.odd31.forbidden=insert 31 spent by decide +kernel]
  apply condition_present M hm <;> decide +kernel

#print axioms high_odd_model
end Core3139Astra4Strategy
