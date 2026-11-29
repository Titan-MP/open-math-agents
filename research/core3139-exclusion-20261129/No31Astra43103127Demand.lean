import No31Astra43103127Reserve
namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31

private theorem seed_free_by_period (a p k : ℕ) (hk : 0<k)
    (period : (2:ℕ)^k ≡ 1 [MOD p]) (table : ∀ r : Fin k, (2^r.val+1)%p≠0) :
    ¬p∣2^a+1 := by
  have red : (2:ℕ)^a ≡ 2^(a%k) [MOD p] := by
    calc
      (2:ℕ)^a = 2^(a%k)*(2^k)^(a/k) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%k)*1^(a/k) [MOD p] := (period.pow _).mul_left _
      _ = _ := by simp
  intro d
  have rem := red.add_right 1
  change (2^a+1)%p = (2^(a%k)+1)%p at rem
  exact table ⟨_,Nat.mod_lt _ hk⟩ (rem.symm.trans (Nat.mod_eq_zero_of_dvd d))

private theorem shifted_of_support {a p : ℕ} {P : Finset ℕ}
    (E : Balance a P) (mem : p∈P) (pr : p.Prime) (p2 : ¬p∣2^21)
    (free : ¬p∣2^a+1) : p∣∏ q∈P,(q+1) := by
  have d := (Finset.dvd_prod_of_mem (fun q:ℕ => q) mem).mul_left (2^(a+1)*D)
  rw [←show (2^a+1)*2^21*(∏ q∈P,(q+1))=_ from E] at d
  rcases pr.dvd_mul.mp d with hx|hx
  · rcases pr.dvd_mul.mp hx with h|h
    · exact (free h).elim
    · exact (p2 h).elim
  · exact hx

/-- The seed never supplies 103 or 127. Together with the registered
139² requirement, their full product must divide the unknown successors. -/
theorem joint_demand_43_103_127 {a : ℕ} {P : Finset ℕ} (reg : a%6≠3)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) :
    252738001∣∏ q∈rem43103127 P,(q+1) := by
  have h103 := shifted_of_support E (sub (by decide : 103∈knownBlock .p43_103 127))
    (by decide) (by decide) (seed_free_by_period a 103 51 (by decide) (by decide) (by decide +kernel))
  have h127 := shifted_of_support E (sub (by decide : 127∈knownBlock .p43_103 127))
    (by decide) (by decide) (seed_free_by_period a 127 7 (by decide) (by decide) (by decide +kernel))
  have h139 := Core3139Preloaded.shifted_product_139 reg E
  have demand : 252738001∣∏ q∈P,(q+1) :=
    (by decide : Nat.Coprime (103*127) 19321).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 103 127).mul_dvd_of_dvd_of_dvd h103 h127) h139
  rw [←Finset.prod_sdiff sub (f:=fun q:ℕ => q+1)] at demand
  have tailD := (by decide +kernel :
    Nat.Coprime 252738001 (∏ q∈knownBlock .p43_103 127,(q+1))).dvd_of_dvd_mul_right demand
  simpa only [knownBlock,rem43103127,tail,Core3139AstraNo31.residual,Finset.sdiff_insert,
    Finset.sdiff_singleton_eq_erase] using tailD

/-- Cancel either one copy of 139 or no copies, according to the two successors. -/
theorem joint_demand_after_two {R : Finset ℕ} {q x g h d : ℕ}
    (demand : 252738001∣∏ r∈R,(r+1)) (mq : q∈R) (mx : x∈R.erase q)
    (gpos : 0<g) (factor : 252738001=g*d) (shift : (q+1)*(x+1)=g*h)
    (cop : Nat.Coprime d h) : d∣∏ r∈(R.erase q).erase x,(r+1) := by
  rw [←Finset.mul_prod_erase R (fun r:ℕ => r+1) mq,
    ←Finset.mul_prod_erase (R.erase q) (fun r:ℕ => r+1) mx] at demand
  change 252738001 ∣ (q+1)*((x+1)*_) at demand
  rw [←Nat.mul_assoc,shift,Nat.mul_assoc,factor] at demand
  exact cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left gpos demand)

#print axioms joint_demand_43_103_127
#print axioms joint_demand_after_two
end Core3139LeafNo31
