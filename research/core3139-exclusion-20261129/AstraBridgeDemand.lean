import AstraBridge

namespace Core3139Preloaded
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover

/-- For this registered exponent restriction, the binary seed cannot
supply even one of the two required copies of the core prime 139. -/
theorem seed_free_139 {a : ℕ} (ha : a%6≠3) : ¬139 ∣ 2^a+1 := by
  have periodic : (2:ℕ)^a ≡ 2^(a%138) [MOD 139] := by
    calc
      (2:ℕ)^a = 2^(a%138) * (2^138)^(a/138) := by
        rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%138) * 1^(a/138) [MOD 139] :=
        ((by decide : (2:ℕ)^138 ≡ 1 [MOD 139]).pow (a/138)).mul_left _
      _ = _ := by simp
  have reg : (a%138)%6≠3 := by omega
  have check : ∀ r : Fin 138, r.val%6≠3 → (2^r.val+1)%139≠0 := by decide +kernel
  have h := check ⟨a%138,Nat.mod_lt _ (by decide)⟩ reg
  intro d
  have eq := periodic.add_right 1
  change (2^a+1)%139 = (2^(a%138)+1)%139 at eq
  exact h (eq.symm.trans (Nat.mod_eq_zero_of_dvd d))

/-- Both factors of 139 must be paid by successors from the residual support. -/
theorem shifted_product_139 {a : ℕ} {P : Finset ℕ} (ha : a%6≠3)
    (E : Balance a P) : 19321 ∣ ∏ q∈P,(q+1) := by
  have cop : Nat.Coprime 139 (2^a+1) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 139)).mpr (seed_free_139 ha)
  have full : 19321 ∣ (2^a+1)*2^21*(∏ q∈P,(q+1)) := by
    rw [show (2^a+1)*2^21*(∏ q∈P,(q+1)) = _ from E]
    exact (((by decide : 19321∣D).mul_left _).mul_right _)
  have cp : Nat.Coprime 19321 ((2^a+1)*2^21) :=
    (cop.pow_left 2).mul_right (by decide)
  exact cp.dvd_of_dvd_mul_left full

/-- The calculation is invariant under removing a fixed row block: none
of the removed successors carries a factor of 139. -/
theorem row_demand_139 {a : ℕ} {P : Finset ℕ} (ha : a%6≠3) (E : Balance a P)
    (b : Branch) : 19321 ∣ ∏ q∈P\b.removed,(q+1) := by
  have hc : ∀ q∈b.removed, Nat.Coprime 19321 (q+1) := by cases b <;> decide +kernel
  have cop : Nat.Coprime 19321 (∏ q∈P∩b.removed,(q+1)) :=
    Nat.Coprime.prod_right fun q h => hc q (Finset.mem_inter.mp h).2
  have eq : P \ (P∩b.removed) = P \ b.removed := by ext q; simp
  have hd := shifted_product_139 ha E
  rw [←Finset.prod_sdiff (Finset.inter_subset_left (s₁:=P) (s₂:=b.removed))
    (f:=fun q : ℕ => q+1), eq] at hd
  exact cop.dvd_of_dvd_mul_right hd

/-- Among primes below 1667, only 277 has a successor divisible by
139, and its successor supplies only one copy. Every actual row therefore
has a remaining prime at least 1667 congruent to -1 modulo 139. -/
theorem large_139_donor {R : Finset ℕ} (hp : ∀ q∈R,q.Prime)
    (hd : 19321 ∣ ∏ q∈R,(q+1)) : ∃ q∈R, 1667≤q ∧ 139∣q+1 := by
  by_contra! none
  have prime139 : Nat.Prime 139 := by decide
  have cp : Nat.Coprime 19321 (∏ q∈R.erase 277,(q+1)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    apply Nat.Coprime.pow_left (m:=139) 2
    apply prime139.coprime_iff_not_dvd.mpr
    intro h
    have small : q<1667 := by
      by_contra! large
      exact none q mem large h
    obtain ⟨k,hk⟩ := h
    have ck : ∀ k : Fin 12, (139*k.val-1).Prime → 139*k.val-1=277 := by decide +kernel
    have eq : 139*k-1=q := by omega
    have pr : (139*k-1).Prime := eq ▸ hp q mem
    exact ne (eq.symm.trans (ck ⟨k,by omega⟩ pr))
  have sub : R ⊆ insert 277 (R.erase 277) := by
    intro q hq
    by_cases e : q=277 <;> simp [e,hq]
  have bigger := hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q:ℕ => q+1) sub)
  rw [Finset.prod_insert (by simp : (277:ℕ) ∉ R.erase 277)] at bigger
  exact (by decide : ¬19321 ∣ 277+1) (cp.dvd_of_dvd_mul_right bigger)

/-- In the six remaining numerical tests it suffices to rule out models
whose unknown successors supply both factors of 139. -/
def RemainingWith139 : Prop :=
  ∀ (b : Branch) {T : ℚ} {R : Finset ℕ},
    ((numerator b.precision:ℕ):ℚ)/(2^b.precision:ℕ) ≤ T → T<2 →
    19321 ∣ ∏ q∈R,(q+1) → Model b.track b.forbidden T b.state R → False

theorem bound_of_original_with139 (done : RemainingWith139) {a : ℕ} {S : Finset ℕ}
    (reg : a%6≠3) (ha : 0<a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    a≤170 := by
  obtain ⟨P,hP,B⟩ := residual_of_original ha hp E
  by_contra! large
  obtain ⟨b,lo,hi,M⟩ := cover_support large hP B
  exact done b lo hi (row_demand_139 reg B b) M

/-- Exactly the upstream R8.H2 target, conditional on six preloaded
row exclusions that incorporate the mandatory 139² demand. -/
theorem finite_original_R8_with139 (done : RemainingWith139) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧
        u*(∏ p ∈ S,(1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  apply (Set.finite_Iic 170).subset
  rintro a ⟨reg,h5,S,_,_,hp,E⟩
  exact bound_of_original_with139 done reg (by omega) hp E

end Core3139Preloaded
