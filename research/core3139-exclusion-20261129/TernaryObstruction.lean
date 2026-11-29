import OriginalMandatoryFactors

/-! Ternary capacity in the residual balance for the fixed odd core 3⁷·139².
The compulsory 11 consumes one of the four available factors of three.
The seed and the other compulsory successors must share the remaining three.
-/
namespace Core3139Ternary
open Core3139Rows Core3139SeedRows Core3139ExponentCover Core3139Mandatory

/-- Five factors of three in any selected subset contradict the residual balance. -/
theorem ternary_budget {a : ℕ} {P B : Finset ℕ} (hp : admissible P)
    (E : Balance a P) (sub : B ⊆ P) : ¬243 ∣ (2^a+1)*(∏ q∈B,(q+1)) := by
  intro h
  have dvd := Finset.prod_dvd_prod_of_subset B P (fun q : ℕ => q+1) sub
  have hlarge := (h.trans (Nat.mul_dvd_mul_left _ dvd)).mul_right (2^21)
  rw [show ((2^a+1)*(∏ q ∈ P,(q+1)))*2^21=(2^a+1)*2^21*(∏ q ∈ P,(q+1)) by ring,
    show (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = _ from E] at hlarge
  rw [show 2^(a+1)*D*(∏ q ∈ P,q) = 81*(2^(a+1)*19321*(∏ q ∈ P,q))
    by unfold D; ring,
    show (243:ℕ)=81*3 by decide] at hlarge
  have h3 := (mul_dvd_mul_iff_left (by decide : (81:ℕ)≠0)).mp hlarge
  rcases Nat.prime_three.dvd_mul.mp h3 with hd | hd
  · rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hd)
    · exact (by decide : ¬3∣19321) hd
  · obtain ⟨p,hm,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp _ hm).1).mp div
    exact (hp _ hm).2.2 (he ▸ (by decide : 3∈spent))

/-- A member whose successor is divisible by 27 cannot be present at an odd
exponent once eleven is compulsory. -/
theorem no_odd_ternary_donor {a q : ℕ} {P : Finset ℕ} (ha : 16≤a) (odd : Odd a)
    (hp : admissible P) (E : Balance a P) (hd : 27∣q+1) : q∉P := by
  intro hq
  have h11 := eleven_mem ha hp E
  have neq : 11 ≠ q := by omega
  have sb : ({11,q} : Finset ℕ) ⊆ P := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 hq
  apply ternary_budget hp E sb
  rw [Finset.prod_pair neq]
  have h3 : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨n,hn⟩ := h3
  obtain ⟨m,hm⟩ := hd
  refine ⟨4*n*m,?_⟩
  rw [hn,hm]
  ring

private theorem force {a p : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (pr : p.Prime) (np : p≠2) (nd : ¬p∣D)
    (h : p ∣ (2^a+1)*2^21*(∏ q ∈ P,(q+1))) : p∈P := by
  unfold Balance at E
  rw [E] at h
  rcases pr.dvd_mul.mp h with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (np ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (nd h).elim
  · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp hd]

/-- At height two, the successors of 17 and 11 already consume three
ternary factors. Every other member has at most one in its successor. -/
theorem no_height_two_ternary_donor {a q : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (hm : a%8=4) (hp : admissible P) (E : Balance a P) (n17 : q≠17)
    (hd : 9∣q+1) : q∉P := by
  intro hq
  have h11 := eleven_mem ha hp E
  have hk : Odd (2*(a/8)+1) := ⟨a/8,rfl⟩
  have dv : 17∣2^a+1 := seed_dvd (show a=4*(2*(a/8)+1) by omega) hk
  have h17 := force hp E (by decide : Nat.Prime 17) (by decide) (by decide)
    ((dv.mul_right _).mul_right _)
  have ne11 : 11≠q := by omega
  have sub : ({11,17,q} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 ⟨h17,hq⟩
  apply ternary_budget hp E sub
  apply Dvd.dvd.mul_left
  have nonmem : (11:ℕ)∉({17,q} : Finset ℕ) := by simp [ne11]
  rw [Finset.prod_insert nonmem,Finset.prod_pair n17.symm]
  obtain ⟨m,hm⟩ := hd
  refine ⟨8*m,?_⟩
  rw [hm]
  ring

theorem no_odd_53_multiple {a : ℕ} {P : Finset ℕ}
    (hp : admissible P) (E : Balance a P) (hm : a%106=53) : False := by
  have odd : Odd a := ⟨a/2,by omega⟩
  have hk : Odd (2*(a/106)+1) := ⟨a/106,rfl⟩
  have dv := (by decide : 107∣(2:ℕ)^53+1).trans
    (seed_dvd (show a=53*(2*(a/106)+1) by omega) hk)
  exact no_odd_ternary_donor (by omega) odd hp E (by decide : 27∣107+1)
    (force hp E (by decide) (by decide) (by decide) ((dv.mul_right _).mul_right _))

set_option maxRecDepth 4096 in
theorem no_height_two_61_multiple {a : ℕ} {P : Finset ℕ}
    (hp : admissible P) (E : Balance a P) (hm : a%488=244) : False := by
  have hk : Odd (2*(a/488)+1) := ⟨a/488,rfl⟩
  have dv := seed_dvd (show a=244*(2*(a/488)+1) by omega) hk
  have seed (q : ℕ) (pr : q.Prime) (np : q≠2) (nd : ¬q∣D)
      (d : q ∣ (2:ℕ)^244+1) : q∈P :=
    force hp E pr np nd (((d.trans dv).mul_right _).mul_right _)
  have shift (q r : ℕ) (hq : q∈P) (pr : r.Prime) (np : r≠2) (nd : ¬r∣D)
      (d : r∣q+1) : r∈P := force hp E pr np nd
    ((d.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)
  have h977 := seed 977 (by norm_num1) (by decide) (by decide) (by decide)
  have h163 := shift 977 163 h977 (by decide) (by decide) (by decide) (by decide)
  have h41 := shift 163 41 h163 (by decide) (by decide) (by decide) (by decide)
  have h17 := seed 17 (by decide) (by decide) (by decide) (by decide)
  have h11 := eleven_mem (by omega) hp E
  have sub : ({11,17,41,977} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 ⟨h17,h41,h977⟩
  exact ternary_budget hp E sub ((by decide : 243∣ ∏ q∈({11,17,41,977} : Finset ℕ),(q+1)).mul_left _)

theorem original_congruences {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀ p ∈ S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    a%106≠53 ∧ a%488≠244 := by
  obtain ⟨_,hP,B⟩ := residual_of_original ha hp E
  exact ⟨no_odd_53_multiple hP B,no_height_two_61_multiple hP B⟩

end Core3139Ternary
