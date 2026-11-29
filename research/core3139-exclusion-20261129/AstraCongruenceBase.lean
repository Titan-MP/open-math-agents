import TernaryObstruction
import LowSeedSquares

/-! Ternary rigidity of the binary seed in the fixed-core height-two row.
The residual balance and its ternary budget are supplied by the preceding
checkpoint. The elementary prime-factor lemma follows the argument in
Core3139Terminal. -/
namespace Core3139AstraCongruence
open Core3139Rows Core3139SeedRows Core3139ExponentCover Core3139Mandatory
open Core3139Ternary Core3139LowSeedSquares

theorem prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases pr : n.Prime
    · exact ⟨n,pr,dvd_refl _,hn⟩
    obtain ⟨b,hb,hb2,hbn⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n) pr
    obtain ⟨c,rfl⟩ := hb
    have hc : c < b*c := by nlinarith
    have hmod := hn
    rw [Nat.mul_mod] at hmod
    have evenResidue : b%3=2 ∨ c%3=2 := by
      by_contra! contra
      have bsmall : b%3=0 ∨ b%3=1 := by omega
      have csmall : c%3=0 ∨ c%3=1 := by omega
      rcases bsmall with h|h <;> rcases csmall with j|j <;> simp [h,j] at hmod
    rcases evenResidue with h|h
    · obtain ⟨p,pr,hd,hm⟩ := ih b hbn h
      exact ⟨p,pr,hd.trans (dvd_mul_right ..),hm⟩
    · obtain ⟨p,pr,hd,hm⟩ := ih c hc h
      exact ⟨p,pr,hd.trans (dvd_mul_left ..),hm⟩

theorem seed_member {a p : ℕ} {P : Finset ℕ} (hp : admissible P)
    (E : Balance a P) (pr : p.Prime) (np : p≠2) (nd : ¬p∣D)
    (hs : p∣2^a+1) : p∈P := by
  have hd := (hs.mul_right (2^21)).mul_right (∏ q∈P,(q+1))
  unfold Balance at E
  rw [E] at hd
  rcases pr.dvd_mul.mp hd with h|h
  · rcases pr.dvd_mul.mp h with h|h
    · exact (np ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
    · exact (nd h).elim
  · obtain ⟨q,hq,h⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp h]

theorem outside_core {p : ℕ} (hp : p.Prime) (h3 : p%3=2) : ¬p∣D := by
  rw [show D=3^4*139^2 by decide]
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 139)).mp (hp.dvd_of_dvd_pow h)
    omega

private theorem even_exponent_no_eleven {a : ℕ} (h : a%2=0) : ¬11 ∣ (2:ℕ)^a+1 := by
  have hpow : (2:ℕ)^a = (2^(a/2))^2 := by
    rw [← pow_mul]; congr 1; omega
  rw [hpow,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
  have tab : ∀ r : Fin 11, ((r.val^2%11 + 1%11)%11)≠0 := by decide
  exact tab ⟨_,Nat.mod_lt _ (by decide)⟩

/-- At binary height two, 17 is the only seed prime congruent to 2 modulo 3.
Any second such prime would force a third by parity of the seed modulo 3.
Their successors, together with 12, would demand five factors of 3. -/
theorem height_two_seed_prime {a q : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (height : a%8=4) (hp : admissible P) (E : Balance a P) (pq : q.Prime)
    (dq : q∣2^a+1) (mq : q%3=2) : q=17 := by
  by_contra nq
  have d17 : 17∣(2:ℕ)^a+1 :=
    seed_dvd (show a=4*(2*(a/8)+1) by omega) ⟨a/8,rfl⟩
  have m17 := seed_member hp E (by decide : Nat.Prime 17) (by decide) (by decide) d17
  have notTwo : ¬2∣(2:ℕ)^a+1 := by
    have := dvd_pow_self 2 (by omega : a≠0)
    omega
  have notEleven := even_exponent_no_eleven (a:=a) (by omega)
  have q2 : q≠2 := fun e => notTwo (e ▸ dq)
  have q11 : q≠11 := fun e => notEleven (e ▸ dq)
  have qD := outside_core pq mq
  have mQ := seed_member hp E pq q2 qD dq
  obtain ⟨n,hn⟩ := d17
  have dn : q∣n := by
    rw [hn] at dq
    rcases pq.dvd_mul.mp dq with h|h
    · exact (nq ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 17)).mp h)).elim
    · exact h
  obtain ⟨c,hc⟩ := dn
  rw [hc] at hn
  have sMod : ((2:ℕ)^a+1)%3=2 := by
    rw [show a=2*(a/2) by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have cMod : c%3=2 := by
    rw [hn,Nat.mul_mod,Nat.mul_mod q,mq] at sMod
    have hc3 := Nat.mod_lt c (by decide : 0<3)
    interval_cases v : c%3 <;> simp at sMod ⊢
  obtain ⟨r,pr,dr,mr⟩ := prime_two_mod_three cMod
  obtain ⟨k,hk⟩ := dr
  rw [hk] at hn
  have ds : r∣2^a+1 := by rw [hn]; exact ((dvd_mul_right r k).mul_left q).mul_left 17
  have r2 : r≠2 := fun e => notTwo (e ▸ ds)
  have r11 : r≠11 := fun e => notEleven (e ▸ ds)
  have rD := outside_core pr mr
  have mR := seed_member hp E pr r2 rD ds
  have sq := no_square (fun v hv => (hp v hv).1) E pr r2 rD
  have noRep : ¬r*r∣2^a+1 := fun hd => sq ((hd.mul_right _).mul_right _)
  have r17 : r≠17 := by
    intro e; subst r; apply noRep
    exact ⟨q*k,by rw [hn]; ring⟩
  have rq : r≠q := by
    intro e; subst r; apply noRep
    exact ⟨17*k,by rw [hn]; ring⟩
  have h11 := eleven_mem ha hp E
  have sub : ({11,17,q,r} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h11 ⟨m17,mQ,mR⟩
  apply ternary_budget hp E sub
  apply Dvd.dvd.mul_left
  have h1 : (11:ℕ)∉({17,q,r} : Finset ℕ) := by simp [Ne.symm q11,Ne.symm r11]
  have h2 : (17:ℕ)∉({q,r} : Finset ℕ) := by simp [Ne.symm nq,Ne.symm r17]
  rw [Finset.prod_insert h1,Finset.prod_insert h2,Finset.prod_pair rq.symm]
  obtain ⟨x,hx⟩ : 3∣q+1 := by omega
  obtain ⟨y,hy⟩ : 3∣r+1 := by omega
  exact ⟨8*x*y,by rw [hx,hy]; ring⟩


end Core3139AstraCongruence
