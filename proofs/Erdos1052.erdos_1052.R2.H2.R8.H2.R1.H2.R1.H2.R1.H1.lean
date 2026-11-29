import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1

/-!
Credit: @Titan-MP for the Fermat-prime and remaining-budget obstruction.
The argument uses @jakubkrcmar's R8 reflection, capacity, seed and Mersenne-tail
lemmas, @ubuwaits's preceding fixed-core split, and @ptc-prover-bot's parent.
-/

/-!
The capacity, reflection and Mersenne tail lemmas are from reduction
Erdos1052.erdos_1052.R2.H2.R8. The unique-consumer argument below is the
corresponding argument in that reduction, exposed here for the residual set.
-/
namespace Core3139Forest

section

private theorem unique_consumers {D : ℕ} {R : Finset ℕ}
    (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ D * ∏ q ∈ R, q) :
    ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : ordCompl[2] (p+1)*ordCompl[2] (q+1) ∣ ∏ v ∈ R, ordCompl[2] (v+1) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => ordCompl[2] (x+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm

theorem reject_139_sq {R : Finset ℕ}
    (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 139)
    (hcap : (∏ q ∈ R, ordCompl[2] (q+1)) ∣ (139^2:ℕ) * ∏ q ∈ R,q)
    (hbal : 2 ≤ (17/10:ℚ) * ∏ q ∈ R,(1+1/(q:ℚ))) : False := by
  classical
  have prime139 : Nat.Prime 139 := by norm_num
  have hp' : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have huniq := unique_consumers (D := 139^2) (R := R) (fun p h =>
    ⟨(hp p h).1,(hp p h).2.1,fun hd => (hp p h).2.2.2.2
      ((Nat.prime_dvd_prime_iff_eq (hp p h).1 prime139).mp ((hp p h).1.dvd_of_dvd_pow hd))⟩) hcap
  apply Core19181Reflection.reject_node hp' huniq (M := 17/115) (by norm_num) hbal _ (by norm_num) (by norm_num)
  let roots := R.filter (fun q => ∀ r ∈ R, ¬r ∣ q+1)
  let pure (q : ℕ) := ordCompl[2] (q+1) = 1
  let M := roots.filter pure
  let T := roots.filter (fun q => ¬pure q)
  have info {q : ℕ} (hq : q ∈ roots) : 1 ≤ (q+1).factorization 2 ∧
      ordCompl[2] (q+1) ∣ 139^2 ∧ q+1 = 2^(q+1).factorization 2 * ordCompl[2] (q+1) :=
    Core19181Capacity.root_form hcap hp' (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hM {q : ℕ} (hq : q ∈ M) : ∃ b : ℕ, 5 ≤ b ∧ q+1 = 2^b := by
    obtain ⟨hqR,hpure⟩ := Finset.mem_filter.mp hq
    obtain ⟨hb,_,hform⟩ := info hqR
    change ordCompl[2] (q+1) = 1 at hpure
    rw [hpure, mul_one] at hform
    let b := (q+1).factorization 2
    change q+1 = 2^b at hform
    refine ⟨b,?_,hform⟩
    have h := hp q (Finset.mem_filter.mp hqR).1
    have smallprime := h.1.two_le
    have h15 : q ≠ 15 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 15) h.1
    by_contra! small
    interval_cases b <;> norm_num at hform <;> omega
  have mcost : ∑ q ∈ M, 2 / ((q:ℚ)-1) ≤ 4 / ((32:ℚ)-2) := by
    apply Core19181MersenneTail.mersenne_tail M (x := 32) (by decide)
    · intro q hq
      obtain ⟨b, hb, he⟩ := hM hq
      rw [he]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hb
    · intro q hq
      obtain ⟨b, _, he⟩ := hM hq
      exact ⟨b,he⟩
  have tsub : T ⊆ R := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have tcharge {q : ℕ} (hq : q ∈ T) : 139 ∣ ordCompl[2] (q+1) := by
    obtain ⟨hqR, hu⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hd, _⟩ := info hqR
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow prime139).mp hd
    change ¬ ordCompl[2] (q+1) = 1 at hu
    rcases j with _|j
    · simp [he] at hu
    · rw [he]
      exact dvd_pow_self _ (by omega)
  have tcard : T.card ≤ 2 := by
    have h := Core19181Capacity.charge_card hcap (by decide) prime139
      (fun p hpR => (hp p hpR).1) tsub
      (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2) (fun _ h => tcharge h)
    rwa [Nat.factorization_pow_self prime139] at h
  have tcost : ∑ q ∈ T, 2 / ((q:ℚ)-1) ≤ 4 / ((277:ℚ)-1) := by
    calc
      (∑ q ∈ T, 2 / ((q:ℚ)-1)) ≤ ∑ _q ∈ T, 2 / ((277:ℚ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hb,_,he⟩ := info (Finset.mem_filter.mp hq).1
        have hpos := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
        have hd := Nat.le_of_dvd hpos (tcharge hq)
        have he' := Nat.pow_le_pow_right (by decide : 0<2) hb
        have hmul : 2*139 ≤ 2^(q+1).factorization 2 * ordCompl[2] (q+1) := Nat.mul_le_mul he' hd
        have hq0 : 277 ≤ q := by omega
        have hq' : (277:ℚ) ≤ q := by exact_mod_cast hq0
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 4 / ((277:ℚ)-1) := by
        have hcardQ : (T.card:ℚ) ≤ 2 := by exact_mod_cast tcard
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith
  change (∑ q ∈ roots, 2 / ((q:ℚ)-1)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not roots pure]
  change (∑ q ∈ M, _) + (∑ q ∈ T, _) ≤ _
  linarith

end
end Core3139Forest


namespace Core3139FermatFour

def forced : Finset ℕ := {7,11,83,331,65537}

theorem force_block {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hm : a % 32 = 16)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    65537 ∣ 2^a+1 ∧ forced ⊆ P := by
  have hk : Odd (2*(a/32)+1) := ⟨a/32, by omega⟩
  have hsum := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^16) 1
  have hex : 16*(2*(a/32)+1) = a := by omega
  rw [← pow_mul, hex, one_pow] at hsum
  have hseed : 65537 ∣ 2^a+1 := by simpa only [show (2:ℕ)^16+1 = 65537 by decide] using hsum
  have member {p : ℕ} (pr : p.Prime) (hne : p ≠ 2) (hd : ¬p ∣ 1565001)
      (h : p ∣ (2^a+1)*2^21*(∏ q ∈ P, (q+1))) : p ∈ P := by
    rw [E] at h
    rcases pr.dvd_mul.mp h with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact (hne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
      · exact (hd h).elim
    · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp hdq]
  have shift {p q : ℕ} (pr : p.Prime) (hne : p ≠ 2) (hd : ¬p ∣ 1565001)
      (hq : q ∈ P) (hs : p ∣ q+1) : p ∈ P :=
    member pr hne hd ((hs.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hq)).mul_left _)
  have hF := member (p:=65537) (by norm_num1) (by decide) (by decide) ((hseed.mul_right _).mul_right _)
  have h331 := shift (p:=331) (by norm_num1) (by decide) (by decide) hF (by decide)
  have h11 := shift (p:=11) (by norm_num1) (by decide) (by decide) hF (by decide)
  have h83 := shift (p:=83) (by norm_num1) (by decide) (by decide) h331 (by decide)
  have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h83 (by decide)
  exact ⟨hseed, by simpa only [forced, Finset.insert_subset_iff, Finset.singleton_subset_iff]
                    using And.intro h7 ⟨h11,h83,h331,hF⟩⟩

theorem cancel_block {a : ℕ} {P : Finset ℕ} (hf : forced ⊆ P)
    (E : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    (2^a+1)*2^31*(∏ q ∈ P \ forced, (q+1)) =
      2^(a+1)*1266240377*(∏ q ∈ P \ forced, q) := by
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
    ← Finset.prod_sdiff hf (f := fun p => p)] at E
  rw [show (∏ p ∈ forced, (p+1)) = 175461479424 by decide,
    show (∏ p ∈ forced, p) = 138638346077 by decide] at E
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 171349101)
  calc
    _ = (2^a+1)*2^21*((∏ q ∈ P \ forced,(q+1))*175461479424) := by ring
    _ = 2^(a+1)*1565001*((∏ q ∈ P \ forced,q)*138638346077) := E
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem remaining_capacity {a : ℕ} {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hm : a % 32 = 16) (hs : 65537 ∣ 2^a+1)
    (E : (2^a+1)*2^31*(∏ q ∈ R,(q+1)) = 2^(a+1)*1266240377*(∏ q ∈ R,q)) :
    (∏ q ∈ R, ordCompl[2] (q+1)) ∣ (139^2:ℕ)*(∏ q ∈ R,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have ha : 0 < a := by omega
  have hd : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
  have seedodd : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have codd : ordCompl[2] (1266240377:ℕ) = 1266240377 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have prododd : (∏ p ∈ R,ordCompl[2] p) = ∏ p ∈ R,p := by
    apply Finset.prod_congr rfl
    intro p h
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  have oddE : (2^a+1)*(∏ p ∈ R, ordCompl[2] (p+1)) = 1266240377 * ∏ p ∈ R,p := by
    simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two,
      seedodd, codd, odd_map, prododd, mul_one, one_mul] using
      congrArg (fun x : ℕ => ordCompl[2] x) E
  obtain ⟨k,hk⟩ := hs
  rw [hk, show (1266240377:ℕ) = 65537*139^2 by decide, Nat.mul_assoc, Nat.mul_assoc] at oddE
  exact ⟨k, (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 65537) oddE).symm.trans (Nat.mul_comm _ _)⟩

theorem remaining_mass {a : ℕ} {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime) (hm : a % 32 = 16)
    (E : (2^a+1)*2^31*(∏ q ∈ R,(q+1)) = 2^(a+1)*1266240377*(∏ q ∈ R,q)) :
    2 ≤ (17/10:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
  have g : (∏ q ∈ R,(1+1/(q:ℚ))) = (2*1266240377/((2:ℚ)^31))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    have hcast : ((2:ℚ)^a+1)*2^31*(∏ q ∈ R,((q:ℚ)+1)) =
        (2:ℚ)^(a+1)*1266240377*(∏ q ∈ R,(q:ℚ)) := by
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
        using congrArg (Nat.cast : ℕ → ℚ) E
    have hprod : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast (hp q h).pos
    have hc (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by
      have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (hp q hq).ne_zero
      field_simp
    rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib]
    rw [pow_succ (2:ℚ) a] at hcast
    have hapos : 0 < (2:ℚ)^a+1 := by positivity
    field_simp [hprod.ne',hapos.ne']
    linear_combination hcast / 2
  rw [g]
  have ha : (2:ℚ)^16 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ a)
  have low : (65536 / 65537 : ℚ) ≤ (2:ℚ)^a / ((2:ℚ)^a+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num at ha
    linarith
  calc
    2 ≤ (17/10:ℚ) * ((2*1266240377/(2:ℚ)^31)*(65536/65537)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low (by positivity)) (by positivity)

end Core3139FermatFour


namespace Core3139HeightFour

/-- The fixed-core arithmetic test of Erdos1052.erdos_1052.R2.H2.R8
cannot hold when the 2-adic valuation of the exponent is four. -/
theorem no_height_four_original_test {a : ℕ} {S : Finset ℕ}
    (hm : a % 32 = 16)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) : False := by
  obtain ⟨hpr,hout,hE⟩ := Core42255027.balance_of_test (by omega : 0<a) hp E
  have hblock := Core3139Seed.block_subset (fun q h => (hp q h).1) hE
  let P := S \ {5,19,23,137,151,547,4831,9661}
  have hP : ∀ p ∈ P, p ∈ S := fun _ h => (Finset.mem_sdiff.mp h).1
  have eP := Core3139Seed.nat_balance hE hblock
  obtain ⟨hseed,hF⟩ := Core3139FermatFour.force_block (P:=P)
    (fun p h => (hp p (hP p h)).1) hm eP
  have eR := Core3139FermatFour.cancel_block hF eP
  let R := P \ Core3139FermatFour.forced
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 139 := by
    intro p h
    obtain ⟨hInP,hOutF⟩ := Finset.mem_sdiff.mp h
    have hS := hP p hInP
    have ht := hout p hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨(hpr p hS).1,(hpr p hS).2,ht.1,
      fun eq => hOutF (eq ▸ (by decide : 7 ∈ Core3139FermatFour.forced)),ht.2⟩
  exact Core3139Forest.reject_139_sq hR
    (Core3139FermatFour.remaining_capacity (R:=R) (fun p h => ⟨(hR p h).1,(hR p h).2.1⟩)
      hm hseed eR)
    (Core3139FermatFour.remaining_mass (R:=R) (fun p h => (hR p h).1) hm eR)

end Core3139HeightFour

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1.H1 := by
  exact fun a S => Core3139HeightFour.no_height_four_original_test (a := a) (S := S)

