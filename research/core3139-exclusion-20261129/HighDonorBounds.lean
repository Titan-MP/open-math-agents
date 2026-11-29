import HighDonorTables

/-! Lower bounds for the terminal and the 139-donors after the tracked rows
load the three compulsory primes 7, 11, and 13. -/
namespace Core3139HighDonor
open Core3139Prefix Core3139Rows Core3139HighFactors Core3139SmallRows Core3139Preloaded

private theorem terminal_progression {q : ℕ} (he : eligible q=true) :
    ∃ i, q=1025+1536*i := by
  have hm : q%3=2 ∧ q%512=1 := of_decide_eq_true he
  let k := q/512
  have eq : q=512*k+1 := by dsimp [k]; omega
  have ck : ∀ n : Fin 3, (512*n.val+1)%3=2 → n.val=2 := by decide
  have hr : (512*(k%3)+1)%3=2 := by
    have h := hm.1
    rw [eq] at h
    exact Eq.trans (((Nat.mod_modEq k 3).mul_left 512).add_right 1) h
  have hk := ck ⟨k%3,Nat.mod_lt _ (by decide)⟩ hr
  have h3 := Nat.mod_add_div k 3
  exact ⟨k/3,by omega⟩

private theorem joint_progression {q : ℕ} (he : eligible q=true) (hd : 139 ∣ q+1) :
    ∃ i, q=80897+213504*i := by
  obtain ⟨k,eq⟩ := terminal_progression he
  have ck : ∀ n : Fin 139, (1026+1536*n.val)%139=0 → n.val=52 := by decide +kernel
  have hr : (1026+1536*(k%139))%139=0 := by
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [show q+1=1026+1536*k by omega] at h
    exact Eq.trans (((Nat.mod_modEq k 139).mul_left 1536).add_left 1026) h
  have hk := ck ⟨k%139,Nat.mod_lt _ (by decide)⟩ hr
  have h139 := Nat.mod_add_div k 139
  exact ⟨k/139,by omega⟩

/-- The bounds apply to every member satisfying the corresponding condition,
including any choice of the mandatory terminal. -/
theorem member_bounds (b : Bool) {T : ℚ} {R : Finset ℕ}
    (M : Model true (reducedForbidden b) T (reducedState b) R)
    {q : ℕ} (hm : q∈R) :
    (eligible q=true → 471041≤q) ∧ (eligible q=true → 139∣q+1 → 15239681≤q) ∧
    (19321∣q+1 → 618271≤q) := by
  refine ⟨?_,?_,?_⟩
  · intro he
    obtain ⟨i,eq⟩ := terminal_progression he
    by_contra! h
    exact terminal_index b M (show i<306 by omega) (eq ▸ hm)
  · intro he hd
    obtain ⟨i,eq⟩ := joint_progression he hd
    by_contra! h
    exact joint_index b M (show i<71 by omega) (eq ▸ hm)
  · intro hd
    have o := (M.members q hm).1.eq_two_or_odd.resolve_left (M.members q hm).2.1
    obtain ⟨k,hk⟩ := hd
    have two : 2∣q+1 := by omega
    rw [hk] at two
    have he := (Nat.prime_two.dvd_mul.mp two).resolve_left (by decide : ¬2∣19321)
    obtain ⟨i,hi⟩ := he
    cases i with
    | zero => simp [hi] at hk
    | succ j =>
      subst k
      have eq : q=38641+38642*j := by omega
      by_contra! h
      exact square_index b M (show j<15 by omega) (eq ▸ hm)

private theorem erase_coprime {q : ℕ} {R : Finset ℕ}
    (cop : Nat.Coprime 19321 (q+1)) (hd : 19321∣∏ p∈R,(p+1)) :
    19321∣∏ p∈R.erase q,(p+1) := by
  by_cases hq : q∈R
  · rw [←Finset.mul_prod_erase R (fun p : ℕ => p+1) hq] at hd
    exact cop.dvd_of_dvd_mul_left hd
  · simpa [Finset.erase_eq_of_notMem hq] using hd

private theorem separate_donor {R : Finset ℕ} {d : ℕ} (hd : d∈R)
    (need : 19321∣∏ p∈R,(p+1)) : 19321∣d+1 ∨ ∃ e∈R,e≠d ∧ 139∣e+1 := by
  by_contra! h
  have cop : Nat.Coprime 19321 (∏ p∈R.erase d,(p+1)) := by
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.pow_left (m:=139) 2
    apply (show Nat.Prime 139 by decide).coprime_iff_not_dvd.mpr
    exact h.2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  rw [←Finset.mul_prod_erase R (fun p : ℕ => p+1) hd] at need
  exact h.1 (cop.dvd_of_dvd_mul_right need)

/-- All actual completions of the registered high rows either pay both 139s
at one successor beyond 618270, or use two different donor primes. A donor
that also serves as terminal must exceed fifteen million. -/
theorem donor_alternatives (b : Bool) {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (Core3139HighFactors.forbidden b) T (start b) R)
    (need : 19321∣∏ p∈R,(p+1)) :
    ∃ t∈R, eligible t=true ∧ 471041≤t ∧ ∃ d∈R, 139∣d+1 ∧ 1667≤d ∧
      (d=t → 15239681≤d) ∧
      ((19321∣d+1 ∧ 618271≤d) ∨ ∃ e∈R, e≠d ∧ 139∣e+1) := by
  have N := conditioned b lo hi M
  let A := ((R.erase 7).erase 11).erase 13
  have sub : A ⊆ R := fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase h))
  have pay : 19321∣∏ p∈A,(p+1) :=
    erase_coprime (q:=13) (by decide) (erase_coprime (q:=11) (by decide)
      (erase_coprime (q:=7) (by decide) need))
  obtain ⟨t,ht,elig⟩ := N.terminal rfl (by cases b <;> decide +kernel)
  obtain ⟨d,hd,large,div⟩ := large_139_donor (fun p h => (N.members p h).1) pay
  refine ⟨t,sub ht,elig,(member_bounds b N ht).1 elig,d,sub hd,div,large,?_,?_⟩
  · rintro rfl
    exact (member_bounds b N ht).2.1 elig div
  · rcases separate_donor hd pay with both|⟨e,he,ne,ed⟩
    · exact Or.inl ⟨both,(member_bounds b N hd).2.2 both⟩
    · exact Or.inr ⟨e,sub he,ne,ed⟩

end Core3139HighDonor
