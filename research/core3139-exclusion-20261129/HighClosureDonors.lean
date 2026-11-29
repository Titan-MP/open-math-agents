import HighClosureTerminal

namespace Core3139HighClosure
open Core3139Prefix Core3139HighFactors Core3139PackingRow Core3139Gap

def donorFloor (b : Bool) : ℕ := if b then 4447 else 3613
def exception (b : Bool) : ℕ := if b then 3613 else 277

/-- In the interval below the claimed second donor, there is room for
only one exceptional prime and its shift pays only a single factor. -/
theorem small_donor17 (b : Bool) {T : ℚ} {R : Finset ℕ} (hi : T<2)
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R)
    {q : ℕ} (hm : q∈R.erase 17) (hd : 139 ∣ q+1) (small : q<donorFloor b) :
    q=exception b := by
  have N := condition17 b M h17
  obtain ⟨t,_,_,lb,_,un⟩ := terminal_unique b M h17
  have cutoff : donorFloor b≤4447 := by cases b <;> decide
  have res := un q hm (by omega)
  obtain ⟨k,hk⟩ := hd
  have test : ∀ i : Fin 32, let v := 139*i.val-1
      v%3=1 → passesScreen v = true → v=277 ∨ v=3613 := by decide +kernel
  have eq : 139*k-1=q := by omega
  have vals := test ⟨k,by omega⟩ (eq ▸ res) (eq ▸ prime_passesScreen (N.members q hm).1)
  rw [eq] at vals
  cases b
  · change q=277
    change q<3613 at small
    omega
  · change q=3613
    have floor := ((raised_model N hi).members q hm).2.2.2.2.2
    rw [show massFloor (post17 true)=1574 by decide +kernel] at floor
    change 1574<q at floor
    omega

theorem donor17 (b : Bool) {T : ℚ} {R : Finset ℕ} (hi : T<2)
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R)
    (need : 19321 ∣ ∏ q∈R,(q+1)) : ∃ q∈R.erase 17, donorFloor b≤q ∧ 139∣q+1 := by
  have N := condition17 b M h17
  rw [←Finset.mul_prod_erase R (fun q : ℕ => q+1) h17] at need
  have demand := (by decide : Nat.Coprime 19321 (17+1)).dvd_of_dvd_mul_left need
  by_contra! none
  let U := R.erase 17
  let x := exception b
  have cop : Nat.Coprime 19321 (∏ q∈U.erase x,(q+1)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hq
    apply Nat.Coprime.pow_left (m:=139) 2
    apply (by decide : Nat.Prime 139).coprime_iff_not_dvd.mpr
    intro hd
    exact ne (small_donor17 b hi M h17 hm hd (by by_contra! large; exact none q hm large hd))
  have sub : U ⊆ insert x (U.erase x) := by
    intro q hq
    by_cases e : q=x <;> simp [e,hq]
  have all := demand.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q:ℕ => q+1) sub)
  rw [Finset.prod_insert (by simp : x ∉ U.erase x)] at all
  exact (by cases b <;> decide : ¬19321 ∣ x+1) (cop.dvd_of_dvd_mul_right all)

private theorem combine_reserve {v s : ℕ} (h3 : 3∣s) (h139 : 139∣s)
    (a : v∣s/3) (b : v∣s/139) : v∣s/417 := by
  have left : v*3∣s := Nat.mul_comm 3 v ▸ Nat.mul_dvd_of_dvd_div h3 a
  have right : v*139∣s := Nat.mul_comm 139 v ▸ Nat.mul_dvd_of_dvd_div h139 b
  have rend : 417∣s/v := (by decide : Nat.Coprime 3 139).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_div_of_mul_dvd left) (Nat.dvd_div_of_mul_dvd right)
  exact Nat.dvd_div_of_mul_dvd (Nat.mul_comm v 417 ▸
    Nat.mul_dvd_of_dvd_div ((dvd_mul_right v 3).trans left) rend)

theorem joint_packing17 (b : Bool) {T : ℚ} {R A : Finset ℕ} (hi : T<2)
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R)
    (need : 19321 ∣ ∏ q∈R,(q+1)) (sub : A⊆R.erase 17)
    (near : ∀ q∈A,q<donorFloor b) (roots : ∀ q∈A,∀ r∈R.erase 17,¬r∣q+1) :
    (∏ q∈A,oddShift q) ∣ (post17 b).stock/417 := by
  have N := condition17 b M h17
  have old := terminal_packing b M h17 sub (fun q h => (near q h).trans_le
    (by cases b <;> decide : donorFloor b≤471041)) roots
  obtain ⟨q,hq,lb,hd⟩ := donor17 b hi M h17 need
  apply combine_reserve (by cases b <;> decide +kernel) (by cases b <;> decide +kernel) old
  apply reserved_family N sub roots hq (fun h => (not_lt_of_ge lb) (near q h))
    (Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)) _ (by decide)
  apply Nat.Coprime.prod_right
  intro p hp
  apply (by decide : Nat.Prime 139).coprime_iff_not_dvd.mpr
  intro d
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 139) (N.members p hp).1).mp d
  exact (N.members p hp).2.2.2.2.1 (eq ▸ (by cases b <;> decide +kernel : 139∈block17 b))

end Core3139HighClosure
#print axioms Core3139HighClosure.small_donor17
#print axioms Core3139HighClosure.donor17
#print axioms Core3139HighClosure.joint_packing17
