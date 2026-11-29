import No31NextSupports
import PackingRowDonor

namespace Core3139LeafNo31
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139SmallRows Core3139ExponentCover
open Core3139AstraNo31 Core3139PackingRow

def state_43_67_103 := take Pair.p43_67.state 103

private theorem floor_103 : massFloor state_43_67_103 = 848 := by decide +kernel
private theorem stock_103 : state_43_67_103.stock = 17200114509 := by decide +kernel

/-- The mass floor puts every sufficiently small donor at a root.
Factoring its shift against the current stock leaves just two possibilities. -/
theorem donor_small_103 {T : ℚ} {R : Finset ℕ}
    (M : Model false blocked T state_43_67_103 R) (hi : T<2) {q : ℕ}
    (hq : q∈R) (hd : 139∣q+1) (small : q<11953) : q=1667 ∨ q=4447 := by
  have raised := raised_model M hi
  have prev : 848<q := floor_103 ▸ (raised.members q hq).2.2.2.2.2
  have pr := (M.members q hq).1
  have odd := pr.eq_two_or_odd.resolve_left (M.members q hq).2.1
  have even : 2∣q+1 := by omega
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 2 139).mul_dvd_of_dvd_of_dvd even hd
  have root := small_donor_root raised hq hk (by decide)
    (show 139≤massFloor state_43_67_103 by rw [floor_103]; decide)
    (show k≤massFloor state_43_67_103 by rw [floor_103]; omega)
  have hp := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have pos : 0<oddShift q := Nat.ordCompl_pos 2 (by omega)
  have le : 2^(twoShift q) ≤ 2^14 := by
    calc
      _ ≤ 2^(twoShift q)*oddShift q := Nat.le_mul_of_pos_right _ pos
      _ = q+1 := hp
      _ ≤ 2^14 := by omega
  have ex : twoShift q≤14 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  change oddShift q∣state_43_67_103.stock at root
  rw [stock_103] at root
  have div : q+1∣2^14*17200114509 := by
    rw [←hp]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 ex) root
  have tab : ∀ k : Fin 43, let p := 278*k.val-1
      848<p → p+1∣2^14*17200114509 → ¬3∣p → ¬5∣p → ¬7∣p → ¬11∣p → p=1667 ∨ p=4447 := by decide +kernel
  have eq : 278*k-1=q := by omega
  have nd (d : ℕ) (h : 1<d) (h' : d≤848) : ¬d∣q := by
    intro v
    rcases pr.eq_one_or_self_of_dvd d v with e|e <;> omega
  simpa only [eq] using tab ⟨k,by omega⟩ (eq ▸ prev) (eq ▸ div)
    (eq ▸ nd 3 (by decide) (by decide)) (eq ▸ nd 5 (by decide) (by decide))
    (eq ▸ nd 7 (by decide) (by decide)) (eq ▸ nd 11 (by decide) (by decide))

private theorem erase_demand {S : Finset ℕ} {p : ℕ}
    (h : 19321∣∏ q∈S,(q+1)) (cop : Nat.Coprime 19321 (p+1)) :
    19321∣∏ q∈S.erase p,(q+1) := by
  by_cases mem : p∈S
  · rw [←Finset.mul_prod_erase S (fun q:ℕ => q+1) mem] at h
    exact cop.dvd_of_dvd_mul_left h
  · rwa [Finset.erase_eq_of_notMem mem]

/-- Both required copies of 139 survive removal of all seven fixed support primes. -/
theorem demand_43_67_103 {a : ℕ} {P : Finset ℕ} (reg : a%6≠3) (E : Balance a P) :
    19321∣∏ q∈(tail P .p43_67).erase 103,(q+1) := by
  apply erase_demand (p:=103) _ (by decide)
  unfold tail Core3139AstraNo31.residual
  apply erase_demand (p:=67) _ (by decide)
  apply erase_demand (p:=43) _ (by decide)
  apply erase_demand (p:=17) _ (by decide)
  apply erase_demand (p:=13) _ (by decide)
  apply erase_demand (p:=11) _ (by decide)
  apply erase_demand (p:=7) _ (by decide)
  exact Core3139Preloaded.shifted_product_139 reg E

/-- At the triple (43,67,103), a genuine balance has a successor donor
of at least 11953. Below that bound only 4447 can occur and it pays one copy. -/
theorem large_donor_43_67_103 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (reg : a%6≠3)
    (hp : admissible P) (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h67 : 67∈P)
    (M : Model false blocked (target a) state_43_67_103 ((tail P .p43_67).erase 103)) :
    ∃ q∈(tail P .p43_67).erase 103, 11953≤q ∧ 139∣q+1 := by
  let R := (tail P .p43_67).erase 103
  have incl : R ⊆ P := by
    intro q h
    simp only [R,tail,Core3139AstraNo31.residual,Finset.mem_erase] at h
    tauto
  have no : 1667∉R := by
    intro h
    have n := no_donor_class_of_67 ha hp E h11 h17 h67 1667 (incl h) (by decide)
    omega
  have hi : target a < 2 := by
    obtain ⟨_,hh⟩ := target_in_interval (p:=0) (a:=a) (by omega)
    exact hh
  change ∃ q∈R, _
  by_contra! none
  have cp : Nat.Coprime 19321 (∏ q∈R.erase 4447,(q+1)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    apply Nat.Coprime.pow_left (m:=139) 2
    apply (by decide : Nat.Prime 139).coprime_iff_not_dvd.mpr
    intro hd
    obtain first|second := donor_small_103 M hi mem hd (by by_contra! lb; exact none q mem lb hd)
    · exact no (first ▸ mem)
    · exact ne second
  have sub : R ⊆ insert 4447 (R.erase 4447) := by
    intro q h; by_cases e : q=4447 <;> simp [e,h]
  have hd := (demand_43_67_103 reg E).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun q:ℕ => q+1) sub)
  rw [Finset.prod_insert (by simp : (4447:ℕ)∉R.erase 4447)] at hd
  exact (by decide : ¬19321∣4447+1) (cp.dvd_of_dvd_mul_right hd)

#print axioms donor_small_103
#print axioms demand_43_67_103
#print axioms large_donor_43_67_103
end Core3139LeafNo31
