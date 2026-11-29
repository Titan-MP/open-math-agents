import PackingRowDonor
import AstraSuffixPacking

namespace Core3139PackingRow
open Core3139Prefix Core3139Packing Core3139LowSeed

/-- A specified donor outside a chosen root set reserves a factor in the
stock even when the donor itself is not a root. -/
theorem reserved_family {track : Bool} {F R A : Finset ℕ} {s : State} {T : ℚ}
    (M : Model track F T s R) (sub : A⊆R)
    (roots : ∀ q∈A, ∀ p∈R, ¬ p∣q+1) {q d : ℕ} (hq : q∈R)
    (away : q∉A) (pay : d∣oddShift q) (cop : d.Coprime (∏ p∈R,p)) (dpos : 0<d) :
    (∏ p∈A, oddShift p) ∣ s.stock/d := by
  have cp : (∏ p∈A, oddShift p).Coprime (∏ r∈R,r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    exact ((M.members r hr).1.coprime_iff_not_dvd.mpr
      (fun h => roots p hp r hr (h.trans (Nat.ordCompl_dvd (p+1) 2)))).symm
  have ss : insert q A⊆R := Finset.insert_subset hq sub
  have all := (Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => oddShift r) ss).trans M.capacity
  rw [Finset.prod_insert away] at all
  have paid := (Nat.mul_dvd_mul pay (dvd_refl (∏ p∈A,oddShift p))).trans all
  obtain ⟨k,hk⟩ := (cop.mul_left cp).dvd_of_dvd_mul_right paid
  rw [hk,Nat.mul_assoc,Nat.mul_div_cancel_left _ dpos]
  exact dvd_mul_right _ _

/-- Applied to the height-three frontier node, every near-root set below
26,687 can be packed with one fewer copy of 139. The cost and packing depth
are arbitrary, so this bound applies to the screened prefix price as well. -/
theorem heavy_reserved_packing {T : ℚ} {R A : Finset ℕ}
    (M : Model false Row.height3with31.forbidden T heavyState R) (hi : T<2)
    (demand : 19321∣∏ q∈R,(q+1)) (sub : A⊆R) (near : ∀ p∈A, p<26687)
    (roots : ∀ q∈A, ∀ p∈R, ¬p∣q+1)
    (xs : List Item) (fuel : ℕ) (cost : ℕ → ℕ)
    (cover : ∀ q∈A, ∃ i∈xs, i.q=q ∧ i.divisor=oddShift q ∧ i.cost=cost q) :
    ∑ q∈A,cost q ≤ packed xs (heavyState.stock/139) fuel := by
  obtain ⟨q,hq,lb,hd⟩ := heavy_donor M hi demand
  apply packed_sound _ _ _ _ _ _ cover
  apply reserved_family M sub roots hq (fun mem => (not_lt_of_ge lb) (near q mem))
    (Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide)) _ (by decide)
  apply Nat.Coprime.prod_right
  intro p hp
  apply (by decide : Nat.Prime 139).coprime_iff_not_dvd.mpr
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 139) (M.members p hp).1).mp h
  exact (M.members p hp).2.2.2.2.1 (he ▸ (by decide : 139∈Row.height3with31.forbidden))

end Core3139PackingRow
