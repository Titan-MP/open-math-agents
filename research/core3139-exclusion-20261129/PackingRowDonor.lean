import AstraLowFrontier

/-! Donor restrictions in the height-three frontier, using the mandatory
139² successor divisibility and the R8 root-capacity theorem. -/
namespace Core3139PackingRow
open Core3139Prefix Core3139LowSeed Core3139LowFrontier

def heavyPath : List ℕ := [7,13,47,61,103]
def heavyState := Core3139LowFrontier.after Row.height3with31.state heavyPath

/-- Every member individually fits below the upper mass endpoint.
This is the numerical test used when preloading the six rows. -/
theorem member_fits {track : Bool} {F R : Finset ℕ} {s : State} {T : ℚ}
    (M : Model track F T s R) (upper : T<2) {q : ℕ} (hq : q∈R) :
    s.num*(q+1) < 2*s.den*q := by
  have one : (1:ℚ) ≤ ∏ p∈R.erase q, (1+1/(p:ℚ)) := by
    apply Finset.one_le_prod
    intro p _
    have : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
    linarith
  have le := mul_le_mul_of_nonneg_left one
    (by positivity : 0 ≤ (s.num:ℚ)/s.den * (1+1/(q:ℚ)))
  rw [mul_one,mul_assoc,Finset.mul_prod_erase R (fun p:ℕ => 1+1/(p:ℚ)) hq,M.mass] at le
  have h := le.trans_lt upper
  have hd : (0:ℚ)<s.den := by exact_mod_cast M.den_pos
  have hp : (0:ℚ)<q := by exact_mod_cast (M.members q hq).1.pos
  field_simp [ne_of_gt hd,ne_of_gt hp] at h
  exact_mod_cast (by nlinarith only [h] : (s.num:ℚ)*(q+1)<2*s.den*q)

/-- One may raise the previous-prime floor to this value before applying
any existing finite-root packing or candidate enumeration routine. -/
def massFloor (s : State) := max s.previous (s.num / (2*s.den-s.num))

theorem raised_model {track : Bool} {F R : Finset ℕ} {s : State} {T : ℚ}
    (M : Model track F T s R) (upper : T<2) :
    Model track F T {s with previous := massFloor s} R := by
  refine { M with members := ?_ }
  intro q hq
  obtain ⟨pr,h2,h3,nd,nf,prev⟩ := M.members q hq
  refine ⟨pr,h2,h3,nd,nf,max_lt prev ?_⟩
  have fit := member_fits M upper hq
  have pos : s.num < 2*s.den := by
    by_contra! h
    have le := Nat.mul_le_mul_right q h
    rw [Nat.mul_add,Nat.mul_one] at fit
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt pos)).mpr
  rw [Nat.mul_sub,Nat.mul_comm q (2*s.den),Nat.mul_comm q s.num]
  rw [Nat.mul_add,Nat.mul_one] at fit
  omega

/-- A small donor has a shift 2*d*k with both d and k below the current
prime floor. No remaining prime divides that shift, so its odd part must
be paid out of stock. -/
theorem small_donor_root {track : Bool} {F R : Finset ℕ} {s : State} {T : ℚ}
    (M : Model track F T s R) {q d k : ℕ} (hq : q∈R)
    (form : q+1=2*d*k) (dp : 0<d) (df : d≤s.previous) (kf : k≤s.previous) :
    oddShift q ∣ s.stock := by
  apply Core19181Capacity.root_dvd M.capacity (fun p h => (M.members p h).1) hq
  intro p hp hv
  obtain ⟨pr,h2,_,_,_,prev⟩ := M.members p hp
  rw [form] at hv
  rcases pr.dvd_mul.mp hv with h | h
  · rcases pr.dvd_mul.mp h with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact (not_le_of_gt prev) ((Nat.le_of_dvd dp h).trans df)
  · have kp : 0<k := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at form
    exact (not_le_of_gt prev) ((Nat.le_of_dvd kp h).trans kf)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem heavy_floor : massFloor heavyState = 4874 := by decide +kernel

/-- Below 26,687 only 17,791 can supply 139 at this leaf. -/
theorem heavy_small_donor {T : ℚ} {R : Finset ℕ}
    (M : Model false Row.height3with31.forbidden T heavyState R) (hi : T<2)
    {q : ℕ} (hq : q∈R) (donor : 139∣q+1) (small : q<26687) : q=17791 := by
  have raised := raised_model M hi
  have pr := (M.members q hq).1
  have ne := (M.members q hq).2.1
  have prev : 4874 < q := heavy_floor ▸ (raised.members q hq).2.2.2.2.2
  have even : 2∣q+1 := by have ho := pr.eq_two_or_odd.resolve_left ne; omega
  obtain ⟨k,hk⟩ := (by decide : Nat.Coprime 2 139).mul_dvd_of_dvd_of_dvd even donor
  have km : k<96 := by omega
  have root := small_donor_root raised hq hk (by decide)
    (show 139 ≤ massFloor heavyState by rw [heavy_floor]; decide)
    (show k ≤ massFloor heavyState by rw [heavy_floor]; omega)
  have hpow := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have vpos : 0 < oddShift q := Nat.ordCompl_pos 2 (by omega)
  have cle : 2^(twoShift q) ≤ 2^16 := by
    calc
      _ ≤ 2^(twoShift q)*oddShift q := Nat.le_mul_of_pos_right _ vpos
      _ = q+1 := hpow
      _ ≤ 2^16 := by omega
  have exp : twoShift q ≤ 16 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cle
  have dv : q+1∣2^16*heavyState.stock := by
    rw [←hpow]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 exp) root
  have stockEq : heavyState.stock = 17116531863 := by decide +kernel
  rw [stockEq] at dv
  have finite : ∀ k : Fin 96, let p := 278*k.val-1
      4874<p → Core3139Gap.passesScreen p = true → p+1∣(2^16*17116531863) → p=17791 := by decide +kernel
  have eq : 278*k-1=q := by omega
  simpa only [eq] using finite ⟨k,km⟩ (eq ▸ prev) (eq ▸ Core3139Gap.prime_passesScreen pr) (eq ▸ dv)

/-- The exceptional donor carries only one factor of 139. Thus in any
actual balance realizing this leaf a donor of at least 26,687 is compulsory. -/
theorem heavy_donor {T : ℚ} {R : Finset ℕ}
    (M : Model false Row.height3with31.forbidden T heavyState R) (hi : T<2)
    (demand : 19321∣∏ q∈R,(q+1)) : ∃ q∈R, 26687≤q ∧ 139∣q+1 := by
  by_contra! none
  have cp : Nat.Coprime 19321 (∏ q∈R.erase 17791,(q+1)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    apply Nat.Coprime.pow_left (m:=139) 2
    apply (by decide : Nat.Prime 139).coprime_iff_not_dvd.mpr
    intro hd
    exact ne (heavy_small_donor M hi mem hd (by by_contra! h; exact none q mem h hd))
  have sub : R ⊆ insert 17791 (R.erase 17791) := by
    intro q hq
    by_cases e : q=17791 <;> simp [e,hq]
  have bigger := demand.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q:ℕ => q+1) sub)
  rw [Finset.prod_insert (by simp : (17791:ℕ) ∉ R.erase 17791)] at bigger
  exact (by decide : ¬19321 ∣ 17791+1) (cp.dvd_of_dvd_mul_right bigger)

end Core3139PackingRow
