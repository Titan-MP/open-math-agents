import AstraLowFrontier

/-! Reconstruction of a model from a certified increasing prefix, for the
untracked interval rows of @Titan-MP's fixed-core search. The stock and mass
updates are those of the existing @ubuwaits and R8 formalization. -/
namespace Core3139LowFrontier
open Core3139Prefix Core3139ExponentCover

/-- These finite arithmetic checks ensure an enumerated step can be reversed
on every model of its child. The stock condition on residual primes follows
because all those primes exceed the odd part of the current shift. -/
def legalStep (F : Finset ℕ) (s : State) (q : ℕ) : Bool :=
  decide (0<s.stock ∧ 0<s.den ∧ s.stock∣s.den ∧ q.Prime ∧ q≠2 ∧ q≠3 ∧
    ¬q∣s.stock ∧ q∉F ∧ s.previous<q ∧ oddShift q∣s.stock ∧ oddShift q≤q ∧
    (((take s q).num:ℚ)/(take s q).den = (s.num:ℚ)/s.den*(1+1/(q:ℚ))))

def legal (F : Finset ℕ) : State → List ℕ → Bool
  | _, [] => true
  | s, q::tail => legalStep F s q && legal F (take s q) tail

private theorem rewind {F R : Finset ℕ} {s : State} {T : ℚ} {q : ℕ}
    (step : legalStep F s q = true) (M : Model false F T (take s q) R) :
    Model false F T s (insert q R) := by
  obtain ⟨hs,hn,hsn,hpr,h2,h3,hnd,hF,hprev,hdiv,hle,hm⟩ := of_decide_eq_true step
  have absent : q∉R := by
    intro h
    have lt : q<q := (M.members q h).2.2.2.2.2
    exact (lt_irrefl q) lt
  have split : oddShift q*(s.stock/oddShift q)=s.stock := Nat.mul_div_cancel' hdiv
  refine ⟨hs,hn,hsn,?_,?_,?_,by simp⟩
  · unfold Capacity
    rw [Finset.prod_insert absent,Finset.prod_insert absent]
    obtain ⟨k,hk⟩ := M.capacity
    change (s.stock/oddShift q*q)*(∏ r∈R,r) = (∏ r∈R,oddShift r)*k at hk
    refine ⟨k,?_⟩
    calc
      s.stock*(q*(∏ r∈R,r)) = (oddShift q*(s.stock/oddShift q))*(q*(∏ r∈R,r)) :=
        by rw [split]
      _ = oddShift q*((s.stock/oddShift q*q)*(∏ r∈R,r)) := by ring
      _ = _ := by rw [hk]; ring
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact ⟨hpr,h2,h3,hnd,hF,hprev⟩
    obtain ⟨pr,n2,n3,nd,nF,lt⟩ := M.members r h
    change q<r at lt
    refine ⟨pr,n2,n3,?_,nF,hprev.trans lt⟩
    intro hd
    rw [←split] at hd
    rcases pr.dvd_mul.mp hd with hd | hd
    · have pos : 0<oddShift q := Nat.ordCompl_pos 2 (by omega)
      exact (Nat.not_le_of_lt lt) ((Nat.le_of_dvd pos hd).trans hle)
    · exact nd (hd.mul_right q)
  · rw [Finset.prod_insert absent,←mul_assoc,←hm]
    exact M.mass

/-- Every completion at a legal leaf extends to a completion of the
original row for the very same target. -/
theorem restore {F R : Finset ℕ} {s : State} {T : ℚ} {path : List ℕ}
    (steps : legal F s path = true) (M : Model false F T (after s path) R) :
    ∃ P : Finset ℕ, Model false F T s P := by
  induction path generalizing s with
  | nil => exact ⟨R,M⟩
  | cons q tail ih =>
    obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp steps
    obtain ⟨P,child⟩ := ih ht M
    exact ⟨insert q P,rewind hq child⟩

theorem exclusion_at_leaf {F : Finset ℕ} {s : State} {precision : ℕ}
    {path : List ℕ} (steps : legal F s path = true)
    (all : excludes false F precision s) : excludes false F precision (after s path) := by
  intro T R lo hi M
  obtain ⟨P,parent⟩ := restore steps M
  exact all lo hi parent

end Core3139LowFrontier
