import HighAstra3Checker

namespace Core3139HighClosure.Next
open Core3139Prefix Core3139LowFrontier
private theorem rewind {F R : Finset ℕ} {s : State} {T : ℚ} {q : ℕ}
    (step : legalStep F s q = true) (M : Model true F T (take s q) R) :
    Model true F T s (insert q R) := by
  obtain ⟨hs,hn,hsn,hpr,h2,h3,hnd,hF,hprev,hdiv,hle,hm⟩ := of_decide_eq_true step
  have absent : q∉R := by
    intro h
    have lt : q<q := (M.members q h).2.2.2.2.2
    exact (lt_irrefl q) lt
  have split : oddShift q*(s.stock/oddShift q)=s.stock := Nat.mul_div_cancel' hdiv
  refine ⟨hs,hn,hsn,?_,?_,?_,?_⟩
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

  · intro _ unseen
    by_cases e : eligible q = true
    · exact ⟨q, Finset.mem_insert_self .., e⟩
    · have old : (take s q).seen = false := by simp [take,unseen,Bool.eq_false_iff.mpr e]
      obtain ⟨r,hr,he⟩ := M.terminal rfl old
      exact ⟨r,Finset.mem_insert_of_mem hr,he⟩

theorem restore {F R : Finset ℕ} {s : State} {T : ℚ} {path : List ℕ}
    (steps : legal F s path = true) (M : Model true F T (after s path) R) :
    ∃ P : Finset ℕ, Model true F T s P := by
  induction path generalizing s with
  | nil => exact ⟨R,M⟩
  | cons q tail ih =>
    obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp steps
    obtain ⟨P,child⟩ := ih ht M
    exact ⟨insert q P,rewind hq child⟩

end Core3139HighClosure.Next
#print axioms Core3139HighClosure.Next.restore
