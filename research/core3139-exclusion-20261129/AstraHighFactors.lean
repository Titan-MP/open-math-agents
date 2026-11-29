import ExponentCoverRows

/-! Numerical reductions of the two tracked 170-bit rows. Each original
interval model contains 7, 11, and 13. Condition on them before the next
increasing-prime search. -/
namespace Core3139HighFactors

open Core3139Prefix Core3139Rows Core3139Search Core3139Candidates
open Core3139SmallRows Core3139SeedRows Core3139ExponentCover

/-- The Boolean records whether 61 was already conditioned on. -/
def forbidden : Bool → Finset ℕ
  | false => insert 31 (insert 61 spent)
  | true => insert 61 (insert 31 spent)
def start : Bool → State
  | false => with31
  | true => with31and61
def stock : Bool → Stock
  | false => [(3,4),(31,1),(139,2)]
  | true => [(3,4),(61,1),(139,2)]

private theorem stock_correct (b : Bool) : stockValue (stock b)=(start b).stock ∧
    ∀ e∈stock b,e.1.Prime := by cases b <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
/-- All six omissions fail the coarse search, without suffix-loss pruning. -/
theorem omissions_checked (b : Bool) {q : ℕ} (hq : q∈({7,11,13}:Finset ℕ)) :
    check true (insert q (forbidden b)) (numerator 170) (2^170)
      (fun _ _ => false) (fun _ _ _ => false) 12 (stock b) (start b) = true := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl <;> cases b <;> decide +kernel

/-- The selected primes occur in any model of either interval, with no
assumption that the target is the exact mass at an integer exponent. -/
theorem necessary (b : Bool) {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (forbidden b) T (start b) R) : {7,11,13} ⊆ R := by
  intro q hq
  by_contra absent
  have M' : Model true (insert q (forbidden b)) T (start b) R := by
    refine {M with members := ?_}
    intro p h
    obtain ⟨pr,h2,h3,nd,nf,lb⟩ := M.members p h
    have ne : p≠q := fun e => absent (e ▸ h)
    exact ⟨pr,h2,h3,nd,by simp [ne,nf],lb⟩
  have h := check_sound (by decide : 0<numerator 170) (by decide) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    12 (stock_correct b).1 (stock_correct b).2 M'
  rw [omissions_checked b hq] at h
  contradiction

private def fixPrime (s : State) (q : ℕ) : State :=
  {take s q with previous := s.previous}
def reducedState (b : Bool) : State := fixPrime (fixPrime (fixPrime (start b) 7) 11) 13
def reducedForbidden (b : Bool) : Finset ℕ := insert 13 (insert 11 (insert 7 (forbidden b)))

theorem conditioned (b : Bool) {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (forbidden b) T (start b) R) :
    Model true (reducedForbidden b) T (reducedState b) (((R.erase 7).erase 11).erase 13) := by
  have needs := necessary b lo hi M
  have h7 : 7∈R := needs (by decide)
  have h11 : 11∈R.erase 7 := Finset.mem_erase.mpr ⟨by decide, needs (by decide)⟩
  have h13 : 13∈(R.erase 7).erase 11 :=
    Finset.mem_erase.mpr ⟨by decide,Finset.mem_erase.mpr ⟨by decide,needs (by decide)⟩⟩
  have M7 : Model true (insert 7 (forbidden b)) T (fixPrime (start b) 7) (R.erase 7) := by
    apply condition_present M h7 <;> cases b <;> decide +kernel
  have M11 : Model true (insert 11 (insert 7 (forbidden b))) T
      (fixPrime (fixPrime (start b) 7) 11) ((R.erase 7).erase 11) := by
    apply condition_present M7 h11 <;> cases b <;> decide +kernel
  apply condition_present M11 h13 <;> cases b <;> decide +kernel

/-- Excluding the two explicitly conditioned states suffices to close the
two original high rows. -/
theorem reduce (b : Bool) (row : excludes true (reducedForbidden b) 170 (reducedState b)) :
    excludes true (forbidden b) 170 (start b) := by
  intro T R lo hi M
  exact row lo hi (conditioned b lo hi M)

end Core3139HighFactors
