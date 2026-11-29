import SeedRows

/-!
# Two mandatory primes in the residual Euler balance

For the odd powerful core (3^7 139^2), the coarse cutoff of @ubuwaits
already suffices to rule out omission of 7 or 11. Both certificates use
the recursive search of the preceding checkpoint. The common residual
balance and spent set come from @jakubkrcmar's R8 reduction.
-/
namespace Core3139Mandatory
open Core3139Prefix Core3139Rows Core3139Candidates Core3139Search
open Core3139SeedRows Core3139SmallRows

def initialStock : Stock := [(3,4),(139,2)]

private theorem stock_prime : ∀ e ∈ initialStock, e.1.Prime := by
  intro e he
  simp [initialStock] at he
  rcases he with rfl | rfl <;> decide

/-- Exclude the possibility that the indicated forbidden prime was omitted. -/
theorem force_of_check {a q k prec : ℕ} {P : Finset ℕ}
    (ha : prec+1 ≤ a) (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent)
    (E : Balance a P)
    (run : check false (insert q spent) (numerator prec) (2^prec)
      (fun _ _ => false) (fun _ _ _ => false) k initialStock baseState = true) : q∈P := by
  by_contra hq
  have M : Model false (insert q spent) (target a) baseState P := by
    apply base_model (by omega) _ (by simp) E
    intro p h
    obtain ⟨pr,h2,hsp⟩ := hp p h
    have h3 : p≠3 := fun z => hsp (z ▸ (by decide : 3∈spent))
    have h139 : p≠139 := fun z => hsp (z ▸ (by decide : 139∈spent))
    have hne : p≠q := fun z => hq (z ▸ h)
    exact ⟨pr,h2,h3,h139,by simp [hne,hsp]⟩
  obtain ⟨lo,hi⟩ := target_in_interval ha
  have hn : 0 < numerator prec := by
    have h := Nat.two_pow_pos prec
    unfold numerator
    omega
  have h := check_sound hn (by positivity : 0 < (2:ℕ)^prec)
    lo hi (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    k (stock := initialStock) (by decide : stockValue initialStock = baseState.stock)
    stock_prime M
  rw [run] at h
  contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem check_without_seven : check false (insert 7 spent) (numerator 4) (2^4)
    (fun _ _ => false) (fun _ _ _ => false) 9 initialStock baseState = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem check_without_eleven : check false (insert 11 spent) (numerator 15) (2^15)
    (fun _ _ => false) (fun _ _ _ => false) 15 initialStock baseState = true := by
  decide +kernel

theorem seven_mem {a : ℕ} {P : Finset ℕ} (ha : 5≤a)
    (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent) (E : Balance a P) : 7∈P :=
  force_of_check ha hp E check_without_seven

theorem eleven_mem {a : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent) (E : Balance a P) : 11∈P :=
  force_of_check ha hp E check_without_eleven

end Core3139Mandatory
