import SearchChecker

/-!
Kernel evaluations for two numerical initial states in @Titan-MP's
fixed-core interval table. These use @ubuwaits' coarse cutoff and omit
all optional suffix-ledger pruning. Both pick up the forced-prime sets
from the published height-four and height-five closures.
-/
namespace Core3139SmallRows
open Core3139Candidates Core3139Prefix Core3139Search

def stock : Stock := [(139,2)]
def forbidden4 : Finset ℕ := {3,5,7,11,19,23,83,137,139,151,331,547,4831,9661,65537}
def forbidden5 : Finset ℕ := {3,5,19,23,107,137,139,151,547,641,4831,9661}
def state4 : State := ⟨1,19321,2147483648,1266240377,false⟩
def state5 : State := ⟨1,19321,16777216,12384761,false⟩
def numerator (p : ℕ) : ℕ := 2*2^p-1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem height4_checked : check false forbidden4 (numerator 40) (2^40)
    (fun _ _ => false) (fun _ _ _ => false) 3 stock state4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem height5_checked : check false forbidden5 (numerator 70) (2^70)
    (fun _ _ => false) (fun _ _ _ => false) 5 stock state5 = true := by decide +kernel

private theorem primeStock : ∀ e ∈ stock,e.1.Prime := by
  intro e h
  have := List.mem_singleton.mp h
  subst e
  decide

theorem exclude_height4_row {R : Finset ℕ} {T : ℚ}
    (low : ((numerator 40 : ℕ):ℚ)/(2^40:ℕ) ≤ T) (high : T<2)
    (M : Model false forbidden4 T state4 R) : False := by
  have h := check_sound (by decide : 0 < numerator 40) (by decide : 0 < (2:ℕ)^40)
    low high (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    3 (stock := stock) (by decide : stockValue stock = state4.stock) primeStock M
  rw [height4_checked] at h
  contradiction

theorem exclude_height5_row {R : Finset ℕ} {T : ℚ}
    (low : ((numerator 70 : ℕ):ℚ)/(2^70:ℕ) ≤ T) (high : T<2)
    (M : Model false forbidden5 T state5 R) : False := by
  have h := check_sound (by decide : 0 < numerator 70) (by decide : 0 < (2:ℕ)^70)
    low high (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    5 (stock := stock) (by decide : stockValue stock = state5.stock) primeStock M
  rw [height5_checked] at h
  contradiction

end Core3139SmallRows
