import LowSeedModels

/-!
For two low-height rows of the fixed-core interval certificate, the coarse
increasing-prime check already forces 13. This uses the upstream fixed-core
balance, @ubuwaits' interval cutoff, and @Titan-MP's seed states.
-/
namespace Core3139LowSeed
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139Candidates
open Core3139Prefix Core3139Search

private theorem force_mem {q a p k : ℕ} {P : Finset ℕ} {r : Row} (ha : p+1≤a)
    (hp : ∀ v∈P,v.Prime ∧ v≠2 ∧ v∉spent) (E : Balance a P) (row : r.applies a P)
    (ok : check false (insert q r.forbidden) (numerator p) (2^p)
      (fun _ _ => false) (fun _ _ _ => false) k r.stock r.state = true) : q∈P := by
  by_contra hn
  have M := Row.model (by omega) hp E row
  have M' : Model false (insert q r.forbidden) (target a) r.state (P\r.block) := by
    refine { M with members := ?_ }
    intro v hv
    obtain ⟨pr,h2,h3,nd,nf,gt⟩ := M.members v hv
    have hne : v≠q := fun z => hn (z ▸ (Finset.mem_sdiff.mp hv).1)
    exact ⟨pr,h2,h3,nd,by simp [hne,nf],gt⟩
  have prime : ∀ e∈r.stock,e.1.Prime := by cases r <;> decide +kernel
  have np : 0<numerator p := by have := Nat.two_pow_pos p; unfold numerator; omega
  obtain ⟨lo,hi⟩ := target_in_interval ha
  have h := check_sound np (Nat.two_pow_pos p) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    k rfl prime M'
  rw [ok] at h
  contradiction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem height2_without13_checked :
    check false (insert 13 Row.height2.forbidden) (numerator 7) (2^7)
      (fun _ _ => false) (fun _ _ _ => false) 13 Row.height2.stock Row.height2.state = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem height3_without13_checked :
    check false (insert 13 Row.height3with31.forbidden) (numerator 6) (2^6)
      (fun _ _ => false) (fun _ _ _ => false) 11 Row.height3with31.stock Row.height3with31.state = true := by
  decide +kernel

theorem height2_thirteen {a : ℕ} {P : Finset ℕ} (ha : 8≤a)
    (hp : ∀ v∈P,v.Prime ∧ v≠2 ∧ v∉spent) (E : Balance a P) (row : a%8=4) : 13∈P :=
  force_mem ha hp E (r := .height2) row height2_without13_checked

theorem height3_thirteen {a : ℕ} {P : Finset ℕ} (ha : 7≤a)
    (hp : ∀ v∈P,v.Prime ∧ v≠2 ∧ v∉spent) (E : Balance a P) (row : a%16=8) (h31 : 31∈P) : 13∈P :=
  force_mem ha hp E (r := .height3with31) ⟨row,h31⟩ height3_without13_checked

end Core3139LowSeed
