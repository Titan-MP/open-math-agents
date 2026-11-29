import SeedRows

/-!
The three remaining low-seed initializations in the fixed-core interval table.
The forced-block and interval algorithm are from the upstream R8 reduction and
@ubuwaits' verifier. The row parameters follow @Titan-MP's fixed-core certificate.
-/
namespace Core3139LowSeed
open Core3139Prefix Core3139Rows Core3139Candidates Core3139Search Core3139SeedRows
open Core3139SmallRows (numerator)

inductive Row where
  | odd31 | height2 | height3with31
  deriving DecidableEq

namespace Row

def seed : Row → ℕ
  | .odd31 => 3 | .height2 => 17 | .height3with31 => 257

def block : Row → Finset ℕ
  | .odd31 => {31}
  | .height2 => {17}
  | .height3with31 => {11,31,43,257}

def forbidden (r : Row) := spent ∪ r.block

def stock : Row → Stock
  | .odd31 => [(3,3),(31,1),(139,2)]
  | .height2 => [(3,2),(139,2)]
  | .height3with31 => [(3,2),(31,1),(139,2)]

def bits : Row → ℕ
  | .odd31 => 26 | .height2 => 22 | .height3with31 => 31

def state (r : Row) := initial r.seed (stockValue r.stock) r.bits

def precision : Row → ℕ
  | .odd31 => 150 | .height2 => 70 | .height3with31 => 120

/-- Exponent and support conditions before the forced block is removed. -/
def applies (a : ℕ) (P : Finset ℕ) : Row → Prop
  | .odd31 => Odd a ∧ 31∈P
  | .height2 => a%8=4
  | .height3with31 => a%16=8 ∧ 31∈P

private def cancel : Row → ℕ
  | .odd31 => 1 | .height2 => 9 | .height3with31 => 4257

private theorem stock_spec (r : Row) :
    ∀ e ∈ r.stock, e.1.Prime ∧ e.1∈r.forbidden := by
  cases r <;> decide +kernel

private theorem stock_supported {S : Stock} {F : Finset ℕ}
    (h : ∀ e ∈ S, e.1.Prime ∧ e.1∈F) {q : ℕ} (hq : q.Prime) (hd : q∣stockValue S) : q∈F := by
  induction S with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons e S ih =>
    obtain ⟨pr,mem⟩ := h e (List.mem_cons_self ..)
    change q ∣ e.1^e.2 * stockValue S at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · rwa [(Nat.prime_dvd_prime_iff_eq hq pr).mp (hq.dvd_of_dvd_pow hd)]
    · exact ih (fun v hv => h v (List.mem_cons_of_mem e hv)) hd

private theorem seed_divides {a : ℕ} {P : Finset ℕ} {r : Row} (row : r.applies a P) :
    r.seed∣2^a+1 := by
  cases r with
  | odd31 =>
    obtain ⟨ha,_⟩ := row
    simpa [seed] using ha.nat_add_dvd_pow_add_pow 2 1
  | height2 =>
    change a%8=4 at row
    have hk : Odd (2*(a/8)+1) := ⟨a/8,rfl⟩
    have h := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^4) 1
    rwa [←pow_mul,show 4*(2*(a/8)+1)=a by omega,one_pow] at h
  | height3with31 =>
    obtain ⟨hm,_⟩ := row
    have hk : Odd (2*(a/16)+1) := ⟨a/16,rfl⟩
    have h := hk.nat_add_dvd_pow_add_pow ((2:ℕ)^8) 1
    rwa [←pow_mul,show 8*(2*(a/16)+1)=a by omega,one_pow] at h

set_option maxRecDepth 4096 in
private theorem forced_block {a : ℕ} {P : Finset ℕ} {r : Row}
    (hp : ∀ q∈P,q.Prime) (E : Balance a P) (row : r.applies a P) : r.block ⊆ P := by
  have forced (p : ℕ) (pr : p.Prime) (h2 : p≠2) (nd : ¬p∣D)
      (h : p∣(2^a+1)*2^21*(∏ q∈P,(q+1))) : p∈P := by
    change _ = _ at E
    rw [show (2^a+1)*2^21*(∏ q∈P,(q+1)) = _ from E] at h
    rcases pr.dvd_mul.mp h with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))).elim
      · exact (nd h).elim
    · obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pr (hp q hq)).mp hd]
  have shift (p q : ℕ) (pr : p.Prime) (h2 : p≠2) (nd : ¬p∣D) (mem : q∈P)
      (hd : p∣q+1) : p∈P :=
    forced p pr h2 nd ((hd.trans (Finset.dvd_prod_of_mem (fun n : ℕ => n+1) mem)).mul_left _)
  have hd := seed_divides row
  cases r with
  | odd31 => exact Finset.singleton_subset_iff.mpr row.2
  | height2 =>
    exact Finset.singleton_subset_iff.mpr (forced 17 (by decide) (by decide) (by decide)
      ((hd.mul_right _).mul_right _))
  | height3with31 =>
    have h257 := forced 257 (by decide) (by decide) (by decide) ((hd.mul_right _).mul_right _)
    have h43 := shift 43 257 (by decide) (by decide) (by decide) h257 (by decide)
    have h11 := shift 11 43 (by decide) (by decide) (by decide) h43 (by decide)
    simpa only [block,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro h11 ⟨row.2,h43,h257⟩

/-- The model starts at the certificate's exact stock and rational state, with
all conditioned or forced primes excluded from its residual support. -/
theorem model {a : ℕ} {P : Finset ℕ} {r : Row} (ha : 0<a)
    (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent) (E : Balance a P) (row : r.applies a P) :
    Model false r.forbidden (target a) r.state (P \ r.block) := by
  have subset := forced_block (fun q h => (hp q h).1) E row
  have ht : 2^21*(∏ q∈r.block,(q+1)) = r.cancel*2^r.bits := by cases r <;> decide +kernel
  have hb : D*(∏ q∈r.block,q) = r.cancel*(r.seed*stockValue r.stock) := by cases r <;> decide +kernel
  apply of_cancelled_balance ha (by cases r <;> decide) (by cases r <;> decide)
    (by cases r <;> decide) (seed_divides row)
  · intro q hq
    obtain ⟨mem,nb⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨pr,h2,nsp⟩ := hp q mem
    have nf : q∉r.forbidden := fun h => (Finset.mem_union.mp h).elim nsp nb
    exact ⟨pr,h2,fun eq => nsp (eq ▸ (by decide : 3 ∈ spent)),
      fun hd => nf (stock_supported (stock_spec r) pr hd), nf⟩
  · unfold Balance at E
    rw [← Finset.prod_sdiff subset (f:=fun q => q+1), ← Finset.prod_sdiff subset (f:=fun q => q)] at E
    apply Nat.eq_of_mul_eq_mul_left (show 0<r.cancel by cases r <;> decide)
    calc
      r.cancel * ((2^a+1)*2^r.bits*(∏ q ∈ P\r.block,(q+1))) =
          (2^a+1)*(r.cancel*2^r.bits)*(∏ q ∈ P\r.block,(q+1)) := by ring
      _ = (2^a+1)*2^21*((∏ q ∈ P\r.block,(q+1))*(∏ q ∈ r.block,(q+1))) := by rw [←ht]; ring
      _ = 2^(a+1)*D*((∏ q ∈ P\r.block,q)*(∏ q ∈ r.block,q)) := E
      _ = 2^(a+1)*(D*(∏ q ∈ r.block,q))*(∏ q ∈ P\r.block,q) := by ring
      _ = r.cancel*(2^(a+1)*(r.seed*stockValue r.stock)*(∏ q ∈ P\r.block,q)) := by rw [hb]; ring

/-- A checked search with any sound pruning callbacks rules out a balance in
its row once the exponent exceeds the certified precision. -/
theorem exclude_of_check {a : ℕ} {P : Finset ℕ} {r : Row} (ha : r.precision+1≤a)
    (hp : ∀ q∈P,q.Prime ∧ q≠2 ∧ q∉spent) (E : Balance a P) (row : r.applies a P)
    (node : Stock → State → Bool) (edge : Stock → State → Candidate → Bool)
    (hn : ∀ st s R, stockValue st=s.stock → (∀ e∈st,e.1.Prime) →
      Model false r.forbidden (target a) s R → node st s=false)
    (he : ∀ st s c R, stockValue st=s.stock → (∀ e∈st,e.1.Prime) →
      Model false r.forbidden (target a) (nextState s c) R → edge st s c=false)
    (k : ℕ) (ok : check false r.forbidden (numerator r.precision) (2^r.precision)
      node edge k r.stock r.state = true) : False := by
  obtain ⟨lo,hi⟩ := target_in_interval ha
  have h := check_sound (by cases r <;> decide : 0<numerator r.precision)
    (Nat.two_pow_pos r.precision) lo hi node edge hn he k (stock := r.stock) rfl
    (fun e hm => (stock_spec r e hm).1) (model (by omega) hp E row)
  rw [ok] at h
  contradiction

end Row
end Core3139LowSeed
