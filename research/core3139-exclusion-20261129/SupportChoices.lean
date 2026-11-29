import MandatoryFactors

/-!
Condition the exact residual balance on the mandatory primes 7 and 11.
The resulting small exclusions force at least two of 13, 17, 31.
The formal interval verifier builds on the increasing-prime and fixed-core
arguments credited to @ubuwaits, @jakubkrcmar and the preceding checkpoint.
-/
namespace Core3139SupportChoices
open Core3139Rows Core3139Prefix Core3139Search Core3139SeedRows
open Core3139Candidates Core3139SmallRows Core3139Mandatory

def after7 : State := ⟨1,10955007,16777216,10955007,false⟩
def after11 : State := ⟨1,40168359,67108864,40168359,false⟩
def stock11 : Stock := [(3,3),(7,1),(11,1),(139,2)]
def forbidden (missing : Finset ℕ) : Finset ℕ := insert 11 (insert 7 (spent ∪ missing))

private theorem stock_prime : ∀ e∈stock11,e.1.Prime := by
  intro e h
  simp [stock11] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

/-- Remove 7 and 11 before any increasing-prime enumeration, while retaining
any supplied forbidden primes. -/
theorem pair_model {a : ℕ} {P missing : Finset ℕ} (ha : 16≤a)
    (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent) (E : Balance a P)
    (no : ∀ p∈P,p∉missing) :
    Model false (forbidden missing) (target a) after11 ((P.erase 7).erase 11) := by
  have M : Model false (spent ∪ missing) (target a) baseState P := by
    apply base_model (by omega) _ (by simp) E
    intro p hm
    obtain ⟨pr,h2,hsp⟩ := hp p hm
    exact ⟨pr,h2,fun h => hsp (h ▸ (by decide : 3∈spent)),
      fun h => hsp (h ▸ (by decide : 139∈spent)),by simp [hsp, no p hm]⟩
  have h7 := seven_mem (by omega : 5≤a) hp E
  have h11 := eleven_mem ha hp E
  have M7 : Model false (insert 7 (spent∪missing)) (target a) after7 (P.erase 7) := by
    apply condition_present M h7 <;> decide +kernel
  have mem : 11∈P.erase 7 := Finset.mem_erase.mpr ⟨by decide,h11⟩
  apply condition_present M7 mem <;> decide +kernel

theorem meets_of_check {a : ℕ} {P missing : Finset ℕ} (ha : 16≤a)
    (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent) (E : Balance a P)
    (run : check false (forbidden missing) (numerator 15) (2^15)
       (fun _ _ => false) (fun _ _ _ => false) 30 stock11 after11 = true) :
    ∃ q∈P,q∈missing := by
  by_contra! hn
  have M := pair_model ha hp E hn
  obtain ⟨lo,hi⟩ := target_in_interval (p:=15) ha
  have h := check_sound (by decide : 0<numerator 15) (by decide) lo hi
    (fun _ _ => false) (fun _ _ _ => false) (by intros; rfl) (by intros; rfl)
    30 (stock:=stock11) (by decide : stockValue stock11 = after11.stock) stock_prime M
  rw [run] at h
  contradiction

inductive Pair | p13_17 | p13_31 | p17_31 | p13_43

def Pair.members : Pair → Finset ℕ
  | .p13_17 => {13,17} | .p13_31 => {13,31}
  | .p17_31 => {17,31} | .p13_43 => {13,43}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem check_pair (v : Pair) : check false (forbidden v.members) (numerator 15) (2^15)
    (fun _ _ => false) (fun _ _ _ => false) 30 stock11 after11 = true := by
  cases v <;> decide +kernel

/-- Every admissible support at exponent at least 16 contains two of 13,17,31.
If 13 is absent, 43 is also forced. -/
theorem forced_choices {a : ℕ} {P : Finset ℕ} (ha : 16≤a)
    (hp : ∀ p∈P,p.Prime ∧ p≠2 ∧ p∉spent) (E : Balance a P) :
    ((13∈P ∧ 17∈P) ∨ (13∈P ∧ 31∈P) ∨ (17∈P ∧ 31∈P)) ∧ (13∈P ∨ 43∈P) := by
  have h (v : Pair) := meets_of_check ha hp E (check_pair v)
  have h1 := h .p13_17
  have h2 := h .p13_31
  have h3 := h .p17_31
  have h4 := h .p13_43
  simp [Pair.members] at h1 h2 h3 h4
  have pair {x y : ℕ} : (∃ q ∈ P, q=x ∨ q=y) → x∈P ∨ y∈P := by
    rintro ⟨q,hq,rfl | rfl⟩
    · exact Or.inl hq
    · exact Or.inr hq
  exact ⟨by have a1 := pair h1; have a2 := pair h2; have a3 := pair h3; tauto,pair h4⟩

end Core3139SupportChoices
