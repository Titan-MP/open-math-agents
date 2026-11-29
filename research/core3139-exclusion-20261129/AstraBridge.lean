import ExponentCoverRows
import SupportChoices
import LowSeedThirteen

/-! Preload compulsory support primes into the six remaining fixed-core rows.
The residual equation and interval cover come from the upstream R8 work by
@jakubkrcmar, @ubuwaits, @sanchan and @Titan-MP. -/
namespace Core3139Preloaded
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139LowSeed
open Core3139Prefix Core3139ExponentCover Core3139Mandatory Core3139SupportChoices
open Core3139Candidates

/-- Each row carries its original seed and terminal test. -/
inductive Branch
  | without31 | odd31 | height2 | height3 | highWithout61 | highWith61

namespace Branch

def track : Branch → Bool
  | .highWithout61 | .highWith61 => true
  | _ => false

def before : Branch → State
  | .without31 => baseState
  | .odd31 => Row.odd31.state
  | .height2 => Row.height2.state
  | .height3 => Row.height3with31.state
  | .highWithout61 => with31
  | .highWith61 => with31and61

def exclusions : Branch → Finset ℕ
  | .without31 => insert 31 spent
  | .odd31 => Row.odd31.forbidden
  | .height2 => Row.height2.forbidden
  | .height3 => Row.height3with31.forbidden
  | .highWithout61 => insert 31 (insert 61 spent)
  | .highWith61 => insert 61 (insert 31 spent)

def beforeBlock : Branch → Finset ℕ
  | .without31 => ∅
  | .odd31 => Row.odd31.block
  | .height2 => Row.height2.block
  | .height3 => Row.height3with31.block
  | .highWithout61 => {31}
  | .highWith61 => {31,61}

def extra : Branch → List ℕ
  | .without31 => [7,11,13,17]
  | .height2 => [7,11,13,31]
  | .height3 => [7,13]
  | _ => [7,11]

def removed (b : Branch) := b.beforeBlock ∪ b.extra.toFinset

def floor : Branch → ℕ
  | .without31 | .height3 => 28
  | .height2 => 58
  | _ => 12

def precision : Branch → ℕ
  | .without31 => 80 | .odd31 => 150 | .height2 => 70 | .height3 => 120
  | .highWithout61 | .highWith61 => 170

/-- The floor is initially held fixed while conditioning out-of-order primes. -/
def addPrime (s : State) (q : ℕ) : State := {take s q with previous := s.previous}

def after (b : Branch) : State := b.extra.foldl addPrime b.before

def state (b : Branch) : State := {b.after with previous := b.floor}

def forbidden (b : Branch) := b.exclusions ∪ b.extra.toFinset

def stock : Branch → Stock
  | .without31 => [(3,1),(11,1),(13,1),(17,1),(139,2)]
  | .odd31 => [(3,2),(7,1),(11,1),(31,1),(139,2)]
  | .height2 => [(3,1),(11,1),(13,1),(31,1),(139,2)]
  | .height3 => [(3,2),(13,1),(31,1),(139,2)]
  | .highWithout61 => [(3,3),(7,1),(11,1),(31,1),(139,2)]
  | .highWith61 => [(3,3),(7,1),(11,1),(61,1),(139,2)]

theorem stock_spec (b : Branch) :
    stockValue b.stock = b.state.stock ∧ ∀ e∈b.stock,e.1.Prime := by
  cases b <;> decide +kernel

end Branch

/-- A compressed run keeps the previous search floor while consuming
known primes. This Boolean checks the exact numerical update for each step. -/
private def validSteps : State → List ℕ → Bool
  | _, [] => true
  | s, q :: qs =>
    let t := Branch.addPrime s q
    decide (oddShift q ∣ s.stock ∧ 0<t.den ∧ t.stock∣t.den ∧
      (t.num:ℚ)/t.den = (s.num:ℚ)/s.den*(1+1/(q:ℚ))) && validSteps t qs

private theorem load_primes {T : ℚ} {track : Bool} {F R : Finset ℕ} {s : State}
    (M : Model track F T s R) {L : List ℕ} (hv : validSteps s L = true)
    (distinct : L.Nodup) (mem : ∀ q ∈ L, q∈R) :
    Model track (F ∪ L.toFinset) T (L.foldl Branch.addPrime s) (R \ L.toFinset) := by
  induction L generalizing s R F with
  | nil => simpa using M
  | cons q qs ih =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hd,hden,hstock,hmass⟩,ht⟩ := hv
    obtain ⟨nq,nds⟩ := List.nodup_cons.mp distinct
    have child : Model track (insert q F) T (Branch.addPrime s q) (R.erase q) :=
      condition_present M (mem q (List.mem_cons_self ..)) hd rfl rfl hden hstock hmass rfl
    have h := ih child ht nds (fun p h => Finset.mem_erase.mpr
      ⟨fun e => nq (e ▸ h),mem p (List.mem_cons_of_mem _ h)⟩)
    have hf : F ∪ (q :: qs).toFinset = insert q F ∪ qs.toFinset := by
      ext p
      simp
    have hr : R \ (q :: qs).toFinset = R.erase q \ qs.toFinset := by
      ext p
      simp
      tauto
    simpa only [hf,hr,List.foldl_cons] using h

private theorem member_mass {track : Bool} {F R : Finset ℕ} {s : State} {T : ℚ}
    (M : Model track F T s R) (upper : T<2) {p : ℕ} (hp : p∈R) :
    s.num*(p+1) < 2*s.den*p := by
  have one : (1:ℚ) ≤ ∏ q∈R.erase p, (1+1/(q:ℚ)) := by
    apply Finset.one_le_prod
    intro q _
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have w : 0 ≤ (s.num:ℚ)/s.den * (1+1/(p:ℚ)) := by positivity
  have le := mul_le_mul_of_nonneg_left one w
  rw [mul_one,mul_assoc,Finset.mul_prod_erase R (fun q:ℕ => 1+1/(q:ℚ)) hp,M.mass] at le
  have h := le.trans_lt upper
  have dpos : (0:ℚ)<s.den := by exact_mod_cast M.den_pos
  have ppos : (0:ℚ)<p := by exact_mod_cast (M.members p hp).1.pos
  field_simp [ne_of_gt dpos,ne_of_gt ppos] at h
  exact_mod_cast (by nlinarith only [h] : (s.num:ℚ)*(p+1)<2*s.den*p)

set_option maxRecDepth 8192 in
private theorem floor_spec (b : Branch) :
    ∀ p : Fin (b.floor+1), p.val.Prime → p.val≠2 → p.val∉b.forbidden →
      2*b.after.den*p.val ≤ b.after.num*(p.val+1) := by
  cases b <;> decide +kernel

theorem preload {b : Branch} {T : ℚ} {R : Finset ℕ}
    (M : Model b.track b.exclusions T b.before R) (upper : T<2)
    (mem : ∀ q∈b.extra,q∈R) :
    Model b.track b.forbidden T b.state (R \ b.extra.toFinset) := by
  have h : Model b.track b.forbidden T b.after (R \ b.extra.toFinset) :=
    load_primes M (by cases b <;> decide +kernel) (by cases b <;> decide) mem
  refine {h with members := ?_}
  intro p hp
  obtain ⟨pr,h2,h3,ns,nf,_⟩ := h.members p hp
  refine ⟨pr,h2,h3,ns,nf,?_⟩
  change b.floor<p
  by_contra! small
  exact (not_le_of_gt (member_mass h upper hp)) (floor_spec b ⟨p,by omega⟩ pr h2 nf)

end Core3139Preloaded

namespace Core3139Preloaded
open Core3139Rows Core3139SeedRows Core3139SmallRows Core3139LowSeed
open Core3139Prefix Core3139ExponentCover Core3139Mandatory Core3139SupportChoices

/-- Every large admissible balance supplies an actual completion of one
preloaded row, with its row-specific precision and mandatory-terminal flag. -/
theorem cover_support {a : ℕ} {P : Finset ℕ} (large : 170<a) (hp : admissible P)
    (E : Balance a P) :
    ∃ b : Branch,
      ((numerator b.precision:ℕ):ℚ)/(2^b.precision:ℕ) ≤ target a ∧
      target a < 2 ∧ Model b.track b.forbidden (target a) b.state (P \ b.removed) := by
  have pos : 0<a := by omega
  have donate {b : Branch} {R : Finset ℕ}
      (M : Model b.track b.exclusions (target a) b.before R)
      (eqR : R = P \ b.beforeBlock) (mem : ∀ q∈b.extra,q∈R) :
      ∃ b : Branch,
        ((numerator b.precision:ℕ):ℚ)/(2^b.precision:ℕ) ≤ target a ∧
        target a<2 ∧ Model b.track b.forbidden (target a) b.state (P \ b.removed) := by
    have prec : b.precision+1≤a := by cases b <;> simp [Branch.precision] <;> omega
    obtain ⟨lo,hi⟩ := target_in_interval prec
    refine ⟨b,lo,hi,?_⟩
    have eqS : R \ b.extra.toFinset = P \ b.removed := by
      rw [eqR]
      ext p
      simp [Branch.removed]
      tauto
    exact eqS ▸ preload M hi mem
  have hpr : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 ∧ q∉spent := by
    intro q hq
    obtain ⟨pr,h2,hF⟩ := hp q hq
    exact ⟨pr,h2,fun e => hF (e ▸ (by decide : 3∈spent)),
      fun e => hF (e ▸ (by decide : 139∈spent)),hF⟩
  have h7 := seven_mem (by omega) hp E
  have h11 := eleven_mem (by omega) hp E
  by_cases h31 : 31∈P
  case neg =>
    have choices := (forced_choices (by omega) hp E).1
    have h13 : 13∈P := by tauto
    have h17 : 17∈P := by tauto
    apply donate (b:=.without31) (row_without31 pos hpr h31 E) (by simp [Branch.beforeBlock])
    simpa [Branch.extra] using And.intro h7 ⟨h11,h13,h17⟩
  obtain ⟨t,k,hk,ha⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases high : 8≤t
  · rcases rows_high pos high hk ha hpr h31 E with ⟨_,M⟩|⟨_,M⟩
    · apply donate (b:=.highWithout61) M (by ext p; simp [Branch.beforeBlock]; tauto)
      simp [Branch.extra,h7,h11]
    · apply donate (b:=.highWith61) M (by ext p; simp [Branch.beforeBlock]; tauto)
      simp [Branch.extra,h7,h11]
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have applyRow : Row.odd31.applies a P := ⟨by simpa [ha] using hk,h31⟩
    apply donate (b:=.odd31) (Row.model pos hp E applyRow) rfl
    simp [Branch.extra,Row.block,h7,h11]
  · exact (forbidden_heights hp E hk ha (Or.inl rfl)).elim
  · have res : a%8=4 := by obtain ⟨j,hj⟩ := hk; norm_num at ha; omega
    have h13 := height2_thirteen (by omega) hp E res
    apply donate (b:=.height2) (Row.model (r:=.height2) pos hp E res) rfl
    simp [Branch.extra,Row.block,h7,h11,h13,h31]
  · have res : a%16=8 := by obtain ⟨j,hj⟩ := hk; norm_num at ha; omega
    have h13 := height3_thirteen (by omega) hp E res h31
    apply donate (b:=.height3) (Row.model (r:=.height3with31) pos hp E ⟨res,h31⟩) rfl
    simp [Branch.extra,Row.block,h7,h13]
  · exact (no_65537_seed (by omega) hp E (seed_dvd ha hk)).elim
  · exact (no_641_seed (by omega) hp E
      ((by decide : 641∣(2:ℕ)^(2^5)+1).trans (seed_dvd ha hk))).elim
  · exact (forbidden_heights hp E hk ha (Or.inr (Or.inl rfl))).elim
  · exact (forbidden_heights hp E hk ha (Or.inr (Or.inr rfl))).elim

theorem cover {a : ℕ} {P : Finset ℕ} (large : 170<a) (hp : admissible P)
    (E : Balance a P) :
    ∃ b : Branch, ∃ R : Finset ℕ,
      ((numerator b.precision:ℕ):ℚ)/(2^b.precision:ℕ) ≤ target a ∧
      target a < 2 ∧ Model b.track b.forbidden (target a) b.state R := by
  obtain ⟨b,lo,hi,M⟩ := cover_support large hp E
  exact ⟨b,_,lo,hi,M⟩

/-- The six remaining obligations can all start after preloading. -/
def Remaining : Prop := ∀ b : Branch, excludes b.track b.forbidden b.precision b.state

theorem bound_of_original (done : Remaining) {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈S,p.Prime ∧ ¬p ∣ 2^a*(3^7*139^2 : ℕ)) (E : Original a S) :
    a≤170 := by
  obtain ⟨P,hP,B⟩ := residual_of_original ha hp E
  by_contra! large
  obtain ⟨b,R,lo,hi,M⟩ := cover large hP B
  exact done b lo hi M

/-- The conclusion is the literal proposition of the registered R8.H2 reduction. -/
theorem finite_original_R8 (done : Remaining) :
    let c : ℕ := 3^7*139^2
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬p ∣ b) ∧
        u*(∏ p ∈ S,(1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite := by
  apply (Set.finite_Iic 170).subset
  rintro a ⟨_,h5,S,_,_,hp,E⟩
  exact bound_of_original done (by omega) hp E

end Core3139Preloaded
