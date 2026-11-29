import ExponentCoverRows

/-!
A finite ordered-prefix certificate for the fixed-core interval rows. The
integer gap bound and increasing-prime search are due to @ubuwaits. The R8
balance and capacity argument are due to @jakubkrcmar, with the 139-side
shift chain credited to @sanchan. The row initializations are @Titan-MP's.
-/
namespace Core3139LowFrontier
open Core3139Prefix Core3139Candidates Core3139Search Core3139Branch
open Core3139Gap Core3139LowSeed Core3139SmallRows

/-- The listed primes are the first members of the residual support in order. -/
def Prefix : Finset ℕ → List ℕ → Prop
  | _, [] => True
  | R, q :: tail => q ∈ R ∧ (∀ r ∈ R, q ≤ r) ∧ Prefix (R.erase q) tail

def tails (q : ℕ) (paths : List (List ℕ)) : List (List ℕ) :=
  paths.filterMap fun
    | h :: t => if h=q then some t else none
    | [] => none

private theorem tails_mem {q : ℕ} {t : List ℕ} {paths : List (List ℕ)} :
    t ∈ tails q paths → q :: t ∈ paths := by
  intro h
  obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp h
  cases v with
  | nil => contradiction
  | cons p tail =>
    change (if p=q then some tail else none) = some t at he
    split at he
    · rename_i hp
      cases hp
      cases he
      exact hv
    · contradiction

def coarse (F : Finset ℕ) (l u fuel : ℕ) :=
  check false F l u (fun _ _ => false) (fun _ _ _ => false) fuel

/-- At a leaf the existing kernel checker must exclude the whole subtree
unless an explicitly listed prefix has been reached. -/
def cover (F : Finset ℕ) (l u fuel : ℕ) :
    ℕ → List (List ℕ) → Stock → State → Bool
  | 0, paths, stock, s => if [] ∈ paths then true else coarse F l u fuel stock s
  | n+1, paths, stock, s =>
    if [] ∈ paths then true
    else if paths = [] then coarse F l u fuel stock s
    else if 2*s.den ≤ s.num then true
    else if u*s.num < l*s.den then
      (tightRows stock s.previous (budget stock s l u) (allowed F)).all fun c =>
        cover F l u fuel n (tails c.q paths) (c.allocation.remaining ++ [(c.q,1)])
          (nextState s c)
    else false

theorem cover_sound {F R : Finset ℕ} {T : ℚ} {l u : ℕ}
    (hl : 0<l) (hu : 0<u) (low : (l:ℚ)/u ≤ T) (hi : T<2) (fuel n : ℕ)
    {stock : Stock} {s : State} {paths : List (List ℕ)}
    (value : stockValue stock=s.stock) (pr : ∀ e∈stock,e.1.Prime)
    (M : Model false F T s R) (run : cover F l u fuel n paths stock s = true) :
    ∃ path ∈ paths, Prefix R path := by
  induction n generalizing stock s R paths with
  | zero =>
    rw [cover] at run
    split at run
    · exact ⟨[],by assumption,True.intro⟩
    · have no := check_sound hl hu low hi (fun _ _ => false) (fun _ _ _ => false)
        (by intros; rfl) (by intros; rfl) fuel value pr M
      change coarse F l u fuel stock s = false at no
      exact Bool.noConfusion (no.symm.trans run)
  | succ n ih =>
    rw [cover] at run
    split at run
    · exact ⟨[],by assumption,True.intro⟩
    split at run
    · have no := check_sound hl hu low hi (fun _ _ => false) (fun _ _ _ => false)
        (by intros; rfl) (by intros; rfl) fuel value pr M
      change coarse F l u fuel stock s = false at no
      exact Bool.noConfusion (no.symm.trans run)
    split at run
    · rename_i over
      apply (reject_upper M hi _).elim
      apply (le_div_iff₀ (by exact_mod_cast M.den_pos)).mpr
      exact_mod_cast over
    split at run <;> try contradiction
    rename_i deficit
    obtain ⟨q,hq,a,mem,split,div,val,child⟩ := enumerated_child M hl hu deficit low
      stock value pr (allowed F) (fun q h => by
        simp [allowed,(M.members q h).2.2.2.2.1,prime_passesScreen (M.members q h).1])
    let c : Candidate := ⟨q,twoShift q,a⟩
    have eqB : budget stock s l u = ceiling s l u := by
      simp only [budget,ceiling,copies_eq_factors pr,value]
    have eqS : nextState s c = take s q := by simp only [nextState,take,c,div]
    have mem' : c ∈ tightRows stock s.previous (budget stock s l u) (allowed F) := eqB ▸ mem
    have yes := List.all_eq_true.mp run c mem'
    have model : Model false F T (nextState s c) (R.erase q) := eqS.symm ▸ child
    obtain ⟨t,ht,tail⟩ := ih (eqS.symm ▸ val) (split.next_primes pr (M.members q hq).1)
      model yes
    refine ⟨q::t,tails_mem ht,hq,?_,tail⟩
    intro r hr
    by_cases h : r=q
    · omega
    · exact (child.members r (Finset.mem_erase.mpr ⟨h,hr⟩)).2.2.2.2.2.le

/-- Replay a realized increasing prefix using exact numerical state updates. -/
def after (s : State) : List ℕ → State
  | [] => s
  | q :: tail => after (take s q) tail

def remainder (R : Finset ℕ) : List ℕ → Finset ℕ
  | [] => R
  | q :: tail => remainder (R.erase q) tail

theorem advance {track : Bool} {F R : Finset ℕ} {T : ℚ} {s : State} {path : List ℕ}
    (M : Model track F T s R) (h : Prefix R path) :
    Model track F T (after s path) (remainder R path) := by
  induction path generalizing R s with
  | nil => exact M
  | cons q tail ih =>
    obtain ⟨hq,hmin,rest⟩ := h
    exact ih (present_child M hq hmin).2.2.2 rest

end Core3139LowFrontier
