import HighAstra3Checker
import LeafH2Step

namespace Core3139HighClosure.Next.Table
open Core3139Prefix Core3139LowFrontier Core3139Candidates Core3139HighFactors Core3139Gap
open Core3139Search Core3139Branch Core3139PackingRow

structure Point where
  state : State
  stock : Stock

structure Edge where
  q : ℕ
  b : ℕ
  d : ℕ
  child : Point

abbrev Goal (b : Bool) (ps : List (List ℕ)) (x : Point) :=
  (∀ e∈x.stock,e.1.Prime) → ∀ {T : ℚ} {R : Finset ℕ}, (L:ℚ)/U≤T → T<2 →
  Model true (reducedForbidden b) T x.state R → ∃ p∈ps, Prefix R p

def known (b : Bool) (ps : List (List ℕ)) : List Edge → Prop
  | [] => True
  | e::es => Goal b (tails e.q ps) e.child ∧ known b ps es

private theorem known_member {b : Bool} {ps : List (List ℕ)} {es : List Edge}
    (ok : known b ps es) {e : Edge} (hm : e∈es) : Goal b (tails e.q ps) e.child := by
  induction es with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ok.1
    · exact ih ok.2 hm

def marked (b : Bool) (keep : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p::ps,d::ds =>
    (if d=0 then decide (p∈keep ∨ p∈reducedForbidden b)
     else decide (1<d ∧ d<p ∧ p%d=0)) && marked b keep ps ds
  | _,_ => false

private theorem marked_ok (b : Bool) (ks ps ds : List ℕ) {p : ℕ} (pr : p.Prime)
    (free : p∉reducedForbidden b) (h : p∈ps) (ok : marked b ks ps ds=true) : p∈ks := by
  induction ps generalizing ds with
  | nil => simp at h
  | cons a as ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp h with rfl|h
      · by_cases z : d=0
        · simpa [z,free] using front
        · have ⟨lo,hi,rem⟩ : 1<d ∧ d<p ∧ p%d=0 := by simpa [z] using front
          exact ((Nat.prime_def_lt'.mp pr).2 _ lo hi (Nat.dvd_of_mod_eq_zero rem)).elim
      · exact ih ds h back

def childState (s : State) (e : Edge) : State :=
  ⟨e.q,s.stock/e.d*e.q,s.num*2^e.b,s.den/e.d*e.q,s.seen || eligible e.q⟩

def edgeOK (x : Point) (e : Edge) : Bool :=
  decide (e.q+1=2^e.b*e.d ∧ ¬2∣e.d) &&
  decide (e.child.state.previous=(childState x.state e).previous ∧
    e.child.state.stock=(childState x.state e).stock ∧
    e.child.state.num=(childState x.state e).num ∧
    e.child.state.den=(childState x.state e).den ∧
    e.child.state.seen=(childState x.state e).seen) &&
  e.child.stock.all (fun a => decide (a.1=e.q ∨ a.1∈x.stock.map Prod.fst))

private theorem edge_state {x : Point} {e : Edge} (yes : edgeOK x e = true) :
    e.child.state = take x.state e.q := by
  obtain ⟨pair,_⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨form,state⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨form,odd⟩ := of_decide_eq_true form
  obtain ⟨p,v,n,d,t⟩ := of_decide_eq_true state
  rw [Core3139HeightTwoLeaves.take_by_shift _ e.q e.b e.d form odd]
  generalize es : e.child.state = z at p v n d t ⊢
  cases z
  simp only [State.mk.injEq]
  exact ⟨p,v,n,d,t⟩

private theorem edge_primes {x : Point} {e : Edge} (yes : edgeOK x e = true)
    (old : ∀ a∈x.stock,a.1.Prime) (prime : e.q.Prime) : ∀ a∈e.child.stock,a.1.Prime := by
  intro a ha
  have entry := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 a ha
  rcases of_decide_eq_true entry with eq | oldmem
  · exact eq ▸ prime
  · obtain ⟨a',hm,eq⟩ := List.mem_map.mp oldmem
    exact eq ▸ old a' hm

def check (b : Bool) (x : Point) (es : List Edge) (ws : List ℕ) : Bool :=
  decide (stockValue x.stock=x.state.stock ∧ U*x.state.num<L*x.state.den) &&
  marked b (es.map Edge.q) ((tightRows x.stock (massFloor x.state)
    (budget x.stock {x.state with previous := massFloor x.state} L U)
    (fun _ => true)).map Candidate.q) ws &&
  es.all (edgeOK x)

theorem close (b : Bool) (ps : List (List ℕ)) (x : Point) (es : List Edge) (ws : List ℕ)
    (cert : check b x es ws=true) (kids : known b ps es) : Goal b ps x := by
  intro pr T R lo hi M
  obtain ⟨hm,edges⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨num,mark⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨v,deficit⟩ := of_decide_eq_true num
  let z := {x.state with previous := massFloor x.state}
  have N : Model true (reducedForbidden b) T z R := raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,K⟩ := enumerated_child N (by decide : 0<L) (by decide : 0<U)
    deficit lo _ v pr (fun _ => true) (by intros; rfl)
  have hb : budget x.stock z L U=ceiling z L U := by
    simp only [budget,ceiling,copies_eq_factors pr,show stockValue x.stock=z.stock from v]
  rw [←hb] at mem
  have inEs := marked_ok _ _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1
    (List.mem_map.mpr ⟨_,mem,rfl⟩) mark
  obtain ⟨e,he,eq⟩ := List.mem_map.mp inEs
  have ok := List.all_eq_true.mp edges e he
  have child : Model true (reducedForbidden b) T e.child.state (R.erase q) := by
    rw [edge_state ok,eq]
    exact K
  obtain ⟨t,ht,tail⟩ := known_member kids he (edge_primes ok pr (eq ▸ (M.members q hq).1)) lo hi child
  rw [eq] at ht
  obtain ⟨p,hp,ep⟩ := List.mem_filterMap.mp ht
  cases p with
  | nil => contradiction
  | cons r rs =>
    change (if r=q then some rs else none)=some t at ep
    split at ep <;> try contradiction
    rename_i h
    cases h; cases ep
    refine ⟨q::t,hp,hq,?_,tail⟩
    intro u hu
    by_cases he : u=q
    · omega
    · exact (K.members u (Finset.mem_erase.mpr ⟨he,hu⟩)).2.2.2.2.2.le

theorem terminal (b : Bool) (ps : List (List ℕ)) (x : Point)
    (un : x.state.seen=false ∧ ¬3∣x.state.stock) : Goal b ps x := by
  intro _ _ _ _ _ M
  exact (terminal_exhaustion M un.1 un.2).elim

theorem kept (b : Bool) (ps : List (List ℕ)) (x : Point) (ok : []∈ps) : Goal b ps x := by
  intro _ _ _ _ _ _
  exact ⟨[],ok,True.intro⟩
end Core3139HighClosure.Next.Table
#print axioms Core3139HighClosure.Next.Table.close
