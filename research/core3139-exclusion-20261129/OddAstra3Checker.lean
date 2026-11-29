import OddNextWitnessPrime

/-! A checkable table of local exclusions. A child inherits prime factors from
its parent stock, together with the prime selected by the residual model. -/
namespace Core3139OddNext.Table
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139Candidates Core3139Gap Core3139Branch Core3139Search Core3139PackingRow

open Core3139LeafOdd
open Core3139OddNext

structure Point where
  state : State
  stock : Stock

structure Edge where
  q : ℕ
  b : ℕ
  d : ℕ
  child : Point

abbrev Valid (x : Point) := (∀ e ∈ x.stock, e.1.Prime) → Core3139OddNext.Empty x.state

def known : List Edge → Prop
  | [] => True
  | e::es => Valid e.child ∧ known es

private theorem known_member {es : List Edge} (ok : known es) {e : Edge}
    (hm : e∈es) : Valid e.child := by
  induction es with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ok.1
    · exact ih ok.2 hm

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
  rw [take_form _ e.q e.b e.d form odd]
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

def check (x : Point) (es : List Edge) (ws : List ℕ) : Bool :=
  decide (stockValue x.stock=x.state.stock) &&
  decide ((2^row.precision)*x.state.num < (numerator row.precision)*x.state.den) &&
  witnessCover (es.map Edge.q) ((tightRows x.stock (massFloor x.state)
    (budget x.stock {x.state with previous := massFloor x.state}
      (numerator row.precision) (2^row.precision)) (fun _ => true)).map Candidate.q) ws &&
  es.all (edgeOK x)

theorem close (x : Point) (es : List Edge) (ws : List ℕ)
    (yes : check x es ws=true) (children : known es) : Valid x := by
  intro primes
  obtain ⟨cert,edges⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨nums,mark⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨val,deficit⟩ := Bool.and_eq_true_iff.mp nums
  apply witness_split_prime _ x.stock (es.map Edge.q) ws (of_decide_eq_true val) primes
    (of_decide_eq_true deficit) mark
  intro q h prime T R lo hi M
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp edges e he
  rw [← edge_state ok] at M
  exact known_member children he (edge_primes ok primes prime) lo hi M

#print axioms close
end Core3139OddNext.Table
