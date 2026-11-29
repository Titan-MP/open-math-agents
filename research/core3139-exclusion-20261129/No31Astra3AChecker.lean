import No31NextThree
import LeafH2Step

/-! A checkable table of local exclusions. A child inherits prime factors from
its parent stock, together with the prime selected by the residual model. -/
namespace Core3139LeafNo31.Third103
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139Candidates Core3139Gap Core3139Branch Core3139Search Core3139PackingRow

open Core3139AstraNo31

abbrev Empty (s : State) : Prop :=
  ∀ {T : ℚ} {R : Finset ℕ}, ((numerator 80 : ℕ) : ℚ)/(2^80:ℕ)≤T → T<2 →
    Model false blocked T s R → (∀ q∈R, q%12≠11) → False

def marked (keep : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p::ps, d::ds =>
    (if d=0 then decide (p ∈ keep ∨ p ∈ blocked ∨ p%12=11) else decide (1<d ∧ d<p ∧ p%d=0)) &&
      marked keep ps ds
  | _, _ => false

private theorem marked_ok (keep ps ds : List ℕ) {p : ℕ} (pr : p.Prime) (free : p ∉ blocked) (good : p%12≠11)
    (mem : p∈ps) (cert : marked keep ps ds = true) : p∈keep := by
  induction ps generalizing ds with
  | nil => simp at mem
  | cons q ps ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
      rcases List.mem_cons.mp mem with rfl | hm
      · by_cases z : d=0
        · simpa [z,free,good] using head
        · have ⟨hd,hp,rem⟩ : 1<d ∧ d<p ∧ p%d=0 := by simpa [z] using head
          exact ((Nat.prime_def_lt'.mp pr).2 _ hd hp (Nat.dvd_of_mod_eq_zero rem)).elim
      · exact ih ds hm tail

private theorem splitPrime (s : State) (stk : Stock) (qs ds : List ℕ)
    (v : stockValue stk = s.stock) (pr : ∀ e∈stk,e.1.Prime)
    (deficit : (2^80)*s.num < (numerator 80)*s.den)
    (cert : marked qs ((tightRows stk (massFloor s)
      (budget stk {s with previous := massFloor s} (numerator 80) (2^80))
      (fun _ => true)).map Candidate.q) ds = true)
    (next : ∀ q∈qs, q.Prime → Empty (take s q)) : Empty s := by
  intro T R lo hi M good
  let s' := {s with previous := massFloor s}
  have M' : Model false blocked T s' R := raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M' (by decide : 0 < numerator 80)
    (Nat.two_pow_pos _) deficit lo stk v pr (fun _ => true) (by intros; rfl)
  have eqB : budget stk s' (numerator 80) (2^80) =
      ceiling s' (numerator 80) (2^80) := by
    simp only [budget,ceiling,copies_eq_factors pr,show stockValue stk=s'.stock from v]
  rw [←eqB] at mem
  exact next q (marked_ok _ _ _ (M.members q hq).1 (M.members q hq).2.2.2.2.1 (good q hq)
    (List.mem_map.mpr ⟨_,mem,rfl⟩) cert) (M.members q hq).1 lo hi model (fun r hr => good r (Finset.mem_of_mem_erase hr))

structure Point where
  state : State
  stock : Stock

structure Edge where
  q : ℕ
  b : ℕ
  d : ℕ
  child : Point

abbrev Valid (x : Point) := (∀ e ∈ x.stock, e.1.Prime) → Empty x.state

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

def check (x : Point) (es : List Edge) (ws : List ℕ) : Bool :=
  decide (stockValue x.stock=x.state.stock) &&
  decide ((2^80)*x.state.num < (numerator 80)*x.state.den) &&
  marked (es.map Edge.q) ((tightRows x.stock (massFloor x.state)
    (budget x.stock {x.state with previous := massFloor x.state}
      (numerator 80) (2^80)) (fun _ => true)).map Candidate.q) ws &&
  es.all (edgeOK x)

theorem close (x : Point) (es : List Edge) (ws : List ℕ)
    (yes : check x es ws=true) (children : known es) : Valid x := by
  intro primes
  obtain ⟨cert,edges⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨nums,mark⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨val,deficit⟩ := Bool.and_eq_true_iff.mp nums
  apply splitPrime _ x.stock (es.map Edge.q) ws (of_decide_eq_true val) primes
    (of_decide_eq_true deficit) mark
  intro q h prime T R lo hi M good
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  have ok := List.all_eq_true.mp edges e he
  rw [← edge_state ok] at M
  exact known_member children he (edge_primes ok primes prime) lo hi M good

#print axioms close
end Core3139LeafNo31.Third103
