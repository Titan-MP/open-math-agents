import Lean

/-!
# Four-point lines in a parabolic strip

For points with 0 ≤ y−x² ≤ D, four marked points on a nonvertical line force
a horizontal gap at most r whenever D ≤ 2r². Distinct lines use distinct
pairs. If horizontal coordinates are integers and every vertical column contains
at most four marks, the number of four-point lines is at most 4n(k+1) for
every integer k ≥ 0 with D ≤ 2k². The ordinate and line parameters need not
be integers. The point and carrier lists use Cartesian coordinates.
-/

namespace ParabolicStrip
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- For a line crossing a parabolic strip, a middle abscissa controls the
product of the horizontal distances to the two endpoints. -/
theorem stripSecantProduct (a x d m b D : R) (ax : a < x) (xd : x < d)
    (loA : 0 ≤ m*a+b-a*a) (loD : 0 ≤ m*d+b-d*d)
    (hiX : m*x+b-x*x ≤ D) : (x-a)*(d-x) ≤ D := by
  have pos : 0 < d-a := by grind
  have p := OrderedRing.mul_nonneg (show 0 ≤ d-x by grind) loA
  have q := OrderedRing.mul_nonneg (show 0 ≤ x-a by grind) loD
  have id : (d-a)*((m*x+b-x*x)-(x-a)*(d-x)) =
      (d-x)*(m*a+b-a*a)+(x-a)*(m*d+b-d*d) := by grind
  apply Classical.byContradiction
  intro h
  have bad : (m*x+b-x*x)-(x-a)*(d-x) < 0 := by grind
  have hn := OrderedRing.mul_lt_mul_of_pos_left bad pos
  grind

/-- On a four-point secant, one of its consecutive gaps is short. -/
theorem fourSecantGap (a x y d m b D r : R) (ax : a < x) (xy : x < y)
    (yd : y < d) (loA : 0 ≤ m*a+b-a*a) (loD : 0 ≤ m*d+b-d*d)
    (hiX : m*x+b-x*x ≤ D) (rnonneg : 0 ≤ r) (width : D ≤ 2*r*r) :
    x-a ≤ r ∨ y-x ≤ r ∨ d-y ≤ r := by
  have P := stripSecantProduct a x d m b D ax (by grind) loA loD hiX
  apply Classical.byContradiction
  intro h
  have h₁ : r < x-a := by grind
  have h₂ : r+r < d-x := by grind
  have h₃ := OrderedRing.mul_lt_mul_of_pos_left h₂ (show 0 < x-a by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right
    (show r ≤ x-a by grind) (show 0 ≤ r+r by grind)
  grind


/-- Cartesian lines as either a vertical line or a graph. -/
inductive Carrier (A : Type) where
  | vertical (c : A)
  | graph (m b : A)

def On (l : Carrier R) (p : R × R) : Prop :=
  match l with
  | .vertical c => p.1 = c
  | .graph m b => p.2 = m*p.1+b

private theorem uniqueCarrier {p q : R × R} (hne : p ≠ q) (hpq : p.1 ≤ q.1)
    {l k : Carrier R} (lp : On l p) (lq : On l q) (kp : On k p) (kq : On k q) : l = k := by
  cases l with
  | vertical c =>
    cases k with
    | vertical d => simp [On] at *; grind
    | graph n e => simp [On] at *; grind
  | graph m b =>
    cases k with
    | vertical d => simp [On] at *; grind
    | graph n e =>
      simp only [On] at lp lq kp kq
      have hd : 0 < q.1-p.1 := by grind
      have he : m*(q.1-p.1)=n*(q.1-p.1) := by grind
      have hmn : m=n := by
        by_cases h : m<n
        · have hh := OrderedRing.mul_lt_mul_of_pos_right h hd
          grind
        · by_cases h' : n<m
          · have hh := OrderedRing.mul_lt_mul_of_pos_right h' hd
            grind
          · grind
      grind

private theorem packingBound {A B : Type} (rel : A → B → Prop) (ls : List A) (ps : List B)
    (hn : ls.Nodup) (cover : ∀ l ∈ ls, ∃ p ∈ ps, rel l p)
    (unique : ∀ l ∈ ls, ∀ k ∈ ls, ∀ p, rel l p → rel k p → l=k) : ls.length ≤ ps.length := by
  classical
  induction ls generalizing ps with
  | nil => simp
  | cons l ls ih =>
    have nd := List.nodup_cons.mp hn
    obtain ⟨p, hp, hrel⟩ := cover l (by simp)
    have htail : ∀ k ∈ ls, ∃ q ∈ ps.erase p, rel k q := by
      intro k hk
      obtain ⟨q,hq,hkq⟩ := cover k (by simp [hk])
      have hne : q ≠ p := by
        intro h
        subst q
        have kl := unique k (by simp [hk]) l (by simp) p hkq hrel
        exact nd.1 (kl ▸ hk)
      exact ⟨q,(List.mem_erase_of_ne hne).mpr hq,hkq⟩
    have len := ih (ps.erase p) nd.2 htail
      (fun k hk j hj => unique k (by simp [hk]) j (by simp [hj]))
    have hp' := List.length_pos_of_mem hp
    rw [List.length_erase_of_mem hp] at len
    simp only [List.length_cons]
    omega

/-- The local strip theorem only needs a list of possible partners for each mark.
The pairs that have to be listed are oriented by increasing horizontal coordinate. -/
private theorem pairListBound {A : Type} (ps : List A) (neigh : A → List A) (B : Nat)
    (bound : ∀ p ∈ ps, (neigh p).length ≤ B) :
    (ps.flatMap (fun p => (neigh p).map (fun q => (p,q)))).length ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := ih (fun q hq => bound q (by simp [hq]))
    have hp := bound p (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    omega


/-- A vertical line needs only two distinct marks for our count. A nonvertical
one supplies four marks in increasing horizontal order. -/
def Witness (ps : List (R × R)) (l : Carrier R) : Prop :=
  match l with
  | .vertical c => ∃ y z, y ≠ z ∧ (c,y) ∈ ps ∧ (c,z) ∈ ps
  | .graph m b => ∃ a x y d : R, a < x ∧ x < y ∧ y < d ∧
      (a,m*a+b) ∈ ps ∧ (x,m*x+b) ∈ ps ∧ (y,m*y+b) ∈ ps ∧ (d,m*d+b) ∈ ps

/-- Four arbitrary distinct marked points on a carrier give a witness.
Sorting is internal, including when several points lie in one vertical column. -/
theorem witnessOfFour (ps : List (R × R)) (l : Carrier R) (marks : List (R × R))
    (four : 4 ≤ marks.length) (nd : marks.Nodup)
    (onLine : ∀ p ∈ marks, p ∈ ps ∧ On l p) : Witness ps l := by
  classical
  let cmp := fun (p q : R × R) => decide (p.1 ≤ q.1)
  let sorted := marks.mergeSort cmp
  have perm := List.mergeSort_perm marks cmp
  have psort : sorted.Pairwise (fun p q => p.1 ≤ q.1) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c => by simp [cmp]; grind) (fun a b => by simp [cmp]; grind) marks
    exact h.imp (fun h => by simpa [cmp] using h)
  have hn : sorted.Nodup := perm.symm.nodup nd
  have hlen : 4 ≤ sorted.length := by simpa [sorted] using four
  have marked : ∀ p ∈ sorted, p ∈ ps ∧ On l p := fun p hp =>
    onLine p (perm.mem_iff.mp hp)
  match sorted with
  | [] | [_] | [_,_] | [_,_,_] => simp at hlen
  | p::q::u::v::rest =>
    have mp := marked p (by simp)
    have mq := marked q (by simp)
    have mu := marked u (by simp)
    have mv := marked v (by simp)
    simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at hn
    simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at psort
    cases l with
    | vertical t =>
      simp only [On] at mp mq mu mv
      exact ⟨p.2,q.2,by grind,by grind,by grind⟩
    | graph m b =>
      simp only [On] at mp mq mu mv
      exact ⟨p.1,q.1,u.1,v.1,by grind,by grind,by grind,
        by grind,by grind,by grind,by grind⟩

private theorem closePair (ps : List (R × R)) (l : Carrier R) (D r : R)
    (hr : 0 ≤ r) (width : D ≤ 2*r*r)
    (strip : ∀ p ∈ ps, 0 ≤ p.2-p.1*p.1 ∧ p.2-p.1*p.1 ≤ D)
    (hw : Witness ps l) :
    ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ p.1 ≤ q.1 ∧ q.1 ≤ p.1+r ∧ On l p ∧ On l q := by
  cases l with
  | vertical c =>
    obtain ⟨y,z,hn,hy,hz⟩ := hw
    refine ⟨(c,y),hy,(c,z),hz,?_,?_,?_,rfl,rfl⟩ <;> grind
  | graph m b =>
    obtain ⟨a,x,y,d,ax,xy,yd,ma,mx,my,md⟩ := hw
    have short := fourSecantGap a x y d m b D r ax xy yd
      (strip _ ma).1 (strip _ md).1 (strip _ mx).2 hr width
    rcases short with h | h | h
    · refine ⟨(a,m*a+b),ma,(x,m*x+b),mx,?_,?_,?_,rfl,rfl⟩ <;> grind
    · refine ⟨(x,m*x+b),mx,(y,m*y+b),my,?_,?_,?_,rfl,rfl⟩ <;> grind
    · refine ⟨(y,m*y+b),my,(d,m*d+b),md,?_,?_,?_,rfl,rfl⟩ <;> grind

/-- If each marked point has at most B candidate partners to its right at
horizontal distance at most r (including partners in the same column),
a parabolic strip of width at most 2r² supports at most nB rich lines. -/
theorem lineCount (ps : List (R × R)) (ls : List (Carrier R)) (D r : R) (B : Nat)
    (neigh : R × R → List (R × R)) (nd : ls.Nodup)
    (hr : 0 ≤ r) (width : D ≤ 2*r*r)
    (strip : ∀ p ∈ ps, 0 ≤ p.2-p.1*p.1 ∧ p.2-p.1*p.1 ≤ D)
    (rich : ∀ l ∈ ls, Witness ps l)
    (covers : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → p.1 ≤ q.1 → q.1 ≤ p.1+r → q ∈ neigh p)
    (capacity : ∀ p ∈ ps, (neigh p).length ≤ B) : ls.length ≤ ps.length*B := by
  let pairs := ps.flatMap (fun p => (neigh p).map (fun q => (p,q)))
  let rel := fun (l : Carrier R) (s : (R × R) × (R × R)) =>
    s.1 ≠ s.2 ∧ s.1.1 ≤ s.2.1 ∧ On l s.1 ∧ On l s.2
  apply Nat.le_trans (packingBound rel ls pairs nd ?_ ?_)
  · exact pairListBound ps neigh B capacity
  · intro l hl
    obtain ⟨p,hp,q,hq,hn,ho,hg,pl,ql⟩ := closePair ps l D r hr width strip (rich l hl)
    refine ⟨(p,q),List.mem_flatMap.mpr ⟨p,hp,?_⟩,hn,ho,pl,ql⟩
    exact List.mem_map.mpr ⟨q,covers p hp q hq hn ho hg,rfl⟩
  · intro l _ k _ s h j
    exact uniqueCarrier h.1 h.2.1 h.2.2.1 h.2.2.2 j.2.2.1 j.2.2.2


private theorem flatLengthBound {A T : Type} (xs : List A) (f : A → List T) (C : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ C) : (xs.flatMap f).length ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => bound y (by simp [hy]))
    have head := bound x (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

attribute [local instance] Ring.intCast

/-- Integer abscissas suffice. Ordinates, slopes, intercepts and strip widths
remain in any linearly ordered commutative ring. A cap of C marks per
column gives at most n*(k+1)*C lines whenever D ≤ 2k². -/
theorem latticeLineCount (ps : List (R × R)) (ls : List (Carrier R)) (D : R) (k C : Nat)
    (idx : R × R → Int) (columns : Int → List (R × R)) (nd : ls.Nodup)
    (grid : ∀ p ∈ ps, p.1 = ((idx p : Int) : R))
    (recorded : ∀ p ∈ ps, p ∈ columns (idx p))
    (cap : ∀ t, (columns t).length ≤ C)
    (width : D ≤ 2*((k : Int) : R)*((k : Int) : R))
    (strip : ∀ p ∈ ps, 0 ≤ p.2-p.1*p.1 ∧ p.2-p.1*p.1 ≤ D)
    (rich : ∀ l ∈ ls, Witness ps l) : ls.length ≤ ps.length*((k+1)*C) := by
  let neigh := fun p => (List.range (k+1)).flatMap (fun (j : Nat) => columns (idx p + (j : Int)))
  apply lineCount ps ls D ((k : Int) : R) ((k+1)*C) neigh nd
    (OrderedRing.nonneg_intCast_of_nonneg _ (by omega)) width strip rich
  · intro p hp q hq _ hl hu
    rw [grid p hp,grid q hq] at hl
    rw [grid p hp,grid q hq,← Ring.intCast_add] at hu
    have low := OrderedRing.le_of_intCast_le_intCast _ _ hl
    have high := OrderedRing.le_of_intCast_le_intCast _ _ hu
    let j := (idx q-idx p).toNat
    have hj : j < k+1 := by dsimp [j]; omega
    have he : idx p + (j : Int) = idx q := by dsimp [j]; omega
    have hmem := recorded q hq
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he ▸ hmem⟩
  · intro p _
    simpa [neigh] using flatLengthBound (List.range (k+1))
      (fun (j : Nat) => columns (idx p + (j : Int))) C (fun j _ => cap _)

/-- In particular, the no-five hypothesis supplies C=4 on each vertical
column. Each line may be witnessed by any list of at least four distinct
incident points, without specifying their order or the form of the line. -/
theorem fourLineLatticeBound (ps : List (R × R)) (ls : List (Carrier R)) (D : R) (k : Nat)
    (idx : R × R → Int) (columns : Int → List (R × R)) (nd : ls.Nodup)
    (grid : ∀ p ∈ ps, p.1 = ((idx p : Int) : R))
    (recorded : ∀ p ∈ ps, p ∈ columns (idx p))
    (fourPerColumn : ∀ t, (columns t).length ≤ 4)
    (width : D ≤ 2*((k : Int) : R)*((k : Int) : R))
    (strip : ∀ p ∈ ps, 0 ≤ p.2-p.1*p.1 ∧ p.2-p.1*p.1 ≤ D)
    (fourPerLine : ∀ l ∈ ls, ∃ marks : List (R × R), 4 ≤ marks.length ∧ marks.Nodup ∧
      ∀ p ∈ marks, p ∈ ps ∧ On l p) : ls.length ≤ ps.length*((k+1)*4) := by
  apply latticeLineCount ps ls D k 4 idx columns nd grid recorded fourPerColumn width strip
  intro l hl
  obtain ⟨marks, count, distinct, incident⟩ := fourPerLine l hl
  exact witnessOfFour ps l marks count distinct incident

/-- Equality example: the line through the lower parabola at a and a+3
meets the upper translate at a+1 and a+2, for strip width 2. -/
theorem sharpTranslate (a : R) :
    let gap := fun x : R => (2*a+3)*x-a*(a+3)-x*x
    gap a = 0 ∧ gap (a+1) = 2 ∧ gap (a+2) = 2 ∧ gap (a+3) = 0 := by
  dsimp
  grind

end ParabolicStrip
