import HighClosureLoss

namespace Core3139HighClosure
open Core3139Prefix Core3139Search Core3139Candidates Core3139Branch Core3139Gap
open Core3139Packing Core3139HighFactors Core3139Suffix Core3139SmallRows
open Core3139PackingRow

def supply (b : Bool) : Stock := [(3,1),(11,1),(13,1),(if b then 61 else 31,1),(139,2),(17,1)]
def cutoff (b : Bool) : ℕ := if b then 4861 else 127
def far (b : Bool) : ℕ := if b then 240000 else 30000
def low (b : Bool) : ℕ := if b then 1574 else 58
def options (b : Bool) : List ℕ :=
  if b then [1663,1951,2287,2683,3613,4447,4861] else [67,103,127]

private theorem supply_correct (b : Bool) :
    stockValue (supply b) = (post17 b).stock ∧ ∀ e∈supply b,e.1.Prime := by
  cases b <;> decide +kernel

private theorem high_enough (b : Bool) {T : ℚ} {R : Finset ℕ}
    (hi : T<2) (M : Model true (block17 b) T (post17 b) R) {q : ℕ} (hq : q∈R) :
    low b < q := by
  have eq : massFloor (post17 b) = low b := by cases b <;> decide +kernel
  have hb := ((raised_model M hi).members q hq).2.2.2.2.2
  simpa only [eq] using hb

def accept (b : Bool) (q : ℕ) := allowed (block17 b) q && decide (q%3=1)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
private theorem short_list (b : Bool) :
    (tightRows (supply b) (low b) (cutoff b) (accept b)).all
      (fun c => decide (c.q∈options b)) = true := by
  cases b <;> decide +kernel

def test (b : Bool) : Prop :=
    reservedCharge (supply b) (post17 b) (block17 b) (cutoff b) (far b) 3 (2^40) 4 *
      (numerator 170*(post17 b).den) <
      (numerator 170*(post17 b).den-2^170*(post17 b).num)*2^40

instance (b : Bool) : Decidable (test b) := inferInstanceAs (Decidable (_<_))

theorem forced_of_test (b : Bool) (check : test b) {T : ℚ} {R : Finset ℕ}
    (lo : ((numerator 170:ℕ):ℚ)/(2^170:ℕ)≤T) (hi : T<2)
    (M : Model true (reducedForbidden b) T (reducedState b) R) (h17 : 17∈R) :
    ∃ q∈options b, q∈R.erase 17 ∧ ∀ r∈R.erase 17,q≤r := by
  have N := condition17 b M h17
  have sc := supply_correct b
  have small : ∃ q∈R.erase 17, q≤cutoff b := by
    by_contra! big
    have bound := reserved_loss b N (supply b) sc.1 sc.2 (cutoff b) (far b) 3 (2^40) 4
      (by decide) big (fun sub near root => terminal_packing b M h17 sub (fun q h =>
      (near q h).trans_lt (by cases b <;> decide : far b<471041)) root)
    have defic : 2^170*(post17 b).num < numerator 170*(post17 b).den := by cases b <;> decide +kernel
    have ne := required_loss N (by decide : 0<numerator 170) (by decide) defic lo
    have op := (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos (by decide : 0<numerator 170) N.den_pos)
      (by norm_num)).mp (ne.trans bound)
    exact (not_le_of_gt check) (by exact_mod_cast op)
  obtain ⟨x,hx,xb⟩ := small
  have nonempty : (R.erase 17).Nonempty := ⟨x,hx⟩
  let q := (R.erase 17).min' nonempty
  have hm : q∈R.erase 17 := Finset.min'_mem _ nonempty
  have minl : ∀ r∈R.erase 17,q≤r := fun r hr => Finset.min'_le _ r hr
  have qb := (minl x hx).trans xb
  obtain ⟨t,_,_,large,_,unique⟩ := terminal_unique b M h17
  have hf : cutoff b<471041 := by cases b <;> decide
  have qt : q≠t := by omega
  have adm : accept b q=true := by
    simp [accept,allowed,(N.members q hm).2.2.2.2.1,prime_passesScreen (N.members q hm).1,unique q hm qt]
  have hp := fun p h => And.intro (N.members p h).1 (N.members p h).2.1
  obtain ⟨a,mem,_⟩ := tightRows_root_cover (accept b) sc.2 (sc.1.symm ▸ N.capacity) hp hm
    (first_root hp hm minl) (high_enough b hi N hm) qb adm
  exact ⟨q,of_decide_eq_true ((List.all_eq_true.mp (short_list b)) _ mem),hm,minl⟩

end Core3139HighClosure
#print axioms Core3139HighClosure.forced_of_test
