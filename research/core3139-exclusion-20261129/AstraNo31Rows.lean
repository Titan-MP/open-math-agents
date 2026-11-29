import AstraNo31Node0
import AstraNo31Node1
import AstraNo31Node2

namespace Core3139AstraNo31
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139SmallRows Core3139Candidates
open Core3139ExponentCover (excludes)

private theorem state_eq {s t : State} (a : s.previous = t.previous)
    (b : s.stock = t.stock) (c : s.num = t.num) (d : s.den=t.den) (e : s.seen=t.seen) : s=t := by
  cases s
  cases t
  simp_all

private theorem step43_eq : take after17 43 = step43 := by apply state_eq <;> decide +kernel
private theorem step47_eq : take after17 47 = step47 := by apply state_eq <;> decide +kernel

/-- The two least residual primes after the mandatory block is removed. -/
inductive Pair where
  | p43_47 | p43_67 | p43_103 | p47_67 | p47_103
  deriving DecidableEq

def Pair.first : Pair → ℕ
  | .p43_47 | .p43_67 | .p43_103 => 43
  | .p47_67 | .p47_103 => 47

def Pair.second : Pair → ℕ
  | .p43_47 => 47
  | .p43_67 | .p47_67 => 67
  | .p43_103 | .p47_103 => 103

def Pair.state (i : Pair) := take (take after17 i.first) i.second

def residual (P : Finset ℕ) := (((P.erase 7).erase 11).erase 13).erase 17

/-- The two least residual primes must form one of the five listed pairs.
The remaining model has its floor at the second prime. -/
theorem five_models {P : Finset ℕ} {T : ℚ}
    (lo : ((numerator 80 : ℕ):ℚ)/(2^80:ℕ) ≤ T) (hi : T<2)
    (M : Model false no31 T baseState P) :
    ∃ i : Pair, i.first∈residual P ∧ i.second∈(residual P).erase i.first ∧
      Model false blocked T i.state (((residual P).erase i.first).erase i.second) := by
  have conditioned := model_after_four lo hi M
  obtain ⟨q,hq,mq,child⟩ := branches_sound lo hi (by decide +kernel) (by decide +kernel)
    (by decide +kernel) first_checked conditioned
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · rw [step43_eq] at child
    obtain ⟨p,hp,mp,rest⟩ := branches_sound lo hi (by decide +kernel) (by decide +kernel)
      (by decide +kernel) second43_checked child
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rw [←step43_eq] at rest
    rcases hp with rfl|rfl|rfl
    · exact ⟨.p43_47,mq,mp,rest⟩
    · exact ⟨.p43_67,mq,mp,rest⟩
    · exact ⟨.p43_103,mq,mp,rest⟩
  · rw [step47_eq] at child
    obtain ⟨p,hp,mp,rest⟩ := branches_sound lo hi (by decide +kernel) (by decide +kernel)
      (by decide +kernel) second47_checked child
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rw [←step47_eq] at rest
    rcases hp with rfl|rfl
    · exact ⟨.p47_67,mq,mp,rest⟩
    · exact ⟨.p47_103,mq,mp,rest⟩

/-- Five disjoint increasing-prefix cases suffice to discharge the exact
`RemainingRows.without31` function type. -/
theorem without31_of_five (done : ∀ i : Pair, excludes false blocked 80 i.state) :
    excludes false (insert 31 spent) 80 baseState := by
  intro T R lo hi M
  obtain ⟨i,_,_,model⟩ := five_models lo hi M
  exact done i lo hi model

end Core3139AstraNo31
