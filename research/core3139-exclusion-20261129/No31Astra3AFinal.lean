import No31Astra3AB2002
namespace Core3139LeafNo31.Third103
open Core3139Prefix Core3139AstraNo31 Core3139SmallRows Core3139Rows Core3139ExponentCover Core3139SeedRows
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem stateFields {x y : State} (hp : x.previous=y.previous) (hs : x.stock=y.stock)
    (hn : x.num=y.num) (hd : x.den=y.den) (ht : x.seen=y.seen) : x=y := by
  cases x; cases y; simp_all

theorem impossible_43_67_103 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Core3139Rows.Balance a P) (sub : knownBlock .p43_67 103 ⊆ P)
    (M : Model false blocked (target a) state_43_67_103 ((tail P .p43_67).erase 103)) : False := by
  have eq : state_43_67_103 = p2001.state := by apply stateFields <;> decide +kernel
  rw [eq] at M
  obtain ⟨lo,hi⟩ := target_in_interval (p:=80) large
  have primes : ∀ e∈p2001.stock,e.1.Prime := by
    intro e h
    change e∈([(3,1),(139,2),(43,1),(67,1),(103,1)] : List (ℕ×ℕ)) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num1
  apply h2001 primes lo hi M
  intro q hq res
  have incl : q∈P := by
    simp only [tail,Core3139AstraNo31.residual,Finset.mem_erase] at hq
    tauto
  have e := no_donor_class_of_67 (by omega) hp E (sub (by decide)) (sub (by decide))
    (sub (by decide)) q incl res
  have prev := (M.members q hq).2.2.2.2.2
  change 103<q at prev
  omega

#print axioms impossible_43_67_103
end Core3139LeafNo31.Third103
