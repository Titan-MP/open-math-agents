import No31Astra4367127Next
import No31Astra4367127Seed

namespace Core3139LeafNo31
open Core3139Rows Core3139Prefix Core3139SeedRows Core3139ExponentCover Core3139AstraNo31

/-- No genuine no-31 balance admits the ordered support prefix 43, 67,
127 after the mandatory four primes have been removed. -/
theorem impossible_43_67_127 {a : ℕ} {P : Finset ℕ} (large : 81≤a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_67 127 ⊆ P)
    (M : Model false blocked (target a) (take Pair.p43_67.state 127) ((tail P .p43_67).erase 127)) : False := by
  have h11 : 11∈P := sub (by decide)
  have h17 : 17∈P := sub (by decide)
  have h67 : 67∈P := sub (by decide)
  obtain ⟨q,hq,mem⟩ := next_43_67_127 large hp E h11 h17 h67 M
  have incl : q∈P := by
    simp only [tail,Core3139AstraNo31.residual,Finset.mem_erase] at mem
    tauto
  exact no_401_or_761_of_67 (by omega) hp E h11 h17 h67 incl
    (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hq)

#print axioms impossible_43_67_127
end Core3139LeafNo31
