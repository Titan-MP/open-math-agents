import No31Astra3BClosed4B000
namespace Core3139LeafNo31.Astra3B.Closed4
open Core3139Prefix Core3139AstraNo31
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
private theorem state_eq {s t : State} (a : s.previous=t.previous)
    (b : s.stock=t.stock) (c : s.num=t.num) (d : s.den=t.den) (e : s.seen=t.seen) : s=t := by
  cases s
  cases t
  simp_all

theorem empty : Empty rule (take (take state43103127 271) 541) := by
  have e : (take (take state43103127 271) 541) = p5.state := by apply state_eq <;> decide +kernel
  rw [e]
  exact @h5 (by decide +kernel)

#print axioms empty
end Core3139LeafNo31.Astra3B.Closed4
