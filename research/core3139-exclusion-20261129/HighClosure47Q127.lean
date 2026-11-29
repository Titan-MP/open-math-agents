import HighClosureTerminal
namespace Core3139HighClosure.Q127
open Core3139Prefix Core3139Search Core3139HighFactors Core3139SmallRows Core3139Candidates
def st : Stock := [(3,2),(11,1),(13,1),(61,1),(139,2),(47,1),(127,1)]
def point : State := ⟨127,9053980635843,17592186044416,9053980635843,false⟩
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
theorem reject : check true (reducedForbidden true) (numerator 170) (2^170)
    (fun _ _ => false) (fun _ _ _ => false) 7 st point = true := by decide +kernel
end Core3139HighClosure.Q127
#print axioms Core3139HighClosure.Q127.reject
