import HighAstra3T43B005
namespace Core3139HighClosure.Next.T43
open Core3139Prefix Core3139Candidates Core3139LowFrontier Table
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false
def p600 : Point := ⟨⟨277,70594364931,137438953472,70594364931,false⟩,[(3,1),(61,1),(139,1),(43,1),(233,1),(277,1)]⟩
theorem h600 : Goal true [] p600 := Table.close _ _ _ [⟨383,7,3,p598⟩,⟨487,3,61,p599⟩] [7,7,3,7,3,0,0,5,5] (by decide +kernel) ⟨h598,h599,trivial⟩

def p601 : Point := ⟨⟨383,4522541763937,8796093022208,4522541763937,false⟩,[(61,1),(139,2),(43,1),(233,1),(383,1)]⟩
theorem h601 : Goal true [] p601 := Table.terminal _ _ _ (by decide +kernel)

def p602 : Point := ⟨⟨487,282816141639,549755813888,282816141639,false⟩,[(3,1),(139,2),(43,1),(233,1),(487,1)]⟩
theorem h602 : Goal true [] p602 := Table.close _ _ _ [] [7,3,5] (by decide +kernel) trivial

def p603 : Point := ⟨⟨233,35424609117,68719476736,35424609117,false⟩,[(3,1),(61,1),(139,2),(43,1),(233,1)]⟩
theorem h603 : Goal true [] p603 := Table.close _ _ _ [⟨257,1,129,p597⟩,⟨277,1,139,p600⟩,⟨383,7,3,p601⟩,⟨487,3,61,p602⟩] [3,7,3,7,0,3,0,0,0,5,5] (by decide +kernel) ⟨h597,h600,h601,h602,trivial⟩

def p604 : Point := ⟨⟨383,71897980292003,140737488355328,71897980292003,false⟩,[(61,1),(139,1),(257,1),(277,1),(311,1),(383,1)]⟩
theorem h604 : Goal true [] p604 := Table.terminal _ _ _ (by decide +kernel)

def p605 : Point := ⟨⟨487,4496124179541,8796093022208,4496124179541,false⟩,[(3,1),(139,1),(257,1),(277,1),(311,1),(487,1)]⟩
theorem h605 : Goal true [] p605 := Table.close _ _ _ [] [7,3,7,3,3] (by decide +kernel) trivial

def p606 : Point := ⟨⟨311,563169558423,1099511627776,563169558423,false⟩,[(3,1),(61,1),(139,1),(257,1),(277,1),(311,1)]⟩
theorem h606 : Goal true [] p606 := Table.close _ _ _ [⟨383,7,3,p604⟩,⟨487,3,61,p605⟩] [7,3,7,3,3,0,0,5] (by decide +kernel) ⟨h604,h605,trivial⟩

def p607 : Point := ⟨⟨487,71981357845449,140737488355328,71981357845449,false⟩,[(3,1),(139,1),(13,1),(257,1),(277,1),(383,1),(487,1)]⟩
theorem h607 : Goal true [] p607 := Table.close _ _ _ [] [7,3,7,3,3,13,7] (by decide +kernel) trivial

def p608 : Point := ⟨⟨383,9016145438547,17592186044416,9016145438547,false⟩,[(3,1),(61,1),(139,1),(13,1),(257,1),(277,1),(383,1)]⟩
theorem h608 : Goal true [] p608 := Table.close _ _ _ [⟨487,3,61,p607⟩] [7,7,3,5,3,0,7,17] (by decide +kernel) ⟨h607,trivial⟩

def p609 : Point := ⟨⟨467,281886584977,549755813888,281886584977,false⟩,[(61,1),(139,1),(257,1),(277,1),(467,1)]⟩
theorem h609 : Goal true [] p609 := Table.terminal _ _ _ (by decide +kernel)

def p610 : Point := ⟨⟨487,563822646309,1099511627776,563822646309,false⟩,[(3,2),(139,1),(13,1),(257,1),(277,1),(487,1)]⟩
theorem h610 : Goal true [] p610 := Table.close _ _ _ [] [7,7,3,3,7,5] (by decide +kernel) trivial

def p611 : Point := ⟨⟨277,70622549127,137438953472,70622549127,false⟩,[(3,2),(61,1),(139,1),(13,1),(257,1),(277,1)]⟩
theorem h611 : Goal true [] p611 := Table.close _ _ _ [⟨311,3,39,p606⟩,⟨383,7,3,p608⟩,⟨467,2,117,p609⟩,⟨487,3,61,p610⟩] [7,7,3,5,3,0,0,0,7,5,7,5,0] (by decide +kernel) ⟨h606,h608,h609,h610,trivial⟩

def p612 : Point := ⟨⟨383,36078769893821,70368744177664,36078769893821,false⟩,[(61,1),(139,2),(257,1),(311,1),(383,1)]⟩
theorem h612 : Goal true [] p612 := Table.terminal _ _ _ (by decide +kernel)

def p613 : Point := ⟨⟨487,2256177837387,4398046511104,2256177837387,false⟩,[(3,1),(139,2),(257,1),(311,1),(487,1)]⟩
theorem h613 : Goal true [] p613 := Table.close _ _ _ [] [7,3,3,3] (by decide +kernel) trivial

def p614 : Point := ⟨⟨311,282601330761,549755813888,282601330761,false⟩,[(3,1),(61,1),(139,2),(257,1),(311,1)]⟩
theorem h614 : Goal true [] p614 := Table.close _ _ _ [⟨383,7,3,p612⟩,⟨487,3,61,p613⟩] [7,3,3,0,0,5] (by decide +kernel) ⟨h612,h613,trivial⟩

def p615 : Point := ⟨⟨487,36120609171543,70368744177664,36120609171543,false⟩,[(3,1),(139,2),(13,1),(257,1),(383,1),(487,1)]⟩
theorem h615 : Goal true [] p615 := Table.close _ _ _ [] [7,3,3,7] (by decide +kernel) trivial

def p616 : Point := ⟨⟨383,4524347350029,8796093022208,4524347350029,false⟩,[(3,1),(61,1),(139,2),(13,1),(257,1),(383,1)]⟩
theorem h616 : Goal true [] p616 := Table.close _ _ _ [⟨487,3,61,p615⟩] [7,3,5,3,0,7] (by decide +kernel) ⟨h615,trivial⟩

def p617 : Point := ⟨⟨467,141452113039,274877906944,141452113039,false⟩,[(61,1),(139,2),(257,1),(467,1)]⟩
theorem h617 : Goal true [] p617 := Table.terminal _ _ _ (by decide +kernel)

def p618 : Point := ⟨⟨487,282929053563,549755813888,282929053563,false⟩,[(3,2),(139,2),(13,1),(257,1),(487,1)]⟩
theorem h618 : Goal true [] p618 := Table.close _ _ _ [] [7,3,3,7,5] (by decide +kernel) trivial

def p619 : Point := ⟨⟨257,35438752089,68719476736,35438752089,false⟩,[(3,2),(61,1),(139,2),(13,1),(257,1)]⟩
theorem h619 : Goal true [] p619 := Table.close _ _ _ [⟨277,1,139,p611⟩,⟨311,3,39,p614⟩,⟨383,7,3,p616⟩,⟨467,2,117,p617⟩,⟨487,3,61,p618⟩] [7,3,5,0,3,0,0,0,5,7,5,0] (by decide +kernel) ⟨h611,h614,h616,h617,h618,trivial⟩

def p620 : Point := ⟨⟨487,288119335069497,562949953421312,288119335069497,false⟩,[(3,1),(139,1),(43,1),(277,1),(311,1),(383,1),(487,1)]⟩
theorem h620 : Goal true [] p620 := Table.close _ _ _ [] [7,3,3,7,3,3,13,5] (by decide +kernel) trivial

def p621 : Point := ⟨⟨383,36088869485091,70368744177664,36088869485091,false⟩,[(3,1),(61,1),(139,1),(43,1),(277,1),(311,1),(383,1)]⟩
theorem h621 : Goal true [] p621 := Table.close _ _ _ [⟨487,3,61,p620⟩] [7,3,7,3,3,0,5] (by decide +kernel) ⟨h620,trivial⟩

def p622 : Point := ⟨⟨487,2256809413077,4398046511104,2256809413077,false⟩,[(3,2),(139,1),(43,1),(277,1),(311,1),(487,1)]⟩
theorem h622 : Goal true [] p622 := Table.close _ _ _ [] [7,3,7,3,3,5,5] (by decide +kernel) trivial

def p623 : Point := ⟨⟨311,282680439831,549755813888,282680439831,false⟩,[(3,2),(61,1),(139,1),(43,1),(277,1),(311,1)]⟩
theorem h623 : Goal true [] p623 := Table.close _ _ _ [⟨383,7,3,p621⟩,⟨487,3,61,p622⟩] [7,3,7,7,3,0,0,5,5,5] (by decide +kernel) ⟨h621,h622,trivial⟩

def p624 : Point := ⟨⟨467,18063774972709,35184372088832,18063774972709,false⟩,[(61,1),(139,1),(43,1),(277,1),(383,1),(467,1)]⟩
theorem h624 : Goal true [] p624 := Table.terminal _ _ _ (by decide +kernel)

def p625 : Point := ⟨⟨487,36130720474953,70368744177664,36130720474953,false⟩,[(3,2),(139,1),(13,1),(43,1),(277,1),(383,1),(487,1)]⟩
theorem h625 : Goal true [] p625 := Table.close _ _ _ [] [7,7,3,3,5,7,5] (by decide +kernel) trivial

def p626 : Point := ⟨⟨383,4525613858259,8796093022208,4525613858259,false⟩,[(3,2),(61,1),(139,1),(13,1),(43,1),(277,1),(383,1)]⟩
theorem h626 : Goal true [] p626 := Table.close _ _ _ [⟨467,2,117,p624⟩,⟨487,3,61,p625⟩] [7,7,3,5,3,0,5,7,5,0] (by decide +kernel) ⟨h624,h625,trivial⟩

def p627 : Point := ⟨⟨431,565865846507,1099511627776,565865846507,false⟩,[(61,1),(139,1),(13,1),(43,1),(277,1),(431,1)]⟩
theorem h627 : Goal true [] p627 := Table.terminal _ _ _ (by decide +kernel)

def p628 : Point := ⟨⟨487,1129614143523,2199023255552,1129614143523,false⟩,[(3,1),(139,1),(43,1),(277,1),(467,1),(487,1)]⟩
theorem h628 : Goal true [] p628 := Table.close _ _ _ [] [7,7,3,5] (by decide +kernel) trivial

def p629 : Point := ⟨⟨467,141491709969,274877906944,141491709969,false⟩,[(3,1),(61,1),(139,1),(43,1),(277,1),(467,1)]⟩
theorem h629 : Goal true [] p629 := Table.close _ _ _ [⟨487,3,61,p628⟩] [7,7,3,0,5] (by decide +kernel) ⟨h628,trivial⟩

def p630 : Point := ⟨⟨487,283008254373,549755813888,283008254373,false⟩,[(3,3),(139,1),(13,1),(43,1),(277,1),(487,1)]⟩
theorem h630 : Goal true [] p630 := Table.close _ _ _ [] [7,7,3,3,5,7,5] (by decide +kernel) trivial

def p631 : Point := ⟨⟨277,35448672519,68719476736,35448672519,false⟩,[(3,3),(61,1),(139,1),(13,1),(43,1),(277,1)]⟩
theorem h631 : Goal true [] p631 := Table.close _ _ _ [⟨311,3,39,p623⟩,⟨383,7,3,p626⟩,⟨431,4,27,p627⟩,⟨467,2,117,p629⟩,⟨487,3,61,p630⟩] [7,7,7,5,3,0,0,5,0,7,5,7,5,0,0] (by decide +kernel) ⟨h623,h626,h627,h629,h630,trivial⟩

def p632 : Point := ⟨⟨487,144579738536679,281474976710656,144579738536679,false⟩,[(3,1),(139,2),(43,1),(311,1),(383,1),(487,1)]⟩
theorem h632 : Goal true [] p632 := Table.close _ _ _ [] [7,3,3,5] (by decide +kernel) trivial

def p633 : Point := ⟨⟨383,18109577106237,35184372088832,18109577106237,false⟩,[(3,1),(61,1),(139,2),(43,1),(311,1),(383,1)]⟩
theorem h633 : Goal true [] p633 := Table.close _ _ _ [⟨487,3,61,p632⟩] [7,3,3,0,5] (by decide +kernel) ⟨h632,trivial⟩

def p634 : Point := ⟨⟨487,1132478369739,2199023255552,1132478369739,false⟩,[(3,2),(139,2),(43,1),(311,1),(487,1)]⟩
theorem h634 : Goal true [] p634 := Table.close _ _ _ [] [7,3,5,5] (by decide +kernel) trivial

def p635 : Point := ⟨⟨311,141850473417,274877906944,141850473417,false⟩,[(3,2),(61,1),(139,2),(43,1),(311,1)]⟩
theorem h635 : Goal true [] p635 := Table.close _ _ _ [⟨383,7,3,p633⟩,⟨487,3,61,p634⟩] [7,7,3,0,0,5,5,5] (by decide +kernel) ⟨h633,h634,trivial⟩

def p636 : Point := ⟨⟨467,9064493578363,17592186044416,9064493578363,false⟩,[(61,1),(139,2),(43,1),(383,1),(467,1)]⟩
theorem h636 : Goal true [] p636 := Table.terminal _ _ _ (by decide +kernel)

def p637 : Point := ⟨⟨487,18130578144471,35184372088832,18130578144471,false⟩,[(3,2),(139,2),(13,1),(43,1),(383,1),(487,1)]⟩
theorem h637 : Goal true [] p637 := Table.close _ _ _ [] [7,3,5,7,5] (by decide +kernel) trivial

def p638 : Point := ⟨⟨383,2270975907213,4398046511104,2270975907213,false⟩,[(3,2),(61,1),(139,2),(13,1),(43,1),(383,1)]⟩
theorem h638 : Goal true [] p638 := Table.close _ _ _ [⟨467,2,117,p636⟩,⟨487,3,61,p637⟩] [7,5,3,0,5,7,5,0] (by decide +kernel) ⟨h636,h637,trivial⟩

def p639 : Point := ⟨⟨431,283954341749,549755813888,283954341749,false⟩,[(61,1),(139,2),(13,1),(43,1),(431,1)]⟩
theorem h639 : Goal true [] p639 := Table.terminal _ _ _ (by decide +kernel)

def p640 : Point := ⟨⟨487,566846086461,1099511627776,566846086461,false⟩,[(3,1),(139,2),(43,1),(467,1),(487,1)]⟩
theorem h640 : Goal true [] p640 := Table.close _ _ _ [] [7,5] (by decide +kernel) trivial

def p641 : Point := ⟨⟨467,71001255183,137438953472,71001255183,false⟩,[(3,1),(61,1),(139,2),(43,1),(467,1)]⟩
theorem h641 : Goal true [] p641 := Table.close _ _ _ [⟨487,3,61,p640⟩] [0] (by decide +kernel) ⟨h640,trivial⟩

def p642 : Point := ⟨⟨487,142014972411,274877906944,142014972411,false⟩,[(3,3),(139,2),(13,1),(43,1),(487,1)]⟩
theorem h642 : Goal true [] p642 := Table.close _ _ _ [] [7,3,5,5] (by decide +kernel) trivial

def p643 : Point := ⟨⟨43,17788323033,34359738368,17788323033,false⟩,[(3,3),(61,1),(139,2),(13,1),(43,1)]⟩
theorem h643 : Goal true [[47],[71,103],[103,127]] p643 := Table.close _ _ _ [⟨47,4,3,p0⟩,⟨53,1,27,p1⟩,⟨71,3,9,p202⟩,⟨103,3,13,p365⟩,⟨107,2,27,p366⟩,⟨127,7,1,p569⟩,⟨191,6,3,p596⟩,⟨233,1,117,p603⟩,⟨257,1,129,p619⟩,⟨277,1,139,p631⟩,⟨311,3,39,p635⟩,⟨383,7,3,p638⟩,⟨431,4,27,p639⟩,⟨467,2,117,p641⟩,⟨487,3,61,p642⟩] [3,0,3,7,5,3,7,3,0,3,5,0,3,11,3,0,0,5,0,0,0,5,7,5,0,5,0,11,7,5,0,0,0,0,5,0] (by decide +kernel) ⟨h0,h1,h202,h365,h366,h569,h596,h603,h619,h631,h635,h638,h639,h641,h642,trivial⟩

abbrev state := p643.state
def paths : List (List ℕ) := [[47],[71,103],[103,127]]
theorem checked {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2) (M : Model true (Core3139HighFactors.reducedForbidden true) T state R) : ∃ p∈paths, Prefix R p := h643 (by decide +kernel) lo hi M
end Core3139HighClosure.Next.T43
