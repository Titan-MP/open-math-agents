import HighAstra3Table
namespace Core3139HighClosure.Next.SmallT
open Core3139Prefix Core3139Candidates Core3139LowFrontier Table
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false
def p0 : Point := ⟨⟨47,278683727517,549755813888,278683727517,false⟩,[(3,2),(61,1),(139,2),(13,1),(43,1),(47,1)]⟩
theorem h0 : Goal true [[]] p0 := Table.kept _ _ _ (by decide)

def p1 : Point := ⟨⟨53,34917819287,68719476736,34917819287,false⟩,[(61,1),(139,2),(13,1),(43,1),(53,1)]⟩
theorem h1 : Goal true [] p1 := Table.terminal _ _ _ (by decide +kernel)

def p2 : Point := ⟨⟨71,140330103927,274877906944,140330103927,false⟩,[(3,1),(61,1),(139,2),(13,1),(43,1),(71,1)]⟩
theorem h2 : Goal true [[]] p2 := Table.kept _ _ _ (by decide)

def p3 : Point := ⟨⟨103,140938251723,274877906944,140938251723,false⟩,[(3,3),(61,1),(139,2),(43,1),(103,1)]⟩
theorem h3 : Goal true [[]] p3 := Table.kept _ _ _ (by decide)

def p4 : Point := ⟨⟨107,70494465353,137438953472,70494465353,false⟩,[(61,1),(139,2),(13,1),(43,1),(107,1)]⟩
theorem h4 : Goal true [] p4 := Table.terminal _ _ _ (by decide +kernel)

def p5 : Point := ⟨⟨127,2259117025191,4398046511104,2259117025191,false⟩,[(3,3),(61,1),(139,2),(13,1),(43,1),(127,1)]⟩
theorem h5 : Goal true [[]] p5 := Table.kept _ _ _ (by decide)

def p6 : Point := ⟨⟨233,2255366780449,4398046511104,2255366780449,false⟩,[(61,1),(139,2),(43,1),(191,1),(233,1)]⟩
theorem h6 : Goal true [] p6 := Table.terminal _ _ _ (by decide +kernel)

def p7 : Point := ⟨⟨311,35855128552931,70368744177664,35855128552931,false⟩,[(61,1),(139,1),(191,1),(257,1),(277,1),(311,1)]⟩
theorem h7 : Goal true [] p7 := Table.terminal _ _ _ (by decide +kernel)

def p8 : Point := ⟨⟨383,574027926254159,1125899906842624,574027926254159,false⟩,[(61,1),(139,1),(13,1),(191,1),(257,1),(277,1),(383,1)]⟩
theorem h8 : Goal true [] p8 := Table.terminal _ _ _ (by decide +kernel)

def p9 : Point := ⟨⟨487,35896708481673,70368744177664,35896708481673,false⟩,[(3,1),(139,1),(13,1),(191,1),(257,1),(277,1),(487,1)]⟩
theorem h9 : Goal true [] p9 := Table.close _ _ _ [] [7,7,3,7,3,3,13,7,7] (by decide +kernel) trivial

def p10 : Point := ⟨⟨277,4496302294419,8796093022208,4496302294419,false⟩,[(3,1),(61,1),(139,1),(13,1),(191,1),(257,1),(277,1)]⟩
theorem h10 : Goal true [] p10 := Table.close _ _ _ [⟨311,3,39,p7⟩,⟨383,7,3,p8⟩,⟨487,3,61,p9⟩] [7,7,3,3,7,5,3,0,0,13,0,7,5,17] (by decide +kernel) ⟨h7,h8,h9,trivial⟩

def p11 : Point := ⟨⟨311,17992284725117,35184372088832,17992284725117,false⟩,[(61,1),(139,2),(191,1),(257,1),(311,1)]⟩
theorem h11 : Goal true [] p11 := Table.terminal _ _ _ (by decide +kernel)

def p12 : Point := ⟨⟨383,288050114618513,562949953421312,288050114618513,false⟩,[(61,1),(139,2),(13,1),(191,1),(257,1),(383,1)]⟩
theorem h12 : Goal true [] p12 := Table.terminal _ _ _ (by decide +kernel)

def p13 : Point := ⟨⟨487,18013149743511,35184372088832,18013149743511,false⟩,[(3,1),(139,2),(13,1),(191,1),(257,1),(487,1)]⟩
theorem h13 : Goal true [] p13 := Table.close _ _ _ [] [7,3,7,3,13,7] (by decide +kernel) trivial

def p14 : Point := ⟨⟨257,2256267216333,4398046511104,2256267216333,false⟩,[(3,1),(61,1),(139,2),(13,1),(191,1),(257,1)]⟩
theorem h14 : Goal true [] p14 := Table.close _ _ _ [⟨277,1,139,p10⟩,⟨311,3,39,p11⟩,⟨383,7,3,p12⟩,⟨487,3,61,p13⟩] [7,3,3,5,0,3,0,0,0,7,5] (by decide +kernel) ⟨h10,h11,h12,h13,trivial⟩

def p15 : Point := ⟨⟨383,2297658023884127,4503599627370496,2297658023884127,false⟩,[(61,1),(139,1),(43,1),(191,1),(277,1),(311,1),(383,1)]⟩
theorem h15 : Goal true [] p15 := Table.terminal _ _ _ (by decide +kernel)

def p16 : Point := ⟨⟨487,143683532632569,281474976710656,143683532632569,false⟩,[(3,1),(139,1),(43,1),(191,1),(277,1),(311,1),(487,1)]⟩
theorem h16 : Goal true [] p16 := Table.close _ _ _ [] [7,3,7,7,3,3,13,5,7] (by decide +kernel) trivial

def p17 : Point := ⟨⟨311,17997321335907,35184372088832,17997321335907,false⟩,[(3,1),(61,1),(139,1),(43,1),(191,1),(277,1),(311,1)]⟩
theorem h17 : Goal true [] p17 := Table.close _ _ _ [⟨383,7,3,p15⟩,⟨487,3,61,p16⟩] [7,3,7,3,7,7,3,3,0,0,13,5,5,17] (by decide +kernel) ⟨h15,h16,trivial⟩

def p18 : Point := ⟨⟨487,2300322536905341,4503599627370496,2300322536905341,false⟩,[(3,1),(139,1),(13,1),(43,1),(191,1),(277,1),(383,1),(487,1)]⟩
theorem h18 : Goal true [] p18 := Table.close _ _ _ [] [7,3,7,7,3,3,3,13,5,7,7] (by decide +kernel) trivial

def p19 : Point := ⟨⟨383,288130748975823,562949953421312,288130748975823,false⟩,[(3,1),(61,1),(139,1),(13,1),(43,1),(191,1),(277,1),(383,1)]⟩
theorem h19 : Goal true [] p19 := Table.close _ _ _ [⟨487,3,61,p18⟩] [7,3,7,7,3,5,3,3,0,13,5,7,7,17] (by decide +kernel) ⟨h18,trivial⟩

def p20 : Point := ⟨⟨467,9008305534693,17592186044416,9008305534693,false⟩,[(61,1),(139,1),(43,1),(191,1),(277,1),(467,1)]⟩
theorem h20 : Goal true [] p20 := Table.terminal _ _ _ (by decide +kernel)

def p21 : Point := ⟨⟨773,35989825753999,70368744177664,35989825753999,false⟩,[(139,1),(13,1),(191,1),(277,1),(487,1),(773,1)]⟩
theorem h21 : Goal true [] p21 := Table.terminal _ _ _ (by decide +kernel)

def p22 : Point := ⟨⟨487,18018192195081,35184372088832,18018192195081,false⟩,[(3,2),(139,1),(13,1),(43,1),(191,1),(277,1),(487,1)]⟩
theorem h22 : Goal true [] p22 := Table.close _ _ _ [⟨773,1,387,p21⟩] [7,7,7,3,3,3,13,5,7,7,5,0] (by decide +kernel) ⟨h21,trivial⟩

def p23 : Point := ⟨⟨773,4507965854197,8796093022208,4507965854197,false⟩,[(61,1),(139,1),(13,1),(191,1),(277,1),(773,1)]⟩
theorem h23 : Goal true [] p23 := Table.terminal _ _ _ (by decide +kernel)

def p24 : Point := ⟨⟨277,2256898817043,4398046511104,2256898817043,false⟩,[(3,2),(61,1),(139,1),(13,1),(43,1),(191,1),(277,1)]⟩
theorem h24 : Goal true [] p24 := Table.close _ _ _ [⟨311,3,39,p17⟩,⟨383,7,3,p19⟩,⟨467,2,117,p20⟩,⟨487,3,61,p22⟩,⟨773,1,387,p23⟩] [7,7,3,7,7,3,5,3,0,0,13,5,0,7,5,17,7,5,0,0] (by decide +kernel) ⟨h17,h19,h20,h22,h23,trivial⟩

def p25 : Point := ⟨⟨383,1152976409097089,2251799813685248,1152976409097089,false⟩,[(61,1),(139,2),(43,1),(191,1),(311,1),(383,1)]⟩
theorem h25 : Goal true [] p25 := Table.terminal _ _ _ (by decide +kernel)

def p26 : Point := ⟨⟨487,72101122873383,140737488355328,72101122873383,false⟩,[(3,1),(139,2),(43,1),(191,1),(311,1),(487,1)]⟩
theorem h26 : Goal true [] p26 := Table.close _ _ _ [] [7,3,3,3,5] (by decide +kernel) trivial

def p27 : Point := ⟨⟨311,9031146807549,17592186044416,9031146807549,false⟩,[(3,1),(61,1),(139,2),(43,1),(191,1),(311,1)]⟩
theorem h27 : Goal true [] p27 := Table.close _ _ _ [⟨383,7,3,p25⟩,⟨487,3,61,p26⟩] [7,3,3,7,3,3,0,0,5,5] (by decide +kernel) ⟨h25,h26,trivial⟩

def p28 : Point := ⟨⟨487,1154313475197987,2251799813685248,1154313475197987,false⟩,[(3,1),(139,2),(13,1),(43,1),(191,1),(383,1),(487,1)]⟩
theorem h28 : Goal true [] p28 := Table.close _ _ _ [] [7,3,7,3,3,13,5,7] (by decide +kernel) trivial

def p29 : Point := ⟨⟨383,144585466092561,281474976710656,144585466092561,false⟩,[(3,1),(61,1),(139,2),(13,1),(43,1),(191,1),(383,1)]⟩
theorem h29 : Goal true [] p29 := Table.close _ _ _ [⟨487,3,61,p28⟩] [7,3,5,3,0,5,7,17] (by decide +kernel) ⟨h28,trivial⟩

def p30 : Point := ⟨⟨467,4520413246651,8796093022208,4520413246651,false⟩,[(61,1),(139,2),(43,1),(191,1),(467,1)]⟩
theorem h30 : Goal true [] p30 := Table.terminal _ _ _ (by decide +kernel)

def p31 : Point := ⟨⟨487,9041619910167,17592186044416,9041619910167,false⟩,[(3,2),(139,2),(13,1),(43,1),(191,1),(487,1)]⟩
theorem h31 : Goal true [] p31 := Table.close _ _ _ [] [7,3,3,5,7,5] (by decide +kernel) trivial

def p32 : Point := ⟨⟨191,1132523233101,2199023255552,1132523233101,false⟩,[(3,2),(61,1),(139,2),(13,1),(43,1),(191,1)]⟩
theorem h32 : Goal true [] p32 := Table.close _ _ _ [⟨233,1,117,p6⟩,⟨257,1,129,p14⟩,⟨277,1,139,p24⟩,⟨311,3,39,p27⟩,⟨383,7,3,p29⟩,⟨467,2,117,p30⟩,⟨487,3,61,p31⟩] [3,7,3,7,3,3,5,0,3,3,0,0,0,5,0,7,5,7,5,0,0] (by decide +kernel) ⟨h6,h14,h24,h27,h29,h30,h31,trivial⟩

def p33 : Point := ⟨⟨257,70574608861,137438953472,70574608861,false⟩,[(61,1),(139,2),(233,1),(257,1)]⟩
theorem h33 : Goal true [] p33 := Table.terminal _ _ _ (by decide +kernel)

def p34 : Point := ⟨⟨383,9012547256191,17592186044416,9012547256191,false⟩,[(61,1),(139,1),(43,1),(233,1),(277,1),(383,1)]⟩
theorem h34 : Goal true [] p34 := Table.terminal _ _ _ (by decide +kernel)

def p35 : Point := ⟨⟨487,563597634777,1099511627776,563597634777,false⟩,[(3,1),(139,1),(43,1),(233,1),(277,1),(487,1)]⟩
theorem h35 : Goal true [] p35 := Table.close _ _ _ [] [7,7,3,5] (by decide +kernel) trivial

def p36 : Point := ⟨⟨277,70594364931,137438953472,70594364931,false⟩,[(3,1),(61,1),(139,1),(43,1),(233,1),(277,1)]⟩
theorem h36 : Goal true [] p36 := Table.close _ _ _ [⟨383,7,3,p34⟩,⟨487,3,61,p35⟩] [7,7,3,7,3,0,0,5,5] (by decide +kernel) ⟨h34,h35,trivial⟩

def p37 : Point := ⟨⟨383,4522541763937,8796093022208,4522541763937,false⟩,[(61,1),(139,2),(43,1),(233,1),(383,1)]⟩
theorem h37 : Goal true [] p37 := Table.terminal _ _ _ (by decide +kernel)

def p38 : Point := ⟨⟨487,282816141639,549755813888,282816141639,false⟩,[(3,1),(139,2),(43,1),(233,1),(487,1)]⟩
theorem h38 : Goal true [] p38 := Table.close _ _ _ [] [7,3,5] (by decide +kernel) trivial

def p39 : Point := ⟨⟨233,35424609117,68719476736,35424609117,false⟩,[(3,1),(61,1),(139,2),(43,1),(233,1)]⟩
theorem h39 : Goal true [] p39 := Table.close _ _ _ [⟨257,1,129,p33⟩,⟨277,1,139,p36⟩,⟨383,7,3,p37⟩,⟨487,3,61,p38⟩] [3,7,3,7,0,3,0,0,0,5,5] (by decide +kernel) ⟨h33,h36,h37,h38,trivial⟩

def p40 : Point := ⟨⟨383,71897980292003,140737488355328,71897980292003,false⟩,[(61,1),(139,1),(257,1),(277,1),(311,1),(383,1)]⟩
theorem h40 : Goal true [] p40 := Table.terminal _ _ _ (by decide +kernel)

def p41 : Point := ⟨⟨487,4496124179541,8796093022208,4496124179541,false⟩,[(3,1),(139,1),(257,1),(277,1),(311,1),(487,1)]⟩
theorem h41 : Goal true [] p41 := Table.close _ _ _ [] [7,3,7,3,3] (by decide +kernel) trivial

def p42 : Point := ⟨⟨311,563169558423,1099511627776,563169558423,false⟩,[(3,1),(61,1),(139,1),(257,1),(277,1),(311,1)]⟩
theorem h42 : Goal true [] p42 := Table.close _ _ _ [⟨383,7,3,p40⟩,⟨487,3,61,p41⟩] [7,3,7,3,3,0,0,5] (by decide +kernel) ⟨h40,h41,trivial⟩

def p43 : Point := ⟨⟨487,71981357845449,140737488355328,71981357845449,false⟩,[(3,1),(139,1),(13,1),(257,1),(277,1),(383,1),(487,1)]⟩
theorem h43 : Goal true [] p43 := Table.close _ _ _ [] [7,3,7,3,3,13,7] (by decide +kernel) trivial

def p44 : Point := ⟨⟨383,9016145438547,17592186044416,9016145438547,false⟩,[(3,1),(61,1),(139,1),(13,1),(257,1),(277,1),(383,1)]⟩
theorem h44 : Goal true [] p44 := Table.close _ _ _ [⟨487,3,61,p43⟩] [7,7,3,5,3,0,7,17] (by decide +kernel) ⟨h43,trivial⟩

def p45 : Point := ⟨⟨467,281886584977,549755813888,281886584977,false⟩,[(61,1),(139,1),(257,1),(277,1),(467,1)]⟩
theorem h45 : Goal true [] p45 := Table.terminal _ _ _ (by decide +kernel)

def p46 : Point := ⟨⟨487,563822646309,1099511627776,563822646309,false⟩,[(3,2),(139,1),(13,1),(257,1),(277,1),(487,1)]⟩
theorem h46 : Goal true [] p46 := Table.close _ _ _ [] [7,7,3,3,7,5] (by decide +kernel) trivial

def p47 : Point := ⟨⟨277,70622549127,137438953472,70622549127,false⟩,[(3,2),(61,1),(139,1),(13,1),(257,1),(277,1)]⟩
theorem h47 : Goal true [] p47 := Table.close _ _ _ [⟨311,3,39,p42⟩,⟨383,7,3,p44⟩,⟨467,2,117,p45⟩,⟨487,3,61,p46⟩] [7,7,3,5,3,0,0,0,7,5,7,5,0] (by decide +kernel) ⟨h42,h44,h45,h46,trivial⟩

def p48 : Point := ⟨⟨383,36078769893821,70368744177664,36078769893821,false⟩,[(61,1),(139,2),(257,1),(311,1),(383,1)]⟩
theorem h48 : Goal true [] p48 := Table.terminal _ _ _ (by decide +kernel)

def p49 : Point := ⟨⟨487,2256177837387,4398046511104,2256177837387,false⟩,[(3,1),(139,2),(257,1),(311,1),(487,1)]⟩
theorem h49 : Goal true [] p49 := Table.close _ _ _ [] [7,3,3,3] (by decide +kernel) trivial

def p50 : Point := ⟨⟨311,282601330761,549755813888,282601330761,false⟩,[(3,1),(61,1),(139,2),(257,1),(311,1)]⟩
theorem h50 : Goal true [] p50 := Table.close _ _ _ [⟨383,7,3,p48⟩,⟨487,3,61,p49⟩] [7,3,3,0,0,5] (by decide +kernel) ⟨h48,h49,trivial⟩

def p51 : Point := ⟨⟨487,36120609171543,70368744177664,36120609171543,false⟩,[(3,1),(139,2),(13,1),(257,1),(383,1),(487,1)]⟩
theorem h51 : Goal true [] p51 := Table.close _ _ _ [] [7,3,3,7] (by decide +kernel) trivial

def p52 : Point := ⟨⟨383,4524347350029,8796093022208,4524347350029,false⟩,[(3,1),(61,1),(139,2),(13,1),(257,1),(383,1)]⟩
theorem h52 : Goal true [] p52 := Table.close _ _ _ [⟨487,3,61,p51⟩] [7,3,5,3,0,7] (by decide +kernel) ⟨h51,trivial⟩

def p53 : Point := ⟨⟨467,141452113039,274877906944,141452113039,false⟩,[(61,1),(139,2),(257,1),(467,1)]⟩
theorem h53 : Goal true [] p53 := Table.terminal _ _ _ (by decide +kernel)

def p54 : Point := ⟨⟨487,282929053563,549755813888,282929053563,false⟩,[(3,2),(139,2),(13,1),(257,1),(487,1)]⟩
theorem h54 : Goal true [] p54 := Table.close _ _ _ [] [7,3,3,7,5] (by decide +kernel) trivial

def p55 : Point := ⟨⟨257,35438752089,68719476736,35438752089,false⟩,[(3,2),(61,1),(139,2),(13,1),(257,1)]⟩
theorem h55 : Goal true [] p55 := Table.close _ _ _ [⟨277,1,139,p47⟩,⟨311,3,39,p50⟩,⟨383,7,3,p52⟩,⟨467,2,117,p53⟩,⟨487,3,61,p54⟩] [7,3,5,0,3,0,0,0,5,7,5,0] (by decide +kernel) ⟨h47,h50,h52,h53,h54,trivial⟩

def p56 : Point := ⟨⟨487,288119335069497,562949953421312,288119335069497,false⟩,[(3,1),(139,1),(43,1),(277,1),(311,1),(383,1),(487,1)]⟩
theorem h56 : Goal true [] p56 := Table.close _ _ _ [] [7,3,3,7,3,3,13,5] (by decide +kernel) trivial

def p57 : Point := ⟨⟨383,36088869485091,70368744177664,36088869485091,false⟩,[(3,1),(61,1),(139,1),(43,1),(277,1),(311,1),(383,1)]⟩
theorem h57 : Goal true [] p57 := Table.close _ _ _ [⟨487,3,61,p56⟩] [7,3,7,3,3,0,5] (by decide +kernel) ⟨h56,trivial⟩

def p58 : Point := ⟨⟨487,2256809413077,4398046511104,2256809413077,false⟩,[(3,2),(139,1),(43,1),(277,1),(311,1),(487,1)]⟩
theorem h58 : Goal true [] p58 := Table.close _ _ _ [] [7,3,7,3,3,5,5] (by decide +kernel) trivial

def p59 : Point := ⟨⟨311,282680439831,549755813888,282680439831,false⟩,[(3,2),(61,1),(139,1),(43,1),(277,1),(311,1)]⟩
theorem h59 : Goal true [] p59 := Table.close _ _ _ [⟨383,7,3,p57⟩,⟨487,3,61,p58⟩] [7,3,7,7,3,0,0,5,5,5] (by decide +kernel) ⟨h57,h58,trivial⟩

def p60 : Point := ⟨⟨467,18063774972709,35184372088832,18063774972709,false⟩,[(61,1),(139,1),(43,1),(277,1),(383,1),(467,1)]⟩
theorem h60 : Goal true [] p60 := Table.terminal _ _ _ (by decide +kernel)

def p61 : Point := ⟨⟨487,36130720474953,70368744177664,36130720474953,false⟩,[(3,2),(139,1),(13,1),(43,1),(277,1),(383,1),(487,1)]⟩
theorem h61 : Goal true [] p61 := Table.close _ _ _ [] [7,7,3,3,5,7,5] (by decide +kernel) trivial

def p62 : Point := ⟨⟨383,4525613858259,8796093022208,4525613858259,false⟩,[(3,2),(61,1),(139,1),(13,1),(43,1),(277,1),(383,1)]⟩
theorem h62 : Goal true [] p62 := Table.close _ _ _ [⟨467,2,117,p60⟩,⟨487,3,61,p61⟩] [7,7,3,5,3,0,5,7,5,0] (by decide +kernel) ⟨h60,h61,trivial⟩

def p63 : Point := ⟨⟨431,565865846507,1099511627776,565865846507,false⟩,[(61,1),(139,1),(13,1),(43,1),(277,1),(431,1)]⟩
theorem h63 : Goal true [] p63 := Table.terminal _ _ _ (by decide +kernel)

def p64 : Point := ⟨⟨487,1129614143523,2199023255552,1129614143523,false⟩,[(3,1),(139,1),(43,1),(277,1),(467,1),(487,1)]⟩
theorem h64 : Goal true [] p64 := Table.close _ _ _ [] [7,7,3,5] (by decide +kernel) trivial

def p65 : Point := ⟨⟨467,141491709969,274877906944,141491709969,false⟩,[(3,1),(61,1),(139,1),(43,1),(277,1),(467,1)]⟩
theorem h65 : Goal true [] p65 := Table.close _ _ _ [⟨487,3,61,p64⟩] [7,7,3,0,5] (by decide +kernel) ⟨h64,trivial⟩

def p66 : Point := ⟨⟨487,283008254373,549755813888,283008254373,false⟩,[(3,3),(139,1),(13,1),(43,1),(277,1),(487,1)]⟩
theorem h66 : Goal true [] p66 := Table.close _ _ _ [] [7,7,3,3,5,7,5] (by decide +kernel) trivial

def p67 : Point := ⟨⟨277,35448672519,68719476736,35448672519,false⟩,[(3,3),(61,1),(139,1),(13,1),(43,1),(277,1)]⟩
theorem h67 : Goal true [] p67 := Table.close _ _ _ [⟨311,3,39,p59⟩,⟨383,7,3,p62⟩,⟨431,4,27,p63⟩,⟨467,2,117,p65⟩,⟨487,3,61,p66⟩] [7,7,7,5,3,0,0,5,0,7,5,7,5,0,0] (by decide +kernel) ⟨h59,h62,h63,h65,h66,trivial⟩

def p68 : Point := ⟨⟨487,144579738536679,281474976710656,144579738536679,false⟩,[(3,1),(139,2),(43,1),(311,1),(383,1),(487,1)]⟩
theorem h68 : Goal true [] p68 := Table.close _ _ _ [] [7,3,3,5] (by decide +kernel) trivial

def p69 : Point := ⟨⟨383,18109577106237,35184372088832,18109577106237,false⟩,[(3,1),(61,1),(139,2),(43,1),(311,1),(383,1)]⟩
theorem h69 : Goal true [] p69 := Table.close _ _ _ [⟨487,3,61,p68⟩] [7,3,3,0,5] (by decide +kernel) ⟨h68,trivial⟩

def p70 : Point := ⟨⟨487,1132478369739,2199023255552,1132478369739,false⟩,[(3,2),(139,2),(43,1),(311,1),(487,1)]⟩
theorem h70 : Goal true [] p70 := Table.close _ _ _ [] [7,3,5,5] (by decide +kernel) trivial

def p71 : Point := ⟨⟨311,141850473417,274877906944,141850473417,false⟩,[(3,2),(61,1),(139,2),(43,1),(311,1)]⟩
theorem h71 : Goal true [] p71 := Table.close _ _ _ [⟨383,7,3,p69⟩,⟨487,3,61,p70⟩] [7,7,3,0,0,5,5,5] (by decide +kernel) ⟨h69,h70,trivial⟩

def p72 : Point := ⟨⟨467,9064493578363,17592186044416,9064493578363,false⟩,[(61,1),(139,2),(43,1),(383,1),(467,1)]⟩
theorem h72 : Goal true [] p72 := Table.terminal _ _ _ (by decide +kernel)

def p73 : Point := ⟨⟨487,18130578144471,35184372088832,18130578144471,false⟩,[(3,2),(139,2),(13,1),(43,1),(383,1),(487,1)]⟩
theorem h73 : Goal true [] p73 := Table.close _ _ _ [] [7,3,5,7,5] (by decide +kernel) trivial

def p74 : Point := ⟨⟨383,2270975907213,4398046511104,2270975907213,false⟩,[(3,2),(61,1),(139,2),(13,1),(43,1),(383,1)]⟩
theorem h74 : Goal true [] p74 := Table.close _ _ _ [⟨467,2,117,p72⟩,⟨487,3,61,p73⟩] [7,5,3,0,5,7,5,0] (by decide +kernel) ⟨h72,h73,trivial⟩

def p75 : Point := ⟨⟨431,283954341749,549755813888,283954341749,false⟩,[(61,1),(139,2),(13,1),(43,1),(431,1)]⟩
theorem h75 : Goal true [] p75 := Table.terminal _ _ _ (by decide +kernel)

def p76 : Point := ⟨⟨487,566846086461,1099511627776,566846086461,false⟩,[(3,1),(139,2),(43,1),(467,1),(487,1)]⟩
theorem h76 : Goal true [] p76 := Table.close _ _ _ [] [7,5] (by decide +kernel) trivial

def p77 : Point := ⟨⟨467,71001255183,137438953472,71001255183,false⟩,[(3,1),(61,1),(139,2),(43,1),(467,1)]⟩
theorem h77 : Goal true [] p77 := Table.close _ _ _ [⟨487,3,61,p76⟩] [0] (by decide +kernel) ⟨h76,trivial⟩

def p78 : Point := ⟨⟨487,142014972411,274877906944,142014972411,false⟩,[(3,3),(139,2),(13,1),(43,1),(487,1)]⟩
theorem h78 : Goal true [] p78 := Table.close _ _ _ [] [7,3,5,5] (by decide +kernel) trivial

def p79 : Point := ⟨⟨43,17788323033,34359738368,17788323033,false⟩,[(3,3),(61,1),(139,2),(13,1),(43,1)]⟩
theorem h79 : Goal true [[47],[71],[103],[127]] p79 := Table.close _ _ _ [⟨47,4,3,p0⟩,⟨53,1,27,p1⟩,⟨71,3,9,p2⟩,⟨103,3,13,p3⟩,⟨107,2,27,p4⟩,⟨127,7,1,p5⟩,⟨191,6,3,p32⟩,⟨233,1,117,p39⟩,⟨257,1,129,p55⟩,⟨277,1,139,p67⟩,⟨311,3,39,p71⟩,⟨383,7,3,p74⟩,⟨431,4,27,p75⟩,⟨467,2,117,p77⟩,⟨487,3,61,p78⟩] [3,0,3,7,5,3,7,3,0,3,5,0,3,11,3,0,0,5,0,0,0,5,7,5,0,5,0,11,7,5,0,0,0,0,5,0] (by decide +kernel) ⟨h0,h1,h2,h3,h4,h5,h32,h39,h55,h67,h71,h74,h75,h77,h78,trivial⟩

abbrev state := p79.state
def paths : List (List ℕ) := [[47],[71],[103],[127]]
theorem checked {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2) (M : Model true (Core3139HighFactors.reducedForbidden true) T state R) : ∃ p∈paths, Prefix R p := h79 (by decide +kernel) lo hi M
end Core3139HighClosure.Next.SmallT
