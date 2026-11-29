import H2Astra3Pack
namespace Core3139HeightTwoLeaves.Astra4Q61R6863
open Core3139Prefix Core3139LowFrontier Core3139LowSeed Astra3Table
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
def p0 : Point := ⟨⟨31231,8682713269194603857,295147905179352825856,147606125576308265569,false⟩,[(139,1),(6863,1),(16381,1),(17791,1),(31231,1)]⟩
theorem h0 : Valid p0 := close _ [] [7,7,7,181,3,3] (by decide +kernel) trivial

def p1 : Point := ⟨⟨17791,16958967353618867,576460752303423488,288302445011520739,false⟩,[(139,1),(61,1),(6863,1),(16381,1),(17791,1)]⟩
theorem h1 : Valid p1 := close _ [⟨31231,9,61,p0⟩] [7,7,181,97,3,0,3,3] (by decide +kernel) ⟨h0,trivial⟩

def p2 : Point := ⟨⟨31231,67837510225285253,2305843009213693952,1153237673829849301,false⟩,[(139,2),(6863,1),(16381,1),(31231,1)]⟩
theorem h2 : Valid p2 := close _ [] [7,181,3,17] (by decide +kernel) trivial

def p3 : Point := ⟨⟨16381,132499379582543,4503599627370496,2252489452903231,false⟩,[(139,2),(61,1),(6863,1),(16381,1)]⟩
theorem h3 : Valid p3 := close _ [⟨17791,7,139,p1⟩,⟨31231,9,61,p2⟩] [3,7,181,97,0,0,3,31,3,17] (by decide +kernel) ⟨h1,h2,trivial⟩

def p4 : Point := ⟨⟨31231,4341621658505158427,147573952589676412928,73807568194587693259,false⟩,[(139,1),(6863,1),(8191,1),(17791,1),(31231,1)]⟩
theorem h4 : Valid p4 := close _ [] [7,7,3,3] (by decide +kernel) trivial

def p5 : Point := ⟨⟨17791,8480001318203537,288230376151711744,144160022409460129,false⟩,[(139,1),(61,1),(6863,1),(8191,1),(17791,1)]⟩
theorem h5 : Valid p5 := close _ [⟨31231,9,61,p4⟩] [7,7,3,97,0,3,3] (by decide +kernel) ⟨h4,trivial⟩

def p6 : Point := ⟨⟨31231,33920825728301783,1152921504606846976,576654037381130311,false⟩,[(139,2),(6863,1),(8191,1),(31231,1)]⟩
theorem h6 : Valid p6 := close _ [] [7,3,3,17] (by decide +kernel) trivial

def p7 : Point := ⟨⟨8191,66253734091973,2251799813685248,1126313479563541,false⟩,[(139,2),(61,1),(6863,1),(8191,1)]⟩
theorem h7 : Valid p7 := close _ [⟨16381,1,8191,p3⟩,⟨17791,7,139,p5⟩,⟨31231,9,61,p6⟩] [3,7,0,3,3,97,3,0,3,0,3,31,3] (by decide +kernel) ⟨h3,h5,h6,trivial⟩

def p8 : Point := ⟨⟨17791,1035282788207,35184372088832,17599807399519,false⟩,[(139,1),(61,1),(6863,1),(17791,1)]⟩
theorem h8 : Valid p8 := close _ [] [97] (by decide +kernel) trivial

def p9 : Point := ⟨⟨6863,8088601403,274877906944,137506223851,false⟩,[(139,2),(61,1),(6863,1)]⟩
theorem h9 : Valid p9 := close _ [⟨8191,13,1,p7⟩,⟨17791,7,139,p8⟩] [0,3,3,37,3,3,0,31] (by decide +kernel) ⟨h7,h8,trivial⟩
end Core3139HeightTwoLeaves.Astra4Q61R6863
