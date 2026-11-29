import HighAstra3Table
namespace Core3139HighClosure.Next.SmallF
open Core3139Prefix Core3139Candidates Core3139LowFrontier Table
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false
def p0 : Point := ⟨⟨47,141626156607,274877906944,141626156607,false⟩,[(3,2),(31,1),(139,2),(13,1),(43,1),(47,1)]⟩
theorem h0 : Goal false [[]] p0 := Table.kept _ _ _ (by decide)

def p1 : Point := ⟨⟨53,17745121277,34359738368,17745121277,false⟩,[(31,1),(139,2),(13,1),(43,1),(53,1)]⟩
theorem h1 : Goal false [] p1 := Table.terminal _ _ _ (by decide +kernel)

def p2 : Point := ⟨⟨71,71315298717,137438953472,71315298717,false⟩,[(3,1),(31,1),(139,2),(13,1),(43,1),(71,1)]⟩
theorem h2 : Goal false [[]] p2 := Table.kept _ _ _ (by decide)

def p3 : Point := ⟨⟨103,71624357433,137438953472,71624357433,false⟩,[(3,3),(31,1),(139,2),(43,1),(103,1)]⟩
theorem h3 : Goal false [[]] p3 := Table.kept _ _ _ (by decide)

def p4 : Point := ⟨⟨107,35825056163,68719476736,35825056163,false⟩,[(31,1),(139,2),(13,1),(43,1),(107,1)]⟩
theorem h4 : Goal false [] p4 := Table.terminal _ _ _ (by decide +kernel)

def p5 : Point := ⟨⟨127,1148075865261,2199023255552,1148075865261,false⟩,[(3,3),(31,1),(139,2),(13,1),(43,1),(127,1)]⟩
theorem h5 : Goal false [[]] p5 := Table.kept _ _ _ (by decide)

def p6 : Point := ⟨⟨233,1146170003179,2199023255552,1146170003179,false⟩,[(31,1),(139,2),(43,1),(191,1),(233,1)]⟩
theorem h6 : Goal false [] p6 := Table.terminal _ _ _ (by decide +kernel)

def p7 : Point := ⟨⟨311,18221458772801,35184372088832,18221458772801,false⟩,[(31,1),(139,1),(191,1),(257,1),(277,1),(311,1)]⟩
theorem h7 : Goal false [] p7 := Table.terminal _ _ _ (by decide +kernel)

def p8 : Point := ⟨⟨383,291719110063589,562949953421312,291719110063589,false⟩,[(31,1),(139,1),(13,1),(191,1),(257,1),(277,1),(383,1)]⟩
theorem h8 : Goal false [] p8 := Table.terminal _ _ _ (by decide +kernel)

def p9 : Point := ⟨⟨277,2285006084049,4398046511104,2285006084049,false⟩,[(3,1),(31,1),(139,1),(13,1),(191,1),(257,1),(277,1)]⟩
theorem h9 : Goal false [] p9 := Table.close _ _ _ [⟨311,3,39,p7⟩,⟨383,7,3,p8⟩] [3,5,0,0,7] (by decide +kernel) ⟨h7,h8,trivial⟩

def p10 : Point := ⟨⟨311,9143620106207,17592186044416,9143620106207,false⟩,[(31,1),(139,2),(191,1),(257,1),(311,1)]⟩
theorem h10 : Goal false [] p10 := Table.terminal _ _ _ (by decide +kernel)

def p11 : Point := ⟨⟨383,146386123822523,281474976710656,146386123822523,false⟩,[(31,1),(139,2),(13,1),(191,1),(257,1),(383,1)]⟩
theorem h11 : Goal false [] p11 := Table.terminal _ _ _ (by decide +kernel)

def p12 : Point := ⟨⟨257,1146627601743,2199023255552,1146627601743,false⟩,[(3,1),(31,1),(139,2),(13,1),(191,1),(257,1)]⟩
theorem h12 : Goal false [] p12 := Table.close _ _ _ [⟨277,1,139,p9⟩,⟨311,3,39,p10⟩,⟨383,7,3,p11⟩] [3,5,0,0,0,7] (by decide +kernel) ⟨h9,h10,h11,trivial⟩

def p13 : Point := ⟨⟨383,1167662274432917,2251799813685248,1167662274432917,false⟩,[(31,1),(139,1),(43,1),(191,1),(277,1),(311,1),(383,1)]⟩
theorem h13 : Goal false [] p13 := Table.terminal _ _ _ (by decide +kernel)

def p14 : Point := ⟨⟨311,9146179695297,17592186044416,9146179695297,false⟩,[(3,1),(31,1),(139,1),(43,1),(191,1),(277,1),(311,1)]⟩
theorem h14 : Goal false [] p14 := Table.close _ _ _ [⟨383,7,3,p13⟩] [3,7,0,7] (by decide +kernel) ⟨h13,trivial⟩

def p15 : Point := ⟨⟨383,146427101938533,281474976710656,146427101938533,false⟩,[(3,1),(31,1),(139,1),(13,1),(43,1),(191,1),(277,1),(383,1)]⟩
theorem h15 : Goal false [] p15 := Table.close _ _ _ [] [7,5,3,5] (by decide +kernel) trivial

def p16 : Point := ⟨⟨467,4577991337303,8796093022208,4577991337303,false⟩,[(31,1),(139,1),(43,1),(191,1),(277,1),(467,1)]⟩
theorem h16 : Goal false [] p16 := Table.terminal _ _ _ (by decide +kernel)

def p17 : Point := ⟨⟨277,1146948579153,2199023255552,1146948579153,false⟩,[(3,2),(31,1),(139,1),(13,1),(43,1),(191,1),(277,1)]⟩
theorem h17 : Goal false [] p17 := Table.close _ _ _ [⟨311,3,39,p14⟩,⟨383,7,3,p15⟩,⟨467,2,117,p16⟩] [3,7,5,0,0,7,7,0] (by decide +kernel) ⟨h14,h15,h16,trivial⟩

def p18 : Point := ⟨⟨383,585938830852619,1125899906842624,585938830852619,false⟩,[(31,1),(139,2),(43,1),(191,1),(311,1),(383,1)]⟩
theorem h18 : Goal false [] p18 := Table.terminal _ _ _ (by decide +kernel)

def p19 : Point := ⟨⟨311,4589599197279,8796093022208,4589599197279,false⟩,[(3,1),(31,1),(139,2),(43,1),(191,1),(311,1)]⟩
theorem h19 : Goal false [] p19 := Table.close _ _ _ [⟨383,7,3,p18⟩] [3,7,0,7] (by decide +kernel) ⟨h18,trivial⟩

def p20 : Point := ⟨⟨383,73477859817531,140737488355328,73477859817531,false⟩,[(3,1),(31,1),(139,2),(13,1),(43,1),(191,1),(383,1)]⟩
theorem h20 : Goal false [] p20 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p21 : Point := ⟨⟨191,575544593871,1099511627776,575544593871,false⟩,[(3,2),(31,1),(139,2),(13,1),(43,1),(191,1)]⟩
theorem h21 : Goal false [] p21 := Table.close _ _ _ [⟨233,1,117,p6⟩,⟨257,1,129,p12⟩,⟨277,1,139,p17⟩,⟨311,3,39,p19⟩,⟨383,7,3,p20⟩] [3,3,7,3,5,0,13,0,0,0,7,7,0] (by decide +kernel) ⟨h6,h12,h17,h19,h20,trivial⟩

def p22 : Point := ⟨⟨257,35865784831,68719476736,35865784831,false⟩,[(31,1),(139,2),(233,1),(257,1)]⟩
theorem h22 : Goal false [] p22 := Table.terminal _ _ _ (by decide +kernel)

def p23 : Point := ⟨⟨277,35875824801,68719476736,35875824801,false⟩,[(3,1),(31,1),(139,1),(43,1),(233,1),(277,1)]⟩
theorem h23 : Goal false [] p23 := Table.close _ _ _ [] [7,7] (by decide +kernel) trivial

def p24 : Point := ⟨⟨233,18002670207,34359738368,18002670207,false⟩,[(3,1),(31,1),(139,2),(43,1),(233,1)]⟩
theorem h24 : Goal false [] p24 := Table.close _ _ _ [⟨257,1,129,p22⟩,⟨277,1,139,p23⟩] [3,7,0,13,0] (by decide +kernel) ⟨h22,h23,trivial⟩

def p25 : Point := ⟨⟨383,36538317853313,70368744177664,36538317853313,false⟩,[(31,1),(139,1),(257,1),(277,1),(311,1),(383,1)]⟩
theorem h25 : Goal false [] p25 := Table.terminal _ _ _ (by decide +kernel)

def p26 : Point := ⟨⟨311,286200923133,549755813888,286200923133,false⟩,[(3,1),(31,1),(139,1),(257,1),(277,1),(311,1)]⟩
theorem h26 : Goal false [] p26 := Table.close _ _ _ [⟨383,7,3,p25⟩] [0,7] (by decide +kernel) ⟨h25,trivial⟩

def p27 : Point := ⟨⟨383,4581975550737,8796093022208,4581975550737,false⟩,[(3,1),(31,1),(139,1),(13,1),(257,1),(277,1),(383,1)]⟩
theorem h27 : Goal false [] p27 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p28 : Point := ⟨⟨277,35890147917,68719476736,35890147917,false⟩,[(3,2),(31,1),(139,1),(13,1),(257,1),(277,1)]⟩
theorem h28 : Goal false [] p28 := Table.close _ _ _ [⟨311,3,39,p26⟩,⟨383,7,3,p27⟩] [5,0,0,7,7] (by decide +kernel) ⟨h26,h27,trivial⟩

def p29 : Point := ⟨⟨311,143617069731,274877906944,143617069731,false⟩,[(3,1),(31,1),(139,2),(257,1),(311,1)]⟩
theorem h29 : Goal false [] p29 := Table.close _ _ _ [] [7] (by decide +kernel) trivial

def p30 : Point := ⟨⟨383,2299258489359,4398046511104,2299258489359,false⟩,[(3,1),(31,1),(139,2),(13,1),(257,1),(383,1)]⟩
theorem h30 : Goal false [] p30 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p31 : Point := ⟨⟨257,18009857619,34359738368,18009857619,false⟩,[(3,2),(31,1),(139,2),(13,1),(257,1)]⟩
theorem h31 : Goal false [] p31 := Table.close _ _ _ [⟨277,1,139,p28⟩,⟨311,3,39,p29⟩,⟨383,7,3,p30⟩] [0,0,0,7,7] (by decide +kernel) ⟨h28,h29,h30,trivial⟩

def p32 : Point := ⟨⟨383,18340245148161,35184372088832,18340245148161,false⟩,[(3,1),(31,1),(139,1),(43,1),(277,1),(311,1),(383,1)]⟩
theorem h32 : Goal false [] p32 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p33 : Point := ⟨⟨311,143657272701,274877906944,143657272701,false⟩,[(3,2),(31,1),(139,1),(43,1),(277,1),(311,1)]⟩
theorem h33 : Goal false [] p33 := Table.close _ _ _ [⟨383,7,3,p32⟩] [7,0,7] (by decide +kernel) ⟨h32,trivial⟩

def p34 : Point := ⟨⟨383,2299902124689,4398046511104,2299902124689,false⟩,[(3,2),(31,1),(139,1),(13,1),(43,1),(277,1),(383,1)]⟩
theorem h34 : Goal false [] p34 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p35 : Point := ⟨⟨431,287571167897,549755813888,287571167897,false⟩,[(31,1),(139,1),(13,1),(43,1),(277,1),(431,1)]⟩
theorem h35 : Goal false [] p35 := Table.terminal _ _ _ (by decide +kernel)

def p36 : Point := ⟨⟨277,18014899149,34359738368,18014899149,false⟩,[(3,3),(31,1),(139,1),(13,1),(43,1),(277,1)]⟩
theorem h36 : Goal false [] p36 := Table.close _ _ _ [⟨311,3,39,p33⟩,⟨383,7,3,p34⟩,⟨431,4,27,p35⟩] [7,5,0,0,7,7,0] (by decide +kernel) ⟨h33,h34,h35,trivial⟩

def p37 : Point := ⟨⟨383,9203227709727,17592186044416,9203227709727,false⟩,[(3,1),(31,1),(139,2),(43,1),(311,1),(383,1)]⟩
theorem h37 : Goal false [] p37 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p38 : Point := ⟨⟨311,72087945507,137438953472,72087945507,false⟩,[(3,2),(31,1),(139,2),(43,1),(311,1)]⟩
theorem h38 : Goal false [] p38 := Table.close _ _ _ [⟨383,7,3,p37⟩] [7,0,7] (by decide +kernel) ⟨h37,trivial⟩

def p39 : Point := ⟨⟨383,1154102510223,2199023255552,1154102510223,false⟩,[(3,2),(31,1),(139,2),(13,1),(43,1),(383,1)]⟩
theorem h39 : Goal false [] p39 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p40 : Point := ⟨⟨43,9039967443,17179869184,9039967443,false⟩,[(3,3),(31,1),(139,2),(13,1),(43,1)]⟩
theorem h40 : Goal false [[47],[71],[103],[127]] p40 := Table.close _ _ _ [⟨47,4,3,p0⟩,⟨53,1,27,p1⟩,⟨71,3,9,p2⟩,⟨103,3,13,p3⟩,⟨107,2,27,p4⟩,⟨127,7,1,p5⟩,⟨191,6,3,p21⟩,⟨233,1,117,p24⟩,⟨257,1,129,p31⟩,⟨277,1,139,p36⟩,⟨311,3,39,p38⟩,⟨383,7,3,p39⟩] [3,0,3,5,3,7,3,0,3,0,0,3,13,0,5,0,0,0,7,5,0,5,7,0,11,7,0,0,0,5] (by decide +kernel) ⟨h0,h1,h2,h3,h4,h5,h21,h24,h31,h36,h38,h39,trivial⟩

abbrev state := p40.state
def paths : List (List ℕ) := [[47],[71],[103],[127]]
theorem checked {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2) (M : Model true (Core3139HighFactors.reducedForbidden false) T state R) : ∃ p∈paths, Prefix R p := h40 (by decide +kernel) lo hi M
end Core3139HighClosure.Next.SmallF
