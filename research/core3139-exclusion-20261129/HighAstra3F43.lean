import HighAstra3F43B008
namespace Core3139HighClosure.Next.F43
open Core3139Prefix Core3139Candidates Core3139LowFrontier Table
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
set_option Elab.async false
def p900 : Point := ⟨⟨383,2299258489359,4398046511104,2299258489359,false⟩,[(3,1),(31,1),(139,2),(13,1),(257,1),(383,1)]⟩
theorem h900 : Goal false [] p900 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p901 : Point := ⟨⟨257,18009857619,34359738368,18009857619,false⟩,[(3,2),(31,1),(139,2),(13,1),(257,1)]⟩
theorem h901 : Goal false [] p901 := Table.close _ _ _ [⟨277,1,139,p898⟩,⟨311,3,39,p899⟩,⟨383,7,3,p900⟩] [0,0,0,7,7] (by decide +kernel) ⟨h898,h899,h900,trivial⟩

def p902 : Point := ⟨⟨383,18340245148161,35184372088832,18340245148161,false⟩,[(3,1),(31,1),(139,1),(43,1),(277,1),(311,1),(383,1)]⟩
theorem h902 : Goal false [] p902 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p903 : Point := ⟨⟨311,143657272701,274877906944,143657272701,false⟩,[(3,2),(31,1),(139,1),(43,1),(277,1),(311,1)]⟩
theorem h903 : Goal false [] p903 := Table.close _ _ _ [⟨383,7,3,p902⟩] [7,0,7] (by decide +kernel) ⟨h902,trivial⟩

def p904 : Point := ⟨⟨383,2299902124689,4398046511104,2299902124689,false⟩,[(3,2),(31,1),(139,1),(13,1),(43,1),(277,1),(383,1)]⟩
theorem h904 : Goal false [] p904 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p905 : Point := ⟨⟨431,287571167897,549755813888,287571167897,false⟩,[(31,1),(139,1),(13,1),(43,1),(277,1),(431,1)]⟩
theorem h905 : Goal false [] p905 := Table.terminal _ _ _ (by decide +kernel)

def p906 : Point := ⟨⟨277,18014899149,34359738368,18014899149,false⟩,[(3,3),(31,1),(139,1),(13,1),(43,1),(277,1)]⟩
theorem h906 : Goal false [] p906 := Table.close _ _ _ [⟨311,3,39,p903⟩,⟨383,7,3,p904⟩,⟨431,4,27,p905⟩] [7,5,0,0,7,7,0] (by decide +kernel) ⟨h903,h904,h905,trivial⟩

def p907 : Point := ⟨⟨383,9203227709727,17592186044416,9203227709727,false⟩,[(3,1),(31,1),(139,2),(43,1),(311,1),(383,1)]⟩
theorem h907 : Goal false [] p907 := Table.close _ _ _ [] [] (by decide +kernel) trivial

def p908 : Point := ⟨⟨311,72087945507,137438953472,72087945507,false⟩,[(3,2),(31,1),(139,2),(43,1),(311,1)]⟩
theorem h908 : Goal false [] p908 := Table.close _ _ _ [⟨383,7,3,p907⟩] [7,0,7] (by decide +kernel) ⟨h907,trivial⟩

def p909 : Point := ⟨⟨383,1154102510223,2199023255552,1154102510223,false⟩,[(3,2),(31,1),(139,2),(13,1),(43,1),(383,1)]⟩
theorem h909 : Goal false [] p909 := Table.close _ _ _ [] [5] (by decide +kernel) trivial

def p910 : Point := ⟨⟨43,9039967443,17179869184,9039967443,false⟩,[(3,3),(31,1),(139,2),(13,1),(43,1)]⟩
theorem h910 : Goal false [[47,103,127]] p910 := Table.close _ _ _ [⟨47,4,3,p596⟩,⟨53,1,27,p597⟩,⟨71,3,9,p711⟩,⟨103,3,13,p822⟩,⟨107,2,27,p823⟩,⟨127,7,1,p875⟩,⟨191,6,3,p891⟩,⟨233,1,117,p894⟩,⟨257,1,129,p901⟩,⟨277,1,139,p906⟩,⟨311,3,39,p908⟩,⟨383,7,3,p909⟩] [3,0,3,5,3,7,3,0,3,0,0,3,13,0,5,0,0,0,7,5,0,5,7,0,11,7,0,0,0,5] (by decide +kernel) ⟨h596,h597,h711,h822,h823,h875,h891,h894,h901,h906,h908,h909,trivial⟩

abbrev state := p910.state
def paths : List (List ℕ) := [[47,103,127]]
theorem checked {T : ℚ} {R : Finset ℕ} (lo : (L:ℚ)/U≤T) (hi : T<2) (M : Model true (Core3139HighFactors.reducedForbidden false) T state R) : ∃ p∈paths, Prefix R p := h910 (by decide +kernel) lo hi M
end Core3139HighClosure.Next.F43
