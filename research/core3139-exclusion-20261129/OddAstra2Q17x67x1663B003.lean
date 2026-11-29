import OddAstra2Q17x67x1663B002
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n105 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,3544705362596277125695633533809419619,21267647932558653966460912964485513216,10634116087788831377086900601428258857,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1),(142327,1),(524287,1)] [720763] [3,17,3,5,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n104 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n106 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,6761001822658729142045546683037,40564819207303340847894502572032,20283005467976187426136640049111,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(131071,1),(142327,1)] [349051,524287] [3,0,281,3,11,3,3,17,3,19,5,3,19,3,7,3,229,3,3,3,0,3,7,3,487,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n103 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n105 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n107 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(131071,1),(349051,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1772360056325235424248660275519445079,10633823966279326983230456482242756608,5317080168975706272745980826558335237,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(131071,1),(349051,1),(524287,1)] [] [17,47,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n108 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(131071,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,3380514978104044968211419080617,20282409603651670423947251286016,10141544934312134904634257241851,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(131071,1),(349051,1)] [524287] [0,3,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n107 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n109 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,443091283494701401302992518636684427,2658455991569831745807614120560689152,1329273850484104203908977555910053281,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1),(131071,1),(524287,1)] [] [17,47,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n110 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,845131165744528094923186191221,5070602400912917605986812821504,2535393497233584284769558573663,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1),(131071,1)] [142327,349051,524287] [3,0,11,3,5,3,0,3,3,19,5,3,3,19,3,7,3,229,3,3,3,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n106 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n108 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n109 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n111 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(71143,1),(142327,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,206330384388512688298424719,1237940039285380274899124224,618991153165538064895274157,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(71143,1),(142327,1),(349051,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n112 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,51582743876667829970363747,309485009821345068724781056,154748231630003489911091241,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(71143,1),(142327,1)] [349051] [3,281,3,3,5,19,7,3,229,3,3,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n111 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n113 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,25791479260126534231152727,154742504910672534362390528,77374437780379602693458181,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(71143,1),(349051,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n114 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,6447888287603879537984651,38685626227668133590597632,19343664862811638613953953,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(71143,1)] [94291,131071,142327,349051] [0,3,5,3,3,0,3,7,3,3,5,3,19,3,7,3,229,3,3,3,3,0,0,3,7,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n101 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n110 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n112 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n113 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n115 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1772358797144938808387124492364594423,10633823966279326983230456482242756608,5317076391434816425161373477093783269,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1),(142327,1),(524287,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n116 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,3380512576403646873538967192329,20282409603651670423947251286016,10141537729210940620616901576987,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(131071,1),(142327,1)] [524287] [3,0,281,11,3,17,3,3,19,5,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n115 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n117 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,422567041016794294316129513857,2535301200456458802993406410752,1267701123050382882948388541571,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(94291,1),(131071,1)] [142327] [3,11,17,3,0,3,3,3,5,5,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n116 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n118 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25791460936466852877745399,154742504910672534362390528,77374382809400558633236197,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(94291,1),(142327,1)] [] [3,281,17,3,3,5,5,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n119 (hp : ∀ e ∈ ([(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,3223955268646720436375167,19342813113834066795298816,9671865805940161309125501,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(8893,1),(16381,1),(17791,1),(94291,1)] [131071,142327] [0,3,17,0,3,7,3,3,5,3,5,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n117 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n118 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n120 (hp : ∀ e ∈ ([(1663,1),(2143,1),(8893,1),(16381,1),(131071,1),(142327,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,3380538743372879091813578492299,20282409603651670423947251286016,10141616230118637275440735476897,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(8893,1),(16381,1),(131071,1),(142327,1),(349051,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n121 (hp : ∀ e ∈ ([(1663,1),(2143,1),(7933,1),(16381,1),(131071,1),(142327,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,3380539788863092369299917077579,20282409603651670423947251286016,10141619366589277107899751232737,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(7933,1),(16381,1),(131071,1),(142327,1),(391291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n122 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,845137107078757970007042810287,5070602400912917605986812821504,2535411321236273910021128430861,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(131071,1),(142327,1)] [349051,391291] [3,281,11,3,5,5,19,7,3,229,3,3,3,0,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n120 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n121 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n123 (hp : ∀ e ∈ ([(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(131071,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,422570311910929703587199722867,2535301200456458802993406410752,1267710935732789110761599168601,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(131071,1),(349051,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n124 (hp : ∀ e ∈ ([(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(131071,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,422570442598124574692186477107,2535301200456458802993406410752,1267711327794373724076559431321,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(7933,1),(16381,1),(17791,1),(131071,1),(391291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n125 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,105642880634301172963635140471,633825300114114700748351602688,316928641902903518890905421413,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1),(131071,1)] [142327,349051,391291] [3,11,0,3,3,3,5,5,3,19,7,229,3,3,3,3,0,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n122 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n123 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n124 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n126 (hp : ∀ e ∈ ([(1663,1),(2143,1),(8893,1),(16381,1),(142327,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,25791660576121942243620469,154742504910672534362390528,77374981728365826730861407,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(8893,1),(16381,1),(142327,1),(349051,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n127 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,6447933616732595082108497,38685626227668133590597632,19343800850197785246325491,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(142327,1)] [349051] [3,281,3,5,5,19,7,229,3,3,0,3,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 349051 2 87263 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n126 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n128 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,805997365048723004811401,4835703278458516698824704,2417992095146169014434203,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(7933,1),(8893,1),(16381,1),(17791,1)] [63463,71143,94291,131071,142327] [7,3,0,3,7,3,0,3,181,3,7,3,3,0,3,5,3,0,3,5,3,5,3,19,3,5,3,7,3,5,3,229,3,3,3,0,3,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 63463 3 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n91 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n114 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n119 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n125 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n127 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n129 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(71167,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,108178497638781736872195094745449,649037107316853453566312041152512,324535492916345210616585284236347,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(71167,1),(94291,1),(131071,1)] [] [3,11,17,317,3,5,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n130 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,825342735149512377811988119,4951760157141521099596496896,2476028205448537133435964357,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(71167,1),(94291,1)] [131071] [0,3,17,317,5,5,3,7,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n129 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n131 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,27044911230541641124691168493647,162259276829213363391578010288128,81134733691624923374073505480941,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(71167,1),(131071,1)] [] [3,11,317,3,5,3,3,3,3,19,7,229,3,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n132 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(71167,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71167,206337872073468891857780657,1237940039285380274899124224,619013616220406675573341971,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(71167,1)] [94291,131071] [0,317,5,5,3,7,3,3,7,3,229,0,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n130 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n131 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n133 (hp : ∀ e ∈ ([(139,1),(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,211289097078570986907346356733,1267650600228229401496703205376,633867291235712960722039070199,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(131071,1)] [] [3,11,17,5,3,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n134 (hp : ∀ e ∈ ([(139,1),(1663,1),(16381,1),(63463,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,1612020180501949225285123,9671406556917033397649408,4836060541505847675855369,false⟩ := by
  apply witness_split_prime _ [(139,1),(1663,1),(16381,1),(63463,1),(71143,1),(94291,1)] [131071] [0,17,5,5,7,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n133 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n135 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,52822834474479577842709014299,316912650057057350374175801344,158468503423438733528127042897,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1)] [] [5,3,3,7,229,3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n136 (hp : ∀ e ∈ ([(139,1),(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,403009319181814267402469,2417851639229258349412352,1209027957545442802207407,false⟩ := by
  apply witness_split_prime _ [(139,1),(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1)] [71167,94291,131071] [0,5,5,7,3,3,7,3,229,0,3,7,3,0,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 71167 9 139 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n132 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n134 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n135 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n137 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(71167,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,13522502277127559788094836843699,81129638414606681695789005144064,40567506831382679364284510531097,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(71167,1),(94291,1),(131071,1)] [] [3,11,17,317,3,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n138 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(71167,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,103169292041165168405633869,618970019642690137449562112,309507876123495505216901607,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(71167,1),(94291,1)] [131071] [0,17,317,5,7,3,3,7] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n137 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n139 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3380661422391617088425826313397,20282409603651670423947251286016,10141984267174851265277478940191,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(71167,1),(131071,1)] [] [317,3,3,3,7,229,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
