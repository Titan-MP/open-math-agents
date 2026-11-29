import OddAstra2Q17x67x1663B001
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n70 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,14178646961201216638935091599512700853,85070591730234615865843651857942052864,42535940883603649916805274798538102559,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1),(524287,1)] [1048573] [3,0,3,5,13,7,3,3,3,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n69 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n71 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,27043674478293790688945351686219,162259276829213363391578010288128,81131023434881372066836055058657,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1)] [524287] [3,0,3,281,3,11,3,13,17,3,7,3,7,3,3,19,3,5,3,7,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n70 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n72 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1772343322677572387693791161528947149,10633823966279326983230456482242756608,5317029968032717163081373484586841447,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1),(131071,1),(524287,1)] [] [7,47,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n73 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3380483061143176137676103282227,20282409603651670423947251286016,10141449183429528413028309846681,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1),(131071,1)] [142327,524287] [3,0,11,3,17,3,3,7,0,3,47,3,19,3,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n71 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n72 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n74 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,108175316898484154686659074848843,649037107316853453566312041152512,324525950695452464059977224546529,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(142327,1),(524287,1)] [] [3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n75 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,206328436330643625889367989,1237940039285380274899124224,618985308991930877668103967,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(142327,1)] [524287] [3,0,281,3,17,3,3,7,3,19,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n74 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n76 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,25791235751182001645490637,154742504910672534362390528,77373707253546004936471911,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(17791,1),(63463,1),(94291,1)] [131071,142327] [0,3,17,3,5,3,0,3,7,3,3,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n73 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n75 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n77 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(524287,1),(782581,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨782581,28357485957177393179587325008005072673,170141183460469231731687303715884105728,85072457871532179538761975024015218019,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(524287,1),(782581,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n78 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(391291,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,14178761096512564647792246412457385103,85070591730234615865843651857942052864,42536283289537693943376739237372155309,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(391291,1),(524287,1)] [782581] [0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 782581 1 391291 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n77 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n79 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,27043892174539068578454637273969,162259276829213363391578010288128,81131676523617205735363911821907,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(63463,1),(131071,1),(142327,1),(391291,1)] [524287] [0,3,3,7,19,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n78 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n80 (hp : ∀ e ∈ ([(1663,1),(2143,1),(8893,1),(63463,1),(131071,1),(142327,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,14178777660460299708935448452199758287,85070591730234615865843651857942052864,42536332981380899126806345356599274861,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(8893,1),(63463,1),(131071,1),(142327,1),(524287,1),(720763,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n81 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,3544699333090075190947353557341770659,21267647932558653966460912964485513216,10634097999270225572842060672025311977,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1),(142327,1),(524287,1)] [720763] [3,3,3,5,5,0,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n80 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n82 (hp : ∀ e ∈ ([(1663,1),(2143,1),(8893,1),(63463,1),(131071,1),(142327,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,27043923767822394430789717182001,162259276829213363391578010288128,81131771303467183292369151546003,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(8893,1),(63463,1),(131071,1),(142327,1),(720763,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n83 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,6760990322266383089695822244957,40564819207303340847894502572032,20282970966799149269087466734871,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(131071,1),(142327,1)] [391291,524287,720763] [3,0,281,3,11,3,3,7,3,19,5,3,19,3,7,3,229,3,5,3,0,3,0,3,7,3,487,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n79 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n81 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n82 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n84 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(131071,1),(391291,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1772357589691731278315933420391277399,10633823966279326983230456482242756608,5317072769075193834947800261173832197,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(131071,1),(391291,1),(524287,1)] [] [47,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n85 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(131071,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,3380510273365029608431895927977,20282409603651670423947251286016,10141530820095088825295687783931,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(131071,1),(391291,1)] [524287] [0,3,7,19,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n84 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n86 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,443090529801130690045770424014188747,2658455991569831745807614120560689152,1329271589403392070137311272042566241,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1),(131071,1),(524287,1)] [] [47,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n87 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,845129728185384512768331894581,5070602400912917605986812821504,2535389184556153538304995683743,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1),(131071,1)] [142327,391291,524287] [3,0,11,3,3,7,0,3,47,3,19,3,5,3,3,19,3,7,3,229,3,3,3,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n83 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n85 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n86 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n88 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(63463,1),(142327,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,206330097233858508582788239,1237940039285380274899124224,618990291701575525748364717,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(63463,1),(142327,1),(391291,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n89 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,51582656134967941723919267,309485009821345068724781056,154747968404903825171757801,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(63463,1),(142327,1)] [391291] [3,281,3,7,3,5,19,7,3,229,3,3,3,0,3,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n88 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n90 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(391291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨391291,25791443365542565544108887,154742504910672534362390528,77374330096627696632326661,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(391291,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n91 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨63463,6447877319814333550276811,38685626227668133590597632,19343631959443000650830433,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(8893,1),(16381,1),(17791,1),(63463,1)] [71143,94291,131071,142327,391291] [3,0,3,5,3,3,0,3,3,7,3,0,3,5,5,3,19,3,7,3,229,3,3,3,3,0,0,3,7,7,3,487] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 71143 3 8893 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n68 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n76 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n87 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n89 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 391291 2 97823 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n90 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n92 (hp : ∀ e ∈ ([(1663,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(1015423,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,3629732760018482820881015632545889500277,21778071482940061661655974875633165533184,10889198280055448462643046897637668500831,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(1015423,1),(1048573,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n93 (hp : ∀ e ∈ ([(1663,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1),(1015423,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1015423,1814868110805647582677834583706224333863,10889035741470030830827987437816582766592,5444604332416942748033503751118673001589,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1),(1015423,1)] [1048573] [3,0,5,13,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n92 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n94 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,28357315114220009018949833727408716767,170141183460469231731687303715884105728,85071945342660027056849501182226150301,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(1048573,1)] [] [3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n95 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,14178671078970244197130911701371229173,85070591730234615865843651857942052864,42536013236910732591392735104113687519,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1),(524287,1)] [1015423,1048573] [3,0,3,5,13,7,17,3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1015423 7 7933 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n93 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n94 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n96 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,27043720479375311989675333741579,162259276829213363391578010288128,81131161438125935969026001224737,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(131071,1),(142327,1)] [524287] [3,0,281,3,11,3,17,3,7,3,17,3,19,5,3,7,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n95 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n97 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1772346337419882485481714994899741709,10633823966279326983230456482242756608,5317039012259647456445144984699225127,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1),(131071,1),(524287,1)] [] [7,17,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n98 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3380488811318767174241808389107,20282409603651670423947251286016,10141466433956301522725425167321,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1),(131071,1)] [142327,524287] [3,0,11,3,17,3,5,3,17,0,3,47,3,19,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n96 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n97 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n99 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,108175500903863129121856945482763,649037107316853453566312041152512,324526502711589387365570836448289,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(142327,1),(524287,1)] [] [3,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n100 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,206328787293721051870172149,1237940039285380274899124224,618986361881163155610516447,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(71143,1),(94291,1),(142327,1)] [524287] [3,0,281,3,17,3,3,17,3,19,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n99 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n101 (hp : ∀ e ∈ ([(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,25791279621874916451707917,154742504910672534362390528,77373838865624749355123751,false⟩ := by
  apply witness_split_prime _ [(1663,1),(7933,1),(16381,1),(17791,1),(71143,1),(94291,1)] [131071,142327] [0,3,17,3,5,3,0,3,7,3,3,5,3,7,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n98 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n100 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n102 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(71143,1),(131071,1),(142327,1),(349051,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,14178780829441952797877526335442418063,85070591730234615865843651857942052864,42536342488325858393632579006327254189,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(71143,1),(131071,1),(142327,1),(349051,1),(524287,1)] [] [499,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n103 (hp : ∀ e ∈ ([(1663,1),(2143,1),(16381,1),(71143,1),(131071,1),(142327,1),(349051,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨349051,27043929812186746567962826344049,162259276829213363391578010288128,81131789436560239703888479032147,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(16381,1),(71143,1),(131071,1),(142327,1),(349051,1)] [524287] [0,3,3,17,19,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n102 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n104 (hp : ∀ e ∈ ([(1663,1),(2143,1),(7933,1),(71143,1),(131071,1),(142327,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,14178801778451645697885920566116391567,85070591730234615865843651857942052864,42536405335354937093657761698349174701,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(7933,1),(71143,1),(131071,1),(142327,1),(524287,1),(720763,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
