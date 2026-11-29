import OddNextQ17x61x4861B000
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddNextQ17x61x4861n24 (hp : ∀ e ∈ ([(16381,1),(71167,1),(131071,1),(142327,1),(1048573,1),(2371801,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2371801,54086626683828415008099081944407,324518553658426726783156020576256,162259880051485245024297245833221,false⟩ := by
  apply witness_split_prime _ [(16381,1),(71167,1),(131071,1),(142327,1),(1048573,1),(2371801,1)] [4194271] [3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n23 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n25 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(1048573,1),(4194271,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨4194271,865386185480003867924088730177507,5192296858534827628530496329220096,2596158556440011603772266190532521,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(1048573,1),(4194271,1)] [] [3,3,313,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n26 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,27043324743930372399083949023107,162259276829213363391578010288128,81129974231791117197251847069321,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(1048573,1)] [2277343,2371801,4194271] [3,7,3,5,3,5,3,3,0,3,0,3,13,233,3,991,3,0,37,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n22 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2371801 1 1185901 (by decide) (by decide)]
    exact OddNextQ17x61x4861n24 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 4194271 5 131071 (by decide) (by decide)]
    exact OddNextQ17x61x4861n25 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n27 (hp : ∀ e ∈ ([(16381,1),(131071,1),(142327,1),(524287,1),(2277343,1),(2371801,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2371801,865386472241741874017533652820157,5192296858534827628530496329220096,2596159416725225622052600958460471,false⟩ := by
  apply witness_split_prime _ [(16381,1),(131071,1),(142327,1),(524287,1),(2277343,1),(2371801,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n28 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(524287,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,432693418553223449243535682973857,2596148429267413814265248164610048,1298080255659670347730607048921571,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(524287,1),(2277343,1)] [2371801] [13,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2371801 1 1185901 (by decide) (by decide)]
    exact OddNextQ17x61x4861n27 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n29 (hp : ∀ e ∈ ([(16381,1),(71167,1),(131071,1),(142327,1),(524287,1),(2371801,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2371801,27043339132501359675817747906333,162259276829213363391578010288128,81130017397504079027453243718999,false⟩ := by
  apply witness_split_prime _ [(16381,1),(71167,1),(131071,1),(142327,1),(524287,1),(2371801,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n30 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,13521675267264199205967087061633,81129638414606681695789005144064,40565025801792597617901261184899,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1),(524287,1)] [1048573,2277343,2371801] [3,7,0,3,3,5,3,13,3,5,3,0,7,3,13,3,233,3,991,0,37] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n26 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n28 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2371801 1 1185901 (by decide) (by decide)]
    exact OddNextQ17x61x4861n29 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n31 (hp : ∀ e ∈ ([(16381,1),(131071,1),(142327,1),(2277343,1),(2371801,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2371801,1650596852948369641088819011,9903520314283042199192993792,4951790558845108923266457033,false⟩ := by
  apply witness_split_prime _ [(16381,1),(131071,1),(142327,1),(2277343,1),(2371801,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n32 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(2277343,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨2277343,825298774436946651821494111,4951760157141521099596496896,2475896323310839955464482333,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(131071,1),(142327,1),(2277343,1)] [2371801] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 2371801 1 1185901 (by decide) (by decide)]
    exact OddNextQ17x61x4861n31 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n33 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,25790598026012850225100159,154742504910672534362390528,77371794078038550675300477,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(131071,1),(142327,1)] [499711,524287,2277343] [3,0,3,7,281,3,5,3,11,3,13,3,3,5,3,0,29,3,7,3,3,19,3,233,3,0,3,991,37] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n16 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n30 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 2277343 5 71167 (by decide) (by decide)]
    exact OddNextQ17x61x4861n32 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n34 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,27692503689342098035988299732978681,166153499473114484112975882535043072,83077511068026294107964899198936043,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1),(1048573,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n35 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,13846265049523591159598995684710739,83076749736557242056487941267521536,41538795148570773478796987054132217,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1),(524287,1)] [1048573] [3,0,53,13,5,3,7,3,47,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n34 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n36 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,26409705084283209691636442797,158456325028528675187087900672,79229115252849629074909328391,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(499711,1)] [524287] [0,3,53,3,13,5,3,7,3,47,3,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n35 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n37 (hp : ∀ e ∈ ([(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,3380439344040591422232623023531,20282409603651670423947251286016,10141318032121774266697869070593,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(1048573,1)] [] [3,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n38 (hp : ∀ e ∈ ([(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,1690221283943997752171832792889,10141204801825835211973625643008,5070663851831993256515498378667,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1),(524287,1)] [1048573] [3,0,13,5,3,7,3,47,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n37 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n39 (hp : ∀ e ∈ ([(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,3223847404082111042562247,19342813113834066795298816,9671542212246333127686741,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(17791,1),(19441,1),(71167,1),(131071,1)] [142327,499711,524287] [3,0,3,11,3,13,317,3,5,3,29,3,7,0,3,47,3,3,19,3,3,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddNextQ17x61x4861n33 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n36 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n38 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n40 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,1690217309466511182828908427967,10141204801825835211973625643008,5070651928399533548486725283901,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(1048573,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n41 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,845109460693980055286393901973,5070602400912917605986812821504,2535328382081940165859181705919,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(142327,1),(499711,1),(524287,1)] [1048573] [3,0,53,3,5,5,3,7,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n40 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n42 (hp : ∀ e ∈ ([(16381,1),(19441,1),(71167,1),(142327,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,1611921448927743879375979,9671406556917033397649408,4835764346783231638127937,false⟩ := by
  apply witness_split_prime _ [(16381,1),(19441,1),(71167,1),(142327,1),(499711,1)] [524287] [0,3,53,3,5,7,19,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n41 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n43 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,206325768048846597638561917,1237940039285380274899124224,618977304146539792915685751,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(1048573,1)] [] [3,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n44 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,103162982408497678403057023,618970019642690137449562112,309488947225493035209171069,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(142327,1),(524287,1)] [1048573] [3,0,3,5,5,3,7,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddNextQ17x61x4861n43 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n45 (hp : ∀ e ∈ ([(61,1),(16381,1),(19441,1),(71167,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,196768148759167552129,1180591620717411303424,590304446277502656387,false⟩ := by
  apply witness_split_prime _ [(61,1),(16381,1),(19441,1),(71167,1),(142327,1)] [499711,524287] [3,0,281,3,317,3,5,29,3,7,3,19,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 499711 13 61 (by decide) (by decide)]
    exact OddNextQ17x61x4861n42 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n44 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddNextQ17x61x4861n46 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(71167,1),(499711,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,105639424811923241293642344109,633825300114114700748351602688,316918274435769723880927032327,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(71167,1),(499711,1),(524287,1)] [] [5,7,47] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddNextQ17x61x4861n47 (hp : ∀ e ∈ ([(16381,1),(17791,1),(19441,1),(71167,1),(499711,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨499711,201491596800842365524307,1208925819614629174706176,604474790402527096572921,false⟩ := by
  apply witness_split_prime _ [(16381,1),(17791,1),(19441,1),(71167,1),(499711,1)] [524287] [0,5,7,47,19] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddNextQ17x61x4861n46 (extend_primes _ _ hpr hp (by decide +kernel))
end Core3139OddNext
