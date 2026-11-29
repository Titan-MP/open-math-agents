import OddAstra2Q17x67x1663B000
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x67x1663n35 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,14178547284971385626638860295137061399,85070591730234615865843651857942052864,42535641854914156879916580885411184197,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1),(524287,1)] [1048573] [3,7,0,3,13,3,7,3,17,3,5,3,5,47,3,7,3,233,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n34 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n36 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,27043484360610477899774093759977,162259276829213363391578010288128,81130453081831433699322281279931,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(131071,1)] [142327,524287] [3,0,3,11,3,13,17,3,7,3,5,3,17,3,3,7,3,0,3,47,3,3,19,3,7,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n33 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n35 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n37 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,1730779091576944851317496511484947,10384593717069655257060992658440192,5192337274730834553952489534454841,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(1048573,1)] [] [3,7,5,5,3,3,3,5,5,233,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n38 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,865390371090617138971436698748593,5192296858534827628530496329220096,2596171113271851416914310096245779,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1),(524287,1)] [1048573] [3,0,3,5,7,3,17,3,3,5,3,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n37 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n39 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,1650604289426625376886012239,9903520314283042199192993792,4951812868279876130658036717,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(94291,1),(142327,1)] [524287] [3,0,3,281,3,5,17,3,7,3,17,3,3,7,3,3,19,3,7,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n38 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n40 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,216348906519813007017569262584251,1298074214633706907132624082305024,649046719559439021052707787752753,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(1048573,1)] [] [3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n41 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,108174556423399421890722282542569,649037107316853453566312041152512,324523669270198265672166847627707,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1),(524287,1)] [1048573] [3,0,7,17,3,3,47,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n40 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n42 (hp : ∀ e ∈ ([(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨94291,206326985836763875302500887,1237940039285380274899124224,618980957510291625907502661,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(17791,1),(63463,1),(71143,1),(94291,1)] [131071,142327,524287] [0,3,0,17,3,7,5,3,17,5,3,7,0,3,47,7,3,19,3,7,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n36 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n39 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n41 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n43 (hp : ∀ e ∈ ([(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(720763,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,226857037468839040840771643854362456823,1361129467683753853853498429727072845824,680571112406517122522314931563087370469,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(720763,1),(1048573,1)] [] [3,7,5,5,5,3,3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n44 (hp : ∀ e ∈ ([(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,113428626908594074237354617028544631037,680564733841876926926749214863536422912,340285880725782222712063851085633893111,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(720763,1)] [1048573] [3,5,0,5,13,3,3,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n43 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n45 (hp : ∀ e ∈ ([(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1),(1170751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1170751,3629714535102161626705466470404531910177,21778071482940061661655974875633165533184,10889143605306484880116399411213595730531,false⟩ := by
  apply witness_split_prime _ [(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1),(1170751,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n46 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1),(1508671,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1508671,3629715229529803148402445444899590864897,21778071482940061661655974875633165533184,10889145688589409445207336334698772594691,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1),(1508671,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n47 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,56714338053628690163256830994045789611,340282366920938463463374607431768211456,170143014160886070489770492982137368833,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1048573,1)] [1170751,1508671] [3,5,3,5,5,3,3,3,3,3,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 1170751 6 18293 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n45 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1508671 6 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n46 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n48 (hp : ∀ e ∈ ([(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(1170751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1170751,1814858998338796643419703634719738941963,10889035741470030830827987437816582766592,5444576995016389930259110904159216825889,false⟩ := by
  apply witness_split_prime _ [(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(1170751,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n49 (hp : ∀ e ∈ ([(1663,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(1508671,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1508671,1814859345552948534118724127905326377643,10889035741470030830827987437816582766592,5444578036658845602356172383715979132929,false⟩ := by
  apply witness_split_prime _ [(1663,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1),(1508671,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n50 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,28357196070395504251609982472727492409,170141183460469231731687303715884105728,85071588211186512754829947418182477227,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(524287,1)] [720763,1048573,1170751,1508671] [3,0,3,5,13,17,3,3,3,3,5,5,3,5,3,3,3,0,3,3,0,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n44 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n47 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1170751 6 18293 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n48 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1508671 6 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n49 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n51 (hp : ∀ e ∈ ([(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,216348349107633937590202726805251,1298074214633706907132624082305024,649045047322901812770608180415753,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(63463,1),(71143,1),(131071,1),(142327,1),(720763,1)] [] [3,5,5,13,3,3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n52 (hp : ∀ e ∈ ([(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1170751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1170751,3461575431660133940799034945973749,20769187434139310514121985316880384,10384726294980401822397104837921247,false⟩ := by
  apply witness_split_prime _ [(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1),(1170751,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n53 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,54087162318339963133951409195207,324518553658426726783156020576256,162261486955019889401854227585621,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(131071,1),(142327,1)] [524287,720763,1170751] [3,0,3,281,3,5,11,3,13,3,17,3,3,7,3,3,19,3,19,3,5,7,3,5,229,3,5,3,3,3,0,3,3,7,3,3,487,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n50 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n51 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1170751 6 18293 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n52 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n54 (hp : ∀ e ∈ ([(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(720763,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,28357328922889651124510235695356204159,170141183460469231731687303715884105728,85071986768668953373530707086068612477,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(720763,1),(1048573,1)] [] [3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n55 (hp : ∀ e ∈ ([(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,14178677983311649755540241778122475221,85070591730234615865843651857942052864,42536033949934949266620725334367425663,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1),(720763,1)] [1048573] [3,0,13,3,3,3,5,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n54 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n56 (hp : ∀ e ∈ ([(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(1048573,1),(1170751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1170751,453717504718026498842222164276398906841,2722258935367507707706996859454145691648,1361152514154079496526666492829196720523,false⟩ := by
  apply witness_split_prime _ [(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(1048573,1),(1170751,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n57 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,7089342066593886098171831628679510163,42535295865117307932921825928971026432,21268026199781658294515494886038530489,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(1048573,1)] [1170751] [3,3,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 1170751 6 18293 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n56 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n58 (hp : ∀ e ∈ ([(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1),(1170751,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1170751,226858968708997808448712804775614433779,1361129467683753853853498429727072845824,680576906126993425346138414326843301337,false⟩ := by
  apply witness_split_prime _ [(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1),(1170751,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n59 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,3544674413768339219827532359793256497,21267647932558653966460912964485513216,10634023241305017659482597079379769491,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1),(524287,1)] [720763,1048573,1170751] [3,0,13,17,3,3,47,3,3,3,5,5,5,7,0,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n55 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1048573 1 524287 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n57 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 1170751 6 18293 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n58 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n60 (hp : ∀ e ∈ ([(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,27043733648386570247860888746283,162259276829213363391578010288128,81131200945159710743582666238849,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(131071,1),(720763,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n61 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨131071,6760942792341483233090907002831,40564819207303340847894502572032,20282828377024449699272721008493,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(131071,1)] [142327,524287,720763] [3,0,11,3,5,3,17,3,7,0,3,47,3,19,3,19,3,7,3,5,229,3,5,3,7,3,0,3,7,3,3,487,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n53 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n59 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n60 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n62 (hp : ∀ e ∈ ([(1663,1),(2143,1),(63463,1),(71143,1),(142327,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,865398348289050012873592305151747,5192296858534827628530496329220096,2596195044867150038620776915455241,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(63463,1),(71143,1),(142327,1),(524287,1),(720763,1)] [] [5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n63 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(142327,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,216349887239705993328882685511879,1298074214633706907132624082305024,649049661719117979986648056535637,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(142327,1),(524287,1)] [720763] [3,17,3,3,5,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n62 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n64 (hp : ∀ e ∈ ([(1663,1),(2143,1),(63463,1),(71143,1),(142327,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,1650619504754170927132643581,9903520314283042199192993792,4951858514262512781397930743,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(63463,1),(71143,1),(142327,1),(720763,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n65 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(142327,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨142327,412655448713597692349577017,2475880078570760549798248448,1237966346140793077048731051,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(63463,1),(71143,1),(142327,1)] [524287,720763] [3,0,281,3,3,17,3,7,3,19,19,3,7,3,229,3,5,3,0,3,7,3,3,487,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n63 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n64 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n66 (hp : ∀ e ∈ ([(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(524287,1),(720763,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨720763,108175553580209579201655909988651,649037107316853453566312041152512,324526660740628737604967729965953,false⟩ := by
  apply witness_split_prime _ [(1663,1),(2143,1),(17791,1),(63463,1),(71143,1),(524287,1),(720763,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x67x1663n67 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(524287,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨524287,27043925916246455889003153709007,162259276829213363391578010288128,81131777748739367667009461127021,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1),(524287,1)] [720763] [17,47,3,5,0,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 720763 2 180191 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n66 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n68 (hp : ∀ e ∈ ([(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨71143,51582293507652213175232561,309485009821345068724781056,154746880522956639525697683,false⟩ := by
  apply witness_split_prime _ [(11,1),(1663,1),(2143,1),(16381,1),(17791,1),(63463,1),(71143,1)] [94291,131071,142327,524287] [0,3,0,5,3,17,5,3,7,3,0,3,47,7,3,19,3,19,3,3,7,3,3,229,3,3,3,0,3,7,7,3,487,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 94291 2 23573 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n42 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 131071 17 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n61 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 142327 3 17791 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n65 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 524287 19 1 (by decide) (by decide)]
    exact OddAstra2Q17x67x1663n67 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x67x1663n69 (hp : ∀ e ∈ ([(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1),(1048573,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨1048573,28357266878727954984079494253673715487,170141183460469231731687303715884105728,85071800636183864952238482761021146461,false⟩ := by
  apply witness_split_prime _ [(1663,1),(8893,1),(16381,1),(63463,1),(94291,1),(131071,1),(142327,1),(1048573,1)] [] [3,5,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
