import OddAstra2Q43x61x103B005
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q43x61x103n420 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,845922205687764029931192617873,5070602400912917605986812821504,2537766617063292089793577853619,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1),(16381,1),(17791,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n421 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6609138698813962124694270917,39614081257132168796771975168,19827416096441886374082812751,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n420 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n422 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,422986923068706133274305520603,2535301200456458802993406410752,1268960769206118399822916561809,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n423 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3304771081251765079260776087,19807040628566084398385987584,9914313243755295237782328261,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(8191,1),(15583,1)] [16381,17791] [3,0,3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n421 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n422 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n424 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,26436765332088884205640172297,158456325028528675187087900672,79310295996266652616920516891,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n425 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,206548838241827604102298013,1237940039285380274899124224,619646514725482812306894039,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n424 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n426 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13219189599849829102521131267,79228162514264337593543950336,39657568799549487307563393801,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n427 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,103280723645614425566322143,618970019642690137449562112,309842170936843276698966429,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1),(8191,1)] [8863,12241,15583,16381,17791] [3,0,0,5,3,0,0,3,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n410 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n419 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n423 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n425 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n426 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n428 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3304345981402040249043264167,19807040628566084398385987584,9913037944206120747129792501,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n429 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,25816654005670484774156243,154742504910672534362390528,77449962017011454322468729,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(8863,1),(12241,1),(15583,1)] [17791] [3,5,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n428 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n430 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,103267438422819328838097263,618970019642690137449562112,309802315268457986514291789,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n431 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,806822210149619847591227,4835703278458516698824704,2420466630448859542773681,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(8863,1),(12241,1)] [15583,17791] [3,5,3,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n429 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n430 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n432 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,1652307961127513141442187727,9903520314283042199192993792,4956923883382539424326563181,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n433 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,12909381518561313397811483,77371252455336267181195264,38728144555683940193434449,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(5503,1),(6121,1),(8863,1),(15583,1)] [17791] [3,5,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n432 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n434 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,403444060805965451115587,2417851639229258349412352,1210332182417896353346761,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(5503,1),(6121,1),(8863,1)] [12241,15583] [3,0,5,3,0,17,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n431 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n433 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n435 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,806861464466966521769297,4835703278458516698824704,2420584393400899565307891,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(12241,1),(15583,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n436 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,25216038836899999749833,151115727451828646838272,75648116510699999249499,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(12241,1)] [15583] [3,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n435 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n437 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,403463689568033827281257,2417851639229258349412352,1210391068704101481843771,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(5503,1),(6121,1),(15583,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n438 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨6121,12609049401247030346273,75557863725914323419136,37827148203741091038819,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(5503,1),(6121,1)] [8191,8863,12241,15583] [0,0,5,29,3,3,0,0,17,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n427 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n434 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n436 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n437 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n439 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13535439306171278495157860574167,81129638414606681695789005144064,40606317918513835485473581722501,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n440 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,105751563349885206611598146243,633825300114114700748351602688,317254690049655619834794438729,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(3061,1),(5503,1),(8863,1),(15583,1),(16381,1)] [17791] [3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n439 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n441 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6768132797561134372372751111837,40564819207303340847894502572032,20304398392683403117118253335511,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n442 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,52879009547580106669653892673,316912650057057350374175801344,158637028642740320008961678019,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(15583,1)] [16381,17791] [3,5,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n440 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n441 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n443 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,423009622159110096075330687263,2535301200456458802993406410752,1269028866477330288225992061789,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n444 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304948427863318720390701227,19807040628566084398385987584,9914845283589956161172103681,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1),(16381,1)] [17791] [3,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n443 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n445 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,211517722672930272691107603893,1267650600228229401496703205376,634553168018790818073322811679,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n446 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1652575091424726429321789497,9903520314283042199192993792,4957725274274179287965368491,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1),(8863,1)] [15583,16381,17791] [3,5,0,5,3,3,0,17,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n442 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n444 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n445 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n447 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,423030202844346625652569940093,2535301200456458802993406410752,1269090608533039876957709820279,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n448 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3305109223504253890489979297,19807040628566084398385987584,9915327670512761671469937891,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(15583,1),(16381,1)] [17791] [3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n447 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n449 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8191,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1652655494153186228985008267,9903520314283042199192993792,4957966482459558686955024801,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(823,1),(3061,1),(5503,1),(8191,1),(15583,1)] [16381] [3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n448 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n450 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103291291269111958202439833,618970019642690137449562112,309873873807335874607319499,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(16381,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n451 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,51648798411897689374042163,309485009821345068724781056,154946395235693068122126489,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1),(8191,1)] [8863,15583,16381] [3,0,5,3,3,0,0,17,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n446 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n449 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n450 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n452 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,201754986134138252877767,1208925819614629174706176,605264958402414758633301,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(487,1),(823,1),(3061,1),(5503,1),(8863,1)] [] [5,3,3,17,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n453 (hp : ∀ e ∈ ([(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨5503,6305554683420545644493,37778931862957161709568,18916664050261636933479,false⟩ := by
  apply witness_split_prime _ [(139,1),(127,1),(191,1),(277,1),(487,1),(823,1),(3061,1),(5503,1)] [6121,8191,8863] [0,5,0,3,29,3,3,0,3,17,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 6121 1 3061 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n438 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n451 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n452 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n454 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8863,1),(11953,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6608501168841998265307771547,39614081257132168796771975168,19825503506525994795923314641,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8863,1),(11953,1),(12241,1),(15583,1),(16381,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n455 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(8191,1),(8863,1),(11953,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,3304452296806349294373723017,19807040628566084398385987584,9913356890419047883121169051,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(8191,1),(8863,1),(11953,1),(12241,1),(15583,1)] [16381] [3,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n454 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n456 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8863,1),(11953,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,206528914151707190862150083,1237940039285380274899124224,619586742455121572586450249,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8863,1),(11953,1),(12241,1),(16381,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n457 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(11953,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,103270760992407887207854913,618970019642690137449562112,309812282977223661623564739,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(11953,1),(12241,1)] [15583,16381] [3,5,0,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n455 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n456 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n458 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(6121,1),(8863,1),(11953,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304520517480750868552313507,19807040628566084398385987584,9913561552442252605656940521,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(6121,1),(8863,1),(11953,1),(15583,1),(16381,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n459 (hp : ∀ e ∈ ([(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(11953,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1652361123172262399384164577,9903520314283042199192993792,4957083369516787198152493731,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(11953,1),(15583,1)] [16381] [3,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n458 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n460 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(11953,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103272893025292028042416523,618970019642690137449562112,309818679075876084127249569,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(11953,1),(16381,1)] [] [3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n461 (hp : ∀ e ∈ ([(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,51639598728415054129505753,309485009821345068724781056,154918796185245162388517259,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(11953,1)] [12241,15583,16381] [3,0,0,3,0,17,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n457 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n459 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n460 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n462 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,422955685156807798790085688487,2535301200456458802993406410752,1268867055470423396370257065461,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1),(16381,1),(17791,1)] [] [5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n463 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,3304527021347663651948845523,19807040628566084398385987584,9913581064042990955846536569,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(8863,1),(12241,1),(15583,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n462 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n464 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(12241,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,211490752525450990775263529357,1267650600228229401496703205376,634472257576352972325790588071,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(12241,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n465 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,1652364375304237407552224753,9903520314283042199192993792,4957093125912712222656674259,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(8191,1),(8863,1),(12241,1),(15583,1)] [16381,17791] [3,5,0,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n463 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n464 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n466 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13218213352458794712877605743,79228162514264337593543950336,39654640057376384138632817229,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n467 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103273096284175845376313147,618970019642690137449562112,309819288852527536128939441,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8863,1),(12241,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n466 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n468 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(12241,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6609510137964103992013947173,39614081257132168796771975168,19828530413892311976041841519,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(12241,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n469 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,51639700364061067668480617,309485009821345068724781056,154919101092183203005441851,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(8191,1),(8863,1),(12241,1)] [15583,16381,17791] [3,5,0,3,0,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n465 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n467 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n468 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n470 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,211495118768468306216331549647,1267650600228229401496703205376,634485356305404918648994648941,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n471 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1652398488495143306394811163,9903520314283042199192993792,4957195465485429919184433489,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(6121,1),(8863,1),(15583,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n470 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n472 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,105754014885081734705938082117,633825300114114700748351602688,317262044655245204117814246351,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n473 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,826249680682725036486166793,4951760157141521099596496896,2478749042048175109458500379,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(823,1),(6121,1),(8191,1),(8863,1),(15583,1)] [16381,17791] [3,5,0,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n471 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n472 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n474 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6609646591814417321911920983,39614081257132168796771975168,19828939775443251965735762949,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n475 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,51640766469687145621143107,309485009821345068724781056,154922299409061436863429321,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8863,1),(16381,1)] [17791] [3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n474 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n476 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,3305025043254495591464534813,19807040628566084398385987584,9915075129763486774393604439,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n477 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,25821959474586863426090177,154742504910672534362390528,77465878423760590278270531,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(487,1),(823,1),(6121,1),(8191,1),(8863,1)] [11953,12241,15583,16381,17791] [3,5,0,0,3,0,17,5,3,3,67,3,0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [take_form _ 11953 1 5977 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n461 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n469 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n473 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n475 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n476 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n478 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(11953,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,206538962402034696997659113,1237940039285380274899124224,619616887206104090992977339,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(11953,1),(12241,1),(15583,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n479 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(8191,1),(11953,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,103275785424276063922094243,618970019642690137449562112,309827356272828191766282729,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(8191,1),(11953,1),(12241,1),(15583,1)] [16381] [3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n478 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n480 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(11953,1),(12241,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,6454756766334524638250657,38685626227668133590597632,19364270299003573914751971,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(11953,1),(12241,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n481 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(11953,1),(12241,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨12241,3227575402786526543673227,19342813113834066795298816,9682726208359579631019681,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(8191,1),(11953,1),(12241,1)] [15583,16381] [3,0,3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n479 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n480 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n482 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(6121,1),(11953,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103277917560889991040165953,618970019642690137449562112,309833752682669973120497859,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(6121,1),(11953,1),(15583,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n483 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(11953,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,51642111149578775203589483,309485009821345068724781056,154926333448736325610768449,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(823,1),(6121,1),(8191,1),(11953,1),(15583,1)] [16381] [3,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n482 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n484 (hp : ∀ e ∈ ([(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1),(11953,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨11953,1613919536022900822957587,9671406556917033397649408,4841758608068702468872761,false⟩ := by
  apply witness_split_prime _ [(127,1),(191,1),(277,1),(487,1),(823,1),(6121,1),(8191,1),(11953,1)] [12241,15583] [0,3,0,17] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 12241 1 6121 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n481 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 15583 5 487 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n483 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n485 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(12241,1),(15583,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,13218856458133336371979435373,79228162514264337593543950336,39656569374400009115938306119,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(12241,1),(15583,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n486 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(12241,1),(15583,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,103278120829662961930478417,618970019642690137449562112,309834362488988885791435251,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(12241,1),(15583,1),(16381,1)] [17791] [3,3,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n485 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n487 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(12241,1),(15583,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,6609831710430996778150513103,39614081257132168796771975168,19829495131292990334451539309,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(12241,1),(15583,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q43x61x103n488 (hp : ∀ e ∈ ([(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(12241,1),(15583,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨15583,51642212790169667369058587,309485009821345068724781056,154926638370509002107175761,false⟩ := by
  apply witness_split_prime _ [(139,1),(43,1),(127,1),(191,1),(277,1),(823,1),(8191,1),(12241,1),(15583,1)] [16381,17791] [3,0,3,5,3,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n486 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 17791 7 139 (by decide) (by decide)]
    exact OddAstra2Q43x61x103n487 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q43x61x103n489 (hp : ∀ e ∈ ([(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1),(16381,1),(17791,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨17791,413115773285691767512929797,2475880078570760549798248448,1239347319857075302538789391,false⟩ := by
  apply witness_split_prime _ [(43,1),(127,1),(191,1),(277,1),(487,1),(823,1),(12241,1),(16381,1),(17791,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
