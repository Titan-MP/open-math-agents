import OddAstra2Q17x127x277B004
namespace Core3139OddNext
open Core3139Prefix Core3139LeafOdd
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem OddAstra2Q17x127x277n175 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,1613459020846873882970191,9671406556917033397649408,4840377062540621648910573,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8191,1),(8863,1)] [8893,9133,16381] [3,5,0,83,0,3,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n171 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n173 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n174 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n176 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(7927,1),(8893,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,403296128155472881109119,2417851639229258349412352,1209888384466418643327357,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(7927,1),(8893,1),(9133,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n177 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(7927,1),(8191,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,201660373952840386372309,1208925819614629174706176,604981121858521159116927,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(7927,1),(8191,1),(8893,1),(9133,1)] [16381] [3,5,5,0,83,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n176 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n178 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,201670143138732579439981,1208925819614629174706176,605010429416197738319943,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8893,1),(16381,1)] [] [3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n179 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,100841227180841130467791,604462909807314587353088,302523681542523391403373,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8191,1),(8893,1)] [9133,16381] [3,5,0,83,0,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n177 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n178 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n180 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(7927,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,201670738997794658978101,1208925819614629174706176,605012216993383976934303,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(7927,1),(9133,1),(16381,1)] [] [3,5,3,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n181 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(7927,1),(8191,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,100841525128559675947111,604462909807314587353088,302524575385679027841333,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(7927,1),(8191,1),(9133,1)] [16381] [3,5,0,83,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n180 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n182 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,100846410270768444930799,604462909807314587353088,302539230812305334792397,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n183 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,50426283287214720250789,302231454903657293676544,151278849861644160752367,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1),(8191,1)] [8863,8893,9133,16381] [3,0,83,0,0,5,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n175 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n179 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n181 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n182 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n184 (hp : ∀ e ∈ ([(127,1),(1087,1),(7927,1),(8863,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,787743126687882907681,4722366482869645213696,2363229380063648723043,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(7927,1),(8863,1),(8893,1),(9133,1)] [] [3,5,5,5,83,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n185 (hp : ∀ e ∈ ([(127,1),(1087,1),(4567,1),(7927,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,393914689541614063219,2361183241434822606848,1181744068624842189657,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4567,1),(7927,1),(8863,1),(8893,1)] [9133] [3,83,0,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n184 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n186 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(7927,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,393915853410661789099,2361183241434822606848,1181747560231985367297,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(7927,1),(8863,1),(9133,1)] [] [83,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n187 (hp : ∀ e ∈ ([(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,196979492228894382001,1180591620717411303424,590938476686683146003,false⟩ := by
  apply witness_split_prime _ [(127,1),(1087,1),(4447,1),(4567,1),(7927,1),(8863,1)] [8893,9133] [0,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n185 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n186 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n188 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(7927,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,24619750207891635499,147573952589676412928,73859250623674906497,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(7927,1),(8893,1),(9133,1)] [] [83,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n189 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12311222949681495601,73786976294838206464,36933668849044486803,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4567,1),(7927,1),(8893,1)] [9133] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n188 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n190 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(7927,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,12311259324692916121,73786976294838206464,36933777974078748363,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(7927,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n191 (hp : ∀ e ∈ ([(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨7927,6156303660995570779,36893488147419103232,18468910982986712337,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(1087,1),(4447,1),(4567,1),(7927,1)] [8191,8863,8893,9133] [0,0,0,5,0,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [take_form _ 8191 13 1 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n183 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n187 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n189 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n190 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n192 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(8863,1),(8893,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,1613206001873311722155413,9671406556917033397649408,4839618005619935166466239,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(8863,1),(8893,1),(9133,1),(16381,1)] [] [3,5,5,5,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n193 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(8191,1),(8863,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,806652241092991655953543,4835703278458516698824704,2419956723278974967860629,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(8191,1),(8863,1),(8893,1),(9133,1)] [16381] [3,5,5,5,0,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n192 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n194 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4567,1),(8863,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806691318357102226550287,4835703278458516698824704,2420073955071306679650861,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4567,1),(8863,1),(8893,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n195 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4567,1),(8191,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,403370281952446391409157,2417851639229258349412352,1210110845857339174227471,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4567,1),(8191,1),(8863,1),(8893,1)] [9133,16381] [3,5,5,0,0,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n193 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n194 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n196 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(8863,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,806693701825100329295527,4835703278458516698824704,2420081105475300987886581,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(8863,1),(9133,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n197 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(8191,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,403371473759196434726797,2417851639229258349412352,1210114421277589304180391,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(8191,1),(8863,1),(9133,1)] [16381] [3,5,5,0,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n196 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n198 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8863,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,403391014588331676764773,2417851639229258349412352,1210173043764995030294319,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8863,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n199 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8191,1),(8863,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8863,201707820065504228336503,1208925819614629174706176,605123460196512685009509,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(4567,1),(8191,1),(8863,1)] [8893,9133,16381] [3,0,0,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n195 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n197 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n198 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n200 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(8893,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,50418375552172779762727,302231454903657293676544,151255126656518339288181,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(8893,1),(9133,1),(16381,1)] [] [3,5,5,3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n201 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(8191,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,25210726704587463465997,151115727451828646838272,75632180113762390397991,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(8191,1),(8893,1),(9133,1)] [16381] [3,5,5,0,3,3,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n200 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n202 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4567,1),(8893,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25211948006873216377573,151115727451828646838272,75635844020619649132719,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4567,1),(8893,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n203 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4567,1),(8191,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,12606743551938130477303,75557863725914323419136,37820230655814391431909,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4567,1),(8191,1),(8893,1)] [9133,16381] [3,0,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n201 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n202 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n204 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4447,1),(9133,1),(16381,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨16381,25212022498652012999533,151115727451828646838272,75636067495956038998599,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4447,1),(9133,1),(16381,1)] [] [3,3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n205 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4447,1),(8191,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,12606780800101253798863,75557863725914323419136,37820342400303761396589,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4447,1),(8191,1),(9133,1)] [16381] [3,0,3,5] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 16381 1 8191 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n204 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n206 (hp : ∀ e ∈ ([(127,1),(277,1),(991,1),(1087,1),(4447,1),(4567,1),(8191,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8191,6304080577473166111837,37778931862957161709568,18912241732419498335511,false⟩ := by
  apply witness_split_prime _ [(127,1),(277,1),(991,1),(1087,1),(4447,1),(4567,1),(8191,1)] [8863,8893,9133] [0,0,5,0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [take_form _ 8863 5 277 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n199 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 8893 1 4447 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n203 (extend_primes _ _ hpr hp (by decide +kernel))
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n205 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n207 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(8863,1),(8893,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,98480312671589751673,590295810358705651712,295440938014769255019,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(8863,1),(8893,1),(9133,1)] [] [3] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h

theorem OddAstra2Q17x127x277n208 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4567,1),(8863,1),(8893,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨8893,49245547790556268027,295147905179352825856,147736643371668804081,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4567,1),(8863,1),(8893,1)] [9133] [0] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · rw [take_form _ 9133 1 4567 (by decide) (by decide)]
    exact OddAstra2Q17x127x277n207 (extend_primes _ _ hpr hp (by decide +kernel))

theorem OddAstra2Q17x127x277n209 (hp : ∀ e ∈ ([(127,1),(991,1),(1087,1),(4447,1),(8863,1),(9133,1)] : Core3139Candidates.Stock), e.1.Prime) : Empty ⟨9133,49245693292540158067,295147905179352825856,147737079877620474201,false⟩ := by
  apply witness_split_prime _ [(127,1),(991,1),(1087,1),(4447,1),(8863,1),(9133,1)] [] [] (by decide +kernel) hp (by decide +kernel) (by decide +kernel)
  intro q h hpr
  simp at h
end Core3139OddNext
