import HighAstra3Table
import PackingRowReserve
namespace Core3139HighClosure.Next.Astra4Wout61.Pack
open Core3139Prefix Core3139LowFrontier Core3139HighFactors Core3139SmallRows
open Core3139Candidates Core3139Gap Core3139Branch Core3139Search Core3139PackingRow
open Core3139Packing Table
def screen (p : ℕ) : Bool :=
  let g := Nat.gcd p 2305567963945518424753102147331756070
  decide (g=1 ∨ g=p)

private theorem accept {p : ℕ} (pr : p.Prime) : screen p = true :=
  decide_eq_true ((Nat.dvd_prime pr).mp (Nat.gcd_dvd_left ..))

abbrev Start := ℕ × ℕ

def marked (keep : List Start) : List Candidate → List ℕ → Bool
  | [], [] => true
  | c::cs, d::ds =>
    (if d=0 then decide ((c.q,c.allocation.divisor) ∈ keep ∨ c.q ∈ (reducedForbidden false))
     else decide (1<d ∧ d<c.q ∧ c.q%d=0)) && marked keep cs ds
  | _, _ => false

private theorem marked_ok (keep : List Start) (cs : List Candidate) (ds : List ℕ)
    {c : Candidate} (pr : c.q.Prime) (free : c.q ∉ (reducedForbidden false))
    (mem : c∈cs) (cert : marked keep cs ds = true) : (c.q,c.allocation.divisor)∈keep := by
  induction cs generalizing ds with
  | nil => simp at mem
  | cons a cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
      rcases List.mem_cons.mp mem with rfl | hm
      · by_cases z : d=0
        · simpa [z,free] using head
        · have ⟨hd,hp,rem⟩ : 1<d ∧ d<c.q ∧ c.q%d=0 := by simpa [z] using head
          exact ((Nat.prime_def_lt'.mp pr).2 _ hd hp (Nat.dvd_of_mod_eq_zero rem)).elim
      · exact ih ds hm tail

def price (depth scale q : ℕ) : ℕ :=
  roundedLoss scale (coefficientNum screen depth q) (12^depth*(q+1))

private theorem price_bound (depth q : ℕ) {scale : ℕ} (hs : 0<scale) :
    coefficient screen depth q / ((q:ℚ)+1) ≤ (price depth scale q:ℚ)/scale := by
  have h := round_up_sound (coefficientNum screen depth q)
    (12^depth*(q+1)) scale (by positivity) hs
  change _ ≤ (price depth scale q:ℚ)/scale at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    coefficientNum_eq] at h
  exact (le_of_eq (by field_simp : coefficient screen depth q / ((q:ℚ)+1) =
    12^depth * coefficient screen depth q / (12^depth*((q:ℚ)+1)))).trans h

def items (rs : List Start) (depth scale : ℕ) : List Item :=
  rs.map fun t => ⟨t.1,t.2,price depth scale t.1⟩

def available (s : State) (rs : List Start) : ℕ :=
  if s.seen=false ∧ ∀ a∈rs, eligible a.1=false then s.stock / 3 else s.stock

def charge (stock : Stock) (s : State) (rs : List Start) (far depth scale fuel : ℕ) : ℕ :=
  packed (items rs depth scale) (available s rs) fuel + roundedLoss scale (2*copies stock+4) (far+1)

private theorem charge_sound {R : Finset ℕ} {T : ℚ} {s : State}
    (stock : Stock) (value : stockValue stock = s.stock) (primes : ∀ e∈stock, e.1.Prime)
    (M : Model true (reducedForbidden false) T s R) (rs : List Start) (ds : List ℕ) (far depth scale fuel : ℕ)
    (hs : 0<scale)
    (cov : marked rs (tightRows stock s.previous far (fun _ => true)) ds=true) :
    1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ (charge stock s rs far depth scale fuel:ℚ)/scale := by
  classical
  let roots := R.filter fun q => ∀ r∈R, ¬r∣q+1
  let near := roots.filter fun q => q≤far
  let distant := roots.filter fun q => ¬q≤far
  let w := fun q : ℕ => coefficient screen depth q / ((q:ℚ)+1)
  have hp : ∀ p∈R,p.Prime ∧ p≠2 := fun p h => ⟨(M.members p h).1,(M.members p h).2.1⟩
  have top : 1 - ∏ p ∈ R, ((p:ℚ)/(p+1)) ≤ ∑ q ∈ roots, w q :=
    root_loss R screen depth hp (unique_consumer M) (fun p h => accept (hp p h).1)
  have ns : near ⊆ R := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have root_near : ∀ q∈near, ∀ r∈R, ¬r∣q+1 := fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have listed : ∀ q∈near, ∃ d, (q,d)∈rs ∧ d=oddShift q := by
    intro q h
    have hR := ns h
    obtain ⟨a,mem,hd,_⟩ := tightRows_root_cover (fun _ => true) primes (value.symm ▸ M.capacity) hp
      hR (root_near q h) (M.members q hR).2.2.2.2.2 (Finset.mem_filter.mp h).2 rfl
    exact ⟨_,marked_ok _ _ _ (hp q hR).1 (M.members q hR).2.2.2.2.1 mem cov,hd⟩
  have cap : (∏ q∈near, oddShift q) ∣ available s rs := by
    unfold available
    split
    · rename_i guard
      obtain ⟨t,ht,he⟩ := M.terminal rfl guard.1
      have away : t∉near := by
        intro h
        obtain ⟨d,hd,_⟩ := listed t h
        have neg := guard.2 (t,d) hd
        simp [he] at neg
      have ht3 : t%3=2 ∧ t%512=1 := of_decide_eq_true he
      apply reserved_family M ns root_near ht away
        (Nat.dvd_ordCompl_of_dvd_not_dvd (show 3∣t+1 by omega) (by decide : ¬2∣3)) _ (by decide)
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes Nat.prime_three (M.members q hq).1).mpr (M.members q hq).2.2.1.symm
    · exact Core19181Capacity.root_family_dvd M.capacity (fun q h => (hp q h).1) ns root_near
  let xs := items rs depth scale
  have pack : ∑ q ∈ near, price depth scale q ≤ packed xs (available s rs) fuel := by
    apply packed_sound _ _ _ _ _ cap
    intro q h
    obtain ⟨d,hm,hd⟩ := listed q h
    exact ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,rfl,hd,rfl⟩
  have hn : ∑ q ∈ near, w q ≤ (packed xs (available s rs) fuel:ℚ)/scale := by
    calc
      _ ≤ ∑ q ∈ near, (price depth scale q:ℚ)/scale :=
        Finset.sum_le_sum fun q _ => price_bound depth q hs
      _ = ((∑ q ∈ near, price depth scale q : ℕ):ℚ)/scale := by simp [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast pack) (by positivity)
  have rd : distant ⊆ R := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have hf : ∑ q ∈ distant, w q ≤ (roundedLoss scale (2*copies stock+4) (far+1):ℚ)/scale := by
    calc
      _ ≤ ∑ q ∈ distant, 2/((q:ℚ)+1) := by
        exact Finset.sum_le_sum fun q _ => div_le_div_of_nonneg_right
          (coefficient_le_two ..) (by positivity)
      _ ≤ ((2*s.stock.primeFactorsList.length+4:ℕ):ℚ)/((far+1:ℕ):ℚ) :=
        coarse_mass M.stock_pos.ne' (Nat.succ_pos _) M.capacity hp rd
          (fun q h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
          (fun q h => by have := (Finset.mem_filter.mp h).2; omega)
      _ ≤ _ := by
        rw [←value,←copies_eq_factors primes]
        exact round_up_sound (2*copies stock+4) (far+1) scale (Nat.succ_pos _) hs
  apply top.trans
  rw [←Finset.sum_filter_add_sum_filter_not roots (fun q => q≤far) w]
  simpa [near,distant,charge,Nat.cast_sum,add_div,xs] using add_le_add hn hf

structure Bound where
  rs : List Start
  ds : List ℕ
  far : ℕ
  depth : ℕ
  scale : ℕ
  fuel : ℕ

def check (x : Point) (b : Bound) : Bool :=
  decide (stockValue x.stock=x.state.stock ∧ 0<b.scale) &&
  marked b.rs (tightRows x.stock (massFloor x.state) b.far (fun _ => true)) b.ds &&
  decide (charge x.stock x.state b.rs b.far b.depth b.scale b.fuel *
    (numerator 170*x.state.den) <
    (numerator 170*x.state.den-2^170*x.state.num)*b.scale)

theorem reject (ps : List (List ℕ)) (x : Point) (b : Bound) (ok : check x b = true) : Goal false ps x := by
  intro primes T R lo hi M
  obtain ⟨one,num⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,cert⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨v,sc⟩ := of_decide_eq_true v
  have h := of_decide_eq_true num
  have pos : 0 < numerator 170*x.state.den-2^170*x.state.num := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.zero_mul] at h
    exact Nat.not_lt_zero _ h
  have need := required_loss M (by decide : 0<numerator 170) (Nat.two_pow_pos _)
    (Nat.sub_pos_iff_lt.mp pos) lo
  have rb := raised_model M hi
  have bound := charge_sound (s:={x.state with previous := massFloor x.state}) x.stock v primes rb b.rs b.ds b.far b.depth b.scale b.fuel sc cert
  have opposite := (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos (by decide : 0<numerator 170) M.den_pos)
    (by exact_mod_cast sc)).mp (need.trans bound)
  exact ((not_le_of_gt h) (by exact_mod_cast opposite)).elim

private theorem known_member {b : Bool} {ps : List (List ℕ)} {es : List Edge}
    (ok : known b ps es) {e : Edge} (hm : e∈es) : Goal b (tails e.q ps) e.child := by
  induction es with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ok.1
    · exact ih ok.2 hm

private theorem edge_state {x : Point} {e : Edge} (yes : edgeOK x e = true) :
    e.child.state = take x.state e.q := by
  obtain ⟨pair,_⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨form,state⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨form,odd⟩ := of_decide_eq_true form
  obtain ⟨p,v,n,d,t⟩ := of_decide_eq_true state
  rw [Core3139HeightTwoLeaves.take_by_shift _ e.q e.b e.d form odd]
  generalize es : e.child.state = z at p v n d t ⊢
  cases z
  simp only [State.mk.injEq]
  exact ⟨p,v,n,d,t⟩

private theorem edge_primes {x : Point} {e : Edge} (yes : edgeOK x e = true)
    (old : ∀ a∈x.stock,a.1.Prime) (prime : e.q.Prime) : ∀ a∈e.child.stock,a.1.Prime := by
  intro a ha
  have entry := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 a ha
  rcases of_decide_eq_true entry with eq | oldmem
  · exact eq ▸ prime
  · obtain ⟨a',hm,eq⟩ := List.mem_map.mp oldmem
    exact eq ▸ old a' hm

def cutCheck (x : Point) (k : ℕ) (es : List Edge) (ws : List ℕ) : Bool :=
  decide (stockValue x.stock = x.state.stock ∧
    (2^170)*x.state.num < (numerator 170)*x.state.den) &&
  marked (es.map (fun e => (e.q,e.d)))
    ((tightRows x.stock (massFloor x.state)
      (budget x.stock {x.state with previous := massFloor x.state}
        (numerator 170) (2^170)) (fun _ => true)).filter (fun c => c.q≤k)) ws &&
  es.all (edgeOK x)

def beyond (x : Point) (k : ℕ) : Point := ⟨{x.state with previous := k},x.stock⟩

theorem cut (ps : List (List ℕ)) (x : Point) (k : ℕ) (es : List Edge) (ws : List ℕ)
    (yes : cutCheck x k es ws=true) (large : Goal false ps (beyond x k)) (small : known false ps es) : Goal false ps x := by
  intro primes T R lo hi M
  obtain ⟨lower,edge⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨numeric,wits⟩ := Bool.and_eq_true_iff.mp lower
  obtain ⟨val,deficit⟩ := of_decide_eq_true numeric
  by_cases later : ∀ r∈R, k<r
  · exact large primes lo hi {M with members := fun r hr =>
      ⟨(M.members r hr).1,(M.members r hr).2.1,(M.members r hr).2.2.1,
       (M.members r hr).2.2.2.1,(M.members r hr).2.2.2.2.1,later r hr⟩}
  push Not at later
  obtain ⟨r,hr,le⟩ := later
  let s' := {x.state with previous := massFloor x.state}
  have M' : Model true (reducedForbidden false) T s' R := raised_model M hi
  obtain ⟨q,hq,a,mem,_,_,_,model⟩ := enumerated_child M' (by decide : 0 < numerator 170)
    (Nat.two_pow_pos _) deficit lo x.stock val primes (fun _ => true) (by intros; rfl)
  have eqB : budget x.stock s' (numerator 170) (2^170) =
      ceiling s' (numerator 170) (2^170) := by
    simp only [budget,ceiling,copies_eq_factors primes,show stockValue x.stock=s'.stock from val]
  rw [←eqB] at mem
  have qle : q ≤ k := by
    by_cases eq : r=q
    · simpa [eq] using le
    · exact le_trans (Nat.le_of_lt ((model.members r (Finset.mem_erase.mpr ⟨eq,hr⟩)).2.2.2.2.2)) le
  let c : Candidate := ⟨q,(q+1).factorization 2,a⟩
  have m := marked_ok _ _ _ (c:=c) (M.members q hq).1 (M.members q hq).2.2.2.2.1
    (List.mem_filter.mpr ⟨mem,by simpa [c] using qle⟩) wits
  obtain ⟨e,he,eq⟩ := List.mem_map.mp m
  have eqQ : e.q=q := congrArg Prod.fst eq
  have ok := List.all_eq_true.mp edge e he
  have ms : Model true (reducedForbidden false) T e.child.state (R.erase q) := by
    rw [edge_state ok,eqQ]
    exact model
  obtain ⟨t,ht,tail⟩ := known_member small he (edge_primes ok primes (eqQ ▸ (M.members q hq).1)) lo hi ms
  rw [eqQ] at ht
  obtain ⟨p,hp,ep⟩ := List.mem_filterMap.mp ht
  cases p with
  | nil => contradiction
  | cons r rs =>
    change (if r=q then some rs else none)=some t at ep
    split at ep <;> try contradiction
    rename_i h
    cases h; cases ep
    refine ⟨q::t,hp,hq,?_,tail⟩
    intro u hu
    by_cases he : u=q
    · omega
    · exact (model.members u (Finset.mem_erase.mpr ⟨he,hu⟩)).2.2.2.2.2.le

#print axioms cut
#print axioms reject
end Core3139HighClosure.Next.Astra4Wout61.Pack
