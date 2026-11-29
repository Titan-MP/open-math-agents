import SupportChoices
import ExponentCoverRows

/-!
Condition the general 80-bit interval model in the row omitting 31. The
search certificates for 7, 11 and the two pairs come from the preceding
fixed-core checkpoint, including its use of the R8 interval search.
-/
namespace Core3139AstraNo31
open Core3139Prefix Core3139Rows Core3139Candidates Core3139Search Core3139SeedRows Core3139SmallRows
open Core3139Mandatory (initialStock)
open Core3139SupportChoices (after7 after11 stock11)
open Core3139ExponentCover (excludes)

def no31 : Finset ℕ := insert 31 spent
def after13 : State := ⟨1,74598381,134217728,74598381,false⟩
def after17 : State := ⟨1,140908053,268435456,140908053,false⟩
def stock17 : Stock := [(3,1),(11,1),(13,1),(17,1),(139,2)]
def blocked := insert 17 (insert 13 (insert 11 (insert 7 no31)))

private theorem restrict {track : Bool} {F G R : Finset ℕ} {T : ℚ} {s : State}
    (M : Model track F T s R) (hG : ∀ q∈R, q∉G) : Model track G T s R := by
  refine ⟨M.stock_pos,M.den_pos,M.stock_dvd_den,M.capacity,?_,M.mass,M.terminal⟩
  intro q hq
  obtain ⟨h1,h2,h3,h4,_,h6⟩ := M.members q hq
  exact ⟨h1,h2,h3,h4,hG q hq,h6⟩

theorem exclude_checked {p k : ℕ} {F R : Finset ℕ} {s : State} {T : ℚ} {st : Stock}
    (lo : ((numerator p : ℕ):ℚ)/(2^p:ℕ) ≤ T) (hi : T<2)
    (hv : stockValue st = s.stock) (hpr : ∀ e ∈ st, e.1.Prime)
    (M : Model false F T s R)
    (run : check false F (numerator p) (2^p) (fun _ _ => false) (fun _ _ _ => false)
      k st s = true) : False := by
  have pos : 0<numerator p := by
    unfold numerator
    have := Nat.two_pow_pos p
    omega
  have h := check_sound pos (Nat.two_pow_pos p) lo hi _ _ (by intros; rfl) (by intros; rfl)
    k hv hpr M
  rw [run] at h
  contradiction

/-- For any target in the stated interval, the general row forces four
support primes. Remove them without paying for a binary seed. -/
theorem model_after_four {P : Finset ℕ} {T : ℚ}
    (lo : ((numerator 80 : ℕ):ℚ)/(2^80:ℕ) ≤ T) (hi : T<2)
    (M : Model false no31 T baseState P) :
    Model false blocked T after17 ((((P.erase 7).erase 11).erase 13).erase 17) := by
  have lo4 : ((numerator 4 : ℕ):ℚ)/(2^4:ℕ) ≤ T :=
    le_trans (by decide +kernel) lo
  have lo15 : ((numerator 15 : ℕ):ℚ)/(2^15:ℕ) ≤ T :=
    le_trans (by decide +kernel) lo
  have hd : stockValue initialStock = baseState.stock := by decide
  have hp : ∀ e∈initialStock,e.1.Prime := by decide +kernel
  have hsp : ∀ q∈P,q∉spent := fun q hm z =>
    (M.members q hm).2.2.2.2.1 (Finset.mem_insert_of_mem z)
  have absent : 31∉P := fun h => (M.members 31 h).2.2.2.2.1 (Finset.mem_insert_self ..)
  have forbid (q : ℕ) (hq : q∉P) : Model false (insert q spent) T baseState P :=
    restrict M (fun x hx => by
      have ne : x ≠ q := fun e => hq (e ▸ hx)
      simp [ne,hsp x hx])
  have h7 : 7∈P := by
    by_contra hx
    exact exclude_checked lo4 hi hd hp (forbid 7 hx) Core3139Mandatory.check_without_seven
  have h11 : 11∈P.erase 7 := Finset.mem_erase.mpr ⟨by decide, by
    by_contra hx
    exact exclude_checked lo15 hi hd hp (forbid 11 hx) Core3139Mandatory.check_without_eleven⟩
  have M7 : Model false (insert 7 no31) T after7 (P.erase 7) := by
    apply condition_present M h7 <;> decide +kernel
  have M11 : Model false (insert 11 (insert 7 no31)) T after11 ((P.erase 7).erase 11) := by
    apply condition_present M7 h11 <;> decide +kernel
  let R := (P.erase 7).erase 11
  have hR (q : ℕ) (h : q∈R) := (M11.members q h).2.2.2.2.1
  have hq (v : Core3139SupportChoices.Pair)
      (missing : ∀ x∈R, x∉v.members) : False := by
    have mv : Model false (Core3139SupportChoices.forbidden v.members) T after11 R :=
      restrict M11 (fun x hx => by
        have nz := hR x hx
        have nm := missing x hx
        simp only [no31,Finset.mem_insert,not_or] at nz
        simp [Core3139SupportChoices.forbidden,nz,nm])
    exact exclude_checked lo15 hi (by decide : stockValue stock11=after11.stock)
      (by decide +kernel) mv (Core3139SupportChoices.check_pair v)
  have force (q : ℕ) (v : Core3139SupportChoices.Pair) (hm : v.members = {q,31}) : q∈R := by
    by_contra h
    apply hq v
    intro x hx
    have ne : x≠q := fun he => h (he ▸ hx)
    have ne31 : x≠31 := fun he => absent (he ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    simp [hm,ne,ne31]
  have h13 := force 13 .p13_31 rfl
  have h17 : 17∈R.erase 13 := Finset.mem_erase.mpr ⟨by decide,force 17 .p17_31 rfl⟩
  have M13 : Model false (insert 13 (insert 11 (insert 7 no31))) T after13 (R.erase 13) := by
    apply condition_present M11 h13 <;> decide +kernel
  apply condition_present M13 h17 <;> decide +kernel

theorem without31_of_after_four (remaining : excludes false blocked 80 after17) :
    excludes false (insert 31 spent) 80 baseState :=
  fun lo hi M => remaining lo hi (model_after_four lo hi M)

end Core3139AstraNo31
