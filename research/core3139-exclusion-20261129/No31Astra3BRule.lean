import No31Astra3BChecker
namespace Core3139LeafNo31.Astra3B
open Core3139SmallRows Core3139ExponentCover Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139AstraCongruence
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem free_shift_of_seed {a p q : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (pr : p.Prime) (p2 : p≠2) (out : ¬p∣D) (seed : p∣2^a+1) (mem : q∈P) : ¬p∣q+1 := by
  intro d
  exact Core3139LowSeedSquares.no_square (fun q h => (hp q h).1) E pr p2 out
    (mul_dvd_mul (seed.mul_right _) (d.trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) mem)))

private theorem no17 {a : ℕ} {P : Finset ℕ} (hp : admissible P) (E : Balance a P)
    (h271 : 271∈P) : ¬17∣2^a+1 :=
  fun d => free_shift_of_seed hp E (by decide : Nat.Prime 17) (by decide) (by decide) d h271 (by decide)

theorem even_and_seed {a x : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (hx : x∈P)
    (n11 : x≠11) (n17 : x≠17) (mx : x%3=2) : a%2=0 ∧ (17∣2^a+1 ∨ x∣2^a+1) := by
  let B : Finset ℕ := {x,11,17}
  have sub : B⊆P := by
    simp only [B,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hx,h11,h17⟩
  have full : 81∣∏ p∈B,(p+1) := by
    have bx : x∉({11,17}:Finset ℕ) := by simp [n11,n17]
    rw [show (∏ p∈B,(p+1))=(x+1)*216 by dsimp only [B]; rw [Finset.prod_insert bx]; rfl]
    obtain ⟨k,hk⟩ : 3∣x+1 := by omega
    exact ⟨8*k,by rw [hk]; ring⟩
  have even : a%2=0 := by
    by_contra h
    have odd : Odd a := ⟨a/2,by omega⟩
    have div : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    exact Core3139Ternary.ternary_budget hp E sub (mul_dvd_mul div full)
  have residue : ((2:ℕ)^a+1)%3=2 := by
    rw [show a=2*(a/2) by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,pr,hd,hm⟩ := prime_two_mod_three residue
  have p2 : p≠2 := by intro e; subst p; have := dvd_pow_self 2 ha.ne'; omega
  have mem := seed_member hp E pr p2 (outside_core pr hm) hd
  have small : p∈B := by
    by_contra n
    apply Core3139Ternary.ternary_budget hp E (Finset.insert_subset mem sub)
    rw [Finset.prod_insert n]
    exact (mul_dvd_mul (show 3∣p+1 by omega) full).mul_left _
  have sq : p∣(2^(a/2))^(2^1)+1 := by simpa only [pow_one,←pow_mul,show a/2*2=a by omega] using hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt pr p2 sq
  norm_num at hk
  refine ⟨even,?_⟩
  have e : p=17 ∨ p=x := by simp only [B,Finset.mem_insert,Finset.mem_singleton] at small; omega
  rcases e with rfl|rfl
  · exact Or.inl hd
  · exact Or.inr hd
private theorem seed_period (a m p : ℕ) (h : (2:ℕ)^m ≡ 1 [MOD p]) :
    (2^a+1)%p = (2^(a%m)+1)%p := by
  have eq : (2:ℕ)^a ≡ 2^(a%m) [MOD p] := by
    calc
      (2:ℕ)^a = 2^(a%m) * (2^m)^(a/m) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%m) * 1^(a/m) [MOD p] := (h.pow (a/m)).mul_left _
      _ = _ := by simp
  exact eq.add_right 1

theorem rule271 {a p : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (h11 : 11∈P) (h17 : 17∈P) (h271 : 271∈P) (mem : p∈P)
    (n11 : p≠11) : p%12≠11 ∧ p≠617 ∧ p≠761 := by
  refine ⟨fun h => no17 hp E h271 (saturated_height_of_shift ha hp E h11 h17 mem n11 h).2, ?_, ?_⟩
  · rintro rfl
    obtain ⟨ev,alt⟩ := even_and_seed ha hp E h11 h17 mem (by decide) (by decide) (by decide)
    have sd := alt.resolve_left (no17 hp E h271)
    have tab : ∀ r : Fin 154, (2^r.val+1)%617=0 → r.val=77 := by decide +kernel
    have r := tab ⟨a%154,Nat.mod_lt _ (by decide)⟩
      ((seed_period a 154 617 (by decide +kernel)).symm.trans (Nat.mod_eq_zero_of_dvd sd))
    change a%154=77 at r
    omega
  · rintro rfl
    obtain ⟨_,alt⟩ := even_and_seed ha hp E h11 h17 mem (by decide) (by decide) (by decide)
    have sd := alt.resolve_left (no17 hp E h271)
    have tab : ∀ r : Fin 380, (2^r.val+1)%761=0 → r.val=190 := by decide +kernel
    have r := tab ⟨a%380,Nat.mod_lt _ (by decide)⟩
      ((seed_period a 380 761 (by decide +kernel)).symm.trans (Nat.mod_eq_zero_of_dvd sd))
    change a%380=190 at r
    have d5 : 5∣2^a+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [seed_period a 4 5 (by decide),show a%4=2 by omega]
      decide
    exact (hp 5 (seed_member hp E (by decide : Nat.Prime 5) (by decide) (by decide) d5)).2.2 (by decide)

theorem ruled {a p x : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (h : p∈P) (nf : p∉blocked)
    (n11 : p≠11) {has : Bool} (h271 : has=true → 271∈P)
    (seed : x=1 ∨ (x.Prime ∧ x≠2 ∧ ¬x∣D ∧ x∣2^a+1)) : allowed ⟨x,has⟩ p=true := by
  apply decide_eq_true
  refine ⟨nf,?_,?_⟩
  · rcases seed with h1|⟨pr,n2,out,d⟩
    · exact Or.inl h1
    · exact Or.inr (free_shift_of_seed hp E pr n2 out d h)
  · cases has with
    | false => exact Or.inl rfl
    | true => exact Or.inr (rule271 ha hp E (sub (by decide)) (sub (by decide)) (h271 rfl) h n11)

end Core3139LeafNo31.Astra3B

namespace Core3139LeafNo31.Astra3B
open Core3139Prefix Core3139Rows Core3139SeedRows Core3139AstraNo31 Core3139ExponentCover
abbrev remPair (P : Finset ℕ) (q x : ℕ) := ((rem43103127 P).erase q).erase x
abbrev pairState (q x : ℕ) := take (take state43103127 q) x

theorem pair_allowed {a q x s : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P)
    (M : Model false blocked (target a) (pairState q x) (remPair P q x))
    {has : Bool} (h271 : has=true → 271∈P)
    (seed : s=1 ∨ (s.Prime ∧ s≠2 ∧ ¬s∣D ∧ s∣2^a+1)) :
    ∀ p∈remPair P q x, allowed ⟨s,has⟩ p=true := by
  intro p h
  have h0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have nf := (M.members p h).2.2.2.2.1
  apply ruled ha hp E sub (member43103127 h0) nf _ h271 seed
  exact fun e => nf (e ▸ (by decide : 11∈blocked))

theorem seed257_only_with271 {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : admissible P)
    (E : Balance a P) (sub : knownBlock .p43_103 127 ⊆ P) (h257 : 257∈P) (h271 : 271∈P) :
    257∣2^a+1 :=
  (even_and_seed ha hp E (sub (by decide)) (sub (by decide)) h257 (by decide) (by decide)
    (by decide)).2.resolve_left (no17 hp E h271)
end Core3139LeafNo31.Astra3B
