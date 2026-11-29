import AstraLowFrontier

/-! First three residual primes in @Titan-MP's odd-with-31 interval row. -/
namespace Core3139LowFrontier
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem odd_base_checked :
    cover Row.odd31.forbidden (numerator Row.odd31.precision) (2^Row.odd31.precision)
      25 3 [[7,11,13]] Row.odd31.stock Row.odd31.state = true := by decide +kernel

theorem odd_base_prefix {R : Finset ℕ} {T : ℚ}
    (lo : ((numerator Row.odd31.precision : ℕ):ℚ)/(2^Row.odd31.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false Row.odd31.forbidden T Row.odd31.state R) :
    Prefix R [7,11,13] := by
  obtain ⟨p,hp,h⟩ := cover_sound (by decide) (by decide) lo hi _ _ rfl (by decide +kernel)
    M odd_base_checked
  exact (List.mem_singleton.mp hp) ▸ h

theorem prefix_append {R : Finset ℕ} {p q : List ℕ} (hp : Prefix R p)
    (hq : Prefix (remainder R p) q) : Prefix R (p++q) := by
  induction p generalizing R with
  | nil => exact hq
  | cons h t ih => exact ⟨hp.1,hp.2.1,ih hp.2.2 hq⟩

end Core3139LowFrontier
