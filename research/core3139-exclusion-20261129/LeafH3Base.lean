import AstraLowRows

/-! Residual height-three prefixes for the 257-and-31 row of @Titan-MP.
The increasing-prime cutoff comes from @ubuwaits, with the residual
capacity proof of @jakubkrcmar. -/
namespace Core3139LeafH3
open Core3139Prefix Core3139Candidates Core3139LowSeed Core3139SmallRows Core3139ExponentCover
open Core3139LowFrontier

deriving instance DecidableEq for Core3139Prefix.State

abbrev row : Row := .height3with31

theorem subcover (p : List ℕ) (st : Stock) (s : State) (hs : after row.state p = s)
    (hstock : stockValue st = s.stock) (pr : ∀ e∈st, e.1.Prime)
    (qs : List ℕ) (fuel : ℕ)
    (run : cover row.forbidden (numerator row.precision) (2^row.precision) fuel 1
      (qs.map (fun q => [q])) st s = true)
    {R : Finset ℕ} {T : ℚ} (lo : ((numerator row.precision:ℕ):ℚ)/(2^row.precision:ℕ) ≤ T)
    (hi : T<2) (M : Model false row.forbidden T (after row.state p) R) :
    ∃ q ∈ qs, Prefix R [q] := by
  rw [hs] at M
  obtain ⟨t,ht,htp⟩ := cover_sound (by decide) (by decide) lo hi fuel 1 hstock pr M run
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  exact ⟨q,hq,htp⟩

end Core3139LeafH3
