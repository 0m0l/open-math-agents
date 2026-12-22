import FormalConjectures.Wikipedia.Mahler32

/-! For a Z-number, the limsup of the fractional parts is at most one half and the liminf is
nonnegative. This bounds the infimum of the spreads by one half. -/

open Filter

theorem OMA.solution : type_of% @Mahler32.mahler_conjecture.variants.consequence := by
  intro h x hx
  let f (y : ℝ) (n : ℕ) := Int.fract (y * (3 / 2 : ℝ) ^ n)
  have lo (y : ℝ) : ∀ᶠ n in atTop, 0 ≤ f y n := .of_forall fun _ ↦ Int.fract_nonneg _
  have hi (y : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f y) :=
    isBoundedUnder_of ⟨1, fun _ ↦ (Int.fract_lt_one _).le⟩
  apply h.not_ge
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨x, hx.1, rfl⟩) ?_
  · rintro _ ⟨y, -, rfl⟩
    exact sub_nonneg.2 (liminf_le_limsup (hi y) ⟨0, lo y⟩)
  · simpa using sub_le_sub
      (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (lo x))
        (eventually_atTop.2 ⟨1, fun n hn ↦ (hx.2 n hn).le⟩))
      (le_liminf_of_le (hi x).isCoboundedUnder_ge (lo x))
