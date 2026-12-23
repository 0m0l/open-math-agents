import Mathlib

/-!
# Perturbing a family of continuum many functions off a perfect set on every perfect set
Source: https://mathoverflow.net/questions/424382
The asker has a family `F` of at most continuum many functions `ℝ → ℝ` and a nonempty perfect set `K`
and wants a function `g : ℝ → ℝ` such that for every `f ∈ F` and every nonempty perfect `P`, the
image `(g + f)[P]` is not contained in `K` (this is the asker's inductive condition (b):
`(g+f)(x) ∉ K` at a point `x ∈ P`). This is impossible for `K = ℝ`, so `K ≠ univ` is assumed
(the asker's `⊊` is read as "not contained in", as in condition (b)).
Perfect sets are Mathlib's `Perfect` (closed and without isolated points).
-/

namespace OMA.S_mo_424382

theorem main : ∀ (K : Set ℝ), Perfect K → K.Nonempty → K ≠ Set.univ →
    ∀ (F : Set (ℝ → ℝ)), Cardinal.mk F ≤ Cardinal.continuum →
    ∃ g : ℝ → ℝ, ∀ f ∈ F, ∀ P : Set ℝ, Perfect P → P.Nonempty →
      ¬ ((fun x => g x + f x) '' P ⊆ K) := by
  sorry

end OMA.S_mo_424382
