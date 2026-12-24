import Mathlib

/-!
# Characterizing essential singularities

Source: https://mathoverflow.net/questions/80529

The logarithmic-derivative moments need not determine even the
punctured germ of a nonvanishing function with an essential singularity.
-/

namespace OMA.S_mo_80529

open Filter Set
open scoped Topology

noncomputable def moment (f : ℂ → ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, r), z ^ n * logDeriv f z)

theorem main :
    ∃ f g : ℂ → ℂ,
      (∀ z ≠ 0, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ f z ≠ 0 ∧ g z ≠ 0) ∧
      ¬MeromorphicAt f 0 ∧ ¬MeromorphicAt g 0 ∧
      ¬(f =ᶠ[𝓝[≠] (0 : ℂ)] g) ∧
      ∀ n r, 0 < r → moment f n r = moment g n r := by
  sorry

end OMA.S_mo_80529
