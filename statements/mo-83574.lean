import Mathlib

/-!
# Transitivity of `SL(n, ℂ)` on `Fl(k-1, k+1; n)` and lines in the Klein quadric

Source: https://mathoverflow.net/q/83574 (question body: transitive action of
`G = SL(n, ℂ)` on the moduli space of unparametrized degree-1 holomorphic
curves in `Gr(k, n)`, identified with the two-step flag manifold
`Fl(k - 1, k + 1; n)`).

Formalized results:
1. Transitivity of `SL(n, ℂ)` on the two-step flag manifold `Fl(a, b; n)`:
   for any `1 ≤ n`, `a ≤ b ≤ n`, and any two nested subspaces `W₁ ≤ U₁` and
   `W₂ ≤ U₂` of `Fin n → ℂ` with `finrank W₁ = finrank W₂ = a` and
   `finrank U₁ = finrank U₂ = b`, there exists `g ∈ SL(n, ℂ)` such that
   `W₂ = W₁.map g.1.mulVecLin` and `U₂ = U₁.map g.1.mulVecLin`.
   (In particular, for `1 ≤ k ≤ n - 1`, `SL(n, ℂ)` acts transitively on
   `Fl(k - 1, k + 1; n)`.)
2. Plücker embedding `Gr(2, 4) ↪ ℙ⁵` and the Klein quadric:
   - Every decomposable bivector `plucker u v` satisfies the Klein quadric
     equation `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂ = 0`.
   - `plucker` is alternating (`plucker v u = -plucker u v`) and transforms
     by `det` under `GL(2, ℂ)` change of basis:
     `plucker (a u + b v) (c u + d v) = (a d - b c) • plucker u v`.
3. Degree-1 lines in the Klein quadric correspond to intersecting 2-planes
   (i.e. flags in `Fl(1, 3; 4)`):
   for any `u₁, u₂, v₁, v₂ ∈ ℂ⁴` and `s, t ∈ ℂ`,
   `klein (s • plucker u₁ u₂ + t • plucker v₁ v₂) = s * t * det ![u₁, u₂, v₁, v₂]`.
   Hence the entire projective pencil `[s p + t q]` lies on the Klein quadric
   iff `det ![u₁, u₂, v₁, v₂] = 0`, and in particular any flag `w, x, y ∈ ℂ⁴`
   gives a line `s • plucker w x + t • plucker w y` entirely inside the
   Klein quadric!

Not formalized: holomorphic-curve moduli theory identifying degree-1 curves
`ℂℙ¹ → Gr(k, n)` with `Fl(k - 1, k + 1; n)` for general `(k, n)`.

Credit: @yhay81
-/

namespace OMA.S_mo_83574

/-- The 6 Plücker coordinates `(p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃)` of `u ∧ v` in `ℂ⁴`. -/
def plucker (u v : Fin 4 → ℂ) : Fin 6 → ℂ
  | 0 => u 0 * v 1 - u 1 * v 0
  | 1 => u 0 * v 2 - u 2 * v 0
  | 2 => u 0 * v 3 - u 3 * v 0
  | 3 => u 1 * v 2 - u 2 * v 1
  | 4 => u 1 * v 3 - u 3 * v 1
  | 5 => u 2 * v 3 - u 3 * v 2

/-- The Klein quadric polynomial `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂` on `ℂ⁶`. -/
def klein (p : Fin 6 → ℂ) : ℂ :=
  p 0 * p 5 - p 1 * p 4 + p 2 * p 3

/-- Transitivity of `SL(n, ℂ)` on two-step flags `Fl(a, b; n)`, Plücker embedding into the Klein quadric, and exact determinant criterion for degree-1 lines inside the Klein quadric (`Fl(1, 3; 4)`). -/
theorem main : (∀ (n a b : ℕ) (W₁ U₁ W₂ U₂ : Submodule ℂ (Fin n → ℂ)), 1 ≤ n → W₁ ≤ U₁ → W₂ ≤ U₂ → Module.finrank ℂ W₁ = a → Module.finrank ℂ W₂ = a → Module.finrank ℂ U₁ = b → Module.finrank ℂ U₂ = b → ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, W₁.map g.1.mulVecLin = W₂ ∧ U₁.map g.1.mulVecLin = U₂) ∧ (∀ (u v : Fin 4 → ℂ) (a b c d : ℂ), klein (plucker u v) = 0 ∧ plucker v u = -plucker u v ∧ plucker (a • u + b • v) (c • u + d • v) = (a * d - b * c) • plucker u v) ∧ (∀ (u₁ u₂ v₁ v₂ : Fin 4 → ℂ) (s t : ℂ), klein (s • plucker u₁ u₂ + t • plucker v₁ v₂) = s * t * (Matrix.of ![u₁, u₂, v₁, v₂]).det) ∧ (∀ (u₁ u₂ v₁ v₂ : Fin 4 → ℂ), (∀ s t : ℂ, klein (s • plucker u₁ u₂ + t • plucker v₁ v₂) = 0) ↔ (Matrix.of ![u₁, u₂, v₁, v₂]).det = 0) ∧ (∀ (w x y : Fin 4 → ℂ) (s t : ℂ), klein (s • plucker w x + t • plucker w y) = 0) := by sorry

end OMA.S_mo_83574
