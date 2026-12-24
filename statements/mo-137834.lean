import Mathlib

/-!
Source: https://mathoverflow.net/questions/137834
See also Tao, A sharp bilinear restriction estimate for paraboloids, §7, (35),
https://arxiv.org/pdf/math/0210084#page=16.

For two smooth densities on the paraboloid `τ = -|ξ|²/2`, supported on caps
of radius at most `K / √R` centered at spatial frequencies `e₁` and `-e₁`,
their convolution is represented by a Lebesgue density. It is supported
in a Euclidean ball about `(-1, 0)` of radius `C / √R`, and its pointwise
norm is at most `C R^ε √R` for every `ε > 0`.

The wave packets in the question come from Tao's decomposition. We use
the frequency-side amplitude estimate `A R^(n/4)` from that decomposition
as stated just before (35) in the paper. The spatial decay estimate is local
in time in the paper and is unnecessary for the frequency-side calculation.
The two densities below are in
graph coordinates, with the surface measure factor included in them.
That factor is smooth and uniformly bounded on the caps for large R, so
it can be absorbed into A. The convolution represents the inverse transform
of the packet product under the sign convention in the question.
We use `L = √R` and `n = m + 1`. The product volume in these orthogonal
coordinates is Lebesgue measure. Equality of densities is expressed by
integration against continuous compactly supported test functions.
-/

namespace OMA.S_mo_137834

open MeasureTheory
open scoped ContDiff

abbrev Tail (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Space (m : ℕ) := ℝ × Tail m
abbrev Spacetime (m : ℕ) := ℝ × Space m

noncomputable def sqNorm {m : ℕ} (x : Space m) : ℝ :=
  x.1 ^ 2 + ‖x.2‖ ^ 2

noncomputable def graph {m : ℕ} (x : Space m) : Spacetime m :=
  (-sqNorm x / 2, x)

noncomputable def cap {m : ℕ} (σ r : ℝ) : Set (Space m) :=
  {x | sqNorm (x - (σ, 0)) ≤ r ^ 2}

noncomputable def freqBall {m : ℕ} (r : ℝ) : Set (Spacetime m) :=
  {z | (z.1 + 1) ^ 2 + sqNorm z.2 < r ^ 2}

theorem main :
    ∀ (m : ℕ) (K A : ℝ), 0 < K → 0 < A →
    ∃ L₀ C : ℝ, 1 ≤ L₀ ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
    ∀ (L : ℝ), L₀ ≤ L →
    ∀ (f₁ f₂ : Space m → ℂ),
      ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      tsupport f₁ ⊆ cap 1 (K / L) →
      tsupport f₂ ⊆ cap (-1) (K / L) →
      (∀ x, ‖f₁ x‖ ≤ A * Real.sqrt L ^ (m + 1)) →
      (∀ x, ‖f₂ x‖ ≤ A * Real.sqrt L ^ (m + 1)) →
      ∃ g : Spacetime m → ℂ,
        Measurable g ∧ Integrable g ∧ tsupport g ⊆ freqBall (C / L) ∧
        (∀ z, ‖g z‖ ≤ D * L ^ (2 * ε) * L) ∧
        ∀ h : Spacetime m → ℂ, Continuous h → HasCompactSupport h →
          (∫ z, h z * g z) =
            ∫ p : Space m × Space m, h (graph p.1 + graph p.2) * (f₁ p.1 * f₂ p.2) := by
  sorry

end OMA.S_mo_137834
