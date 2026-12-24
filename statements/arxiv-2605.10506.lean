import Mathlib

/-!
# Anisotropic Sobolev inequalities on ℝ³

Source: https://arxiv.org/abs/2605.10506, Appendix A, Lemma `lemm:sobolev-ie` (eq. `ie:Sobolev`).
Credit: @yhay81

We formalize all four anisotropic Sobolev inequalities from Lemma `lemm:sobolev-ie` on
`ℝ × ℝ × ℝ` (equipped with product Lebesgue measure), with explicit constant `1` (replacing
the paper's `≲` notation):

1. `|f(p)| ≤ ∏_{S ⊆ {0,1,2}} ‖∂_S f‖_{L²}^{1/8}`.
2. For pairwise distinct `i, j, k ∈ {0, 1, 2}`,
   `∫ |f g h| ≤ ‖f‖_{L²} ‖g‖_{L²}^{1/2} ‖∂_i g‖_{L²}^{1/2} ‖h‖_{L²}^{1/4} ‖∂_j h‖_{L²}^{1/4} ‖∂_k h‖_{L²}^{1/4} ‖∂_j ∂_k h‖_{L²}^{1/4}`.
3. `∫ |f g h| ≤ ‖f‖_{L²}^{1/2} ‖∂_0 f‖_{L²}^{1/2} ‖g‖_{L²}^{1/2} ‖∂_1 g‖_{L²}^{1/2} ‖h‖_{L²}^{1/2} ‖∂_2 h‖_{L²}^{1/2}`.
4. For `1/2 ≤ s ≤ 1`,
   `(∫_{(x,y) ∈ ℝ²} (sup_{z ∈ ℝ} |f(x, y, z)|)^{2/s})^{s/2} ≤ (‖f‖_{L²} ‖∂_1 f‖_{L²} + ‖∂_0 f‖_{L²} ‖∂_0 ∂_1 f‖_{L²})^{(1-s)/2} ‖f‖_{L²}^{(2s-1)/2} ‖∂_2 f‖_{L²}^{1/2}`.

Conventions and scope:
- Coordinates `1, 2, 3` in the paper are indexed by `0, 1, 2 : Fin 3`.
- The paper states the lemma for suitable functions on `ℝ³`; here we assume `f, g, h` are
  real-valued `C³` functions with compact support (`ContDiff ℝ 3` and `HasCompactSupport`).
- In (4), the exponent range `1/2 ≤ s ≤ 1` matches the paper's proof (`2/(2s-1) ≥ 2` and
  `(4-4s)/(2s-1) ≥ 0`), including the boundary cases `s = 1/2` and `s = 1`.
- Not formalized: extension to Sobolev spaces `H³(ℝ³)` by density, or the subsequent
  Hardy-Littlewood-Sobolev lemma (`H-L`).
-/

namespace OMA.S_arxiv_2605_10506

open MeasureTheory

/-- Standard basis vector `e_i` in `ℝ × ℝ × ℝ`. -/
def basis3 : Fin 3 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

/-- Partial derivative along the `i`-th coordinate in `ℝ × ℝ × ℝ`. -/
noncomputable def pderiv (i : Fin 3) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (basis3 i)

/-- The `L²` norm on `ℝ × ℝ × ℝ` with respect to product Lebesgue measure. -/
noncomputable def l2Norm (f : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ p : ℝ × ℝ × ℝ, f p ^ 2)

theorem main :
    (∀ (f : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ 3 f → HasCompactSupport f →
      ∀ p : ℝ × ℝ × ℝ,
        |f p| ≤
          l2Norm f ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 0 f) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 1 f) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 0 (pderiv 1 f)) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 2 f) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 0 (pderiv 2 f)) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 1 (pderiv 2 f)) ^ (1 / 8 : ℝ) *
          l2Norm (pderiv 0 (pderiv 1 (pderiv 2 f))) ^ (1 / 8 : ℝ)) ∧
    (∀ (f g h : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ 3 f → HasCompactSupport f →
      ContDiff ℝ 3 g → HasCompactSupport g →
      ContDiff ℝ 3 h → HasCompactSupport h →
      ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
        ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
          l2Norm f *
          l2Norm g ^ (1 / 2 : ℝ) * l2Norm (pderiv i g) ^ (1 / 2 : ℝ) *
          l2Norm h ^ (1 / 4 : ℝ) * l2Norm (pderiv j h) ^ (1 / 4 : ℝ) *
          l2Norm (pderiv k h) ^ (1 / 4 : ℝ) * l2Norm (pderiv j (pderiv k h)) ^ (1 / 4 : ℝ)) ∧
    (∀ (f g h : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ 3 f → HasCompactSupport f →
      ContDiff ℝ 3 g → HasCompactSupport g →
      ContDiff ℝ 3 h → HasCompactSupport h →
      ∫ p : ℝ × ℝ × ℝ, |f p * g p * h p| ≤
        l2Norm f ^ (1 / 2 : ℝ) * l2Norm (pderiv 0 f) ^ (1 / 2 : ℝ) *
        l2Norm g ^ (1 / 2 : ℝ) * l2Norm (pderiv 1 g) ^ (1 / 2 : ℝ) *
        l2Norm h ^ (1 / 2 : ℝ) * l2Norm (pderiv 2 h) ^ (1 / 2 : ℝ)) ∧
    (∀ (f : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ 3 f → HasCompactSupport f →
      ∀ (s : ℝ), (1 / 2 : ℝ) ≤ s → s ≤ 1 →
        (∫ q : ℝ × ℝ, (⨆ z : ℝ, |f (q.1, q.2, z)|) ^ (2 / s)) ^ (s / 2) ≤
          (l2Norm f * l2Norm (pderiv 1 f) +
            l2Norm (pderiv 0 f) * l2Norm (pderiv 0 (pderiv 1 f))) ^ ((1 - s) / 2) *
          l2Norm f ^ ((2 * s - 1) / 2) *
          l2Norm (pderiv 2 f) ^ (1 / 2 : ℝ)) := by sorry

end OMA.S_arxiv_2605_10506
