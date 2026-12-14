import Mathlib

/-!
# MO 353708: Hardness results for approximating Hölder continuous functions

Source: https://mathoverflow.net/questions/353708
Credit: @mjkang-estrella

The question. Let `f ∈ Lip^{L,α}[a,b]` and let `f_h ∈ C^L` be a spline which interpolates `f` at
the grid points `a + i h`. The standard estimate is `‖f - f_h‖_∞ ≤ C h^(α+L)`. Is there a matching
lower bound, that is, does there exist `C₁ > 0` with `‖f - f_h‖_∞ ≥ C₁ h^(α+L)`? The asker notes
that a polynomial of degree `L` has error zero, so they add two assumptions: `f` lies in
`Lip^{L,α}[a,b]` but not in `Lip^{L,α+ε}[a,b]`, and the set of points where `f` is not infinitely
differentiable is infinite. The underlying question is whether the Hölder regularity of `f`
limits how fast its spline interpolants can converge.

Whether it was answered on MathOverflow: no; the question has no answer there. It is settled
here (in the negative). The claim fails already for `L = 0`, `α = 1/2` on `[0,1]`. Take
`F(x) = Σ 2^(-n) |x|^(1/2 + 1/(n+2)) - Σ 2^(-k) |x - 1/(k+2)|`. It is `1/2`-Hölder and in no
`Lip^{0,1/2+ε}`, it has kinks at every `1/(k+2)`, and its modulus of continuity is `o(h^(1/2))`.
So the piecewise linear interpolation error is `o(h^(1/2))`. The rate is governed by the modulus
of continuity, not by the critical Hölder exponent.

Translation choices.
* `[a,b]` is any interval with `a < b`; the grid step is `h = (b - a)/N` for `N ≥ 1`
  (`step a b N`), and the grid points are `a + i h`, `0 ≤ i ≤ N`.
* `Lip^{L,β}[a,b]` (`InLip L β a b f`): `f` is `C^L` on `[a,b]` and its `L`-th derivative on
  `[a,b]` (`iteratedDerivWithin`) satisfies `|D^L f x - D^L f y| ≤ C |x - y|^β` there. The Hölder
  exponent `α` lies in `(0,1]`. Not lying in `Lip^{L,α+ε}` is required for every `ε > 0`.
* Points where `f` is not infinitely differentiable are the `x ∈ (a,b)` with
  `¬ ContDiffAt ℝ ∞ f x` (`∞` is smoothness, not analyticity).
* A `C^L` spline interpolant on the grid (`IsSplineInterpolant`) is a function that is `C^L` on
  `[a,b]`, agrees with a polynomial of degree at most `L + 1` on each grid cell (the usual
  smoothness/degree pairing of splines; for `L = 0` this is exactly the piecewise linear
  interpolant), and equals `f` at every grid point. `fh N` is the interpolant used for the step
  `(b - a)/N`; the lower bound is asked for whichever interpolants are used, so `fh` is arbitrary.
* `‖f - f_h‖_∞ ≥ C₁ h^(α+L)` is stated as: some point `x ∈ [a,b]` has
  `|f x - f_h x| ≥ C₁ h^(α+L)` (the supremum of a continuous function on `[a,b]` is attained).
  The bound is required for every step `h = (b - a)/N`, as in the upper estimate.
* `main` is the claimed lower bound under the asker's two extra assumptions.
-/

namespace OMA.S_mo_353708

open scoped ContDiff

/-- The grid step `(b - a)/N`. -/
noncomputable def step (a b : ℝ) (N : ℕ) : ℝ := (b - a) / N

/-- `f ∈ Lip^{L,β}[a,b]`: `f` is `C^L` on `[a,b]` and its `L`-th derivative is `β`-Hölder there. -/
def InLip (L : ℕ) (β a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ L f (Set.Icc a b) ∧
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |iteratedDerivWithin L f (Set.Icc a b) x - iteratedDerivWithin L f (Set.Icc a b) y| ≤
        C * |x - y| ^ β

/-- `g` is a `C^L` spline of degree at most `L + 1` on the uniform grid of step `(b - a)/N` of
`[a,b]` which interpolates `f` at the grid points. -/
def IsSplineInterpolant (L : ℕ) (a b : ℝ) (N : ℕ) (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ L g (Set.Icc a b) ∧
    (∀ i : ℕ, i ≤ N → g (a + i * step a b N) = f (a + i * step a b N)) ∧
    (∀ i : ℕ, i < N → ∃ p : Polynomial ℝ, p.natDegree ≤ L + 1 ∧
      ∀ x ∈ Set.Icc (a + i * step a b N) (a + (i + 1) * step a b N), g x = p.eval x)

/-- The claimed lower bound: for `f ∈ Lip^{L,α}[a,b]` outside every `Lip^{L,α+ε}[a,b]`, with
infinitely many points where `f` is not infinitely differentiable, the `C^L` spline interpolants
`f_h` satisfy `‖f - f_h‖_∞ ≥ C₁ h^(α+L)` for some `C₁ > 0`. -/
theorem main : ∀ (L : ℕ) (α a b : ℝ) (f : ℝ → ℝ), 0 < α → α ≤ 1 → a < b →
    InLip L α a b f → (∀ ε : ℝ, 0 < ε → ¬ InLip L (α + ε) a b f) →
    {x ∈ Set.Ioo a b | ¬ ContDiffAt ℝ ∞ f x}.Infinite →
    ∀ fh : ℕ → ℝ → ℝ, (∀ N : ℕ, 0 < N → IsSplineInterpolant L a b N f (fh N)) →
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, 0 < N →
      ∃ x ∈ Set.Icc a b, C₁ * step a b N ^ (α + L) ≤ |f x - fh N x| := by
  sorry

end OMA.S_mo_353708
