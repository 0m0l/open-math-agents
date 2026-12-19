import Mathlib

/-!
# Variation of a Dirichlet eigenvalue of -d^2/dx^2 + V with the right endpoint
Source: https://mathoverflow.net/questions/209065

The asker wants to know how the Dirichlet spectrum of the Schrodinger operator `-u'' + V u`
on `[a, b]` varies with the endpoint `b` (the potential `V` is defined on all of `ℝ`).
The precise answer is the Hadamard variational formula: any continuous branch `b ↦ lam b`
of Dirichlet eigenvalues of `-u'' + V u = lam u` on `[a, b]`, `u a = u b = 0`, is differentiable
in `b`, and
`d lam / d b = - (u'(b))^2 / ∫_a^b u^2`
for any eigenfunction `u` of `lam b` (the formula is invariant under rescaling of `u`).

Here an eigenfunction is a nontrivial solution: `u` and its derivative `u'` are given as
functions on `ℝ` (the ODE `u'' = (V - lam) u` extends to all of `ℝ` since `V` is continuous
on `ℝ`), with `u a = 0 = u b` and `u' a ≠ 0`, `u' b ≠ 0` (both automatic for a nontrivial solution).
-/

namespace OMA.S_mo_209065

/-- `IsDirEig V a b l u u'` : `u` is a nontrivial Dirichlet eigenfunction of `-d^2/dx^2 + V`
on `[a, b]` with eigenvalue `l`, with `u'` its derivative. -/
def IsDirEig (V : ℝ → ℝ) (a b l : ℝ) (u u' : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt u (u' x) x) ∧ (∀ x, HasDerivAt u' ((V x - l) * u x) x) ∧
    u a = 0 ∧ u b = 0 ∧ u' a ≠ 0 ∧ u' b ≠ 0

theorem main : ∀ (V : ℝ → ℝ), Continuous V →
    -- variation with the right endpoint `b`
    (∀ (a : ℝ) (lam : ℝ → ℝ),
      (∀ b, a < b → ∃ u u' : ℝ → ℝ, IsDirEig V a b (lam b) u u') →
      ContinuousOn lam (Set.Ioi a) →
      ∀ b, a < b → ∀ u u' : ℝ → ℝ, IsDirEig V a b (lam b) u u' →
        HasDerivAt lam (-(u' b) ^ 2 / ∫ x in a..b, (u x) ^ 2) b) ∧
    -- variation with the left endpoint `a`
    (∀ (b : ℝ) (lam : ℝ → ℝ),
      (∀ a, a < b → ∃ u u' : ℝ → ℝ, IsDirEig V a b (lam a) u u') →
      ContinuousOn lam (Set.Iio b) →
      ∀ a, a < b → ∀ u u' : ℝ → ℝ, IsDirEig V a b (lam a) u u' →
        HasDerivAt lam ((u' a) ^ 2 / ∫ x in a..b, (u x) ^ 2) a) := by
  sorry

end OMA.S_mo_209065
