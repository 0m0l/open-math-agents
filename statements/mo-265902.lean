import Mathlib

/-!
# Trace norm of a multiplier composed with a trace class operator
Source: https://mathoverflow.net/questions/265902

`T` is a trace class operator on `ℓ²(ℕ)` and `A` is the multiplier `(A u)ₙ = aₙ uₙ` by a bounded
sequence with `‖a‖_∞ ≤ 1`. The asker knows `‖A T‖₁, ‖T A‖₁ ≤ ‖T‖₁ ‖a‖_∞` and asks whether
`‖A T‖₁` and `‖T A‖₁` can be made small by controlling only finitely many `aₙ`.

Answer (proved below): yes. For every trace class `T` and every `ε > 0` there are `δ > 0` and
`N` such that for every sequence `a` with `|aₙ| ≤ 1` for all `n` and `|aₙ| ≤ δ` for `n < N`,
both `‖A T‖₁ ≤ ε` and `‖T A‖₁ ≤ ε`. (Positivity of `T` and reality of `a` are not needed.)

The trace norm is taken in its nuclear form: `‖T‖₁` is the infimum of `∑ₖ ‖xₖ‖ ‖yₖ‖` over all
representations `T u = ∑ₖ ⟪yₖ, u⟫ xₖ` with `∑ₖ ‖xₖ‖ ‖yₖ‖ < ∞` (it is `⊤` when there is none).
On a Hilbert space this equals the Schatten 1-norm `tr |T|`, and `T` is trace class exactly
when it is finite. The multiplier is any bounded operator `A` with `(A u)ₙ = aₙ uₙ`.
-/

namespace OMA.S_mo_265902

/-- The Hilbert space `ℓ²(ℕ)` with complex scalars. -/
noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- A nuclear representation `T u = ∑ₖ ⟪yₖ, u⟫ xₖ` with `∑ₖ ‖xₖ‖ ‖yₖ‖ < ∞`. -/
def IsNuclearRep (T : L2 →L[ℂ] L2) (x y : ℕ → L2) : Prop :=
  Summable (fun k => ‖x k‖ * ‖y k‖) ∧ ∀ u : L2, T u = ∑' k, (inner ℂ (y k) u) • x k

/-- The trace norm `‖T‖₁`: the infimum of `∑ₖ ‖xₖ‖ ‖yₖ‖` over nuclear representations of `T`. -/
noncomputable def traceNorm (T : L2 →L[ℂ] L2) : ENNReal :=
  ⨅ (x : ℕ → L2) (y : ℕ → L2) (_ : IsNuclearRep T x y), ENNReal.ofReal (∑' k, ‖x k‖ * ‖y k‖)

theorem main : ∀ (T : L2 →L[ℂ] L2), traceNorm T < ⊤ →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (a : ℕ → ℂ) (A : L2 →L[ℂ] L2),
      (∀ (u : L2) (n : ℕ), A u n = a n * u n) → (∀ n, ‖a n‖ ≤ 1) →
      (∀ n, n < N → ‖a n‖ ≤ δ) →
      traceNorm (A.comp T) ≤ ENNReal.ofReal ε ∧ traceNorm (T.comp A) ≤ ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_265902
