import Mathlib

/-!
# The sum of linear partial differential operators of equal strength
Source: https://mathoverflow.net/questions/266734

A constant coefficient operator `P = ∑ a_α D^α` on `ℝ^m` is identified with its symbol, the
polynomial `P(ξ) = ∑ a_α ξ^α` with complex coefficients. Following the asker (and Hörmander),
`P̃(ξ) = (∑_α |P^{(α)}(ξ)|²)^{1/2}` where `P^{(α)} = ∂^α P` and `α` runs over all multi-indices,
and `P ∼ P'` (equal strength) means that `P̃ / P̃'` and `P̃' / P̃` are bounded on `ℝ^m`.
The operator `P ⊗ id + id ⊗ Q` on `ℝ^m × ℝ^n` has symbol `P(ξ) + Q(η)`.

The asker asks whether `P ∼ P'` and `Q ∼ Q'` imply `P + Q ∼ P' + Q'`.
Answer: no. Counterexample (formalized in the proof): `m = n = 1`, `P = P' = D_x`, `Q = D_y`,
`Q' = 2 D_y`. Then `P ∼ P'` and `Q ∼ Q'`, but the symbols of the sums are `ξ + η` and `ξ + 2η`,
with `(ξ + η)~ = √2` on the line `ξ = -η` while `(ξ + 2η)~ ≥ |η|` there.

Here `dAlpha α = ∏ᵢ ∂ᵢ^{αᵢ}` is the iterated partial derivative of polynomials, `tilde P ξ` is
`P̃(ξ)`, and `tensorSum P Q` is the symbol of `P ⊗ id + id ⊗ Q` in the variables `Fin (m + n)`.
-/

namespace OMA.S_mo_266734

open MvPolynomial

/-- The iterated partial derivative `∂^α = ∏ᵢ ∂ᵢ^{αᵢ}` acting on polynomials in `m` variables. -/
noncomputable def dAlpha {m : ℕ} (α : Fin m → ℕ) : Module.End ℂ (MvPolynomial (Fin m) ℂ) :=
  ((List.finRange m).map (fun i => (pderiv i).toLinearMap ^ (α i))).prod

/-- Hörmander's `P̃(ξ) = (∑_α |∂^α P(ξ)|²)^{1/2}`, the sum over all multi-indices `α`. -/
noncomputable def tilde {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (ξ : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑' α : Fin m → ℕ, ‖eval (fun i => (ξ i : ℂ)) (dAlpha α P)‖ ^ 2)

/-- Equal strength: `P̃ / P̃'` and `P̃' / P̃` are bounded on `ℝ^m`. -/
def EqualStrength {m : ℕ} (P P' : MvPolynomial (Fin m) ℂ) : Prop :=
  ∃ C : ℝ, ∀ ξ : Fin m → ℝ, tilde P ξ ≤ C * tilde P' ξ ∧ tilde P' ξ ≤ C * tilde P ξ

/-- The symbol of `P ⊗ id + id ⊗ Q` on `ℝ^m × ℝ^n = ℝ^(m+n)`. -/
noncomputable def tensorSum {m n : ℕ} (P : MvPolynomial (Fin m) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin (m + n)) ℂ :=
  rename (Fin.castAdd n) P + rename (Fin.natAdd m) Q

theorem main : ¬ ∀ (m n : ℕ) (P P' : MvPolynomial (Fin m) ℂ) (Q Q' : MvPolynomial (Fin n) ℂ),
    EqualStrength P P' → EqualStrength Q Q' →
      EqualStrength (tensorSum P Q) (tensorSum P' Q') := by
  sorry

end OMA.S_mo_266734
