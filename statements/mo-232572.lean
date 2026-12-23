import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The matrix Banach algebra condition for p-operator spaces

Source: https://mathoverflow.net/questions/232572
Credit: @samuelkahessay

We take the specific question to ask whether (1) forces A to be an Lᵖ
operator algebra. In the comments the author specifies concrete p-operator
spaces on SQₚ spaces. The conclusion here asks for a representation on an
actual Lᵖ space, as in the question, rather than just another SQₚ space.

All spaces are complex. An SQₚ space embeds isometrically into a quotient
of a closed subspace of Lᵖ. This is equivalent to being a subspace of a
quotient of Lᵖ, since the inclusion induces an isometry on quotients by
the same closed subspace. A concrete p-operator space is a closed linear
subspace of B(X) for such X. Closedness of an isometric image of a Banach
space is automatic. For each n we spell out the amplified matrix action
on the ℓᵖ sum of n copies of X. Injectivity and closed range express that
the operator norm gives a complete norm, and we impose submultiplicativity
for the given product on A. The approximate identity is contractive.
An Lᵖ operator algebra need only have an isometric algebra representation.
No unitality of the representation is required.
-/

namespace OMA.S_mo_232572

open MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Ops (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X

abbrev Block (p : ℝ≥0∞) (n : ℕ) (X : Type) := PiLp p (fun _ : Fin n => X)

def subquotient (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
    Nonempty (E →ₗᵢ[ℂ] Lp ℂ p μ) ∧
    ∃ S : Submodule ℂ E, IsClosed (S : Set E) ∧ Nonempty (X →ₗᵢ[ℂ] (E ⧸ S))

def approxUnit (A : Type) [NonUnitalNormedRing A] : Prop :=
  ∀ s : Finset A, ∀ ε : ℝ, 0 < ε → ∃ e : A, ‖e‖ ≤ 1 ∧
    ∀ a ∈ s, ‖e * a - a‖ < ε ∧ ‖a * e - a‖ < ε

def matrixTest (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (j : A →ₗᵢ[ℂ] Ops X) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ Φ : Matrix (Fin n) (Fin n) A →ₗ[ℂ] Ops (Block p n X),
    (∀ M x i, Φ M x i = ∑ k, j (M i k) (x k)) ∧
    Function.Injective Φ ∧ IsClosed (Set.range Φ) ∧
    ∀ M N, ‖Φ (M * N)‖ ≤ ‖Φ M‖ * ‖Φ N‖

theorem main : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
    ∀ (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A], approxUnit A →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      subquotient p X → ∀ j : A →ₗᵢ[ℂ] Ops X, matrixTest p j →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ρ : A →ₗᵢ[ℂ] Ops (Lp ℂ p μ)), ∀ a b, ρ (a * b) = ρ a * ρ b := by
  sorry

end
end OMA.S_mo_232572
