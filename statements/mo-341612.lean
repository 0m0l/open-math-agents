import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# An axiomatic derivation and a limit of the Born rule

Source: More Anonymous, MathOverflow 341612,
"What is the status of the Born Rule in axiomatic QM?"
https://mathoverflow.net/questions/341612/what-is-the-status-of-the-born-rule-in-axiomatic-qm

Whether a rule is redundant depends on the other axioms. We give an
explicit sufficient set and a countermodel to a smaller set. For a pure
state in an orthonormal measurement basis, suppose every outcome has
probability p(z) depending only on its complex amplitude z, with one and
the same function across outcomes, states, bases and numbers of outcomes.
This is a substantive measurement assumption. Unit norm of the state is
the Hilbert-space normalization, independent of the probability rule.

Nonnegativity and probability normalization for just two and three
outcomes are equivalent to the Born rule on the entire physical disk.
The proof deduces phase independence and additivity in the squared
modulus. It does not assume continuity, measurability, or a power law.
The conclusion applies to measurements of every finite size.
For the bounded additive function argument see Wright and Weigert,
"Gleason-Type Theorems from Cauchy's Functional Equation", Theorem 1,
doi:10.1007/s10701-019-00275-x. Our amplitude hypothesis differs from
Gleason's assumptions on projectors.

With only binary normalization, even continuity, phase independence,
and the correct probabilities at zero and one fail to force the rule.
Thus this derivation does not extract probabilities from dynamics alone.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_341612

def Nonnegative (p : ℂ → ℝ) : Prop := ∀ z, ‖z‖ ^ 2 ≤ 1 → 0 ≤ p z

def BinaryLaw (p : ℂ → ℝ) : Prop :=
  ∀ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 → p z + p w = 1

def TernaryLaw (p : ℂ → ℝ) : Prop :=
  ∀ z w u : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖u‖ ^ 2 = 1 → p z + p w + p u = 1

def Born (p : ℂ → ℝ) : Prop := ∀ z, ‖z‖ ^ 2 ≤ 1 → p z = ‖z‖ ^ 2

theorem main :
    (∀ p : ℂ → ℝ, Nonnegative p ∧ BinaryLaw p ∧ TernaryLaw p ↔ Born p) ∧
    (∀ p : ℂ → ℝ, Nonnegative p → BinaryLaw p → TernaryLaw p →
      ∀ (n : ℕ) (z : Fin n → ℂ), ∑ i, ‖z i‖ ^ 2 = 1 →
        (∀ i, p (z i) = ‖z i‖ ^ 2) ∧ ∑ i, p (z i) = 1) ∧
    (∃ p : ℂ → ℝ, Continuous p ∧ Nonnegative p ∧ BinaryLaw p ∧
      p 0 = 0 ∧ p 1 = 1 ∧ (∀ z w : ℂ, ‖z‖ = ‖w‖ → p z = p w) ∧
      ¬ Born p ∧ ¬ TernaryLaw p) := by
  sorry

end OMA.S_mo_341612

