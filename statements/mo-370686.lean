import Mathlib

/-!
# KL divergence after mixing inputs to the same channel

Source: https://mathoverflow.net/questions/370686
Credit: @marcusbuffett

Read the conditional divergence inequality row by row on the supports of the
discrete input laws, as indicated by the sums in the question.
-/

namespace OMA.S_mo_370686

open scoped ENNReal

def IsLaw {A : Type} (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑' a, p a) = 1

noncomputable def push {A B : Type} (p : A → ℝ) (K : A → B → ℝ) (b : B) : ℝ :=
  ∑' a, p a * K a b

/-- The correction by q - p gives nonnegative summands and leaves the KL divergence
unchanged for probability laws. A positive mass over a zero mass contributes infinity. -/
noncomputable def divergence {B : Type} (p q : B → ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' b, if q b = 0 ∧ p b ≠ 0 then ⊤
    else ENNReal.ofReal (p b * Real.log (p b / q b) - p b + q b)

theorem main :
    ∀ (X Y : Type) (p : X → ℝ) (K₁ K₂ : X → X → ℝ) (K : X → Y → ℝ),
      IsLaw p → (∀ x, IsLaw (K₁ x)) → (∀ x, IsLaw (K₂ x)) → (∀ x, IsLaw (K x)) →
      ∃ mix ∈ Set.Icc (0 : ℝ) 1,
        let q := fun z => mix * push p K₁ z + (1 - mix) * push p K₂ z
        ∀ x z, 0 < p x → 0 < q z →
          divergence (K z) (push q K) ≤ divergence (K x) (push p K) := by sorry

end OMA.S_mo_370686
