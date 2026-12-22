import Mathlib

/-!
# Two bounded solutions of the fourth-order equation in MathOverflow 432901

Source: https://mathoverflow.net/questions/432901

The question asks whether the assumptions on the solitary wave and on the
far-field characteristic roots force uniqueness of the bounded translation
mode, or force an additional bounded solution to vanish to the stated order
at zero. We state the proposed universal implication with the coefficient
assumptions specified in the posted question.
-/

namespace OMA.S_mo_432901

noncomputable def profile (A B : ℝ) (x : ℝ) : ℝ :=
  A / (Real.cosh (B * x)) ^ 2

def IsBoundedSolution (C4 C2 α k1 k3 : ℝ) (φ v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 v ∧ (∃ M : ℝ, ∀ x : ℝ, |v x| ≤ M) ∧
    ∀ x : ℝ,
      iteratedDeriv 4 v x + ((-C2 - 2 * α * φ x) / C4) * iteratedDeriv 2 v x
        + ((4 * α * deriv φ x) / C4) * deriv v x
        + ((k1 + 3 * k3 * φ x ^ 2 - 2 * α * iteratedDeriv 2 φ x) / C4) * v x = 0

theorem main :
    ∀ C4 C2 α k1 k3 A B : ℝ,
      C4 ≠ 0 → A ≠ 0 → B ≠ 0 →
      (∃ l r : ℝ, 0 < l ∧ l < r ∧ ∀ z : ℝ,
        C4 * z ^ 4 - C2 * z ^ 2 + k1 = C4 * (z ^ 2 - l ^ 2) * (z ^ 2 - r ^ 2)) →
      let φ := profile A B
      IsBoundedSolution C4 C2 α k1 k3 φ (deriv φ) →
      ∀ w : ℝ → ℝ,
        IsBoundedSolution C4 C2 α k1 k3 φ w →
        (∃ c : ℝ, w = fun x => c * deriv φ x) ∨
        (w 0 = 0 ∧ iteratedDeriv 2 w 0 = 0) := by
  sorry

end OMA.S_mo_432901
