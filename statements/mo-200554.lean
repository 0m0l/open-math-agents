import Mathlib

namespace OMA.S_mo_200554

theorem main :
    ∀ (X : Type*) (Sol SolClosed : ℝ → (ℝ → X → ℝ) → Prop)
      (T_star : ℝ) (u : ℝ → X → ℝ),
      0 < T_star →
      Sol T_star u →
      (∀ T v, 0 < T → Sol T v →
        (∃ M : ℝ, ∀ t, 0 ≤ t → t < T → ∀ x : X, |v t x| ≤ M) →
        SolClosed T v) →
      (∀ T v, 0 < T → SolClosed T v →
        ∃ T', T < T' ∧ ∃ w, Sol T' w ∧ ∀ t, t < T → ∀ x : X, w t x = v t x) →
      (¬ ∃ T', T_star < T' ∧ ∃ w, Sol T' w ∧ ∀ t, t < T_star → ∀ x : X, w t x = u t x) →
      ∀ M : ℝ, ∃ t, 0 ≤ t ∧ t < T_star ∧ ∃ x : X, M < |u t x| := by sorry

end OMA.S_mo_200554
