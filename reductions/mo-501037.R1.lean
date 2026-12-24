import OMAStatements.S_mo_501037

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_501037_R1

open OMA.S_mo_501037 (Lp01)

/-- The case with an ℓ² model carrying the hyperplane to the first-coordinate kernel. -/
def H1 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)],
    ∀ (M : Submodule ℝ (Lp01 p)) (H : Submodule ℝ M),
      (∃ e : M ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2,
        ∀ x : M, x ∈ H ↔ e x 0 = 0) →
      Nonempty (M ≃L[ℝ] H)

/-- The remaining closed, infinite-dimensional pairs with no such ℓ² model. -/
def H2 : Prop :=
  ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
    ∀ M : Submodule ℝ (Lp01 p),
      IsClosed (M : Set (Lp01 p)) → ¬ FiniteDimensional ℝ M →
      ∀ H : Submodule ℝ M,
        IsClosed (H : Set M) → Module.finrank ℝ (M ⧸ H) = 1 →
        (¬ ∃ e : M ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2,
          ∀ x : M, x ∈ H ↔ e x 0 = 0) →
        Nonempty (M ≃L[ℝ] H)

theorem main : H1 → H2 → type_of% @OMA.S_mo_501037.main := by
  intro h₁ h₂ p _ hp hp' M hM hinf H hH hcodim
  by_cases h : ∃ e : M ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2,
    ∀ x : M, x ∈ H ↔ e x 0 = 0
  · exact h₁ p M H h
  · exact h₂ p hp hp' M hM hinf H hH hcodim h

end OMA.R_mo_501037_R1
