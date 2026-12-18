import OMAStatements.S_mo_178693

-- Credit: @bigdegenenergy

namespace OMA.R_mo_178693_R1

open OMA.S_mo_178693 (E sphere GeneratesFlow compactified)
open scoped InnerProductSpace

/-- Positive latitude-dependent rotations have the linear rotation as a model.
No regularity of the speed is needed for the trajectory formula, because the
speed is constant along each trajectory. -/
def H1 : Prop :=
  ∀ (X : E → E) (f : ℝ → ℝ),
    (∀ z, 0 < f z) →
    (∀ x ∈ sphere, X x = f (x 2) • (WithLp.toLp 2 ![-x 1, x 0, 0] : E)) →
    ∃ (φ ψ : ℝ → E → E),
      GeneratesFlow X φ ∧
      GeneratesFlow (compactified (-MvPolynomial.X 1) (MvPolynomial.X 0)) ψ ∧
      ∀ x ∈ sphere, ∀ t : ℝ, φ t x = ψ (f (x 2) * t) x

/-- The complementary realization problem: fields not given on the sphere
by a positive speed depending only on latitude times the standard rotation. -/
def H2 : Prop :=
  ∀ (X : E → E),
    AnalyticOnNhd ℝ X sphere →
    (∀ x ∈ sphere, ⟪x, X x⟫_ℝ = 0) →
    {x | x ∈ sphere ∧ X x = 0}.Finite →
    (∀ x ∈ sphere, x 2 = 0 → X x 2 = 0) →
    ((∀ x ∈ sphere, X (-x) = -X x) ∨ (∀ x ∈ sphere, X (-x) = X x)) →
    (¬ ∃ f : ℝ → ℝ, (∀ z, 0 < f z) ∧
      (∀ x ∈ sphere, X x = f (x 2) • (WithLp.toLp 2 ![-x 1, x 0, 0] : E))) →
    ∃ (d : ℕ) (p q : MvPolynomial (Fin 3) ℝ),
      p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      (∃ m : Fin 3 →₀ ℕ, m 2 = 0 ∧ (p.coeff m ≠ 0 ∨ q.coeff m ≠ 0)) ∧
      ∃ (φ ψ : ℝ → E → E), GeneratesFlow X φ ∧ GeneratesFlow (compactified p q) ψ ∧
        ∃ h : sphere ≃ₜ sphere,
          ∀ x : sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : E) ∈ sphere,
              (h ⟨φ t (x : E), ht⟩ : E) = ψ (θ t) (h x : E)

theorem main : H1 → H2 → type_of% @OMA.S_mo_178693.main := by
  classical
  intro h1 h2 X ha ht hf he hg
  by_cases hr : ∃ f : ℝ → ℝ, (∀ z, 0 < f z) ∧
      (∀ x ∈ sphere, X x = f (x 2) • (WithLp.toLp 2 ![-x 1, x 0, 0] : E))
  · obtain ⟨f, hp, hX⟩ := hr
    obtain ⟨φ, ψ, hφ, hψ, htime⟩ := h1 X f hp hX
    refine ⟨1, -MvPolynomial.X 1, MvPolynomial.X 0,
      (MvPolynomial.isHomogeneous_X ℝ _).neg, MvPolynomial.isHomogeneous_X ℝ _,
      ?_, φ, ψ, hφ, hψ, Homeomorph.refl _, ?_⟩
    · refine ⟨Finsupp.single 0 1, ?_, Or.inr ?_⟩
      · simp
      · simp [MvPolynomial.coeff_X]
    · intro x
      refine ⟨OrderIso.smulRight (β := ℝ) (hp (x.1 2)), ?_, ?_⟩
      · change f (x.1 2) * 0 = 0
        exact mul_zero _
      · intro t
        exact ⟨((hφ x x.property).2 t).1, htime x x.property t⟩
  · exact h2 X ha ht hf he hg hr

end OMA.R_mo_178693_R1
