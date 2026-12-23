import Mathlib

/-!
# A pseudo-Riemannian version of a theorem by Fubini

Source: https://mathoverflow.net/questions/365993
Asker: Thomas Schucker
Credit: @evnsnclr

The full isometry group of a connected smooth pseudo-Riemannian n-manifold
of any signature cannot have dimension n(n+1)/2 − 1 when n ≥ 3. This is the
pseudo-Riemannian extension asked for in the last sentence of the question.

Conventions. We read manifold in the question as smooth, Hausdorff and
without boundary, modeled on real n-space. We use the connected and
paracompact convention from the first sentence of the theorem quoted in
the answer. The metric has p negative and q positive squares, as in Hall.
A linear coordinate system exhibiting this diagonal form on each tangent
space certifies symmetry, nondegeneracy and signature.
[MathOverflow answer](https://mathoverflow.net/a/443740)
[Hall's paper](https://arxiv.org/abs/gr-qc/0310074)

The question's isometry group is the group of all metric-preserving
diffeomorphisms from the manifold onto itself. Its dimension is the real
rank of its Lie algebra, identified by the action with the complete smooth
Killing fields. We test the Killing condition by vanishing Lie derivative
and completeness by an integral curve defined on all real time through
each point. These fields already form a vector space, so taking their
span gives that same Lie algebra as a real vector space.
[Complete Killing fields and the isometry group](https://arxiv.org/abs/2502.17193)

Controls. Exact row reduction of AᵀJ + JA = 0 for the diagonal signature
matrix J gives full flat-space isometry dimensions 6, 10, 15, 6 and 10 in
signatures (0, 3), (1, 3), (2, 3), (1, 2) and (2, 2), respectively, after
adding the translations. These compare with excluded dimensions 5, 9, 14,
5 and 9. For the flat (1, 3) quotient by a spacelike translation, imposing
that the linear part annihilate the translation direction gives dimension 7.
For the flat (1, 3) half-space with timelike normal, the identity component
has three skew generators and three translations preserving its boundary,
giving dimension 6. The unrestricted Killing-field rank there is 10.
-/

namespace OMA.S_mo_365993

open scoped Manifold ContDiff BigOperators

abbrev Model (n : ℕ) := Fin n → ℝ

abbrev SmoothVectorField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M] :=
  Cₛ^∞⟮𝓘(ℝ, Model n); Model n, TangentSpace 𝓘(ℝ, Model n) (M := M)⟯

/-- A smooth family of bilinear forms with a fixed pseudo-Riemannian signature. -/
structure PseudoRiemannianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M] (p q : ℕ) where
  form (x : M) : TangentSpace 𝓘(ℝ, Model n) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] ℝ
  smooth : ContMDiff 𝓘(ℝ, Model n)
    (𝓘(ℝ, Model n).prod 𝓘(ℝ, Model n →L[ℝ] Model n →L[ℝ] ℝ)) ∞
    (fun x ↦ Bundle.TotalSpace.mk' (Model n →L[ℝ] Model n →L[ℝ] ℝ) x (form x))
  signature (x : M) :
    ∃ e : TangentSpace 𝓘(ℝ, Model n) x ≃ₗ[ℝ] Model (p + q),
      ∀ u v, form x u v =
        ∑ i : Fin (p + q), (if i.val < p then (-1 : ℝ) else 1) * e u i * e v i

section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℝ, Model n) ∞ M]

/-- The Lie derivative of the metric along X, evaluated on Y and Z at x. -/
noncomputable def metricLieDerivative (g : PseudoRiemannianMetric n M p q)
    (X Y Z : SmoothVectorField n M) (x : M) : ℝ :=
  let f : M → ℝ := fun y ↦ g.form y (Y y) (Z y)
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x))
    - g.form x (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y x) (Z x)
    - g.form x (Y x) (VectorField.mlieBracket 𝓘(ℝ, Model n) X Z x)

/-- The space of global smooth Killing vector fields of the given metric. -/
noncomputable def killingFields (g : PseudoRiemannianMetric n M p q) :
    Submodule ℝ (SmoothVectorField n M) where
  carrier := {X | ∀ Y Z x, metricLieDerivative g X Y Z x = 0}
  zero_mem' := by
    intro Y Z x
    simp [metricLieDerivative, ContMDiffSection.coe_zero]
  add_mem' := by
    intro X X' hX hX' Y Z x
    have h₁ := hX Y Z x
    have h₂ := hX' Y Z x
    unfold metricLieDerivative at h₁ h₂ ⊢
    simp only [ContMDiffSection.coe_add, Pi.add_apply,
      VectorField.mlieBracket_add_left X.mdifferentiableAt X'.mdifferentiableAt,
      map_add, add_apply]
    linarith
  smul_mem' := by
    intro c X hX Y Z x
    have h := hX Y Z x
    unfold metricLieDerivative at h ⊢
    simp only [ContMDiffSection.coe_smul, Pi.smul_apply,
      VectorField.mlieBracket_const_smul_left X.mdifferentiableAt,
      map_smul, smul_apply, smul_eq_mul]
    rw [← mul_sub, ← mul_sub, h, mul_zero]

/-- The Lie algebra dimension of all global isometries, via their complete Killing fields. -/
noncomputable def isometryGroupDimension (g : PseudoRiemannianMetric n M p q) : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ {X : killingFields g |
    ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurve (I := 𝓘(ℝ, Model n)) γ (fun y ↦ X.val y)})

end

theorem main : ∀ (n p q : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ParacompactSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] (g : PseudoRiemannianMetric n M p q),
    3 ≤ n → isometryGroupDimension g ≠ (↑(n * (n + 1) / 2 - 1) : Cardinal) := by
  sorry

end OMA.S_mo_365993
