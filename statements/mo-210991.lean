import Mathlib.Algebra.Quaternion
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Representations of `ℍˣ` as Irreducible Subrepresentations of Harmonic Polynomials

Source: https://mathoverflow.net/questions/210991

Let `V_j = Sym^j(ℂ²)` be the `(j + 1)`-dimensional complex representation of `ℍˣ ↪ GL₂(ℂ)`
realized as homogeneous polynomials of degree `j` in two complex variables, and let `P_j`
be the complexified space of harmonic homogeneous polynomials of degree `j` in four real
variables (identified with one quaternion variable) with `ℍˣ` acting by left multiplication.
We state that `V_j` embeds explicitly as an irreducible `(j + 1)`-dimensional
`ℍˣ`-subrepresentation of `P_j`.
-/

namespace OMA.S_mo_210991

/-- Standard complex matrix representation `ℍ → M₂(ℂ)` corresponding to writing a quaternion
`q = (q.re + i q.imI) + j (q.imJ - i q.imK)` as a column vector in `ℂ²`. -/
noncomputable def quatToMat (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(q.re : ℂ) + (q.imI : ℂ) * Complex.I, -((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I)],
    ![(q.imJ : ℂ) - (q.imK : ℂ) * Complex.I, (q.re : ℂ) - (q.imI : ℂ) * Complex.I]]

/-- Left action of `ℍˣ` on `ℂ[X₀, X₁]` induced by `g ↦ quatToMat g⁻¹` (the standard action on
homogeneous polynomials of degree `j`, realizing `Sym^j((ℂ²)^\*) ≅ Sym^j(ℂ²)`). -/
noncomputable def actV (g : (Quaternion ℝ)ˣ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 =>
    MvPolynomial.C (quatToMat (g⁻¹ : (Quaternion ℝ)ˣ).val i 0) * MvPolynomial.X 0 +
    MvPolynomial.C (quatToMat (g⁻¹ : (Quaternion ℝ)ˣ).val i 1) * MvPolynomial.X 1

/-- Left action of `ℍˣ` on `ℂ[x₀, x₁, x₂, x₃]` by left quaternion multiplication
`(g · F)(q) = F(g⁻¹ q)`. -/
noncomputable def actPoly4 (g : (Quaternion ℝ)ˣ) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  let h : Quaternion ℝ := (g⁻¹ : (Quaternion ℝ)ˣ).val
  MvPolynomial.aeval fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ =>
        MvPolynomial.C (h.re : ℂ) * MvPolynomial.X 0 -
        MvPolynomial.C (h.imI : ℂ) * MvPolynomial.X 1 -
        MvPolynomial.C (h.imJ : ℂ) * MvPolynomial.X 2 -
        MvPolynomial.C (h.imK : ℂ) * MvPolynomial.X 3
    | ⟨1, _⟩ =>
        MvPolynomial.C (h.imI : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C (h.re : ℂ) * MvPolynomial.X 1 -
        MvPolynomial.C (h.imK : ℂ) * MvPolynomial.X 2 +
        MvPolynomial.C (h.imJ : ℂ) * MvPolynomial.X 3
    | ⟨2, _⟩ =>
        MvPolynomial.C (h.imJ : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C (h.imK : ℂ) * MvPolynomial.X 1 +
        MvPolynomial.C (h.re : ℂ) * MvPolynomial.X 2 -
        MvPolynomial.C (h.imI : ℂ) * MvPolynomial.X 3
    | ⟨3, _⟩ =>
        MvPolynomial.C (h.imK : ℂ) * MvPolynomial.X 0 -
        MvPolynomial.C (h.imJ : ℂ) * MvPolynomial.X 1 +
        MvPolynomial.C (h.imI : ℂ) * MvPolynomial.X 2 +
        MvPolynomial.C (h.re : ℂ) * MvPolynomial.X 3

/-- The formal Laplacian `∂₀² + ∂₁² + ∂₂² + ∂₃²` on `ℂ[x₀, x₁, x₂, x₃]`. -/
noncomputable def laplacian (F : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 F) +
  MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F) +
  MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 F) +
  MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 F)

/-- The complexified space `P_j` of harmonic homogeneous polynomials of degree `j` in four real
variables. -/
noncomputable def HarmonicHomogeneous (j : ℕ) : Submodule ℂ (MvPolynomial (Fin 4) ℂ) where
  carrier := { F | F.IsHomogeneous j ∧ laplacian F = 0 }
  add_mem' {F G} hF hG := by
    refine ⟨hF.1.add hG.1, ?_⟩
    simp only [laplacian, map_add]
    have h1 := hF.2
    have h2 := hG.2
    simp only [laplacian] at h1 h2
    calc
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 F) +
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 G) +
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 G)) +
          (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 F) +
            MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 G)) +
          (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 F) +
            MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 G))
          = (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 F) +
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F) +
              MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 F) +
              MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 F)) +
            (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 G) +
              MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 G) +
              MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 G) +
              MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 G)) := by ring
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := add_zero 0
  zero_mem' := ⟨(MvPolynomial.homogeneousSubmodule (Fin 4) ℂ j).zero_mem, by simp [laplacian]⟩
  smul_mem' c {F} hF := by
    refine ⟨by rw [MvPolynomial.smul_eq_C_mul]; exact hF.1.C_mul c, ?_⟩
    simp only [laplacian, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← mul_add]
    have h1 := hF.2
    simp only [laplacian] at h1
    rw [h1, mul_zero]

/-- For every `j : ℕ`, the `(j + 1)`-dimensional representation `V_j` of `ℍˣ` embeds as an
irreducible `ℍˣ`-subrepresentation of the space `P_j` of harmonic homogeneous polynomials of
degree `j` in four variables via the explicit map `P(X₀, X₁) ↦ P(x₀ + i x₁, x₂ - i x₃)`. -/
theorem main :
    (Function.Injective quatToMat ∧
      quatToMat 1 = 1 ∧
      ∀ a b : Quaternion ℝ, quatToMat (a * b) = quatToMat a * quatToMat b) ∧
    ∀ j : ℕ,
      ∃ Φ : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j →ₗ[ℂ] HarmonicHomogeneous j,
        Function.Injective Φ ∧
        Module.finrank ℂ (LinearMap.range Φ) = j + 1 ∧
        (∀ (g : (Quaternion ℝ)ˣ) (P : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ j),
          actPoly4 g (Φ P : MvPolynomial (Fin 4) ℂ) =
            (Φ ⟨actV g P.1, by
              have hhom : ∀ i : Fin 2,
                  (MvPolynomial.C (quatToMat (g⁻¹ : (Quaternion ℝ)ˣ).val i 0) * MvPolynomial.X 0 +
                   MvPolynomial.C (quatToMat (g⁻¹ : (Quaternion ℝ)ˣ).val i 1) * MvPolynomial.X 1 :
                    MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := fun i =>
                (MvPolynomial.isHomogeneous_C_mul_X _ (0 : Fin 2)).add
                  (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 2))
              simpa [actV, one_mul] using P.2.aeval _ hhom⟩ : MvPolynomial (Fin 4) ℂ)) ∧
        (∀ W : Submodule ℂ (MvPolynomial (Fin 4) ℂ),
          W ≤ (LinearMap.range Φ).map (HarmonicHomogeneous j).subtype →
          (∀ (g : (Quaternion ℝ)ˣ) (F : MvPolynomial (Fin 4) ℂ), F ∈ W → actPoly4 g F ∈ W) →
          W = ⊥ ∨ W = (LinearMap.range Φ).map (HarmonicHomogeneous j).subtype) := by
  sorry

end OMA.S_mo_210991
