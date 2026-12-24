import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
The zero groups of real Bott periodicity, reduced to one uniform real Bott theorem and to a statement
on finite-dimensional Clifford modules.

1. By H1, w + c + 1 extends over the ball for an orthogonal linear Clifford map c. This statement is the
   same for all dimensions m.
2. By H2, for m = 2, 4, 5, 6 mod 8 there is an orthogonal matrix e such that the transpose of e times c is
   skew. So c x + sqrt (1 - |x|^2) e is orthogonal on the ball, and it extends c.
3. Multiplication by the transpose of this extension removes the block c.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open scoped BigOperators ContinuousMap
open Matrix

/-- Uniform real Bott generation: in each dimension m, an invertible real matrix function on the sphere S^m
extends to an invertible matrix function on the ball, after a direct sum with an orthogonal linear Clifford
map and an identity block. -/
def H1 : Prop :=
  ∀ m N : ℕ,
    let S := {a : Fin (m + 1) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix (Fin N) (Fin N) ℝ), (∀ a, IsUnit (w a).det) →
      ∃ (d t : ℕ) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : C(B, Matrix ((Fin N ⊕ Fin d) ⊕ Fin t) ((Fin N ⊕ Fin d) ⊕ Fin t) ℝ)),
        (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1

/-- Extension of real Clifford modules (finite-dimensional algebra): for m = 2, 4, 5, 6 mod 8 an orthogonal
linear Clifford map on R^(m+1) is the restriction of an orthogonal linear Clifford map on R^(m+2). The
matrix e is the value on the new unit vector. -/
def H2 : Prop :=
  ∀ m d : ℕ, (m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6) →
    ∀ c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ,
      (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) →
      ∃ e : Matrix (Fin d) (Fin d) ℝ, eᵀ * e = 1 ∧ ∀ a, eᵀ * c a + (c a)ᵀ * e = 0

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 m N hm S B w hw
  obtain ⟨d, t, c, W, hc, hW, hb⟩ := h1 m N w hw
  obtain ⟨e, he, hec⟩ := h2 m d hm c hc
  have cc : Continuous fun a : Fin (m + 1) → ℝ => c a := LinearMap.continuous_of_finiteDimensional c
  let G : B → Matrix (Fin d) (Fin d) ℝ := fun x => c x.val + Real.sqrt (1 - dotProduct x.val x.val) • e
  have cd : Continuous fun x : B => dotProduct x.val x.val :=
    continuous_subtype_val.dotProduct continuous_subtype_val
  have cG : Continuous G :=
    (cc.comp continuous_subtype_val).add ((Real.continuous_sqrt.comp (continuous_const.sub cd)).smul continuous_const)
  have hG : ∀ x, (G x)ᵀ * G x = 1 := by
    intro x
    have hs : Real.sqrt (1 - dotProduct x.val x.val) * Real.sqrt (1 - dotProduct x.val x.val) =
      1 - dotProduct x.val x.val := Real.mul_self_sqrt (by linarith [x.property])
    generalize hr : Real.sqrt (1 - dotProduct x.val x.val) = r at hs
    have e1 : G x = c x.val + r • e := by simp only [G, hr]
    have e2 : (G x)ᵀ * G x = (c x.val)ᵀ * c x.val + r • (eᵀ * c x.val + (c x.val)ᵀ * e) + (r * r) • (eᵀ * e) := by
      rw [e1]
      simp only [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul]
      abel
    rw [e2, (hc _).2, hec, he, hs, smul_zero, add_zero, ← add_smul]
    simp
  let φ : Fin N ⊕ Fin (d + t) ≃ (Fin N ⊕ Fin d) ⊕ Fin t :=
    ((Equiv.refl (Fin N)).sumCongr finSumFinEquiv.symm).trans (Equiv.sumAssoc (Fin N) (Fin d) (Fin t)).symm
  have hφ : ∀ A : Matrix (Fin N) (Fin N) ℝ, (fromBlocks (fromBlocks A 0 0 1) 0 0 1 :
      Matrix ((Fin N ⊕ Fin d) ⊕ Fin t) ((Fin N ⊕ Fin d) ⊕ Fin t) ℝ).submatrix φ φ = fromBlocks A 0 0 1 := by
    intro A
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · simp [φ]
      · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        rcases j with j | j <;> simp [φ]
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases j with j | j
      · rcases i with i | i <;> simp [φ]
      · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        rcases i with i | i <;> rcases j with j | j <;> simp [φ, Matrix.one_apply, Fin.ext_iff] <;> omega
  let F : B → Matrix ((Fin N ⊕ Fin d) ⊕ Fin t) ((Fin N ⊕ Fin d) ⊕ Fin t) ℝ := fun x =>
    fromBlocks (fromBlocks 1 0 0 (G x)ᵀ) 0 0 1
  have cF : Continuous F := (continuous_const.matrix_fromBlocks continuous_const continuous_const
    cG.matrix_transpose).matrix_fromBlocks continuous_const continuous_const continuous_const
  have hF : ∀ x, IsUnit (F x).det := by
    intro x
    simp only [F, det_fromBlocks_zero₂₁, det_one, one_mul, mul_one]
    have h3 := congrArg det (hG x)
    rw [det_mul, det_one] at h3
    exact IsUnit.of_mul_eq_one _ h3
  refine ⟨d + t, ⟨fun x => (W x * F x).submatrix φ φ, (W.continuous.matrix_mul cF).matrix_submatrix _ _⟩,
    fun x => ?_, fun a x hx => ?_⟩
  · change IsUnit ((W x * F x).submatrix φ φ).det
    rw [det_submatrix_equiv_self, det_mul]
    exact (hW x).mul (hF x)
  · change (W x * F x).submatrix φ φ = _
    have e3 : G x = c a.val := by
      simp only [G, hx, a.property, sub_self, Real.sqrt_zero, zero_smul, add_zero]
    rw [hb a x hx, ← hφ]
    congr 1
    simp only [F, e3, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, (hc _).1, a.property, one_smul]

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
