import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A real symmetric matrix is the difference of two positive semidefinite matrices with zero
product. The spectral theorem gives A = U D U*. The two parts are U D+ U* and U D- U*,
where D+ and D- hold the positive and the negative parts of the eigenvalues.
-/

open Matrix

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n A hA
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hA
  have hUU : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  have hspec : A = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal hH.eigenvalues * star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa using h
  generalize (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = U at hUU hspec
  generalize hH.eigenvalues = d at hspec
  have hsub : ∀ x : ℝ, max x 0 - max (-x) 0 = x := by
    intro x
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have hmul : ∀ x : ℝ, max x 0 * max (-x) 0 = 0 := by
    intro x
    rcases le_total 0 x with h | h
    · rw [max_eq_right (by linarith : -x ≤ 0)]
      ring
    · rw [max_eq_right h]
      ring
  refine ⟨U * diagonal (fun i => max (d i) 0) * star U,
    U * diagonal (fun i => max (-d i) 0) * star U, ?_, ?_, ?_, ?_⟩
  · have h1 : (diagonal (fun i => max (d i) 0) : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
      PosSemidef.diagonal (fun i => le_max_right _ _)
    have h2 := h1.mul_mul_conjTranspose_same U
    rwa [← star_eq_conjTranspose] at h2
  · have h1 : (diagonal (fun i => max (-d i) 0) : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
      PosSemidef.diagonal (fun i => le_max_right _ _)
    have h2 := h1.mul_mul_conjTranspose_same U
    rwa [← star_eq_conjTranspose] at h2
  · calc U * diagonal (fun i => max (d i) 0) * star U *
          (U * diagonal (fun i => max (-d i) 0) * star U)
        = U * (diagonal (fun i => max (d i) 0) * (star U * U) *
          diagonal (fun i => max (-d i) 0)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
          have h0 : (fun i => max (d i) 0 * max (-d i) 0) = fun _ : Fin n => (0 : ℝ) := by
            funext i
            exact hmul (d i)
          rw [h0]
          simp
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    have h0 : (fun i => max (d i) 0 - max (-d i) 0) = d := by
      funext i
      exact hsub (d i)
    rw [h0]
    exact hspec
