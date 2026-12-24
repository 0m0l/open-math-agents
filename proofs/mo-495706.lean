import OMAStatements.S_mo_495706
import Mathlib

open OMA.S_mo_495706

theorem OMA.solution : type_of% @OMA.S_mo_495706.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Friedrich spinor eigenvalue bound and twistor-spinor rigidity
    intro n lam R₀ normPsi2 normGrad2 normD2 hn hp hR hD hlich htw
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hcomb : (1 / (n : ℝ)) * normD2 + (R₀ / 4) * normPsi2 ≤ normD2 := by linarith
    have hfac : (R₀ / 4) * normPsi2 ≤ ((n : ℝ) - 1) / (n : ℝ) * normD2 := by
      have hsub : normD2 - (1 / (n : ℝ)) * normD2 = ((n : ℝ) - 1) / (n : ℝ) * normD2 := by
        field_simp [hn0.ne']
      linarith
    have hlam_ge : ((n : ℝ) / (4 * ((n : ℝ) - 1))) * R₀ ≤ lam := by
      rw [hD] at hfac
      have hfac2 : R₀ / 4 ≤ ((n : ℝ) - 1) / (n : ℝ) * lam := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hfac2 (div_nonneg hn0.le hn1.le)
      have hL : (n : ℝ) / ((n : ℝ) - 1) * (R₀ / 4) = ((n : ℝ) / (4 * ((n : ℝ) - 1))) * R₀ := by
        field_simp [hn1.ne']
      have hR' : (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (n : ℝ) * lam) = lam := by
        field_simp [hn0.ne', hn1.ne']
      linarith
    have hrig : lam = ((n : ℝ) / (4 * ((n : ℝ) - 1))) * R₀ →
        normGrad2 = (1 / (n : ℝ)) * normD2 ∧ normGrad2 + (R₀ / 4) * normPsi2 = normD2 := by
      intro heq
      have hsum : (1 / (n : ℝ)) * normD2 + (R₀ / 4) * normPsi2 = normD2 := by
        rw [hD, heq]; field_simp [hn0.ne', hn1.ne']; ring
      exact ⟨by linarith, by linarith⟩
    exact ⟨hlam_ge, hrig⟩
  · -- (2) Matsushima-Lichnerowicz vs Riemannian Lichnerowicz vs Friedrich comparison
    intro m R hm hR
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have h2m : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have hle : R / (2 * (m : ℝ) - 1) ≤ R / (m : ℝ) :=
      div_le_div_of_nonneg_left hR.le hm0 (by linarith)
    have hlt : 2 ≤ m → R / (2 * (m : ℝ) - 1) < R / (m : ℝ) := fun hm2 => by
      have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      exact div_lt_div_of_pos_left hR hm0 (by linarith)
    have hiff : (2 * (m : ℝ) / (4 * (2 * (m : ℝ) - 1)) * R < R / (m : ℝ)) ↔
        (m : ℝ) ^ 2 < 4 * (m : ℝ) - 2 := by
      have hrew : 2 * (m : ℝ) / (4 * (2 * (m : ℝ) - 1)) * R =
          R * ((m : ℝ) / (2 * (2 * (m : ℝ) - 1))) := by
        field_simp [h2m.ne']; ring
      rw [hrew, div_eq_mul_inv R (m : ℝ), mul_lt_mul_iff_right₀ hR,
        div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (m : ℝ) - 1)),
        ← mul_lt_mul_iff_left₀ hm0]
      have hR1 : (m : ℝ)⁻¹ * (2 * (2 * (m : ℝ) - 1)) * (m : ℝ) = 2 * (2 * (m : ℝ) - 1) := by
        field_simp [hm0.ne']
      rw [hR1]; constructor <;> intro h <;> nlinarith
    exact ⟨hle, hlt, hiff⟩
  · -- (3) 3D Pauli-Dirac Clifford principal-symbol identity
    intro ξ₁ ξ₂ ξ₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauli2]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauli3]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, pauli3]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two] <;>
        push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring
