import OMAStatements.S_mo_176812
import Mathlib

namespace OMA_H_S
open Matrix

lemma inv1 (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h]; simp

lemma fricke (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B * A.adjugate * B.adjugate).trace = B.det * A.trace ^ 2 + A.det * B.trace ^ 2
      + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma key (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (hB : B.det = 1) :
    (A * B * A⁻¹ * B⁻¹).trace = A.trace ^ 2 + B.trace ^ 2
      + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 := by
  rw [inv1 A hA, inv1 B hB, fricke, hA, hB]; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_176812.main := by
  refine ⟨?_, ?_⟩
  · intro A B hA hB
    rw [OMA_H_S.key A B hA hB]
    constructor <;> intro h <;> linarith
  · intro x y z hx h
    have hs : 0 < x ^ 2 - 4 := by nlinarith
    obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = x ^ 2 - 4 :=
      ⟨Real.sqrt (x^2-4), Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (x + s) / 2 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (x - s) / 2 := ⟨_, rfl⟩
    have hlm : l * m = 1 := by rw [hl, hm]; linear_combination (-1/4 : ℝ) * hs2
    have hsum : l + m = x := by rw [hl, hm]; ring
    have hd : l - m ≠ 0 := by
      have : l - m = s := by rw [hl, hm]; ring
      rw [this]; exact hs0.ne'
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (z - y * m) / (l - m) := ⟨_, rfl⟩
    have haz : l * a + m * (y - a) = z := by
      have : a * (l - m) = z - y * m := by rw [ha]; field_simp
      linear_combination this
    have hA : (!![l, 0; 0, m] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      simp [Matrix.det_fin_two, hlm]
    have hB : (!![a, 1; a * (y - a) - 1, y - a] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      simp [Matrix.det_fin_two]
    have tA : (!![l, 0; 0, m] : Matrix (Fin 2) (Fin 2) ℝ).trace = x := by
      simp [Matrix.trace_fin_two, hsum]
    have tB : (!![a, 1; a * (y - a) - 1, y - a] : Matrix (Fin 2) (Fin 2) ℝ).trace = y := by
      simp [Matrix.trace_fin_two]
    have tAB : ((!![l, 0; 0, m] : Matrix (Fin 2) (Fin 2) ℝ) * !![a, 1; a * (y - a) - 1, y - a]).trace = z := by
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, haz]
    have tC := OMA_H_S.key _ _ hA hB
    rw [tA, tB, tAB] at tC
    have tC2 := tC.trans (show _ = (-2 : ℝ) by linarith)
    refine ⟨_, _, hA, hB, tA, tB, tAB, tC2, ?_⟩
    intro hc
    have hz : z ≠ 0 := by
      intro hz
      subst hz
      nlinarith [sq_nonneg y]
    generalize (!![l, 0; 0, m] : Matrix (Fin 2) (Fin 2) ℝ) = A at *
    generalize (!![a, 1; a * (y - a) - 1, y - a] : Matrix (Fin 2) (Fin 2) ℝ) = B at *
    have uA : IsUnit A.det := by rw [hA]; exact isUnit_one
    have uB : IsUnit B.det := by rw [hB]; exact isUnit_one
    have h1 : A * B = -(B * A) := by
      have := congrArg (fun M => M * B * A) hc
      have e : A * B * A⁻¹ * B⁻¹ * B * A = A * B := by
        rw [Matrix.nonsing_inv_mul_cancel_right _ _ uB, Matrix.nonsing_inv_mul_cancel_right _ _ uA]
      simp only [e] at this
      rw [this]; simp
    have h2 := congrArg Matrix.trace h1
    rw [Matrix.trace_neg, Matrix.trace_mul_comm B A, tAB] at h2
    exact hz (by linarith)
