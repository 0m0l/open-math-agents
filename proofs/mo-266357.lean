import OMAStatements.S_mo_266357
import Mathlib

namespace OMA.Aux266357

open OMA.S_mo_266357 Filter Topology

theorem U (s a b c d : ℝ) (hs : 1 < s) (hdet : a * d = b * c)
    (h : (s - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 ≤ 1) : a = s ∧ d = 0 := by
  have h' : 0 ≤ 2 * s * (1 - ((s - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have key : (s + 1) * (a + d - s) ^ 2 + (s - 1) * (a - d - s) ^ 2 +
      (s + 1) * (b - c) ^ 2 + (s - 1) * (b + c) ^ 2 ≤ 0 := by
    nlinarith [h', hdet]
  have hT1 : 0 ≤ (s + 1) * (a + d - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hT2 : 0 ≤ (s - 1) * (a - d - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hT3 : 0 ≤ (s + 1) * (b - c) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hT4 : 0 ≤ (s - 1) * (b + c) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have z1 : (s + 1) * (a + d - s) ^ 2 = 0 := by linarith
  have z2 : (s - 1) * (a - d - s) ^ 2 = 0 := by linarith
  have w1 : a + d - s = 0 := by
    rcases mul_eq_zero.mp z1 with h1 | h1
    · linarith
    · exact (pow_eq_zero_iff two_ne_zero).mp h1
  have w2 : a - d - s = 0 := by
    rcases mul_eq_zero.mp z2 with h1 | h1
    · linarith
    · exact (pow_eq_zero_iff two_ne_zero).mp h1
  constructor <;> linarith

theorem lim_eq (G g : ℝ → ℝ) (hG : ContinuousAt G 0) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, 0 < t → G t = g t) : G 0 = g 0 := by
  have h1 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := hG.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have hev : g =ᶠ[𝓝[>] (0 : ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).symm
  exact tendsto_nhds_unique h1 (h2.congr' hev)

noncomputable def g1 (t : ℝ) : Mat := 1 + t • Matrix.diagonal ![1, 0]
noncomputable def g2 (t : ℝ) : Mat := 1 + t • Matrix.diagonal ![0, 1]

theorem g1_00 (t : ℝ) : g1 t 0 0 = 1 + t := by simp [g1]
theorem g1_01 (t : ℝ) : g1 t 0 1 = 0 := by simp [g1]
theorem g1_10 (t : ℝ) : g1 t 1 0 = 0 := by simp [g1]
theorem g1_11 (t : ℝ) : g1 t 1 1 = 1 := by simp [g1]
theorem g2_00 (t : ℝ) : g2 t 0 0 = 1 := by simp [g2]
theorem g2_01 (t : ℝ) : g2 t 0 1 = 0 := by simp [g2]
theorem g2_10 (t : ℝ) : g2 t 1 0 = 0 := by simp [g2]
theorem g2_11 (t : ℝ) : g2 t 1 1 = 1 + t := by simp [g2]

end OMA.Aux266357

open OMA.S_mo_266357 OMA.Aux266357 in
theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  have hc : ContinuousAt F 1 := hdiff.continuousAt
  have hg1c : Continuous g1 := continuous_const.add (continuous_id.smul continuous_const)
  have hg2c : Continuous g2 := continuous_const.add (continuous_id.smul continuous_const)
  have hg10 : g1 0 = 1 := by simp [g1]
  have hg20 : g2 0 = 1 := by simp [g2]
  have hG1 : ContinuousAt (fun t : ℝ => F (g1 t) 1 1) 0 := by
    have h1 : ContinuousAt F (g1 0) := by rw [hg10]; exact hc
    have h2 : ContinuousAt (fun t => F (g1 t)) 0 := h1.comp hg1c.continuousAt
    exact (continuous_apply_apply (1 : Fin 2) (1 : Fin 2)).continuousAt.comp h2
  have hG2 : ContinuousAt (fun t : ℝ => F (g2 t) 1 1) 0 := by
    have h1 : ContinuousAt F (g2 0) := by rw [hg20]; exact hc
    have h2 : ContinuousAt (fun t => F (g2 t)) 0 := h1.comp hg2c.continuousAt
    exact (continuous_apply_apply (1 : Fin 2) (1 : Fin 2)).continuousAt.comp h2
  have v1 : ∀ t : ℝ, 0 < t → F (g1 t) 1 1 = 0 := by
    intro t ht
    have hd := (hF (g1 t)).1
    rw [Matrix.det_fin_two] at hd
    have hcomp := (hF (g1 t)).2 (Matrix.diagonal ![1 + t, 0]) (by simp [Matrix.det_fin_two])
    have e : errorSq (g1 t) (Matrix.diagonal ![1 + t, 0]) = 1 := by
      simp [errorSq, g1_00, g1_01, g1_10, g1_11]
    rw [e] at hcomp
    unfold errorSq at hcomp
    rw [g1_00, g1_01, g1_10, g1_11] at hcomp
    exact (U (1 + t) (F (g1 t) 0 0) (F (g1 t) 0 1) (F (g1 t) 1 0) (F (g1 t) 1 1)
      (by linarith) (by linarith) (by linarith [hcomp])).2
  have v2 : ∀ t : ℝ, 0 < t → F (g2 t) 1 1 = 1 + t := by
    intro t ht
    have hd := (hF (g2 t)).1
    rw [Matrix.det_fin_two] at hd
    have hcomp := (hF (g2 t)).2 (Matrix.diagonal ![0, 1 + t]) (by simp [Matrix.det_fin_two])
    have e : errorSq (g2 t) (Matrix.diagonal ![0, 1 + t]) = 1 := by
      simp [errorSq, g2_00, g2_01, g2_10, g2_11]
    rw [e] at hcomp
    unfold errorSq at hcomp
    rw [g2_00, g2_01, g2_10, g2_11] at hcomp
    exact (U (1 + t) (F (g2 t) 1 1) (F (g2 t) 0 1) (F (g2 t) 1 0) (F (g2 t) 0 0)
      (by linarith) (by linarith) (by linarith [hcomp])).1
  have e1 := lim_eq (fun t => F (g1 t) 1 1) (fun _ => 0) hG1 continuousAt_const v1
  have e2 := lim_eq (fun t => F (g2 t) 1 1) (fun t => 1 + t) hG2
    (continuous_const.add continuous_id).continuousAt v2
  simp only [hg10, hg20] at e1 e2
  linarith
