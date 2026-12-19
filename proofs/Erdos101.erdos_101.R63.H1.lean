import OMAReductions.R_Erdos101_erdos_101_R63
import Mathlib

/-!
# Erdos101.erdos_101.R63.H1: splitters, the Nagel point, the Nagel line and the Spieker centre

With side lengths `a, b, c` and `s = a + b + c`: `dist B T_A = (a + b - c) / 2` (the triangle
inequality makes the parameter nonnegative), `Na = ((b + c - a) A + (c + a - b) B + (a + b - c) C) / s`
from each vertex, `I = (a A + b B + c C) / s`, so `(2 I + Na) / 3` is the centroid and the Spieker
centre `(I + Na) / 2` is the incenter of the medial triangle; all are coordinate identities.
-/

namespace OMA.R63H1Proof
lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist2 (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y = Real.sqrt ((X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dsq (X Y : EuclideanSpace ℝ (Fin 2)) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [dist2, Real.sq_sqrt (by positivity)]

end OMA.R63H1Proof

open OMA.R63H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63.H1 := by
  intro S B hB A B₀ C hdet a b c M₁ M₂ M₃ T_A T_B T_C Na I G Sp
  have hBC : B₀ ≠ C := by intro h; apply hdet; rw [h]; ring
  have hCA : C ≠ A := by intro h; apply hdet; rw [h]; ring
  have hAB : A ≠ B₀ := by intro h; apply hdet; rw [h]; ring
  have ha : 0 < a := dist_pos.mpr hBC
  have hb : 0 < b := dist_pos.mpr hCA
  have hc : 0 < c := dist_pos.mpr hAB
  have t1 : c ≤ a + b := by
    show dist A B₀ ≤ dist B₀ C + dist C A
    have := dist_triangle A C B₀
    rw [dist_comm A C, dist_comm C B₀] at this; linarith
  have t2 : a ≤ b + c := by
    show dist B₀ C ≤ dist C A + dist A B₀
    have := dist_triangle B₀ A C
    rw [dist_comm B₀ A, dist_comm A C] at this; linarith
  have t3 : b ≤ c + a := by
    show dist C A ≤ dist A B₀ + dist B₀ C
    have := dist_triangle C B₀ A
    rw [dist_comm C B₀, dist_comm B₀ A] at this; linarith
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hbc : b + c ≠ 0 := by linarith
  have hs : a + b + c ≠ 0 := by linarith
  have hd1 : dist B₀ T_A = (a + b - c) / 2 := by
    simp only [T_A]
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      show dist B₀ C = a from rfl]
    field_simp
  have hd2 : dist T_A C = (a - b + c) / 2 := by
    simp only [T_A]
    rw [dist_lineMap_right, Real.norm_eq_abs,
      show (1 : ℝ) - (a + b - c) / (2 * a) = (a - b + c) / (2 * a) by field_simp; ring,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith)), show dist B₀ C = a from rfl]
    field_simp
  have e3 : Na = AffineMap.lineMap B₀ T_B ((2 * b) / (a + b + c)) := by
    apply pt_eq <;> simp only [Na, T_A, T_B, lm] <;> field_simp <;> ring
  have e4 : Na = AffineMap.lineMap C T_C ((2 * c) / (a + b + c)) := by
    apply pt_eq <;> simp only [Na, T_A, T_C, lm] <;> field_simp <;> ring
  have e5 : AffineMap.lineMap I Na (1 / 3 : ℝ) = G := by
    apply pt_eq <;> simp only [Na, T_A, I, G, M₁, lm] <;> field_simp <;> ring
  refine ⟨by rw [hd1, hd2]; ring, by rw [hd1]; ring, e3, e4, e5, ?_, ?_, ?_⟩
  · rw [← e5, dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 3)]
    ring
  · apply pt_eq <;> simp only [Sp, Na, T_A, I, M₁, M₂, M₃, lm] <;> field_simp <;> ring
  · intro L₁ _ L₂ _ L₃ _ hA1 hT1 hB2 hT2 hC3 hT3
    refine ⟨AffineMap.lineMap_mem _ hA1 hT1, ?_, ?_⟩
    · rw [e3]; exact AffineMap.lineMap_mem _ hB2 hT2
    · rw [e4]; exact AffineMap.lineMap_mem _ hC3 hT3
