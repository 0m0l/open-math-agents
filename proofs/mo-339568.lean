import OMAStatements.S_mo_339568
import Mathlib

open OMA.S_mo_339568

theorem OMA.solution : type_of% @OMA.S_mo_339568.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) O'Neill fiber-shrinking PSC lemma with explicit threshold
    intro B₀ F₀ A₀ hB hF hA
    let D : ℝ := B₀ + A₀ + 2
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let t₀ : ℝ := min 1 (Real.sqrt (F₀ / D))
    have ht0_pos : 0 < t₀ := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hF hD_pos))
    refine ⟨t₀, ht0_pos, fun RB RF A t hRB hRF hAA ht hlt => ?_⟩
    unfold oneillR
    have ht1 : t < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hts : t < Real.sqrt (F₀ / D) := lt_of_lt_of_le hlt (min_le_right _ _)
    have ht2_le1 : t ^ 2 < 1 := by nlinarith
    have ht2_lt : t ^ 2 < F₀ / D := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (F₀ / D)]) hts
      rwa [Real.sq_sqrt (div_pos hF hD_pos).le] at hsq
    have hD_lt : D < t⁻¹ ^ 2 * F₀ := by
      have h1 : t ^ 2 * D < F₀ := (lt_div_iff₀ hD_pos).mp ht2_lt
      have ht2_pos : 0 < t ^ 2 := by positivity
      have hinv : t⁻¹ ^ 2 = (t ^ 2)⁻¹ := by field_simp [ht.ne']
      rw [hinv]
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht2_pos)
      have h3 : (t ^ 2)⁻¹ * (t ^ 2 * D) = D := by field_simp [ht2_pos.ne']
      linarith
    have hA_bound : t ^ 2 * A ≤ A₀ := by
      rcases le_or_gt A 0 with hAn | hAp
      · nlinarith [sq_nonneg t]
      · nlinarith
    have hRF_le : t⁻¹ ^ 2 * F₀ ≤ t⁻¹ ^ 2 * RF :=
      mul_le_mul_of_nonneg_left hRF (sq_nonneg _)
    dsimp [D] at hD_lt
    linarith
  · -- (2) Round-sphere product PSC stabilization
    intro n B₀ hn hB
    have hsn : 0 < sphereScal n := by
      unfold sphereScal
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    let D : ℝ := B₀ + 1
    have hD_pos : 0 < D := by dsimp [D]; linarith
    refine ⟨Real.sqrt (sphereScal n / D), Real.sqrt_pos.mpr (div_pos hsn hD_pos),
      fun RM r hRM hr hlt => ?_⟩
    have hr2_lt : r ^ 2 < sphereScal n / D := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (sphereScal n / D)]) hlt
      rwa [Real.sq_sqrt (div_pos hsn hD_pos).le] at hsq
    have h1 : D < sphereScal n / r ^ 2 := by
      have h2 : r ^ 2 * D < sphereScal n := (lt_div_iff₀ hD_pos).mp hr2_lt
      rw [lt_div_iff₀ (by positivity : 0 < r ^ 2)]
      linarith
    dsimp [D] at h1
    linarith
  · -- (3) Exact S^n and HP^m scalar curvatures
    intro n m
    refine ⟨fun hn => ?_, by simp [sphereScal], fun hm => ?_, by unfold hpScal; push_cast; norm_num, by unfold hpScal; push_cast; norm_num⟩
    · unfold sphereScal
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    · unfold hpScal
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
  · -- (4) Ideal closure of ker α for cobordism ring homomorphisms
    intro R S _ _ α x y F hF
    refine ⟨by rw [map_mul, hF, mul_zero], by rw [map_mul, hF, zero_mul], fun hx hy => ?_⟩
    exact ⟨by rw [map_add, hx, hy, add_zero], by rw [map_neg, hx, neg_zero]⟩
