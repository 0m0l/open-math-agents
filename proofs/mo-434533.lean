import OMAStatements.S_mo_434533
import Mathlib

open OMA.S_mo_434533

theorem OMA.solution : type_of% @OMA.S_mo_434533.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Γ(2) subgroup and parabolic generators
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, by simp, by simp⟩
    · refine ⟨by rw [Matrix.det_fin_two]; norm_num, by simp, by simp, by simp, by simp⟩
    · refine ⟨by rw [Matrix.det_fin_two]; unfold genT2; norm_num,
        by simp [genT2], by simp [genT2], by simp [genT2], by simp [genT2]⟩
    · refine ⟨by rw [Matrix.det_fin_two]; unfold genL2; norm_num,
        by simp [genL2], by simp [genL2], by simp [genL2], by simp [genL2]⟩
    · intro h
      have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      change (∑ k : Fin 2, genT2 0 k * genL2 k 0) = (∑ k : Fin 2, genL2 0 k * genT2 k 0) at h00
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h00
      norm_num [genT2, genL2] at h00
    · intro A B hA hB
      rcases hA with ⟨hdA, ha00, ha01, ha10, ha11⟩
      rcases hB with ⟨hdB, hb00, hb01, hb10, hb11⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [Matrix.det_mul, hdA, hdB, mul_one]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [Int.add_emod, Int.mul_emod (A 0 0), Int.mul_emod (A 0 1), ha00, hb00, ha01, hb10]; norm_num
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [Int.add_emod, Int.mul_emod (A 0 0), Int.mul_emod (A 0 1), ha00, hb01, ha01, hb11]; norm_num
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [Int.add_emod, Int.mul_emod (A 1 0), Int.mul_emod (A 1 1), ha10, hb00, ha11, hb10]; norm_num
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [Int.add_emod, Int.mul_emod (A 1 0), Int.mul_emod (A 1 1), ha10, hb01, ha11, hb11]; norm_num
      · rw [Matrix.det_fin_two]; rw [Matrix.det_fin_two] at hdA
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · simp only [Matrix.of_apply, Matrix.cons_val_zero]; omega
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · -- (2) Surjectivity of mod-2 reduction SL(2, ℤ) → SL(2, ZMod 2)
    intro M hM
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM
    have hcases : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
        (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
        (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
        (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
        (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by decide
    have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    have h1 : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
        ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = 1 ∧
          (A 0 0 : ZMod 2) = a ∧ (A 0 1 : ZMod 2) = b ∧
          (A 1 0 : ZMod 2) = c ∧ (A 1 1 : ZMod 2) = d := by
      intro a b c d hab
      rcases hcases a b c d hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨Matrix.of ![![1, 0], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp, by simp, by simp⟩
      · exact ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp, by simp, by simp⟩
      · exact ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp, by simp, by simp⟩
      · exact ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp [hm1], by simp, by simp⟩
      · exact ⟨Matrix.of ![![0, -1], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp [hm1], by simp, by simp⟩
      · exact ⟨Matrix.of ![![1, -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num,
          by simp, by simp [hm1], by simp, by simp⟩
    obtain ⟨A, hAd, h00, h01, h10, h11⟩ := h1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd
    refine ⟨A, hAd, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> assumption
  · -- (3) |SL(2, ZMod 2)| = 6
    decide
  · -- (4) Exact cyclic graph Laplacian eigenvalue 4 sin²(π / N) and bound
    intro N hN
    dsimp only
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpi_lt : Real.pi / (N : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
    have hsin_pos : 0 < Real.sin (Real.pi / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_lt
    refine ⟨?_, ?_, ?_, by positivity, ?_⟩
    · intro j
      have harg : 2 * Real.pi * ((j + (N : ℤ) : ℤ) : ℝ) / (N : ℝ) =
          2 * Real.pi * (j : ℝ) / (N : ℝ) + 2 * Real.pi := by
        push_cast; field_simp [hN_pos.ne']
      rw [harg, Real.cos_add_two_pi]
    · simp
    · intro j
      unfold cycLap
      set θ : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
      set δ : ℝ := 2 * Real.pi / (N : ℝ)
      have hplus : 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (N : ℝ) = θ + δ := by
        dsimp only [θ, δ]; push_cast; ring
      have hminus : 2 * Real.pi * ((j - 1 : ℤ) : ℝ) / (N : ℝ) = θ - δ := by
        dsimp only [θ, δ]; push_cast; ring
      dsimp only
      rw [hplus, hminus, Real.cos_add, Real.cos_sub]
      have hhalf : 1 - Real.cos δ = 2 * (Real.sin (Real.pi / (N : ℝ))) ^ 2 := by
        have h := Real.cos_two_mul (Real.pi / (N : ℝ))
        have h2d : 2 * (Real.pi / (N : ℝ)) = δ := by dsimp only [δ]; ring
        rw [h2d] at h
        have hs := Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))
        linarith
      linear_combination 2 * Real.cos θ * hhalf
    · have hle : Real.sin (Real.pi / (N : ℝ)) ≤ Real.pi / (N : ℝ) :=
        Real.sin_le (by positivity)
      have hsq : (Real.sin (Real.pi / (N : ℝ))) ^ 2 ≤ (Real.pi / (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hsin_pos.le hle 2
      have hrw : 4 * (Real.pi / (N : ℝ)) ^ 2 = 4 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by ring
      linarith
  · -- (5) λ₁(C_N) → 0 as N → ∞
    have hdiv : Filter.Tendsto (fun N : ℕ => Real.pi / (N : ℝ)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using h.const_mul Real.pi
    have hsin : Filter.Tendsto (fun N : ℕ => Real.sin (Real.pi / (N : ℝ))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sin.tendsto 0).comp hdiv
    simpa using (hsin.pow 2).const_mul (4 : ℝ)
