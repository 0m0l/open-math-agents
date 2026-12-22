import OMAStatements.S_mo_356279
import Mathlib

open OMA.S_mo_356279 in
theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (4, 0), (0, 3), ?_, ?_⟩
  · simp only [area]; norm_num
  intro n
  refine ⟨fun i => 4 * ((i : ℝ) + 2) ^ 2 / (((i : ℝ) + 3) * (9 * (i : ℝ) + 15)), ?_, ?_⟩
  · intro i j h
    simp only at h
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have key : 3 * ((j : ℝ) - i) * (2 * i * j + 3 * i + 3 * j + 4) = 0 := by nlinarith
    have hpos : (0 : ℝ) < 2 * i * j + 3 * i + 3 * j + 4 := by positivity
    have : ((j : ℝ) - i) = 0 := by
      rcases mul_eq_zero.mp key with h1 | h1
      · linarith
      · linarith
    apply Fin.ext
    exact_mod_cast (by linarith : (i : ℝ) = j)
  · intro i
    set k : ℝ := ((i : ℕ) : ℝ) with hk
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; nlinarith
    refine ⟨(k + 2) / (k + 3), 4 * (k + 2) / (9 * k + 15), by positivity, ?_, by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [div_lt_one (by positivity)]; linarith
    simp only [area, sideLength, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    have hu : 0 ≤ (k + 2) / (k + 3) := by positivity
    have hv : 0 ≤ 4 * (k + 2) / (9 * k + 15) := by positivity
    have s1 : Real.sqrt (((k + 2) / (k + 3) * 4) ^ 2) = (k + 2) / (k + 3) * 4 :=
      Real.sqrt_sq (by positivity)
    have s2 : Real.sqrt ((4 * (k + 2) / (9 * k + 15) * 3) ^ 2) = 4 * (k + 2) / (9 * k + 15) * 3 :=
      Real.sqrt_sq (by positivity)
    have s3 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have s4 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have s5 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    norm_num
    rw [s1, s2, abs_of_nonneg hu, abs_of_nonneg hv, ← hk]
    have h3 : (k + 3) ≠ 0 := by positivity
    have h15 : (9 * k + 15) ≠ 0 := by positivity
    constructor
    · field_simp; ring
    · field_simp; ring
