import OMAStatements.S_mo_257896
import Mathlib

open Filter Topology
open OMA.S_mo_257896

theorem OMA.solution : type_of% @OMA.S_mo_257896.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Minimal model central charges
    refine ⟨?_, ?_, by unfold minimalC; norm_num, by unfold minimalC; norm_num,
      by unfold minimalC; norm_num, by unfold minimalC; norm_num, by unfold minimalC; norm_num⟩
    · intro p hp
      have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      have h1 : minimalC p (p + 1) = 1 - 6 / ((p : ℚ) * ((p : ℚ) + 1)) := by
        unfold minimalC; push_cast; ring
      have h2 : minimalC (p + 1) (p + 2) = 1 - 6 / (((p : ℚ) + 1) * ((p : ℚ) + 2)) := by
        unfold minimalC; push_cast; ring
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [h1, sub_nonneg, div_le_one (by positivity : (0 : ℚ) < (p : ℚ) * ((p : ℚ) + 1))]
        nlinarith
      · rw [h1, h2]
        have hd : 6 / (((p : ℚ) + 1) * ((p : ℚ) + 2)) < 6 / ((p : ℚ) * ((p : ℚ) + 1)) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
        linarith
      · rw [h1]; linarith [div_pos (by norm_num : (0 : ℚ) < 6) (by positivity : (0 : ℚ) < (p : ℚ) * ((p : ℚ) + 1))]
    · have hfn : (fun p : ℕ ↦ (minimalC p (p + 1) : ℝ)) =
          fun p : ℕ ↦ 1 - 6 / ((p : ℝ) * ((p : ℝ) + 1)) := by
        funext p; unfold minimalC; push_cast; ring
      rw [hfn]
      have hden : Tendsto (fun p : ℕ ↦ (p : ℝ) * ((p : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdiv : Tendsto (fun p : ℕ ↦ (6 : ℝ) / ((p : ℝ) * ((p : ℝ) + 1))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hdiv
  · -- 2. Kac conformal weights
    refine ⟨?_, by unfold kacH; norm_num, by unfold kacH; norm_num, by unfold kacH; norm_num, ?_⟩
    · intro p q r s hp hq
      constructor
      · unfold kacH
        have h : q * (p - r) - p * (q - s) = -(q * r - p * s) := by ring
        rw [h]; push_cast; ring
      · unfold kacH; ring
    · intro p r s hp hr1 hrp hs1 hsp
      unfold kacH
      refine div_nonneg ?_ (by
        have hp' : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
        positivity)
      have hdiff_ne : (p + 1) * r - p * s ≠ 0 := by
        intro h0
        have heq : p * (s - r) = r := by linarith
        have hdvd : p ∣ r := ⟨s - r, heq.symm⟩
        have hle := Int.le_of_dvd (by omega) hdvd
        omega
      have habs : 1 ≤ |(p + 1) * r - p * s| := Int.one_le_abs hdiff_ne
      have hsq : (1 : ℤ) ≤ ((p + 1) * r - p * s) ^ 2 := by
        have := sq_le_sq' (by linarith) habs
        simpa [abs_of_nonneg (abs_nonneg _)] using (by simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) habs 2)
      have hcast : (1 : ℚ) ≤ (((p + 1) * r - p * s : ℤ) : ℚ) ^ 2 := by exact_mod_cast hsq
      have hqp : (((p + 1) - p : ℤ) : ℚ) ^ 2 = 1 := by push_cast; ring
      linarith
  · -- 3. Exact 2-site Jordan-Wigner CAR and Majorana Clifford algebra
    have h1r : ∀ i j : Fin 4, jwC1.conjTranspose i j = jwC1 j i := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, jwC1]
    have h2r : ∀ i j : Fin 4, jwC2.conjTranspose i j = jwC2 j i := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, jwC2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply,
        h1r, h2r, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [jwC1, jwC2] <;>
        norm_num
