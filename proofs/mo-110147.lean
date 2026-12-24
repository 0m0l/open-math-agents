import OMAStatements.S_mo_110147
import Mathlib

open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_mo_110147.main := by
  let f (n : ℕ) : ℝ := 1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1))
  have hH (n : ℕ) : ((harmonic (n + 1) : ℚ) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have hps (N : ℕ) : ∑ n ∈ range N, f n =
      ((harmonic (4 * N + 1) : ℝ) - (harmonic (2 * N) : ℝ) / 2 - 1 - (harmonic N : ℝ) / 2) / 2 := by
    induction N with
    | zero => simp [harmonic]
    | succ N ih =>
      rw [sum_range_succ, ih]
      have h4 : ((harmonic (4 * (N + 1) + 1) : ℚ) : ℝ) = (harmonic (4 * N + 1) : ℝ) +
          1 / (4 * (N : ℝ) + 2) + 1 / (4 * (N : ℝ) + 3) + 1 / (4 * (N : ℝ) + 4) + 1 / (4 * (N : ℝ) + 5) := by
        rw [show 4 * (N + 1) + 1 = 4 * N + 1 + 1 + 1 + 1 + 1 by ring, hH, hH, hH, hH]; push_cast; ring
      have h2 : ((harmonic (2 * (N + 1)) : ℚ) : ℝ) =
          (harmonic (2 * N) : ℝ) + 1 / (2 * (N : ℝ) + 1) + 1 / (2 * (N : ℝ) + 2) := by
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, hH, hH]; push_cast; ring
      have h1 : ((harmonic (N + 1) : ℚ) : ℝ) = (harmonic N : ℝ) + 1 / ((N : ℝ) + 1) := hH N
      rw [h4, h2, h1]; dsimp [f]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : (4 * ((N : ℝ) + 1) - 1) ≠ 0 := by linarith
      field_simp; ring
  show HasSum f (3 / 4 * Real.log 2 - 1 / 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by
    dsimp [f]
    have : (0 : ℝ) < 4 * ((n : ℝ) + 1) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity]
  simp_rw [hps]
  have hγ := Real.tendsto_harmonic_sub_log
  have hA := hγ.comp (tendsto_atTop_mono (fun N : ℕ => show N ≤ 4 * N + 1 by omega) tendsto_id)
  have hB := hγ.comp (tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) tendsto_id)
  have hD : Tendsto (fun N : ℕ => Real.log ((4 * (N : ℝ) + 1) / N)) atTop (𝓝 (Real.log 4)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp
      (((by simpa using tendsto_const_nhds (x := (4 : ℝ)).add tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun N : ℕ => (4 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 4))).congr'
        (by filter_upwards [eventually_ne_atTop 0] with N hN; have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
            field_simp))
  have hlim := ((((hA.sub (hB.div_const 2)).sub (hγ.div_const 2)).add
    (hD.sub (tendsto_const_nhds (x := Real.log 2 / 2)))).sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  rw [show ((Real.eulerMascheroniConstant - Real.eulerMascheroniConstant / 2 -
      Real.eulerMascheroniConstant / 2 + (Real.log 4 - Real.log 2 / 2)) - 1) / 2 =
      3 / 4 * Real.log 2 - 1 / 2 by
    rw [show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : Real.log ((4 * (N : ℝ) + 1) / N) = Real.log ((4 * N + 1 : ℕ) : ℝ) - Real.log N := by
    rw [Real.log_div (by positivity) hN']; push_cast; ring
  have h2 : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log N := by
    push_cast; rw [Real.log_mul (by norm_num) hN']
  dsimp only [Function.comp_def]; rw [h1, h2]; ring
