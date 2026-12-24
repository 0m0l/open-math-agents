import OMAStatements.S_mo_315732
import Mathlib
open Real

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315732.main) := by
  intro h
  obtain ⟨C, hC, hmain⟩ := h
  have ht : Tendsto (fun d : ℕ => (((fun d : ℕ => d) d : ℕ) : ℝ) / √ (d:ℝ)) atTop atTop := by
    simp only [div_sqrt]
    exact tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hmain 1 1 one_pos le_rfl le_rfl (fun d => d) (fun d hd => ⟨hd, le_rfl⟩) ht
  have h2 : ∀ᶠ d : ℕ in atTop, exp (C * 1 ^ 4 * ((1:ℕ):ℝ) ^ 2 / (d:ℝ) ^ 2 * (((fun d : ℕ => d) d : ℕ) : ℝ) ^ 2)
      < OMA.S_mo_315732.moment ((fun d : ℕ => d) d) d 1 1 := by
    rw [eventually_atTop]
    refine ⟨⌈324 * (3 + |C|)⌉₊ + 1, fun d hd => ?_⟩
    have hdR : (324 * (3 + |C|) : ℝ) ≤ d := by
      have := Nat.le_ceil (324 * (3 + |C|))
      have h' : ((⌈324 * (3 + |C|)⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.le_succ _).trans hd
      linarith
    have hd1 : (1 : ℝ) ≤ d := by have := abs_nonneg C; linarith
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hL : C * 1 ^ 4 * ((1:ℕ):ℝ) ^ 2 / (d:ℝ) ^ 2 * (((fun d : ℕ => d) d : ℕ) : ℝ) ^ 2 = C := by
      simp only [Nat.cast_one]; field_simp
    rw [hL]
    set s := √ (d : ℝ) with hs_def
    have hs2 : s ^ 2 = d := sq_sqrt (by positivity)
    have hs1 : 1 ≤ s := by rw [hs_def]; exact one_le_sqrt.mpr hd1
    have hspos : 0 < s := by linarith
    set E := exp 1 with hE
    have hE3 : E < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hE2 : 2 < E := lt_trans (by norm_num) exp_one_gt_d9
    -- erf bound
    set x := 1 / s with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hspos]; exact hs1
    have hint : x * exp (-1) ≤ ∫ u in (0:ℝ)..x, exp (-(u ^ 2)) := by
      have := intervalIntegral.integral_mono_on hx0 (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
        ((by fun_prop : Continuous fun u : ℝ => exp (-(u ^ 2))).intervalIntegrable 0 x)
        (fun u hu => exp_le_exp.mpr (by nlinarith [hu.1, hu.2] : (-1:ℝ) ≤ -(u ^ 2)))
      simpa using this
    have hpi : 1 ≤ 2 / √ π := by
      have : √ π ≤ 2 := by
        rw [show (2:ℝ) = √ 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt pi_le_four
      rw [le_div_iff₀ (sqrt_pos.mpr pi_pos)]; linarith
    have hipos : 0 ≤ ∫ u in (0:ℝ)..x, exp (-(u ^ 2)) :=
      intervalIntegral.integral_nonneg hx0 (fun u _ => (exp_pos _).le)
    have herf : x * exp (-1) ≤ OMA.S_mo_315732.erf x := by
      unfold OMA.S_mo_315732.erf
      nlinarith
    have hEinv : exp (-1) * E = 1 := by rw [hE, ← exp_add]; simp
    -- sum
    set S := ∑ j : Fin d, OMA.S_mo_315732.erf ((if (fun _ : Fin d => true) j then (1:ℝ) else -1) / s)
      with hS_def
    have hS : S = d * OMA.S_mo_315732.erf x := by
      rw [hS_def]; simp [hx]
    have hSE : s ≤ S * E := by
      rw [hS, ← hs2]
      have : s ^ 2 * (x * exp (-1)) * E = s := by
        rw [hx]; field_simp; nlinarith [hEinv]
      have hxe : 0 ≤ x * exp (-1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left herf (by positivity : (0:ℝ) ≤ s ^ 2 * E)]
    have hS0 : 0 ≤ S := by nlinarith
    have hS2 : (d : ℝ) ≤ 9 * S ^ 2 := by
      have : s ^ 2 ≤ (S * E) ^ 2 := pow_le_pow_left₀ hspos.le hSE 2
      have hE9 : E ^ 2 ≤ 9 := by nlinarith
      have : (S * E) ^ 2 ≤ 9 * S ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg S]
      linarith
    set D := exp S - 1 with hD
    have hDS : S ^ 2 / 2 ≤ D := by
      have := quadratic_le_exp_of_nonneg hS0; linarith
    have hD18 : (d : ℝ) / 18 ≤ D := by linarith
    have hDD : 2 * (d : ℝ) + C < D * D := by
      have h18 : 0 ≤ (d:ℝ) / 18 := by positivity
      have : (d / 18) * (d / 18) ≤ D * D := mul_le_mul hD18 hD18 h18 (h18.trans hD18)
      have hCa := le_abs_self C
      nlinarith
    -- moment lower bound
    have hdev : OMA.S_mo_315732.deviation d 1 (fun _ : Fin d => true) = D := by
      unfold OMA.S_mo_315732.deviation; rfl
    have hmom : exp ((1:ℕ) * D * D) / (4:ℝ) ^ d ≤ OMA.S_mo_315732.moment ((fun d : ℕ => d) d) d 1 1 := by
      unfold OMA.S_mo_315732.moment
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← hdev]
      refine le_trans ?_ (Finset.single_le_sum (f := fun z => ∑ w : Fin d → Bool,
        exp (((1:ℕ):ℝ) * OMA.S_mo_315732.deviation d 1 z * OMA.S_mo_315732.deviation d 1 w))
        (fun z _ => Finset.sum_nonneg (fun w _ => (exp_pos _).le)) (Finset.mem_univ (fun _ => true)))
      exact Finset.single_le_sum (f := fun w => exp (((1:ℕ):ℝ) *
        OMA.S_mo_315732.deviation d 1 (fun _ => true) * OMA.S_mo_315732.deviation d 1 w))
        (fun w _ => (exp_pos _).le) (Finset.mem_univ (fun _ => true))
    refine lt_of_lt_of_le ?_ hmom
    rw [lt_div_iff₀ (by positivity)]
    have h4 : (4:ℝ) ^ d ≤ exp (d * 2) := by
      rw [exp_nat_mul]
      apply pow_le_pow_left₀ (by norm_num)
      have : (4:ℝ) < exp 2 := by
        have := add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)
        have h22 : exp 2 = E * E := by rw [hE, ← exp_add]; norm_num
        nlinarith
      exact this.le
    calc exp C * 4 ^ d ≤ exp C * exp (d * 2) :=
          mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ = exp (C + d * 2) := (exp_add _ _).symm
      _ < exp ((1:ℕ) * D * D) := by
          rw [exp_lt_exp]; push_cast; linarith
  obtain ⟨d, hd1, hd2⟩ := (h1.and h2).exists
  linarith
