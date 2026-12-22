import OMAStatements.S_mo_275952

open Complex Filter OMA.S_mo_275952
open scoped BigOperators Topology

namespace MixedBesselSeries

private theorem coefficient_succ {μ x : ℂ} {k : ℕ} (h : μ + k + 1 ≠ 0) :
    coefficient μ x (k+1) = x / ((k+1 : ℂ) * (μ+k+1)) * coefficient μ x k := by
  have he : μ + ((k+1 : ℕ) : ℂ) + 1 = (μ + k + 1) + 1 := by push_cast; ring
  unfold coefficient
  rw [he, Complex.Gamma_add_one _ h]
  simp only [Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_norm_coefficient (μ x : ℂ) : Summable (fun k => ‖coefficient μ x k‖) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 2 * ‖x‖ - μ.re)
  refine summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  let z : ℂ := μ + k + 1
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hzre : z.re = μ.re + (k : ℝ) + 1 := by simp [z]
  have hzpos : 0 < z.re := by linarith [norm_nonneg x]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hzpos
  have hnorm : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hkpos : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden : 0 < ((k : ℝ) + 1) * ‖z‖ :=
    mul_pos (zero_lt_one.trans_le hkpos) (hzpos.trans_le hnorm)
  have hden' : ‖z‖ ≤ ((k : ℝ) + 1) * ‖z‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hkpos (norm_nonneg z)
  have hquot : ‖x / ((k+1 : ℂ) * z)‖ ≤ (1/2 : ℝ) := by
    rw [norm_div, norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ, div_le_iff₀ hden]
    linarith
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    coefficient_succ hz0, norm_mul]
  exact mul_le_mul_of_nonneg_right hquot (norm_nonneg _)

theorem convolution_hasSum (μ η x y : ℂ) :
    HasSum (convolution μ η x y) ((∑' j, coefficient μ x j) * ∑' k, coefficient η y k) := by
  exact hasSum_sum_range_mul_of_summable_norm (summable_norm_coefficient μ x)
    (summable_norm_coefficient η y)

theorem mixed_nonIntegral_series (μ ν u v : ℂ) :
    modifiedI μ u * modifiedKNonIntegral ν v =
      (Real.pi : ℂ) * (u/2)^μ / (2 * Complex.sin (Real.pi * ν)) *
      ((v/2)^(-ν) * (∑' m, convolution μ (-ν) ((u/2)^2) ((v/2)^2) m) -
        (v/2)^ν * ∑' m, convolution μ ν ((u/2)^2) ((v/2)^2) m) := by
  rw [(convolution_hasSum μ (-ν) ((u/2)^2) ((v/2)^2)).tsum_eq,
    (convolution_hasSum μ ν ((u/2)^2) ((v/2)^2)).tsum_eq]
  unfold modifiedKNonIntegral modifiedI
  ring

private theorem harmonic_bounds (n : ℕ) : 0 ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      (inv_le_one₀ hpos).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨add_nonneg ih.1 (inv_nonneg.mpr hpos.le), add_le_add ih.2 hinv⟩

theorem summable_norm_weightedCoefficient (n : ℕ) (y : ℂ) :
    Summable (fun k => ‖weightedCoefficient n y k‖) := by
  let C : ℝ := n + 2 + 2*|Real.eulerMascheroniConstant|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply ((summable_norm_coefficient (n : ℂ) (2*y)).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  have h2 (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hw : |(harmonic k : ℝ) + (harmonic (n+k) : ℝ) - 2*Real.eulerMascheroniConstant| ≤
      C * (2 : ℝ)^k := by
    calc
      _ ≤ |(harmonic k : ℝ) + (harmonic (n+k) : ℝ)| + |2*Real.eulerMascheroniConstant| := by
        simpa using abs_sub_le ((harmonic k : ℝ) + (harmonic (n+k) : ℝ)) 0
          (2*Real.eulerMascheroniConstant)
      _ ≤ (k : ℝ) + (n+k : ℕ) + 2*|Real.eulerMascheroniConstant| := by
        rw [abs_of_nonneg (add_nonneg (harmonic_bounds k).1 (harmonic_bounds (n+k)).1), abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        gcongr
        · exact (harmonic_bounds k).2
        · exact (harmonic_bounds (n+k)).2
      _ ≤ C * ((k : ℝ)+1) := by
        dsimp [C]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg Real.eulerMascheroniConstant)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2 k) hC
  have hscale : coefficient (n : ℂ) (2*y) k = (2:ℂ)^k * coefficient n y k := by
    simp [coefficient, mul_pow, mul_div_assoc]
  rw [weightedCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs, hscale, norm_mul, norm_pow]
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

theorem summable_norm_finiteCoefficient (n : ℕ) (y : ℂ) :
    Summable (fun k => ‖finiteCoefficient n y k‖) := by
  apply summable_of_hasFiniteSupport
  apply (Finset.range n).finite_toSet.subset
  intro k hk
  change k ∈ Finset.range n
  rw [Finset.mem_range]
  by_contra hn
  apply Function.mem_support.mp hk
  simp [finiteCoefficient, hn]

theorem mixed_integralOrder_series (μ u v : ℂ) (n : ℕ) :
    let s := u/2
    let t := v/2
    let x := s^2
    let y := t^2
    modifiedI μ u * modifiedKIntegralOrder n v = s^μ *
      ((t^n)⁻¹ / 2 * (∑' m, finiteProductCoefficient μ n x y m) +
      (-1 : ℂ)^(n+1) * t^n * Complex.log t * (∑' m, convolution μ n x y m) +
      (-1 : ℂ)^n * t^n / 2 * ∑' m, weightedProductCoefficient μ n x y m) := by
  dsimp only
  have hf : HasSum (finiteProductCoefficient μ n ((u/2)^2) ((v/2)^2))
      ((∑' j, coefficient μ ((u/2)^2) j) * ∑' k, finiteCoefficient n ((v/2)^2) k) :=
    hasSum_sum_range_mul_of_summable_norm (summable_norm_coefficient _ _)
      (summable_norm_finiteCoefficient _ _)
  have hw : HasSum (weightedProductCoefficient μ n ((u/2)^2) ((v/2)^2))
      ((∑' j, coefficient μ ((u/2)^2) j) * ∑' k, weightedCoefficient n ((v/2)^2) k) :=
    hasSum_sum_range_mul_of_summable_norm (summable_norm_coefficient _ _)
      (summable_norm_weightedCoefficient _ _)
  rw [hf.tsum_eq, hw.tsum_eq, (convolution_hasSum μ (n : ℂ) ((u/2)^2) ((v/2)^2)).tsum_eq]
  unfold modifiedKIntegralOrder modifiedI
  rw [Complex.cpow_natCast]
  ring

end MixedBesselSeries

theorem OMA.solution : type_of% @OMA.S_mo_275952.main := by
  constructor
  · intro μ ν u v _ _ _
    exact MixedBesselSeries.mixed_nonIntegral_series μ ν u v
  · intro μ u v order _ _
    exact MixedBesselSeries.mixed_integralOrder_series μ u v order.natAbs
