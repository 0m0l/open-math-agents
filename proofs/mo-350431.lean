import OMAStatements.S_mo_350431
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

open scoped ComplexConjugate
open Filter MeasureTheory intervalIntegral

private theorem wave_bound (d T : ℝ) (hd : d ≠ 0) :
    ‖∫ t in (0 : ℝ)..T, Complex.exp (((d : ℂ) * Complex.I) * (t : ℂ))‖ ≤
      2 / |d| := by
  have hc : (d : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg d)
  have hn : ‖Complex.exp (((d : ℂ) * Complex.I) * (T : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  simpa [hn, one_add_one_eq_two] using norm_sub_le (Complex.exp (((d : ℂ) * Complex.I) * (T : ℂ))) (1 : ℂ)

theorem OMA.solution : type_of% @OMA.S_mo_350431.main := by
  intro N σ
  let s := Finset.Icc 1 N
  let a (n : ℕ) : ℝ := (n : ℝ) ^ (-σ)
  let L (n : ℕ) : ℝ := Real.log (n : ℝ)
  let d (m n : ℕ) := L n - L m
  let f (t : ℝ) := ‖∑ n ∈ s, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2
  let A := ∑ n ∈ s, (n : ℝ) ^ (-(2 * σ))
  let B := 2 * ∑ m ∈ s, ∑ n ∈ s.filter (· ≠ m),
    a m * a n / |Real.log ((n : ℝ) / (m : ℝ))|
  let g (m n : ℕ) (t : ℝ) : ℂ :=
    ((a m * a n : ℝ) : ℂ) * Complex.exp (((d m n : ℂ) * Complex.I) * (t : ℂ))
  let J (T : ℝ) (m n : ℕ) := ∫ t in (0 : ℝ)..T, (g m n t).re
  have hp (n : ℕ) (hn : n ∈ s) : 0 < (n : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hlog (m n : ℕ) (hm : m ∈ s) (hn : n ∈ s) :
      Real.log ((n : ℝ) / (m : ℝ)) = d m n :=
    Real.log_div (hp n hn).ne' (hp m hm).ne'
  have hpow (n : ℕ) (hn : n ∈ s) (t : ℝ) :
      (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ)) =
        (a n : ℂ) * Complex.exp (-((L n : ℂ) * Complex.I * (t : ℂ))) := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by exact_mod_cast hp n hn : 0 < n))
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log]
    change Complex.exp ((L n : ℂ) * (-(σ : ℂ) - Complex.I * (t : ℂ))) = _
    unfold a
    rw [Real.rpow_def_of_pos (hp n hn), Complex.ofReal_exp]
    change _ = Complex.exp (((L n * -σ : ℝ) : ℂ)) * _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf (t : ℝ) : f t = ∑ m ∈ s, ∑ n ∈ s, (g m n t).re := by
    let p (n : ℕ) := (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))
    have he : (↑(f t) : ℂ) = ∑ m ∈ s, ∑ n ∈ s, g m n t := by
      change (↑(‖∑ n ∈ s, p n‖ ^ 2) : ℂ) = _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        mul_comm (conj (∑ n ∈ s, p n)), map_sum,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [p, g]
      rw [hpow m hm, hpow n hn, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        neg_mul, neg_neg, Complex.ofReal_mul, Complex.ofReal_sub, d]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      ring
    simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re he
  have hc (m n : ℕ) : Continuous (g m n) := by unfold g; fun_prop
  have hcr (m n : ℕ) : Continuous (fun t => (g m n t).re) :=
    Complex.continuous_re.comp (hc m n)
  have hint (T : ℝ) : (∫ t in (0 : ℝ)..T, f t) = ∑ m ∈ s, ∑ n ∈ s, J T m n := by
    simp_rw [hf]
    rw [integral_finsetSum (fun m _ => (continuous_finsetSum _ fun n _ => hcr m n).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun m _ =>
      integral_finsetSum fun n _ => (hcr m n).intervalIntegrable _ _
  have hdiag (T : ℝ) (m : ℕ) (hm : m ∈ s) : J T m m = T * (m : ℝ) ^ (-(2 * σ)) := by
    have he : a m * a m = (m : ℝ) ^ (-(2 * σ)) := by
      dsimp [a]
      rw [← Real.rpow_add (hp m hm)]
      congr 1
      ring
    simp [J, g, d, he, smul_eq_mul, mul_comm]
  have hbound (T : ℝ) (m n : ℕ) (hm : m ∈ s) (hn : n ∈ s) (hne : n ≠ m) :
      |J T m n| ≤ 2 * (a m * a n / |Real.log ((n : ℝ) / (m : ℝ))|) := by
    have hd : d m n ≠ 0 := by
      intro hz
      apply hne
      exact_mod_cast Real.log_injOn_pos (hp n hn) (hp m hm) (sub_eq_zero.mp hz)
    have ha : 0 ≤ a m * a n := mul_nonneg (Real.rpow_nonneg (hp m hm).le _) (Real.rpow_nonneg (hp n hn).le _)
    calc
      |J T m n| ≤ ‖∫ t in (0 : ℝ)..T, g m n t‖ := by
        unfold J
        rw [show (∫ t in (0 : ℝ)..T, (g m n t).re) =
          (∫ t in (0 : ℝ)..T, g m n t).re from
            Complex.reCLM.intervalIntegral_comp_comm ((hc m n).intervalIntegrable _ _)]
        exact Complex.abs_re_le_norm _
      _ ≤ _ := by
        unfold g
        rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ha, hlog m n hm hn, ← mul_div_assoc, mul_comm 2]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (wave_bound _ _ hd) ha
  have hb (T : ℝ) : |(∫ t in (0 : ℝ)..T, f t) - T * A| ≤ B := by
    have hs (m : ℕ) (hm : m ∈ s) :
        ∑ n ∈ s, J T m n = (∑ n ∈ s.filter (· ≠ m), J T m n) + J T m m := by
      rw [Finset.filter_ne']
      exact (Finset.sum_erase_add s (J T m) hm).symm
    rw [hint, Finset.sum_congr rfl hs, Finset.sum_add_distrib]
    have hD : ∑ m ∈ s, J T m m = T * A := by
      rw [Finset.sum_congr rfl (hdiag T), Finset.mul_sum]
    rw [hD, add_sub_cancel_right]
    unfold B
    simp_rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    exact hbound T m n hm (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  refine ⟨fun T _ => hb T, ?_⟩
  change Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, f t) atTop (nhds A)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun T : ℝ => (1 / T) * B) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.dist_eq, show 1 / T * (∫ t in (0 : ℝ)..T, f t) - A =
        (1 / T) * ((∫ t in (0 : ℝ)..T, f t) - T * A) by field_simp,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / T)]
    exact mul_le_mul_of_nonneg_left (hb T) (by positivity)
  · simpa only [one_div, zero_mul] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const B
