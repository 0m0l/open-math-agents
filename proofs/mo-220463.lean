import OMAStatements.S_mo_220463

open OMA.S_mo_220463
open Real Filter Topology MeasureTheory
open scoped Interval

namespace OMA.P_mo_220463

lemma near (e : ℝ) (he : 0 < e) :
    ∃ k l : ℤ, 0 < (k : ℝ) * sqrt 2 + l ∧ (k : ℝ) * sqrt 2 + l < e := by
  have hd : Dense (AddSubgroup.closure ({sqrt 2, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  obtain ⟨x, hx, hxg⟩ := hd.inter_open_nonempty (Set.Ioo 0 e) isOpen_Ioo (Set.nonempty_Ioo.mpr he)
  obtain ⟨k, l, hkl⟩ := AddSubgroup.mem_closure_pair.mp hxg
  simp only [zsmul_eq_mul, mul_one] at hkl
  exact ⟨k, l, by simpa [hkl] using hx⟩

lemma independent (k l : ℤ) (h : (k : ℝ) * sqrt 2 + (l : ℝ) * 1 = 0) :
    k = 0 ∧ l = 0 := by
  by_cases hk : k = 0
  · simp_all
  · exfalso
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two (-l) k hk
    push_cast
    apply (eq_div_iff (by exact_mod_cast hk)).mpr
    linarith

lemma int_s (w d T : ℝ) (hd : 0 < d) :
    (∫ t in (0:ℝ)..T, w * sin (d*t)) = w / d * (1 - cos (d*T)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left sin hd.ne',
    integral_sin]
  simp [div_eq_mul_inv, mul_assoc]

lemma norm_s (w d : ℝ) (hw : 0 ≤ w) (t : ℝ) :
    ‖w * sin (d*t)‖ ≤ w := by
  rw [norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (x := d*t)) hw

end OMA.P_mo_220463

open OMA.P_mo_220463

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_220463.main := by
  classical
  let w : ℕ → ℝ := fun n => (1/2)^n
  have wp (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have ws : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hex (n : ℕ) : ∃ k l : ℤ, 0 < (k : ℝ) * sqrt 2 + l ∧
      (k : ℝ) * sqrt 2 + l < w n ^ 2 / (π * (n+1)) :=
    near _ (by positivity)
  choose k l hl using hex
  let d : ℕ → ℝ := fun n => (k n : ℝ) * sqrt 2 + l n
  have dp (n : ℕ) : 0 < d n := (hl n).1
  let g : ℕ → ℝ → ℝ := fun n t => w n * sin (d n * t)
  let f : ℝ → ℝ → ℝ := fun a b => ∑' n, w n * sin ((k n : ℝ) * a + (l n : ℝ) * b)
  have gb (n : ℕ) (t : ℝ) : ‖g n t‖ ≤ w n := norm_s _ _ (wp n).le _
  have gc (n : ℕ) : Continuous (g n) := by dsimp [g]; fun_prop
  have fe (t : ℝ) : f (sqrt 2 * t) (1*t) = ∑' n, g n t := by
    apply tsum_congr
    intro n
    dsimp [g, d]
    congr 2 <;> ring
  have hs (T : ℝ) : HasSum (fun n => ∫ t in (0:ℝ)..T, g n t)
      (∫ t in (0:ℝ)..T, f (sqrt 2*t) (1*t)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => w n)
    · intro n
      exact (gc n).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun t _ => gb n t
    · exact ae_of_all _ fun _ _ => ws
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t _ => by
        rw [fe]
        exact (ws.of_norm_bounded (fun n => gb n t)).hasSum
  have gi (n : ℕ) (T : ℝ) : (∫ t in (0:ℝ)..T, g n t) =
      w n / d n * (1 - cos (d n*T)) := int_s _ _ _ (dp n)
  have gn (n : ℕ) (T : ℝ) : 0 ≤ ∫ t in (0:ℝ)..T, g n t := by
    rw [gi]
    exact mul_nonneg (div_nonneg (wp n).le (dp n).le) (sub_nonneg.mpr (cos_le_one _))
  refine ⟨sqrt 2, 1, f, by positivity, by norm_num, independent, ?_, ?_, ?_, ?_⟩
  · apply continuous_tsum (u := w)
    · intro n
      fun_prop
    · exact ws
    · intro n x
      rw [norm_mul, Real.norm_of_nonneg (wp n).le, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (x := (k n : ℝ)*x.1+(l n : ℝ)*x.2)) (wp n).le
  · intro a b
    constructor <;> apply tsum_congr <;> intro n <;> congr 1
    · rw [show (k n : ℝ)*(a+2*π)+(l n : ℝ)*b =
          (k n : ℝ)*a+(l n : ℝ)*b+(k n : ℝ)*(2*π) by ring, sin_add_int_mul_two_pi]
    · rw [show (k n : ℝ)*a+(l n : ℝ)*(b+2*π) =
          (k n : ℝ)*a+(l n : ℝ)*b+(l n : ℝ)*(2*π) by ring, sin_add_int_mul_two_pi]
  · have hm : Tendsto (fun T : ℝ => ∑' n, (1/T) * ∫ t in (0:ℝ)..T, g n t) atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun T n => (1/T) * ∫ t in (0:ℝ)..T, g n t)
        (g := fun _ => (0:ℝ)) ws
      simp only [tsum_zero] at h
      apply h
      · intro n
        simp only [one_div, mul_comm ( _ ⁻¹), ← div_eq_mul_inv]
        apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := w n / d n * 2)
        · exact Eventually.of_forall (gn n)
        · exact Eventually.of_forall fun T => by
            rw [gi]
            exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (d n*T)])
              (div_nonneg (wp n).le (dp n).le)
        · exact tendsto_id
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT n
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0:ℝ)) (b := T) (fun t _ => gb n t)
        rw [sub_zero, abs_of_pos hT] at hh
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/T)]
        calc
          _ ≤ (1/T) * (w n * T) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = w n := by field_simp
    convert hm using 1
    ext T
    rw [tsum_mul_left, (hs T).tsum_eq]
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_gt M
    let T := π / d n
    have tp : 0 < T := div_pos pi_pos (dp n)
    refine ⟨T, tp, ?_⟩
    have hterm := (hs T).summable.le_tsum n (fun i _ => gn i T)
    rw [(hs T).tsum_eq, gi] at hterm
    have hdT : d n * T = π := by dsimp [T]; field_simp [(dp n).ne']
    rw [hdT, cos_pi] at hterm
    have hlow : w n / d n ≤ ∫ t in (0:ℝ)..T, f (sqrt 2*t) (1*t) := by
      linarith [div_pos (wp n) (dp n)]
    have hsmall := (hl n).2
    change d n < w n ^ 2 / (π * (↑n+1)) at hsmall
    have hlarge : (n : ℝ) + 1 < w n ^ 2 / (π * d n) := by
      apply (lt_div_iff₀ (mul_pos pi_pos (dp n))).mpr
      have := (lt_div_iff₀ (by positivity : 0 < π * ((n:ℝ)+1))).mp hsmall
      nlinarith
    simp only [periodogram, zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal, Complex.norm_real]
    calc
      M < (n : ℝ) + 1 := by linarith
      _ < w n ^ 2 / (π * d n) := hlarge
      _ = (1/T) * (w n / d n)^2 := by
        dsimp [T]
        field_simp
        <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.norm_of_nonneg (le_trans (div_nonneg (wp n).le (dp n).le) hlow)]
        exact pow_le_pow_left₀ (div_nonneg (wp n).le (dp n).le) hlow 2
