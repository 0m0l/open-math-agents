import OMAStatements.S_mo_203826
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology

namespace SaksProof

private theorem continuity (α : Type) [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : Integrable f μ) (φ : ℕ → α → ℝ) (M : ℝ)
    (hφ : ∀ n, Integrable (φ n) μ) (hb : ∀ n x, |φ n x| ≤ M)
    (hlim : Tendsto (fun n => ∫ x, |φ n x| ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f x * φ n x ∂μ) atTop (nhds 0) := by
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb' n x : |φ n x| ≤ C := (hb n x).trans (le_max_left _ _)
  let r (k : ℕ) (x : α) := C * max 0 (|f x| - (k : ℝ))
  have hr0 k x : 0 ≤ r k x := mul_nonneg hC (le_max_left _ _)
  have hrm k : AEStronglyMeasurable (r k) μ := by
    have hcont : Continuous (fun t : ℝ => C * max 0 (|t| - (k : ℝ))) := by
      fun_prop
    exact hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hrd k x : ‖r k x‖ ≤ C * |f x| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr0 k x)]
    exact mul_le_mul_of_nonneg_left
      (max_le (abs_nonneg _) (sub_le_self _ (Nat.cast_nonneg k))) hC
  have hri k : Integrable (r k) μ :=
    (hf.abs.const_mul C).mono' (hrm k) (Eventually.of_forall (hrd k))
  have hrt : Tendsto (fun k => ∫ x, r k x ∂μ) atTop (nhds 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
        (fun x => C * |f x|) hrm (hf.abs.const_mul C)
        (fun k => Eventually.of_forall (hrd k)) (by
          filter_upwards [] with x
          have hk : ∀ᶠ k : ℕ in atTop, |f x| ≤ (k : ℝ) :=
            (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
          apply tendsto_const_nhds.congr'
          filter_upwards [hk] with k hk
          simp [r, max_eq_left (sub_nonpos.mpr hk)]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (hrt.eventually (gt_mem_nhds (half_pos hε))).exists
  have hs : Tendsto (fun n => (k : ℝ) * ∫ x, |φ n x| ∂μ) atTop (nhds 0) := by
    simpa only [mul_zero] using hlim.const_mul (k : ℝ)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero]
  have hi : Integrable (fun x => f x * φ n x) μ :=
    hf.mul_bdd (hφ n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb' n x)
  calc
    |∫ x, f x * φ n x ∂μ| ≤ ∫ x, |f x * φ n x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * φ n x))
    _ ≤ ∫ x, ((k : ℝ) * |φ n x| + r k x) ∂μ := by
      apply integral_mono hi.abs (((hφ n).abs.const_mul (k : ℝ)).add (hri k))
      intro x
      have hh : |f x| ≤ (k : ℝ) + max 0 (|f x| - (k : ℝ)) := by
        linarith [le_max_right 0 (|f x| - (k : ℝ))]
      change |f x * φ n x| ≤ (k : ℝ) * |φ n x| + r k x
      rw [abs_mul]
      calc
        |f x| * |φ n x| ≤ ((k : ℝ) + max 0 (|f x| - (k : ℝ))) * |φ n x| :=
          mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        _ ≤ (k : ℝ) * |φ n x| + r k x := by
          simp only [add_mul, r, mul_comm C]
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left (hb' n x) (le_max_left _ _)) _
    _ = (k : ℝ) * (∫ x, |φ n x| ∂μ) + ∫ x, r k x ∂μ := by
      rw [integral_add ((hφ n).abs.const_mul (k : ℝ)) (hri k), integral_const_mul]
    _ < ε := by linarith

end SaksProof

theorem OMA.solution : type_of% @OMA.S_mo_203826.main := by
  refine ⟨SaksProof.continuity, ?_⟩
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  let r (n : ℕ) : ℝ := 1 / a n
  let φ (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - a n * |x|)
  have ha n : 1 ≤ a n := by
    dsimp [a]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hap n : 0 < a n := zero_lt_one.trans_le (ha n)
  have hr n : 0 ≤ r n := div_nonneg zero_le_one (hap n).le
  have hr1 n : r n ≤ 1 := (div_le_iff₀ (hap n)).2 (by simpa using ha n)
  have hc n : Continuous (φ n) := by dsimp [φ]; fun_prop
  have hnon n x : 0 ≤ φ n x := le_max_left _ _
  have hb n x : |φ n x| ≤ 1 := by
    rw [abs_of_nonneg (hnon n x)]
    exact max_le zero_le_one (sub_le_self _ (mul_nonneg (hap n).le (abs_nonneg x)))
  have hz n x (hx : x ∉ Set.Icc (-r n) (r n)) : φ n x = 0 := by
    have hh : r n < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    have hh' : 1 ≤ a n * |x| := by
      simpa only [mul_comm] using ((div_lt_iff₀ (hap n)).mp hh).le
    exact max_eq_left (sub_nonpos.mpr hh')
  let s (n : ℕ) := Set.Icc (-r n) (r n)
  let g (n : ℕ) : ℝ → ℝ := (s n).indicator 1
  have hgi n : Integrable (g n) volume := by
    have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (s n) volume :=
      integrableOn_const (by simp [s, Real.volume_Icc])
    exact h.integrable_indicator measurableSet_Icc
  have hle n x : |φ n x| ≤ g n x := by
    by_cases hx : x ∈ s n
    · simpa [g, Set.indicator_of_mem hx] using hb n x
    · simp [g, Set.indicator_of_notMem hx, hz n x hx]
  have hi n : Integrable (φ n) volume :=
    (hgi n).mono' (hc n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hle n x)
  refine ⟨φ, hc, hi, ?_, hb, ?_, ?_⟩
  · intro n x hx
    apply hz
    exact fun h => hx ⟨(neg_le_neg (hr1 n)).trans h.1, h.2.trans (hr1 n)⟩
  · intro n
    simp [φ]
  · have hg n : (∫ x, g n x) = 2 * r n := by
      change (∫ x, (Set.Icc (-r n) (r n)).indicator (1 : ℝ → ℝ) x) = _
      rw [integral_indicator_one measurableSet_Icc, measureReal_def]
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hr n])]
      ring
    apply squeeze_zero (g := fun n => 2 * r n)
      (fun n => integral_nonneg (fun x => abs_nonneg (φ n x)))
    · intro n
      rw [← hg n]
      exact integral_mono (hi n).abs (hgi n) (hle n)
    · have h : Tendsto r atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero] using h.const_mul (2 : ℝ)
