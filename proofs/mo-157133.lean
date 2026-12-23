import OMAStatements.S_mo_157133
import Mathlib
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace Counter
noncomputable section
abbrev X := Fin 1 → ℝ≥0
def z : X := fun _ => 0
def v (n : ℕ) : X := fun _ => n + 1
def a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ ^ 3
lemma apos (n : ℕ) : 0 ≤ a n := by unfold a; positivity
lemma ale (n : ℕ) : a n ≤ 1 := by
  unfold a
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith))
def μ (n : ℕ) : Measure X := ENNReal.ofReal (1-a n) • Measure.dirac z + ENNReal.ofReal (a n) • Measure.dirac (v n)
instance (n : ℕ) : IsProbabilityMeasure (μ n) := by
  constructor
  simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (ale n)) (apos n)]
  simp
 def Q (n : ℕ) : ProbabilityMeasure X := ⟨μ n, inferInstance⟩
def qt : ProbabilityMeasure X := ⟨Measure.dirac z, inferInstance⟩
lemma integ (n : ℕ) (f : X → ℝ) : Integrable f (μ n) := by
  apply Integrable.add_measure
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
lemma integral (n : ℕ) (f : X → ℝ) : (∫ x, f x ∂μ n) = (1-a n)*f z + a n*f (v n) := by
  rw [μ, integral_add_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (apos n), ENNReal.toReal_ofReal (sub_nonneg.mpr (ale n))]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
lemma alim : Tendsto a atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  change Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹ ^ 3) atTop (𝓝 0)
  convert (tendsto_inv_atTop_zero.comp h).pow 3 using 1 <;> norm_num
lemma weak : Tendsto Q atTop (𝓝 qt) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hb : Tendsto (fun n => a n * f (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using alim.mul_const ‖f‖)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (apos n)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (apos n)
  have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub alim).mul_const (f z)).add hb
  simpa [Q, qt, integral] using hh
lemma moment (n : ℕ) : (∫ x, ((x 0 : ℝ≥0) : ℝ) ^ (3 : ℝ) ∂μ n) = 1 := by
  rw [integral]
  simp [z, v, a, Real.rpow_natCast]
  field_simp
lemma grid (n : ℕ) (hn : 1 ≤ n) : ∀ᵐ x ∂μ n, ∀ i, x i ∈ OMA.S_mo_157133.gridU n := by
  have hz : ∀ i, z i ∈ OMA.S_mo_157133.gridU n := by
    intro i; exact ⟨0, by simp [z]⟩
  have hv : ∀ i, v n i ∈ OMA.S_mo_157133.gridU n := by
    intro i
    refine ⟨(n+1)*n, ?_⟩
    simp [v, Nat.cast_mul, Nat.cast_add, Nat.cast_one, (show (n : ℝ≥0) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)), mul_div_cancel_right₀]
  simp [ae_iff, μ, Measure.dirac_apply', hz, hv]
end
end Counter
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  have hh := h 1 (by omega) 3 (by norm_num) Counter.Q Counter.qt
    (by intro n hn; exact ⟨Counter.grid n hn, Counter.integ n _⟩)
    Counter.weak (by intro k hk; omega)
    (by refine ⟨1, ?_⟩; intro n hn; simpa [Counter.Q] using (Counter.moment n).le)
    (fun x : ℝ≥0 => (x : ℝ)^ (3 : ℝ))
    (by
      have hc : Continuous (fun x : ℝ≥0 => (x : ℝ)^3) := continuous_subtype_val.pow 3
      convert hc using 1
      funext x
      exact Real.rpow_natCast (x : ℝ) 3)
    (by refine ⟨1, ?_⟩; intro x; rw [abs_of_nonneg (Real.rpow_nonneg x.coe_nonneg _)]; linarith)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    convert hh using 1
    · funext n
      exact (Counter.moment n).symm
    · simp [Counter.qt, Counter.z]
  have := tendsto_nhds_unique hc tendsto_const_nhds
  norm_num at this
