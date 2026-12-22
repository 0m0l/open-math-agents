import OMAStatements.S_mo_244891

/-!
For a nonnegative integrable weight, truncate at `R`. The variance of the
truncation is at most `R^2/4`, and it divides by the sample size under
averaging. Chebyshev's inequality at `t/2` controls this part. Markov's
inequality controls the centered excess by its first moment.
-/

namespace TruncatedSample

open OMA.S_mo_244891 MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped ENNReal

private noncomputable def sampleMean {X : Type*} (n : ℕ) (f : X → ℝ)
    (ω : Fin n → X) : ℝ := (∑ i, f (ω i))/(n : ℝ)

private theorem sampleMean_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (sampleMean n f) (Measure.pi (fun _ : Fin n => ν)) :=
  (integrable_finsetSum _ (fun i _ => integrable_comp_eval (i := i) hf)).div_const _

private theorem sampleMean_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {f : X → ℝ} (hf : Integrable f ν) :
    (∫ ω, sampleMean n f ω ∂Measure.pi (fun _ : Fin n => ν)) = ∫ x, f x ∂ν := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sampleMean
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_comp_eval (i := i) hf)]
  simp_rw [integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable]
  simp [hne, mul_comm]

private theorem sampleMean_variance {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    variance (sampleMean n f) (Measure.pi (fun _ : Fin n => ν)) = variance f ν / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv := variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => f) (fun _ => hf)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have heq : (∑ i : Fin n, fun ω : Fin n → X => f (ω i)) =
      fun ω => ∑ i, f (ω i) := by
    funext ω
    simp only [Finset.sum_apply]
  have hv' : variance (fun ω : Fin n → X => ∑ i, f (ω i)) (Measure.pi (fun _ : Fin n => ν)) =
      (n : ℝ)*variance f ν := by
    simpa only [heq] using hv
  unfold sampleMean
  simp only [div_eq_mul_inv]
  rw [variance_mul_const, hv']
  field_simp

private theorem sample_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {f : X → ℝ} (hf : Integrable f ν) (hfm : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => ν)).real {ω | t ≤ |sampleMean n f ω - ∫ x, f x ∂ν|} ≤
      R^2/((n : ℝ)*t^2) + 4*(∫ x, max (f x-R) 0 ∂ν)/t := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let Y (x : X) := min (f x) R
  let T (x : X) := max (f x-R) 0
  let y := ∫ x, Y x ∂ν
  let z := ∫ x, T x ∂ν
  have hy_meas : Measurable Y := hfm.min measurable_const
  have hy_bdd : ∀ x, Y x ∈ Icc (0 : ℝ) R := fun x =>
    ⟨le_min (hfn x) hR.le, min_le_right _ _⟩
  have hy_lp := memLp_of_bounded (μ := ν) (Eventually.of_forall hy_bdd) hy_meas.aestronglyMeasurable 2
  have hy_int := hy_lp.integrable (by norm_num)
  have hsplit (x : X) : f x = Y x + T x := by
    rcases le_or_gt (f x) R with hl | hl
    · simp [Y, T, min_eq_left hl, max_eq_right (sub_nonpos.mpr hl)]
    · rw [show Y x = R from min_eq_right hl.le, show T x = f x-R from max_eq_left (sub_nonneg.mpr hl.le)]
      ring
  have hz_int : Integrable T ν := by
    have h : T = fun x => f x - Y x := funext (fun x => by linarith [hsplit x])
    rw [h]
    exact hf.sub hy_int
  have hz_nonneg : 0 ≤ z := integral_nonneg (fun _ => le_max_right _ _)
  have hsample_z (ω : Fin n → X) : 0 ≤ sampleMean n T ω :=
    div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)
  have hm : (∫ x, f x ∂ν) = y+z := by
    rw [show f = fun x => Y x+T x from funext hsplit, integral_add hy_int hz_int]
  have hm_sample (ω : Fin n → X) : sampleMean n f ω = sampleMean n Y ω + sampleMean n T ω := by
    unfold sampleMean
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, add_div]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hhalf : 0 < t/2 := by linarith
  let A := {ω | t/2 ≤ |sampleMean n Y ω-y|}
  let B := {ω | t/2 ≤ sampleMean n T ω+z}
  have hA : μ.real A ≤ R^2/((n : ℝ)*t^2) := by
    have hs : MemLp (fun ω : Fin n → X => ∑ i, Y (ω i)) 2 μ :=
      memLp_finsetSum _ (fun i _ => hy_lp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n => ν) i))
    have hylp : MemLp (sampleMean n Y) 2 μ := by
      change MemLp (fun ω : Fin n → X => (∑ i, Y (ω i))/(n : ℝ)) 2 μ
      simp only [div_eq_mul_inv]
      exact hs.mul_const (n : ℝ)⁻¹
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hylp hhalf)
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
      show (∫ ω, sampleMean n Y ω ∂μ) = y from sampleMean_integral ν hn hy_int,
      show variance (sampleMean n Y) μ = variance Y ν/(n : ℝ) from sampleMean_variance ν hn hy_lp] at h
    have hvar := variance_le_sq_of_bounded (μ := ν) (Eventually.of_forall hy_bdd) hy_meas.aemeasurable
    change variance Y ν ≤ ((R-0)/2)^2 at hvar
    calc
      μ.real A ≤ (variance Y ν/(n : ℝ))/(t/2)^2 := h
      _ ≤ (((R-0)/2)^2/(n : ℝ))/(t/2)^2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvar hnR.le) (sq_nonneg _)
      _ = R^2/((n : ℝ)*t^2) := by field_simp; ring
  have hB : μ.real B ≤ 4*z/t := by
    have hint : Integrable (fun ω => sampleMean n T ω + z) μ :=
      (sampleMean_integrable ν n hz_int).add (integrable_const _)
    have hpos : ∀ᵐ ω ∂μ, 0 ≤ sampleMean n T ω + z :=
      Eventually.of_forall (fun ω => add_nonneg (hsample_z ω) hz_nonneg)
    have h := mul_meas_ge_le_integral_of_nonneg hpos hint (t/2)
    have hi : (∫ ω, sampleMean n T ω + z ∂μ) = 2*z := by
      rw [integral_add (sampleMean_integrable ν n hz_int) (integrable_const _),
        show (∫ ω, sampleMean n T ω ∂μ) = z from sampleMean_integral ν hn hz_int]
      simp [two_mul]
    rw [hi] at h
    apply (le_div_iff₀ ht).mpr
    change t/2 * μ.real B ≤ 2*z at h
    linarith
  have hsub : {ω | t ≤ |sampleMean n f ω - ∫ x, f x ∂ν|} ⊆ A ∪ B := by
    intro ω hω
    by_contra! hh
    have hyy : |sampleMean n Y ω-y| < t/2 := lt_of_not_ge (fun h => hh (Or.inl h))
    have hzz : sampleMean n T ω+z < t/2 := lt_of_not_ge (fun h => hh (Or.inr h))
    have hzabs : |sampleMean n T ω-z| ≤ sampleMean n T ω+z :=
      abs_le.mpr ⟨by linarith [hsample_z ω], by linarith⟩
    have hlt : |sampleMean n f ω - ∫ x, f x ∂ν| < t := calc
      |sampleMean n f ω - ∫ x, f x ∂ν| =
          |(sampleMean n Y ω-y)+(sampleMean n T ω-z)| := by rw [hm_sample, hm]; congr 1; ring
      _ ≤ |sampleMean n Y ω-y| + |sampleMean n T ω-z| := abs_add_le _ _
      _ < t := by linarith
    exact (not_lt_of_ge hω) hlt
  calc
    μ.real _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ R^2/((n : ℝ)*t^2) + 4*z/t := add_le_add hA hB

theorem solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hm R t hR ht
  have hmpos : 0 < m := div_pos (Real.sqrt_pos.mpr hP.det_pos) (Real.sqrt_pos.mpr hQ.det_pos)
  have hf : Integrable (weight P Q) ν := by
    by_contra h
    rw [integral_undef h] at hm
    linarith
  have hfm : Measurable (weight P Q) := by
    unfold weight dotProduct Matrix.mulVec
    fun_prop
  rw [← hm]
  exact sample_bound ν hn hf hfm (fun _ => (Real.exp_pos _).le) hR ht

end TruncatedSample

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := TruncatedSample.solution
