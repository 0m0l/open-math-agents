import OMAStatements.S_mo_490776

namespace OMA.X_mo_490776

open MeasureTheory ProbabilityTheory
open OMA.S_mo_490776

-- Clamp inputs to the feasible set, then take the supremum over a countable dense set.
private noncomputable def value {n : ℕ} (y x : Fin n → ℝ) : ℝ :=
  (∑ i, y i * x i) / Real.sqrt (∑ i, (x i) ^ 2)

private lemma value_le {n : ℕ} (y x : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    value y x ≤ Real.sqrt n := by
  have hy' (i) : y i ^ 2 ≤ 1 := by
    exact (sq_le_one_iff_abs_le_one _).2 (hy i)
  have hy'' : ∑ i, y i ^ 2 ≤ (n : ℝ) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hy' i)
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y x
  unfold value
  rcases (Real.sqrt_nonneg (∑ i, x i ^ 2)).eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    positivity
  · exact (div_le_iff₀ hx).2 <| h.trans <|
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hy'') hx.le

private lemma valueSet_bddAbove {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    BddAbove {s : ℝ | ∃ v : Fin k → ℝ, (∀ i, |A.mulVec v i| ≤ 1) ∧
      s = value (A.mulVec v) x} := by
  refine ⟨Real.sqrt n, ?_⟩
  rintro s ⟨v, hv, rfl⟩
  exact value_le _ _ hv

lemma sectionSupport_nonneg {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    0 ≤ sectionSupport A x := by
  apply le_csSup (valueSet_bddAbove A x)
  exact ⟨0, by simp, by simp [value]⟩

lemma sectionSupport_le_sqrt {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → ℝ) :
    sectionSupport A x ≤ Real.sqrt n := by
  unfold sectionSupport
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact value_le (A.mulVec v) x hv

private noncomputable def clamped {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (v : Fin k → ℝ) : Fin n → ℝ :=
  fun i ↦ A.mulVec v i / max 1 ‖A.mulVec v‖

private lemma clamped_feasible {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (v : Fin k → ℝ) :
    ∀ i, |clamped A v i| ≤ 1 := by
  intro i
  have h : 0 < max 1 ‖A.mulVec v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [clamped, abs_div, abs_of_pos h, div_le_iff₀ h, one_mul, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (A.mulVec v) i).trans (le_max_right _ _)

private lemma clamped_mulVec {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (v : Fin k → ℝ) :
    A.mulVec ((max 1 ‖A.mulVec v‖)⁻¹ • v) = clamped A v := by
  rw [Matrix.mulVec_smul]
  ext i
  simp [clamped, div_eq_mul_inv, mul_comm]

private lemma clamped_eq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (v : Fin k → ℝ)
    (hv : ∀ i, |A.mulVec v i| ≤ 1) : clamped A v = A.mulVec v := by
  have hb : ‖A.mulVec v‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simpa [Real.norm_eq_abs] using hv)
  ext i
  rw [clamped, max_eq_left hb, div_one]

private lemma continuous_mulVec_pair {n k : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × (Fin k → ℝ) ↦ p.1.mulVec p.2) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma continuous_clamped_pair {n k : ℕ} :
    Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × (Fin k → ℝ) ↦ clamped p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × (Fin k → ℝ) ↦
    (p.1.mulVec p.2 i) / max 1 ‖p.1.mulVec p.2‖)
  have h := @continuous_mulVec_pair n k
  exact ((continuous_apply i).comp h).div (continuous_const.max h.norm)
    (fun _ ↦ ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))

private lemma sectionSupport_eq_iSup {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (s : Set (Fin k → ℝ)) (hs : Dense s) :
    sectionSupport A x = ⨆ v : s, value (clamped A v) x := by
  have hne : Nonempty s := hs.nonempty.to_subtype
  have hbdd : BddAbove (Set.range (fun v : s ↦ value (clamped A v) x)) := by
    exact ⟨Real.sqrt n, fun _ ⟨v, hv⟩ ↦ hv ▸ value_le _ _ (clamped_feasible A v)⟩
  have hpoint (v : s) : value (clamped A v) x ≤ sectionSupport A x := by
    apply le_csSup (valueSet_bddAbove A x)
    refine ⟨(max 1 ‖A.mulVec (v : Fin k → ℝ)‖)⁻¹ • (v : Fin k → ℝ), ?_⟩
    rw [clamped_mulVec]
    exact ⟨clamped_feasible A v, rfl⟩
  have hcont : Continuous (fun v ↦ value (clamped A v) x) := by
    have hclamp : Continuous (fun v ↦ clamped A v) :=
      continuous_clamped_pair.comp (continuous_const.prodMk continuous_id)
    unfold value
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hclamp).mul_const _
  refine le_antisymm (csSup_le ⟨0, 0, by simp, by simp⟩ ?_) (ciSup_le hpoint)
  rintro t ⟨v, hv, rfl⟩
  change value (A.mulVec v) x ≤ _
  rw [← clamped_eq A v hv]
  have hsub : s ⊆ {w | value (clamped A w) x ≤ ⨆ u : s, value (clamped A u) x} :=
    fun w hw ↦ le_ciSup hbdd ⟨w, hw⟩
  exact (closure_minimal hsub (isClosed_le hcont continuous_const)) (hs v)

lemma measurable_sectionSupport {n k : ℕ} :
    Measurable (fun p : (Fin n → Fin k → ℝ) × (Fin n → ℝ) ↦ sectionSupport (Matrix.of p.1) p.2) := by
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense (Fin k → ℝ)
  let : Countable s := hcount.to_subtype
  simp_rw [sectionSupport_eq_iSup _ _ s hdense]
  apply Measurable.iSup
  intro v
  have hc : Continuous (fun p : (Fin n → Fin k → ℝ) × (Fin n → ℝ) ↦ clamped (Matrix.of p.1) v) :=
    continuous_clamped_pair.comp ((show Continuous (fun p : (Fin n → Fin k → ℝ) × (Fin n → ℝ) ↦ Matrix.of p.1) from
      continuous_fst).prodMk continuous_const)
  unfold value
  apply Measurable.div
  · exact Finset.measurable_fun_sum _ (fun i _ ↦
      ((continuous_apply i).comp hc).measurable.mul
        (((continuous_apply i).comp continuous_snd).measurable))
  · exact Real.continuous_sqrt.measurable.comp <| Finset.measurable_fun_sum _ fun i _ ↦
      (((continuous_apply i).comp continuous_snd).measurable).pow_const 2

lemma integrable_sectionSupport {n k : ℕ}
    (μ : Measure ((Fin n → Fin k → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ] :
    Integrable (fun p : (Fin n → Fin k → ℝ) × (Fin n → ℝ) ↦ sectionSupport (Matrix.of p.1) p.2) μ := by
  refine (integrable_const (Real.sqrt n)).mono' measurable_sectionSupport.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sectionSupport_nonneg (Matrix.of p.1) p.2)]
  exact sectionSupport_le_sqrt (Matrix.of p.1) p.2

-- Identify Gaussian row and column marginals and compute the relevant second moments.
open scoped RealInnerProductSpace

private noncomputable abbrev gaussianVector (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

private noncomputable abbrev gaussianMatrix (n k : ℕ) : Measure (Fin n → Fin k → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianVector k)

private lemma map_gaussian_dotProduct {n : ℕ} (w : Fin n → ℝ) :
    (gaussianVector n).map (fun x ↦ dotProduct w x) =
      gaussianReal 0 (∑ i, w i ^ 2).toNNReal := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ (WithLp.toLp 2 w)
  have hcomp : (fun x : Fin n → ℝ ↦ dotProduct w x) =
      L ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    ext x
    simp [L, dotProduct, PiLp.inner_apply, mul_comm]
  rw [hcomp, ← Measure.map_map L.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 2
  rw [show ‖L‖ = ‖WithLp.toLp 2 w‖ by simp [L]]
  simpa [Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (WithLp.toLp 2 w)

private lemma gaussian_dotProduct_measurePreserving {n : ℕ} (w : Fin n → ℝ) :
    MeasurePreserving (fun x ↦ dotProduct w x) (gaussianVector n)
      (gaussianReal 0 (∑ i, w i ^ 2).toNNReal) := by
  refine ⟨?_, map_gaussian_dotProduct w⟩
  unfold dotProduct
  fun_prop

private lemma map_gaussian_mulVec {n k : ℕ} (v : Fin k → ℝ) :
    (gaussianMatrix n k).map (fun A ↦ (Matrix.of A).mulVec v) =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (∑ j, v j ^ 2).toNNReal) := by
  have h := measurePreserving_pi (fun _ : Fin n ↦ gaussianVector k)
    (fun _ : Fin n ↦ gaussianReal 0 (∑ j, v j ^ 2).toNNReal)
    (fun _ ↦ gaussian_dotProduct_measurePreserving v)
  convert h.map_eq using 2
  ext A i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma column_measurePreserving (n k : ℕ) (j : Fin k) :
    MeasurePreserving (fun A : Fin n → Fin k → ℝ ↦ fun i ↦ A i j)
      (gaussianMatrix n k) (gaussianVector n) :=
  measurePreserving_pi (fun _ ↦ gaussianVector k) (fun _ ↦ gaussianReal 0 1)
    (fun _ ↦ measurePreserving_eval _ j)

private lemma gaussian_sq_integrable (s : NNReal) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 s) := by
  have h := memLp_id_gaussianReal (μ := 0) (v := s) 2
  simpa using (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

private lemma gaussian_sq_integral (s : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 s) = s := by
  have h := variance_id_gaussianReal (μ := 0) (v := s)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

lemma expectedWidth_eq_prod (n k : ℕ) :
    expectedWidth n k =
      ∫ p : (Fin n → Fin k → ℝ) × (Fin n → ℝ),
        sectionSupport (Matrix.of p.1) p.2 ∂(gaussianMatrix n k).prod (gaussianVector n) := by
  unfold expectedWidth
  exact (integral_prod _ (integrable_sectionSupport _)).symm

lemma expectedWidth_bounds (n k : ℕ) :
    0 ≤ expectedWidth n k ∧ expectedWidth n k ≤ Real.sqrt n := by
  rw [expectedWidth_eq_prod]
  refine ⟨integral_nonneg (fun p ↦ sectionSupport_nonneg (Matrix.of p.1) p.2), ?_⟩
  calc
    _ ≤ ∫ _ : (Fin n → Fin k → ℝ) × (Fin n → ℝ), Real.sqrt n
          ∂(gaussianMatrix n k).prod (gaussianVector n) :=
      integral_mono (integrable_sectionSupport _) (integrable_const _)
        (fun p ↦ sectionSupport_le_sqrt (Matrix.of p.1) p.2)
    _ = Real.sqrt n := by simp

private noncomputable def length {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

private lemma length_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ length x :=
  Real.sqrt_nonneg _

private lemma length_sq {n : ℕ} (x : Fin n → ℝ) : length x ^ 2 = ∑ i, x i ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def unitVector {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i / length x

private lemma unitVector_sq_sum_le_one {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, unitVector x i ^ 2 ≤ 1 := by
  simp only [unitVector, div_pow, ← Finset.sum_div, ← length_sq]
  by_cases h : length x = 0
  · simp [h]
  · simp [h]

private noncomputable def dualSq {n k : ℕ} (x : Fin n → ℝ) (A : Fin n → Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (dotProduct (unitVector x) (fun i ↦ A i j)) ^ 2

private lemma gaussian_dualSq_integrable {n k : ℕ} (x : Fin n → ℝ) :
    Integrable (dualSq (k := k) x) (gaussianMatrix n k) := by
  unfold dualSq
  apply integrable_finsetSum
  intro j _
  have h := (gaussian_dotProduct_measurePreserving (unitVector x)).comp
    (column_measurePreserving n k j)
  exact h.integrable_comp_of_integrable (gaussian_sq_integrable _)

private lemma gaussian_dualSq_integral_le {n k : ℕ} (x : Fin n → ℝ) :
    (∫ A, dualSq x A ∂gaussianMatrix n k) ≤ k := by
  unfold dualSq
  rw [integral_finsetSum]
  · refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq (by simp)
    have h := (gaussian_dotProduct_measurePreserving (unitVector x)).comp
      (column_measurePreserving n k j)
    change (∫ A, (((fun y ↦ dotProduct (unitVector x) y) ∘
      fun (A : Fin n → Fin k → ℝ) i ↦ A i j) A) ^ 2 ∂gaussianMatrix n k) ≤ 1
    rw [← integral_map h.aemeasurable (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) _),
      h.map_eq, gaussian_sq_integral, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact unitVector_sq_sum_le_one x
  · intro j _
    have h := (gaussian_dotProduct_measurePreserving (unitVector x)).comp
      (column_measurePreserving n k j)
    exact h.integrable_comp_of_integrable (gaussian_sq_integrable _)

private lemma sectionSupport_le_radius_mul {n k : ℕ} (A : Fin n → Fin k → ℝ)
    (x : Fin n → ℝ) {t : ℝ}
    (hrad : ∀ v : Fin k → ℝ, (∀ i, |(Matrix.of A).mulVec v i| ≤ 1) → length v ≤ t) :
    sectionSupport (Matrix.of A) x ≤ t * Real.sqrt (dualSq x A) := by
  unfold sectionSupport
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have hid :
      (∑ i, (Matrix.of A).mulVec v i * x i) / Real.sqrt (∑ i, x i ^ 2) =
        ∑ j, v j * dotProduct (unitVector x) (fun i ↦ A i j) := by
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, length, unitVector, Finset.sum_div,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul_of_nonneg_right (hrad v hv) (Real.sqrt_nonneg _))

private lemma sectionSupport_le_radius_young {n k : ℕ} (A : Fin n → Fin k → ℝ)
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (hk : 0 < k)
    (hrad : ∀ v : Fin k → ℝ, (∀ i, |(Matrix.of A).mulVec v i| ≤ 1) → length v ≤ t) :
    sectionSupport (Matrix.of A) x ≤ t * ((dualSq x A + k) / (2 * Real.sqrt k)) := by
  apply (sectionSupport_le_radius_mul A x hrad).trans
  apply mul_le_mul_of_nonneg_left _ ht
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (k : ℝ))]
  have hq : 0 ≤ dualSq x A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg (Real.sqrt (dualSq x A) - Real.sqrt k),
    Real.sq_sqrt hq, Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)]

lemma expectedWidth_le_of_radius_outside {n k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (bad : Set (Fin n → Fin k → ℝ)) (hbad : MeasurableSet bad)
    (hrad : ∀ A ∉ bad, ∀ v : Fin k → ℝ,
      (∀ i, |(Matrix.of A).mulVec v i| ≤ 1) → length v ≤ t) :
    expectedWidth n k ≤ t * Real.sqrt k + Real.sqrt n * (gaussianMatrix n k).real bad := by
  rw [expectedWidth_eq_prod, integral_prod_symm _ (integrable_sectionSupport _)]
  let bound := t * Real.sqrt k + Real.sqrt n * (gaussianMatrix n k).real bad
  suffices h : ∀ x : Fin n → ℝ,
      (∫ A, sectionSupport (Matrix.of A) x ∂gaussianMatrix n k) ≤ bound by
    apply (integral_mono (integrable_sectionSupport ((gaussianMatrix n k).prod
      (gaussianVector n))).integral_prod_right (integrable_const bound) h).trans_eq
    simp [bound]
  intro x
  let young (A : Fin n → Fin k → ℝ) := t * ((dualSq x A + k) / (2 * Real.sqrt k))
  let tail := bad.indicator (fun _ ↦ Real.sqrt n)
  have hy : Integrable young (gaussianMatrix n k) :=
    (((gaussian_dualSq_integrable x).add (integrable_const _)).div_const _).const_mul _
  have ht' : Integrable tail (gaussianMatrix n k) := (integrable_const _).indicator hbad
  have hp : Integrable (fun A : Fin n → Fin k → ℝ ↦ sectionSupport (Matrix.of A) x)
      (gaussianMatrix n k) := by
    refine (integrable_const (Real.sqrt n)).mono'
      (measurable_sectionSupport.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun A ↦ ?_)
    simpa [Real.norm_of_nonneg (sectionSupport_nonneg (Matrix.of A) x)] using
      sectionSupport_le_sqrt (Matrix.of A) x
  calc
    _ ≤ ∫ A, young A + tail A ∂gaussianMatrix n k := by
      apply integral_mono hp (hy.add ht')
      intro A
      change sectionSupport (Matrix.of A) x ≤ young A + bad.indicator (fun _ ↦ Real.sqrt n) A
      by_cases hA : A ∈ bad
      · have hq : 0 ≤ dualSq x A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact (sectionSupport_le_sqrt (Matrix.of A) x).trans (by
          rw [Set.indicator_of_mem hA]
          exact le_add_of_nonneg_left (by unfold young; positivity))
      · simpa only [Set.indicator_of_notMem hA, add_zero, young] using
          sectionSupport_le_radius_young A x ht hk (hrad A hA)
    _ = (∫ A, young A ∂gaussianMatrix n k) + (gaussianMatrix n k).real bad * Real.sqrt n := by
      rw [integral_add hy ht', integral_indicator_const _ hbad, smul_eq_mul]
    _ ≤ bound := by
      have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
      have heq : ((k : ℝ) + k) / (2 * Real.sqrt k) = Real.sqrt k :=
        (div_eq_iff (by positivity)).2 (by nlinarith [Real.sq_sqrt (show 0 ≤ (k : ℝ) by positivity)])
      unfold bound young
      rw [integral_const_mul, integral_div, integral_add (gaussian_dualSq_integrable x)
        (integrable_const _), integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [mul_comm (((gaussianMatrix n k) bad).toReal)]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ ht
      exact (div_le_div_of_nonneg_right
        (add_le_add_left (gaussian_dualSq_integral_le (k := k) x) _) (by positivity)).trans_eq heq

lemma expectedWidth_lower_of_event {n k : ℕ} {t : ℝ}
    (good : Set ((Fin n → Fin k → ℝ) × (Fin n → ℝ))) (hgood : MeasurableSet good)
    (hbound : ∀ p ∈ good, t ≤ sectionSupport (Matrix.of p.1) p.2) :
    ((gaussianMatrix n k).prod (gaussianVector n)).real good * t ≤ expectedWidth n k := by
  rw [expectedWidth_eq_prod, ← smul_eq_mul, ← integral_indicator_const _ hgood]
  apply integral_mono ((integrable_const _).indicator hgood) (integrable_sectionSupport _)
  intro p
  by_cases hp : p ∈ good
  · simpa only [Set.indicator_of_mem hp] using hbound p hp
  · simpa only [Set.indicator_of_notMem hp] using sectionSupport_nonneg (Matrix.of p.1) p.2

-- A maximal separated subset of the sphere gives a net with a volume bound on its size.
open scoped NNReal ENNReal Function
open Metric

private lemma separated_card_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E) {r : ℝ} (hr : 0 < r)
    (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (hsep : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → r ≤ dist c d) :
    (s.card : ℝ) ≤ (1 + 2 / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < 1 + δ := by positivity
  let d := Module.finrank ℝ E
  have hdis : Set.PairwiseDisjoint (s : Set E) (fun c ↦ ball c δ) := by
    intro c hc e he hce
    apply ball_disjoint_ball
    rw [show δ + δ = r by dsimp [δ]; ring]
    exact hsep c hc e he hce
  have hsub : (⋃ c ∈ s, ball c δ) ⊆ ball (0 : E) (1 + δ) := by
    refine Set.iUnion₂_subset fun c hc ↦ ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs c hc]
  have hvol :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ d) * μ (ball 0 1) ≤
        ENNReal.ofReal ((1 + δ) ^ d) * μ (ball 0 1) := by
    calc
      _ = μ (⋃ c ∈ s, ball c δ) := by
        rw [measure_biUnion_finset hdis (fun _ _ ↦ measurableSet_ball)]
        simp only [Measure.addHaar_ball_of_pos μ _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc, d]
      _ ≤ μ (ball (0 : E) (1 + δ)) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hcancel :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hcancel
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hreal
  calc
    _ ≤ (1 + δ) ^ d / δ ^ d := (le_div_iff₀ (pow_pos hδ _)).2 hreal
    _ = (1 + 2 / r) ^ d := by
      rw [← div_pow]
      congr 1
      dsimp [δ]
      field_simp
      ring

private lemma exists_sphere_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) ∧
      (∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ r) ∧
      (s.card : ℝ) ≤ (1 + 2 / r) ^ Module.finrank ℝ E := by
  classical
  let S := sphere (0 : E) 1
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  let η : ℝ≥0 := ε / 2
  have hη : η ≠ 0 := by
    have hε : 0 < ε := hr
    exact ne_of_gt (div_pos hε (by norm_num))
  obtain ⟨C, _, hC, hcover⟩ := Metric.exists_finite_isCover_of_isCompact hη
    (isCompact_sphere (0 : E) 1)
  have hpack : packingNumber ε S ≠ ⊤ := by
    have heq : 2 * η = ε := by dsimp [η]; ring
    rw [← heq]
    have hc := (packingNumber_two_mul_le_externalCoveringNumber η S).trans
      (hcover.externalCoveringNumber_le_encard)
    exact ne_of_lt (hc.trans_lt hC.encard_lt_top)
  have hTcover := isCover_maximalSeparatedSet hpack
  let T' := maximalSeparatedSet ε S
  have hT'fin : T'.Finite := Set.encard_ne_top_iff.mp (by
    change (maximalSeparatedSet ε S).encard ≠ ⊤
    rwa [encard_maximalSeparatedSet hpack])
  have hT'sub : T' ⊆ S := maximalSeparatedSet_subset
  have hT'sep : IsSeparated (ε : ℝ≥0∞) T' := isSeparated_maximalSeparatedSet
  refine ⟨hT'fin.toFinset, ?_, ?_, separated_card_le _ hr ?_ ?_⟩
  · intro x hx
    simpa [S, mem_sphere, dist_zero_right] using hT'sub (hT'fin.mem_toFinset.mp hx)
  · intro x hx
    have hxS : x ∈ S := by simpa [S, mem_sphere, dist_zero_right]
    obtain ⟨y, hy, hd⟩ := hTcover hxS
    have hd' : nndist x y ≤ ε := by
      change edist x y ≤ (ε : ℝ≥0∞) at hd
      rw [edist_nndist] at hd
      exact ENNReal.coe_le_coe.mp hd
    exact ⟨y, hT'fin.mem_toFinset.mpr hy, hd'⟩
  · intro x hx
    exact le_of_eq (by simpa [S, mem_sphere, dist_zero_right] using
      (hT'sub (hT'fin.mem_toFinset.mp hx)))
  · intro x hx y hy hxy
    have hd := hT'sep (hT'fin.mem_toFinset.mp hx) (hT'fin.mem_toFinset.mp hy) hxy
    have hd' : ε < nndist x y := by
      change (ε : ℝ≥0∞) < edist x y at hd
      rw [edist_nndist] at hd
      exact ENNReal.coe_lt_coe.mp hd
    exact le_of_lt hd'

-- Derive the Gaussian tail estimates from the density and the quadratic exponential moment.
private lemma gaussianPDFReal_standard (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

private lemma standardGaussian_tail_lower {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 2) ^ 2 / 2) ≤
      (gaussianReal 0 1).real {x : ℝ | a < |x|} := by
  let I := Set.Icc (a + 1) (a + 2)
  have hsub : I ⊆ {x : ℝ | a < |x|} := by
    intro x hx
    exact (show a < x by linarith [hx.1]).trans_le (le_abs_self _)
  apply le_trans _ (measureReal_mono hsub)
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg (show MeasurableSet I from measurableSet_Icc) (fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x))]
  let b := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + 2) ^ 2 / 2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hi : volume.real I = 1 := by
    norm_num [measureReal_def, I, Real.volume_Icc]
  calc
    b = ∫ _ in I, b := by rw [setIntegral_const, hi, one_smul]
    _ ≤ ∫ x in I, gaussianPDFReal 0 1 x := by
      apply setIntegral_mono_on (integrable_const _) (integrable_gaussianPDFReal _ _).integrableOn hI
      intro x hx
      rw [gaussianPDFReal_standard]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hx' : 0 ≤ x := by linarith [hx.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ x + (a + 2) by linarith)]

private lemma integral_standardGaussian_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1)) =
      (Real.sqrt (1 - 2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq (x : ℝ) :
      gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    rw [gaussianPDFReal_standard, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [heq, integral_const_mul, integral_gaussian]
  rw [← div_eq_inv_mul, ← Real.sqrt_div (by positivity : 0 ≤ Real.pi / (1 / 2 - t))]
  rw [show Real.pi / (1 / 2 - t) / (2 * Real.pi) = (1 - 2 * t)⁻¹ by
    field_simp [Real.pi_ne_zero, show 1 / 2 - t ≠ 0 by linarith,
      show 1 - 2 * t ≠ 0 by linarith]
    , Real.sqrt_inv]

private lemma integrable_standardGaussian_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_standardGaussian_exp_sq ht]
  exact ne_of_gt (inv_pos.mpr <| Real.sqrt_pos.mpr (by linarith))

private lemma measureReal_event_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {S : Set Ω} {b : ℝ} (hb : 0 < b) (hle : ∀ x ∈ S, b ≤ f x) :
    μ.real S ≤ (∫ x, f x ∂μ) / b := by
  refine (le_div_iff₀ hb).2 ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hle) hb.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hf b)

private lemma gaussianVector_exp_length_sq {n : ℕ} {t : ℝ} (ht : t < 1 / 2) :
    (∫ x, Real.exp (t * length x ^ 2) ∂gaussianVector n) =
      ((Real.sqrt (1 - 2 * t))⁻¹) ^ n := by
  simp_rw [length_sq, Finset.mul_sum, Real.exp_sum]
  unfold gaussianVector
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n ↦ fun y : ℝ ↦ Real.exp (t * y ^ 2))]
  simp [integral_standardGaussian_exp_sq ht]

private lemma integrable_gaussianVector_exp_length_sq {n : ℕ} {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * length x ^ 2)) (gaussianVector n) := by
  apply Integrable.of_integral_ne_zero
  rw [gaussianVector_exp_length_sq ht]
  have h : 0 < 1 - 2 * t := by linarith
  positivity

private lemma gaussianVector_large_length {n : ℕ} (a : ℝ) (ha : 0 ≤ a) :
    (gaussianVector n).real {x | a ≤ length x} ≤
      (Real.sqrt 2) ^ n / Real.exp (a ^ 2 / 4) := by
  calc
    _ ≤ (∫ x, Real.exp ((1 / 4) * length x ^ 2) ∂gaussianVector n) /
        Real.exp (a ^ 2 / 4) := by
      refine measureReal_event_le_integral
        (integrable_gaussianVector_exp_length_sq (by norm_num))
        (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _) ?_
      intro x hx
      have hx' : a ≤ length x := hx
      exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [length_nonneg x]) hx'])
    _ = _ := by
      rw [gaussianVector_exp_length_sq (by norm_num)]
      congr 2
      norm_num [show (1 - 2 * (1 / 4) : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]

private lemma gaussianVector_small_length {n : ℕ} (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    (gaussianVector n).real {x | length x ≤ a} ≤
      ((Real.sqrt (1 + 2 * t))⁻¹) ^ n / Real.exp (-t * a ^ 2) := by
  calc
    _ ≤ (∫ x, Real.exp (-t * length x ^ 2) ∂gaussianVector n) /
        Real.exp (-t * a ^ 2) := by
      refine measureReal_event_le_integral
        (integrable_gaussianVector_exp_length_sq (by linarith))
        (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _) ?_
      intro x hx
      have hx' : length x ≤ a := hx
      apply Real.exp_le_exp.mpr
      have hsq : length x ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [length_nonneg x]) hx'
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    _ = _ := by
      rw [gaussianVector_exp_length_sq (by linarith)]
      congr 2
      ring

-- Control the operator norm and the radius of the feasible set using sphere nets.
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma norm_toLp_eq_length {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : Euc n)‖ = length x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (length_nonneg _)).mp
  rw [length_sq]
  simpa [Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (WithLp.toLp 2 x)

private noncomputable def asCLM {n k : ℕ} (A : Fin n → Fin k → ℝ) : Euc k →L[ℝ] Euc n :=
  (Matrix.of A).toEuclideanLin.toContinuousLinearMap

private lemma norm_asCLM_eq_length {n k : ℕ} (A : Fin n → Fin k → ℝ) (v : Euc k) :
    ‖asCLM A v‖ = length ((Matrix.of A).mulVec (WithLp.ofLp v)) := by
  change ‖(Matrix.of A).toEuclideanLin v‖ = _
  rw [Matrix.toLpLin_apply, norm_toLp_eq_length]

private lemma continuous_length {n : ℕ} : Continuous (length (n := n)) := by
  unfold length
  fun_prop

private lemma continuous_norm_asCLM_apply {n k : ℕ} (v : Euc k) :
    Continuous (fun A : Fin n → Fin k → ℝ ↦ ‖asCLM A v‖) := by
  simp_rw [norm_asCLM_eq_length]
  exact continuous_length.comp (continuous_mulVec_pair.comp
    ((show Continuous (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) from
      continuous_id).prodMk continuous_const))

private lemma map_gaussian_mulVec_unit {n k : ℕ} (v : Euc k) (hv : ‖v‖ = 1) :
    (gaussianMatrix n k).map (fun A ↦ (Matrix.of A).mulVec (WithLp.ofLp v)) =
      gaussianVector n := by
  rw [map_gaussian_mulVec]
  have hs : ∑ i, (WithLp.ofLp v) i ^ 2 = 1 := by
    rw [← length_sq, ← norm_toLp_eq_length, WithLp.toLp_ofLp, hv, one_pow]
  simp [hs, gaussianVector]

private lemma measureReal_mulVec_unit {n k : ℕ} (v : Euc k) (hv : ‖v‖ = 1)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    (gaussianMatrix n k).real {A | (Matrix.of A).mulVec (WithLp.ofLp v) ∈ B} =
      (gaussianVector n).real B := by
  unfold Measure.real
  congr 1
  have hf : Measurable (fun A : Fin n → Fin k → ℝ ↦
      (Matrix.of A).mulVec (WithLp.ofLp v)) :=
    (continuous_mulVec_pair.comp
      ((show Continuous (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) from
        continuous_id).prodMk (continuous_const (y := WithLp.ofLp v)))).measurable
  rw [← map_gaussian_mulVec_unit v hv, Measure.map_apply hf hB]
  rfl

private lemma opNorm_le_of_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (s : Finset E) {r M : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hM : 0 ≤ M)
    (hcover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ r)
    (hnorm : ∀ y ∈ s, ‖f y‖ ≤ M) :
    ‖f‖ ≤ M / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr')).2
  have h : ‖f‖ ≤ M + ‖f‖ * r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    calc
      ‖f x‖ ≤ ‖f y‖ + ‖f x - f y‖ := norm_le_insert' _ _
      _ ≤ M + ‖f‖ * r := add_le_add (hnorm y hy) (by
        rw [← dist_eq_norm]
        exact (f.dist_le_opNorm x y).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)))
  linarith

private lemma gaussianMatrix_opNorm_bad (n k : ℕ) :
    ∃ bad : Set (Fin n → Fin k → ℝ), MeasurableSet bad ∧
      (∀ A ∉ bad, ‖asCLM A‖ ≤ 8 * Real.sqrt n) ∧
      (gaussianMatrix n k).real bad ≤ (5 : ℝ) ^ k * (Real.sqrt 2) ^ n / Real.exp (4 * n) := by
  classical
  obtain ⟨s, hunit, hcover, hcard⟩ := exists_sphere_net (E := Euc k) (r := 1 / 2) (by norm_num)
  let a := 4 * Real.sqrt (n : ℝ)
  let bad := ⋃ v ∈ s, {A : Fin n → Fin k → ℝ | a ≤ ‖asCLM A v‖}
  refine ⟨bad, Finset.measurableSet_biUnion s (fun v _ ↦ ?_), ?_, ?_⟩
  · exact measurableSet_le measurable_const (continuous_norm_asCLM_apply v).measurable
  · intro A hA
    have hi := opNorm_le_of_net (asCLM A) s (by norm_num) (by norm_num)
      (show 0 ≤ a by positivity) hcover fun v hv ↦ ?_
    · calc
        _ ≤ a / (1 - 1 / 2) := hi
        _ = _ := by unfold a; ring
    · exact le_of_not_ge (fun hv' ↦ hA (Set.mem_iUnion₂.mpr ⟨v, hv, hv'⟩))
  · have hsingle (v : Euc k) (hv : v ∈ s) :
        (gaussianMatrix n k).real {A | a ≤ ‖asCLM A v‖} ≤
          (Real.sqrt 2) ^ n / Real.exp (4 * n) := by
      simp_rw [norm_asCLM_eq_length]
      have hmap := measureReal_mulVec_unit (n := n) v (hunit v hv)
        {x | a ≤ length x} (measurableSet_le measurable_const continuous_length.measurable)
      change (gaussianMatrix n k).real {A | (Matrix.of A).mulVec (WithLp.ofLp v) ∈
        {x | a ≤ length x}} ≤ _
      rw [hmap]
      have htail := gaussianVector_large_length (n := n) a (by positivity)
      have heq : a ^ 2 / 4 = 4 * n := by
        unfold a
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rwa [heq] at htail
    calc
      _ ≤ ∑ v ∈ s, (gaussianMatrix n k).real {A | a ≤ ‖asCLM A v‖} :=
        measureReal_biUnion_finset_le s _
      _ ≤ ∑ _v ∈ s, (Real.sqrt 2) ^ n / Real.exp (4 * n) :=
        Finset.sum_le_sum fun v hv ↦ hsingle v hv
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
        have h5 : (s.card : ℝ) ≤ (5 : ℝ) ^ k := by
          norm_num [Euc] at hcard ⊢
          exact hcard
        gcongr

private noncomputable def countCoords {n : ℕ} (U : Set ℝ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i ↦ x i ∈ U).card : ℝ)

private lemma countCoords_eq_sum {n : ℕ} (U : Set ℝ) (x : Fin n → ℝ) :
    countCoords U x = ∑ i, U.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
  classical
  simp only [countCoords, Set.indicator_apply]
  rw [← Finset.sum_filter]
  simp

private lemma measurable_countCoords {n : ℕ} {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (countCoords (n := n) U) := by
  rw [show countCoords (n := n) U = _ from funext (countCoords_eq_sum U)]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (measurable_const.indicator hU).comp (measurable_pi_apply i)

private lemma gaussian_count_exp {n : ℕ} {U : Set ℝ} (hU : MeasurableSet U) :
    (∫ x, Real.exp (-countCoords U x) ∂gaussianVector n) =
      ((gaussianReal 0 1).real U * Real.exp (-1) + (1 - (gaussianReal 0 1).real U)) ^ n := by
  classical
  let f := U.piecewise (fun _ ↦ Real.exp (-1)) (fun _ ↦ (1 : ℝ))
  have hf (x : ℝ) : Real.exp (-U.indicator (fun _ ↦ (1 : ℝ)) x) = f x := by
    by_cases hx : x ∈ U <;> simp [f, hx]
  simp_rw [countCoords_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum, hf]
  unfold gaussianVector
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n ↦ f)]
  suffices h :
      (∫ x, f x ∂(gaussianReal 0 1)) =
        (gaussianReal 0 1).real U * Real.exp (-1) + (1 - (gaussianReal 0 1).real U) by simp [h]
  rw [integral_piecewise hU (integrable_const _).integrableOn (integrable_const _).integrableOn]
  simp [smul_eq_mul, measureReal_compl hU, probReal_univ]

private lemma gaussian_count_lower_tail {n : ℕ} {U : Set ℝ} (hU : MeasurableSet U) :
    let q := (gaussianReal 0 1).real U
    (gaussianVector n).real {x | countCoords U x ≤ n * q / 4} ≤ Real.exp (-(n * q / 4)) := by
  intro q
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := measureReal_le_one
  have hx0 (x : Fin n → ℝ) : 0 ≤ countCoords U x := by unfold countCoords; positivity
  have hi : Integrable (fun x ↦ Real.exp (-countCoords U x)) (gaussianVector n) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_countCoords hU).neg).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx0 x))
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← inv_eq_one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    exact Real.exp_one_gt_two.le
  have hle : q * Real.exp (-1) + (1 - q) ≤ Real.exp (-q / 2) := by
    have h₁ := mul_le_mul_of_nonneg_left hexp hq0
    exact (show q * Real.exp (-1) + (1 - q) ≤ 1 + (-q / 2) by linarith).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (-q / 2))
  calc
    _ ≤ (∫ x, Real.exp (-countCoords U x) ∂gaussianVector n) /
        Real.exp (-(n * q / 4)) := by
      refine measureReal_event_le_integral hi (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _) ?_
      intro x hx
      exact Real.exp_le_exp.mpr (neg_le_neg hx)
    _ ≤ Real.exp (-q / 2) ^ n / Real.exp (-(n * q / 4)) := by
      rw [gaussian_count_exp hU]
      apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by positivity : 0 ≤ q * Real.exp (-1) + (1 - q)) hle _
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      ring

private def largeCoords (a : ℝ) : Set ℝ := {x | a < |x|}

private lemma measurableSet_largeCoords (a : ℝ) : MeasurableSet (largeCoords a) :=
  measurableSet_lt measurable_const continuous_abs.measurable

private lemma asCLM_ofLp {n k : ℕ} (A : Fin n → Fin k → ℝ) (v : Euc k) :
    WithLp.ofLp (asCLM A v) = (Matrix.of A).mulVec (WithLp.ofLp v) := rfl

private lemma euclidean_sq_eq_sum_sq {n : ℕ} (x : Euc n) :
    ‖x‖ ^ 2 = ∑ i, (WithLp.ofLp x) i ^ 2 := by
  simpa [Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) x

private lemma countCoords_bounded_by_norm {n k : ℕ} (A : Fin n → Fin k → ℝ)
    (v w : Euc k) {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, |(WithLp.ofLp (asCLM A v)) i| ≤ a) :
    a ^ 2 * countCoords (largeCoords (2 * a)) (WithLp.ofLp (asCLM A w)) ≤
      ‖asCLM A (w - v)‖ ^ 2 := by
  classical
  let s := Finset.univ.filter (fun i ↦ (WithLp.ofLp (asCLM A w)) i ∈ largeCoords (2 * a))
  have hle (i) (hi : i ∈ s) : a ^ 2 ≤ ((WithLp.ofLp (asCLM A (w - v))) i) ^ 2 := by
    have hw : 2 * a < |(WithLp.ofLp (asCLM A w)) i| := (Finset.mem_filter.mp hi).2
    rw [map_sub]
    change a ^ 2 ≤ ((WithLp.ofLp (asCLM A w)) i - (WithLp.ofLp (asCLM A v)) i) ^ 2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg ha]
    have h := abs_sub_abs_le_abs_sub ((WithLp.ofLp (asCLM A w)) i)
      ((WithLp.ofLp (asCLM A v)) i)
    linarith [hv i]
  rw [euclidean_sq_eq_sum_sq]
  calc
    _ = ∑ _i ∈ s, a ^ 2 := by simp [countCoords, s, mul_comm]
    _ ≤ ∑ i ∈ s, ((WithLp.ofLp (asCLM A (w - v))) i) ^ 2 :=
      Finset.sum_le_sum hle
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

private lemma radius_of_good_nets {n k : ℕ} (A : Fin n → Fin k → ℝ)
    (s : Finset (Euc k)) {a δ M b : ℝ} (ha : 0 < a)
    (hcover : ∀ x : Euc k, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ δ)
    (hop : ‖asCLM A‖ ≤ M)
    (hcount : ∀ y ∈ s, b < countCoords (largeCoords (2 * a)) (WithLp.ofLp (asCLM A y)))
    (hcomp : M ^ 2 * δ ^ 2 ≤ a ^ 2 * b) :
    ∀ v : Fin k → ℝ, (∀ i, |(Matrix.of A).mulVec v i| ≤ 1) → length v ≤ 1 / a := by
  have hunit (v : Euc k) (hv : ‖v‖ = 1) :
      ∃ i, a < |(WithLp.ofLp (asCLM A v)) i| := by
    by_contra! hv'
    obtain ⟨w, hw, hd⟩ := hcover v hv
    have hupper : ‖asCLM A (w - v)‖ ≤ M * δ := by
      exact (asCLM A).le_of_opNorm_le hop _ |>.trans
        (mul_le_mul_of_nonneg_left (by simpa [← dist_eq_norm, dist_comm] using hd)
          ((norm_nonneg _).trans hop))
    have hsquare : ‖asCLM A (w - v)‖ ^ 2 ≤ (M * δ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (asCLM A (w - v))]) hupper
    rw [mul_pow] at hsquare
    have hlower := countCoords_bounded_by_norm A v w ha.le hv'
    exact (not_lt_of_ge (hlower.trans (hsquare.trans hcomp)))
      (mul_lt_mul_of_pos_left (hcount w hw) (sq_pos_of_pos ha))
  intro v hv
  rw [← norm_toLp_eq_length]
  by_contra! hb
  let x : Euc k := WithLp.toLp 2 v
  have hne : 0 < ‖x‖ := lt_trans (by positivity : 0 < 1 / a) hb
  obtain ⟨i, hi⟩ := hunit (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hne.ne'])
  rw [map_smul] at hi
  change a < |‖x‖⁻¹ * (WithLp.ofLp (asCLM A x)) i| at hi
  rw [abs_mul, abs_of_nonneg (by positivity), asCLM_ofLp, WithLp.ofLp_toLp] at hi
  have hu : a < ‖x‖⁻¹ * 1 := hi.trans_le (mul_le_mul_of_nonneg_left (hv i) (by positivity))
  have h₁ : a * ‖x‖ < 1 := by
    apply (lt_div_iff₀ hne).mp
    simpa [div_eq_mul_inv] using hu
  have h₂ : 1 < ‖x‖ * a := (div_lt_iff₀ ha).mp hb
  linarith [mul_comm a ‖x‖]

private lemma gaussianMatrix_radius_bad {n k : ℕ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (hcomp : (8 * Real.sqrt n) ^ 2 * δ ^ 2 ≤
      a ^ 2 * (n * (gaussianReal 0 1).real (largeCoords (2 * a)) / 4)) :
    ∃ bad : Set (Fin n → Fin k → ℝ), MeasurableSet bad ∧
      (∀ A ∉ bad, ∀ v : Fin k → ℝ, (∀ i, |(Matrix.of A).mulVec v i| ≤ 1) → length v ≤ 1 / a) ∧
      (gaussianMatrix n k).real bad ≤
        (5 : ℝ) ^ k * (Real.sqrt 2) ^ n / Real.exp (4 * n) +
          (1 + 2 / δ) ^ k * Real.exp (-(n * (gaussianReal 0 1).real (largeCoords (2 * a)) / 4)) := by
  classical
  obtain ⟨s, hunit, hcover, hcard⟩ := exists_sphere_net (E := Euc k) hδ
  obtain ⟨bad₀, hbad₀, hop, hprob₀⟩ := gaussianMatrix_opNorm_bad n k
  let U := largeCoords (2 * a)
  have hU : MeasurableSet U := measurableSet_largeCoords _
  let b := n * (gaussianReal 0 1).real U / 4
  let B := {x : Fin n → ℝ | countCoords U x ≤ b}
  have hB : MeasurableSet B := measurableSet_le (measurable_countCoords hU) measurable_const
  let event (v : Euc k) := {A : Fin n → Fin k → ℝ | (Matrix.of A).mulVec (WithLp.ofLp v) ∈ B}
  let bad₁ := ⋃ v ∈ s, event v
  have hmes (v : Euc k) : MeasurableSet (event v) := by
    have hf : Measurable (fun A : Fin n → Fin k → ℝ ↦
        (Matrix.of A).mulVec (WithLp.ofLp v)) :=
      (continuous_mulVec_pair.comp
        ((show Continuous (Matrix.of : (Fin n → Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ) from
          continuous_id).prodMk (continuous_const (y := WithLp.ofLp v)))).measurable
    exact hf hB
  refine ⟨bad₀ ∪ bad₁, hbad₀.union (s.measurableSet_biUnion (fun v _ ↦ hmes v)), ?_, ?_⟩
  · intro A hA
    have hA₀ : A ∉ bad₀ := fun h ↦ hA (Or.inl h)
    refine radius_of_good_nets A s ha hcover (hop A hA₀) ?_ hcomp
    intro v hv
    rw [asCLM_ofLp]
    exact lt_of_not_ge fun hc ↦ hA (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hv, hc⟩))
  · apply (measureReal_union_le _ _).trans
    apply add_le_add hprob₀
    calc
      _ ≤ ∑ v ∈ s, (gaussianMatrix n k).real (event v) := measureReal_biUnion_finset_le s _
      _ ≤ ∑ _v ∈ s, Real.exp (-b) := by
        refine Finset.sum_le_sum (fun v hv ↦ ?_)
        change (gaussianMatrix n k).real {A | (Matrix.of A).mulVec (WithLp.ofLp v) ∈ B} ≤ _
        rw [measureReal_mulVec_unit v (hunit v hv) B hB]
        exact gaussian_count_lower_tail hU
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Euc] using hcard) (Real.exp_pos _).le

-- Convert the radius estimate to the expected upper bound, with explicit uniform constants.
private noncomputable def gaussTailConstant : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)

private lemma gaussTailConstant_pos : 0 < gaussTailConstant := by
  unfold gaussTailConstant
  positivity

private lemma q_ge_exponential {L : ℝ} (hL : 0 ≤ L) :
    gaussTailConstant * Real.exp (-L / 4) ≤
      (gaussianReal 0 1).real (largeCoords (2 * (Real.sqrt L / 4))) := by
  refine le_trans ?_ (standardGaussian_tail_lower (a := 2 * (Real.sqrt L / 4)) (by positivity))
  unfold gaussTailConstant
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.sq_sqrt hL, sq_nonneg (Real.sqrt L - 4)]

private lemma gaussian_op_tail_bound {n k : ℕ} (hkn : k ≤ n) :
    (5 : ℝ) ^ k * (Real.sqrt 2) ^ n / Real.exp (4 * n) ≤ Real.exp (-(2 * n)) := by
  have hconst : 5 * Real.sqrt 2 ≤ Real.exp (2 : ℝ) := by
    have hs : Real.sqrt 2 ≤ 29 / 20 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ Real.exp 1 + 27 / 10 by positivity)]
  calc
    _ ≤ (5 : ℝ) ^ n * (Real.sqrt 2) ^ n / Real.exp (4 * n) := by
      gcongr
      norm_num
    _ ≤ Real.exp (2 * (n : ℝ)) / Real.exp (4 * n) := by
      rw [← mul_pow, mul_comm (2 : ℝ), Real.exp_nat_mul]
      gcongr
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

private lemma sqrt_scale_absorbs_tail {n k : ℕ} {L : ℝ} (hL : 0 < L)
    (hr : (n : ℝ) ≤ k * Real.exp L) :
    Real.sqrt n * Real.exp (-L) ≤ Real.sqrt (k / L) := by
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hNL : (n : ℝ) * L ≤ k * Real.exp L ^ 2 := by
    calc
      _ ≤ (k * Real.exp L) * Real.exp L := by gcongr
      _ = _ := by ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [le_div_iff₀ hL, Real.exp_neg, inv_pow]
  rw [mul_right_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).2 hNL

private lemma expectedWidth_upper_full :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < k → k ≤ n →
      expectedWidth n k ≤ C * Real.sqrt ((k : ℝ) / Real.log (Real.exp 1 * n / k)) := by
  let c := gaussTailConstant
  have hc : 0 < c := gaussTailConstant_pos
  let L₀ := 100000 / c + 1
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  let C := 6 + Real.sqrt (Real.exp L₀ * L₀)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n k hk hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let r := (n : ℝ) / k
  let L := Real.log (Real.exp 1 * r)
  have hr₁ : 1 ≤ r := (one_le_div₀ hk').2 hkn'
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hL_eq : L = 1 + Real.log r := by
    dsimp [L]
    rw [Real.log_mul (Real.exp_ne_zero _) hr.ne', Real.log_exp]
  have hL₁ : 1 ≤ L := by rw [hL_eq]; linarith [Real.log_nonneg hr₁]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hLn : L ≤ n := by
    rw [hL_eq]
    have hlog := Real.log_le_sub_one_of_pos hr
    have hrn : r ≤ n := (div_le_iff₀ hk').2 (by nlinarith)
    linarith
  have hn_eq : (n : ℝ) = k * Real.exp (L - 1) := by
    rw [hL_eq, show 1 + Real.log r - 1 = Real.log r by ring, Real.exp_log hr]
    dsimp [r]
    field_simp
  have hn_le : (n : ℝ) ≤ k * Real.exp L := by
    nth_rw 1 [hn_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk'.le
  rw [mul_div_assoc]
  change expectedWidth n k ≤ C * Real.sqrt (k / L)
  let scale := Real.sqrt ((k : ℝ) / L)
  change expectedWidth n k ≤ C * scale
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  by_cases hlarge : L₀ ≤ L
  · have hcL : 100000 ≤ c * L := by
      have h₁ : 100000 / c ≤ L := (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans hlarge
      simpa [mul_comm] using (div_le_iff₀ hc).mp h₁
    let a := Real.sqrt L / 4
    let δ := Real.exp (-L)
    let q := (gaussianReal 0 1).real (largeCoords (2 * a))
    have ha : 0 < a := by dsimp [a]; positivity
    have hδ : 0 < δ := Real.exp_pos _
    have hq : c * Real.exp (-L / 4) ≤ q := q_ge_exponential hL.le
    have ha2 : a ^ 2 = L / 16 := by
      unfold a
      rw [div_pow, Real.sq_sqrt hL.le]
      norm_num
    have hcomp : (8 * Real.sqrt n) ^ 2 * δ ^ 2 ≤ a ^ 2 * (n * q / 4) := by
      rw [mul_pow, Real.sq_sqrt hn.le, ha2, show δ ^ 2 = Real.exp (-2 * L) by
        unfold δ; rw [← Real.exp_nat_mul]; congr 1; ring]
      calc
        _ ≤ 8 ^ 2 * (n : ℝ) * Real.exp (-L / 4) := by
          gcongr
          linarith
        _ ≤ L / 16 * (n * (c * Real.exp (-L / 4)) / 4) := by
          have hp := mul_le_mul_of_nonneg_right (show 4096 ≤ L * c by linarith [mul_comm c L])
            (show 0 ≤ (n : ℝ) * Real.exp (-L / 4) by positivity)
          nlinarith
        _ ≤ _ := by gcongr
    obtain ⟨bad, hbad, hrad, hprob⟩ := gaussianMatrix_radius_bad (k := k) ha hδ hcomp
    have hb : 5 * (k : ℝ) * L ≤ n * q / 4 := by
      have hpow : L ^ 2 / 8 ≤ Real.exp (3 * L / 4) := by
        have h₁ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by positivity)
        exact (show L ^ 2 / 8 ≤ Real.exp (L / 2) by linarith).trans
          (Real.exp_le_exp.mpr (by linarith))
      have hcle : 480 ≤ c * L := by linarith
      have hpoly : 5 * (k : ℝ) * L ≤ k * c * (L ^ 2 / 8) / 12 := by
        have h₂ := mul_le_mul_of_nonneg_right hcle (show 0 ≤ (k : ℝ) * L by positivity)
        nlinarith
      calc
        _ ≤ k * c * (L ^ 2 / 8) / 12 := hpoly
        _ ≤ k * c * Real.exp (3 * L / 4) / 12 := by gcongr
        _ ≤ k * c * Real.exp (3 * L / 4) / (4 * Real.exp 1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith [Real.exp_one_lt_three]
        _ = n * (c * Real.exp (-L / 4)) / 4 := by
          rw [hn_eq, show 3 * L / 4 = L + (-L / 4) by ring, Real.exp_add, Real.exp_sub]
          ring
        _ ≤ _ := by gcongr
    have hnet : (1 + 2 / δ) ^ k * Real.exp (-(n * q / 4)) ≤ Real.exp (-(2 * k * L)) := by
      have hcover : 1 + 2 / δ ≤ Real.exp (3 * L) := by
        have h₁ : 1 ≤ Real.exp L := Real.one_le_exp (by positivity)
        have h₃ : (3 : ℝ) ≤ Real.exp (2 * L) := by
          have he := Real.exp_one_gt_two
          calc
            _ ≤ Real.exp (1 + 1) := by rw [Real.exp_add]; nlinarith
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
        calc
          _ = 1 + 2 * Real.exp L := by simp [δ, Real.exp_neg, div_eq_mul_inv]
          _ ≤ 3 * Real.exp L := by linarith
          _ ≤ Real.exp (2 * L) * Real.exp L := mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ ≤ Real.exp (3 * L) ^ k * Real.exp (-(n * q / 4)) := by gcongr
        _ ≤ Real.exp (-(2 * k * L)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
    have hprob' : (gaussianMatrix n k).real bad ≤ 2 * Real.exp (-L) := by
      have h₁ := (gaussian_op_tail_bound hkn).trans (Real.exp_le_exp.mpr (by linarith : -(2 * n : ℝ) ≤ -L))
      have h₂ : Real.exp (-(2 * (k : ℝ) * L)) ≤ Real.exp (-L) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact hprob.trans <| (add_le_add h₁ (hnet.trans h₂)).trans_eq (by ring)
    have htail := sqrt_scale_absorbs_tail hL hn_le
    have hterm : 1 / a * Real.sqrt k = 4 * scale := by
      unfold a scale
      rw [Real.sqrt_div (by positivity : 0 ≤ (k : ℝ))]
      ring
    calc
      _ ≤ 1 / a * Real.sqrt k + Real.sqrt n * (gaussianMatrix n k).real bad :=
        expectedWidth_le_of_radius_outside hk (by positivity) bad hbad hrad
      _ ≤ 4 * scale + 2 * scale := by
        rw [hterm]
        have h₁ := mul_le_mul_of_nonneg_left hprob' (Real.sqrt_nonneg (n : ℝ))
        linarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ (2 : ℝ) by norm_num)]
      _ ≤ _ := by
        unfold C
        have h₁ := Real.sqrt_nonneg (Real.exp L₀ * L₀)
        nlinarith
  · have hsmall : L ≤ L₀ := le_of_not_ge hlarge
    have hNL : (n : ℝ) ≤ (Real.exp L₀ * L₀) * (k / L) := by
      calc
        _ ≤ k * Real.exp L := hn_le
        _ ≤ k * Real.exp L₀ := by gcongr
        _ ≤ _ := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hL).2
          nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (k : ℝ) * Real.exp L₀ by positivity)]
    calc
      _ ≤ Real.sqrt n := (expectedWidth_bounds n k).2
      _ ≤ Real.sqrt (Real.exp L₀ * L₀) * scale := by
        unfold scale
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.exp L₀ * L₀)]
        exact Real.sqrt_le_sqrt hNL
      _ ≤ _ := by unfold C; nlinarith

-- Cover the scaled convex hull of signed rows by averages of row multisets.
open scoped InnerProduct

private lemma greedy_multiset_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) {R : ℝ} (hf : ∀ i, ‖f i‖ ≤ R)
    (z : E) (hz : z ∈ convexHull ℝ (Set.range f)) (m : ℕ) :
    ∃ s : Sym ι m, ‖((s : Multiset ι).map f).sum - (m : ℝ) • z‖ ^ 2 ≤ m * (2 * R) ^ 2 := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp <|
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mpr (hf i))
      (convex_closedBall _ _) hz
  have hchoose (e : E) : ∃ i, ⟪e, f i⟫ ≤ ⟪e, z⟫ := by
    by_contra! h
    have hconv : Convex ℝ {w | ⟪e, z⟫ < ⟪e, w⟫} :=
      convex_halfSpace_gt (innerSL ℝ e).toLinearMap.isLinear _
    have hz' := convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hconv hz
    exact lt_irrefl (⟪e, z⟫) hz'
  induction m with
  | zero => exact ⟨Sym.nil, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    let e := ((s : Multiset ι).map f).sum - (m : ℝ) • z
    obtain ⟨i, hi⟩ := hchoose e
    refine ⟨Sym.cons i s, ?_⟩
    have he :
        (((Sym.cons i s : Sym ι (m + 1)) : Multiset ι).map f).sum - (↑(m + 1) : ℝ) • z =
          e + (f i - z) := by
      simp only [Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul, e]
      abel
    have hnorm : ‖f i - z‖ ≤ 2 * R := by linarith [norm_sub_le (f i) z, hf i]
    have hsq : ‖f i - z‖ ^ 2 ≤ (2 * R) ^ 2 := by gcongr
    rw [he, norm_add_sq_real, inner_sub_right, Nat.cast_succ]
    change ‖e‖ ^ 2 ≤ _ at hs
    linarith

private noncomputable def multisetAverage {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E) {m : ℕ} (s : Sym ι m) : E := (m : ℝ)⁻¹ • ((s : Multiset ι).map f).sum

private lemma convexHull_average_cover {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R)
    {m : ℕ} (hm : 0 < m) :
    convexHull ℝ (Set.range f) ⊆ ⋃ s : Sym ι m, closedBall (multisetAverage f s) (2 * R / Real.sqrt m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  intro z hz
  obtain ⟨s, hs⟩ := greedy_multiset_sum f hf z hz m
  refine Set.mem_iUnion.mpr ⟨s, ?_⟩
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  have heq : multisetAverage f s - z =
      (m : ℝ)⁻¹ • (((s : Multiset ι).map f).sum - (m : ℝ) • z) := by
    simp [multisetAverage, smul_sub, smul_smul, hm'.ne']
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖((s : Multiset ι).map f).sum - (m : ℝ) • z‖ ≤ Real.sqrt m * (2 * R) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2 at hs
    rwa [Real.sqrt_mul hm'.le, Real.sqrt_sq (by positivity)] at hs
  calc
    _ ≤ (m : ℝ)⁻¹ * (Real.sqrt m * (2 * R)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by rw [← mul_assoc, mul_comm ((m : ℝ)⁻¹), ← div_eq_mul_inv, Real.sqrt_div_self]; ring

private noncomputable def signedRow {n k : ℕ} (A : Fin n → Fin k → ℝ) (i : Fin n × Bool) : Euc k :=
  if i.2 then WithLp.toLp 2 (A i.1) else -(WithLp.toLp 2 (A i.1))

private noncomputable def scaledHull {n k : ℕ} (A : Fin n → Fin k → ℝ) (u : ℝ) : Set (Euc k) :=
  convexHull ℝ (Set.range (fun i ↦ u • signedRow A i))

private lemma inner_row_eq_mulVec {n k : ℕ} (A : Fin n → Fin k → ℝ) (v : Euc k) (i : Fin n) :
    ⟪v, (WithLp.toLp 2 (A i) : Euc k)⟫ = (Matrix.of A).mulVec (WithLp.ofLp v) i := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]

private lemma sectionSupport_lower_outside_hull {n k : ℕ} (hn : 0 < n)
    (A : Fin n → Fin k → ℝ) (x : Fin n → ℝ) {u : ℝ} (hu : 0 < u)
    (hx : 0 < length x)
    (hout : ContinuousLinearMap.adjoint (asCLM A) (WithLp.toLp 2 x) ∉ scaledHull A u) :
    u / length x ≤ sectionSupport (Matrix.of A) x := by
  let H := scaledHull A u
  have hclosed : IsClosed H := (Set.finite_range _).isClosed_convexHull ℝ
  obtain ⟨f, b, hfb, hb⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hclosed hout
  have hpos (i : Fin n) : f (u • (WithLp.toLp 2 (A i) : Euc k)) < b := by
    simpa [signedRow] using hfb _ (subset_convexHull ℝ _ (Set.mem_range_self (i, true)))
  have hneg (i : Fin n) : -f (u • (WithLp.toLp 2 (A i) : Euc k)) < b := by
    have h := hfb _ (subset_convexHull ℝ _ (Set.mem_range_self (i, false)))
    simpa [signedRow, smul_neg] using h
  have hb' : 0 < b := by
    linarith [hpos ⟨0, hn⟩, hneg ⟨0, hn⟩]
  let w := (InnerProductSpace.toDual ℝ (Euc k)).symm f
  have hw (y : Euc k) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  let v : Euc k := (u / b) • w
  have hv (i : Fin n) : |(Matrix.of A).mulVec (WithLp.ofLp v) i| ≤ 1 := by
    rw [← inner_row_eq_mulVec]
    dsimp only [v]
    rw [real_inner_smul_left, hw, abs_mul, abs_of_pos (by positivity),
      ← mul_div_right_comm, div_le_iff₀ hb', one_mul]
    rw [← abs_of_pos hu, ← abs_mul, ← smul_eq_mul, ← map_smul]
    exact (abs_lt.mpr ⟨by linarith [hneg i], hpos i⟩).le
  have hle : value ((Matrix.of A).mulVec (WithLp.ofLp v)) x ≤ sectionSupport (Matrix.of A) x :=
    le_csSup (valueSet_bddAbove _ _) ⟨WithLp.ofLp v, hv, rfl⟩
  apply le_trans _ hle
  unfold value
  change u / length x ≤ (∑ i, (Matrix.of A).mulVec (WithLp.ofLp v) i * x i) / length x
  apply div_le_div_of_nonneg_right _ hx.le
  have hin :
      (∑ i, (Matrix.of A).mulVec (WithLp.ofLp v) i * x i) =
        ⟪asCLM A v, (WithLp.toLp 2 x : Euc n)⟫ := by
    simp [PiLp.inner_apply, asCLM_ofLp, mul_comm]
  rw [hin, ← ContinuousLinearMap.adjoint_inner_right]
  dsimp only [v]
  rw [real_inner_smul_left, hw]
  convert mul_le_mul_of_nonneg_left hb.le (show 0 ≤ u / b by positivity) using 1
  field_simp

-- Bound Gaussian mass in balls, then transfer the bound to the adjoint of an injective map.
private lemma standardGaussian_shift_quad_le (b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-t * (x - b) ^ 2) ∂(gaussianReal 0 1)) ≤
      (Real.sqrt (2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let D := (Real.sqrt (2 * Real.pi))⁻¹
  let g := fun x : ℝ ↦ D * Real.exp (-t * (x - b) ^ 2)
  have hg : Integrable g := ((integrable_exp_neg_mul_sq ht).comp_sub_right b).const_mul D
  have hpos (x : ℝ) : 0 ≤ gaussianPDFReal 0 1 x • Real.exp (-t * (x - b) ^ 2) := by
    rw [smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
  have hle (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-t * (x - b) ^ 2) ≤ g x := by
    unfold g D
    rw [gaussianPDFReal_standard, smul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))
      (Real.exp_pos _).le).trans_eq (one_mul _)
  have hf : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (-t * (x - b) ^ 2)) := by
    refine hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hpos x)]
    exact hle x
  refine (integral_mono hf hg hle).trans_eq ?_
  rw [show (∫ x, g x) = D * ∫ x : ℝ, Real.exp (-t * (x - b) ^ 2) from
    integral_const_mul _ _]
  rw [integral_sub_right_eq_self (f := fun x : ℝ ↦ Real.exp (-t * x ^ 2)), integral_gaussian]
  unfold D
  rw [← div_eq_inv_mul, ← Real.sqrt_div (by positivity : 0 ≤ Real.pi / t),
    show Real.pi / t / (2 * Real.pi) = (2 * t)⁻¹ by field_simp [Real.pi_ne_zero, ht.ne'],
    Real.sqrt_inv]

private lemma gaussianVector_ball_probability {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) :
    (gaussianVector n).real {x | length (x - z) ≤ r} ≤ (2 * r / Real.sqrt n) ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let t := (n : ℝ) / (2 * r ^ 2)
  have ht : 0 < t := by unfold t; positivity
  let f := fun x : Fin n → ℝ ↦ Real.exp (-t * length (x - z) ^ 2)
  have hf : Integrable f (gaussianVector n) := by
    have hcont : Continuous f := Real.continuous_exp.comp (continuous_const.mul
      ((continuous_length.comp (continuous_id.sub continuous_const)).pow 2))
    refine (integrable_const (1 : ℝ)).mono' hcont.measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  have hI : (∫ x, f x ∂gaussianVector n) ≤ ((Real.sqrt (2 * t))⁻¹) ^ n := by
    unfold f gaussianVector
    simp_rw [length_sq, Pi.sub_apply, Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i : Fin n ↦ fun y : ℝ ↦ Real.exp (-t * (y - z i) ^ 2))]
    refine (Finset.prod_le_prod (fun _ _ ↦ integral_nonneg (fun _ ↦ (Real.exp_pos _).le))
      (fun i _ ↦ standardGaussian_shift_quad_le (z i) ht)).trans_eq ?_
    simp
  have hbase : (Real.sqrt (2 * t))⁻¹ = r / Real.sqrt n := by
    rw [show 2 * t = (n : ℝ) / r ^ 2 by unfold t; ring, Real.sqrt_div hn'.le, Real.sqrt_sq hr.le,
      inv_div]
  have hexp : Real.exp (-t * r ^ 2) = (Real.exp (-(1 / 2))) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold t
    field_simp
  have hexp' : 1 / Real.exp (-(1 / 2 : ℝ)) ≤ (2 : ℝ) := by
    rw [Real.exp_neg, one_div, inv_inv]
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    linarith [Real.exp_one_lt_three]
  calc
    _ ≤ (∫ x, f x ∂gaussianVector n) / Real.exp (-t * r ^ 2) := by
      refine measureReal_event_le_integral hf (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _) ?_
      intro x hx
      apply Real.exp_le_exp.mpr
      have hsq : length (x - z) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [length_nonneg (x - z)]) hx
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    _ ≤ ((Real.sqrt (2 * t))⁻¹) ^ n / Real.exp (-t * r ^ 2) :=
      div_le_div_of_nonneg_right hI (Real.exp_pos _).le
    _ ≤ _ := by
      rw [hbase, hexp, ← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hm := mul_le_mul_of_nonneg_right hexp' (show 0 ≤ r / Real.sqrt (n : ℝ) by positivity)
      rwa [one_div, inv_mul_eq_div, ← mul_div_assoc] at hm

private lemma stdGaussian_ball_probability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hn : 0 < Module.finrank ℝ E) (z : E) {r : ℝ} (hr : 0 < r) :
    (stdGaussian E).real (closedBall z r) ≤ (2 * r / Real.sqrt (Module.finrank ℝ E)) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  let repr := b.repr
  let m := Module.finrank ℝ E
  have hmap : (gaussianVector m).map (fun x ↦ repr.symm (WithLp.toLp 2 x)) = stdGaussian E := by
    rw [show (fun x : Fin m → ℝ ↦ repr.symm (WithLp.toLp 2 x)) = repr.symm ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map repr.symm.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
      stdGaussian_map repr.symm]
  rw [← hmap, Measure.real, Measure.map_apply (by fun_prop) measurableSet_closedBall]
  have hpre : (fun x : Fin m → ℝ ↦ repr.symm (WithLp.toLp 2 x)) ⁻¹' closedBall z r =
      {x | length (x - WithLp.ofLp (repr z)) ≤ r} := by
    ext x
    change dist (repr.symm (WithLp.toLp 2 x)) z ≤ r ↔ length (x - WithLp.ofLp (repr z)) ≤ r
    rw [← repr.dist_map, LinearIsometryEquiv.apply_symm_apply, dist_eq_norm,
      ← WithLp.toLp_ofLp 2 (repr z), ← WithLp.toLp_sub, norm_toLp_eq_length]
  rw [hpre]
  exact gaussianVector_ball_probability hn (WithLp.ofLp (repr z)) hr

private lemma map_stdGaussian_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  let P := S.orthogonalProjectionOnto
  let : IsProbabilityMeasure ((stdGaussian E).map P) :=
    Measure.isProbabilityMeasure_map P.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  ext ℓ
  change charFunDual ((stdGaussian E).map P) ℓ = _
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have hnorm : ‖ℓ.comp P‖ = ‖ℓ‖ := by
    let v := (InnerProductSpace.toDual ℝ S).symm ℓ
    have he : ℓ = InnerProductSpace.toDual ℝ S v := by simp [v]
    have hc : ℓ.comp P = InnerProductSpace.toDual ℝ E (S.subtypeL v) := by
      ext x
      rw [ContinuousLinearMap.comp_apply, he, InnerProductSpace.toDual_apply_apply,
        InnerProductSpace.toDual_apply_apply, ← P.adjoint_inner_left,
        Submodule.adjoint_orthogonalProjectionOnto]
    rw [hc, he]
    simp
  rw [hnorm]

private lemma gaussian_adjoint_ball {m n : ℕ} (T : Euc m →L[ℝ] Euc n) (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) (hT : ∀ v, s * ‖v‖ ≤ ‖T v‖) (z : Euc m)
    {r : ℝ} (hr : 0 < r) :
    (gaussianVector n).real {x | T.adjoint (WithLp.toLp 2 x) ∈ closedBall z r} ≤
      (2 * (r / s) / Real.sqrt m) ^ m := by
  have hinj : Function.Injective T := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective T.toLinearMap)
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    have hl := hT x
    change T x = 0 at hx
    rw [hx, norm_zero] at hl
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_right hl hs).antisymm (norm_nonneg _))
  let S := T.range
  have hclosed : IsClosed (S : Set (Euc n)) := Submodule.closed_of_finiteDimensional S
  let e := T.equivRange hinj hclosed
  let inv : Euc m →L[ℝ] S := e.symm.toContinuousLinearMap.adjoint
  let P := S.orthogonalProjectionOnto
  have hinv : ‖inv‖ ≤ s⁻¹ := by
    change ‖e.symm.toContinuousLinearMap.adjoint‖ ≤ s⁻¹
    rw [show ‖e.symm.toContinuousLinearMap.adjoint‖ = ‖e.symm.toContinuousLinearMap‖ from
      ContinuousLinearMap.adjoint.norm_map _]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have h := hT (e.symm y)
    have heq : T (e.symm y) = (y : Euc n) := by
      change ((e (e.symm y) : S) : Euc n) = _
      rw [e.apply_symm_apply]
    rw [heq] at h
    change s * ‖e.symm y‖ ≤ ‖y‖ at h
    change ‖e.symm y‖ ≤ s⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    simpa [mul_comm] using h
  have hcomp : inv.comp T.adjoint = P := by
    change _ = S.orthogonalProjectionOnto
    rw [← S.adjoint_subtypeL]
    dsimp only [inv]
    rw [← ContinuousLinearMap.adjoint_comp]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    change T (e.symm x) = (x : Euc n)
    change ((e (e.symm x) : S) : Euc n) = _
    rw [e.apply_symm_apply]
  have hpoint (x : Euc n) : inv (T.adjoint x) = P x := DFunLike.congr_fun hcomp x
  have hsub : {x : Fin n → ℝ | T.adjoint (WithLp.toLp 2 x) ∈ closedBall z r} ⊆
      (fun x : Fin n → ℝ ↦ P (WithLp.toLp 2 x)) ⁻¹' closedBall (inv z) (r / s) := by
    intro x hx
    change dist (T.adjoint (WithLp.toLp 2 x)) z ≤ r at hx
    rw [Set.mem_preimage, mem_closedBall, ← hpoint]
    calc
      _ ≤ ‖inv‖ * dist (T.adjoint (WithLp.toLp 2 x)) z := inv.dist_le_opNorm _ _
      _ ≤ s⁻¹ * r := mul_le_mul hinv hx dist_nonneg (by positivity)
      _ = _ := by ring
  have hf : Measurable (fun x : Fin n → ℝ ↦ P (WithLp.toLp 2 x)) := by fun_prop
  have hmap : (gaussianVector n).map (fun x : Fin n → ℝ ↦ P (WithLp.toLp 2 x)) =
      stdGaussian S := by
    rw [show (fun x : Fin n → ℝ ↦ P (WithLp.toLp 2 x)) = P ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map P.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian]
    exact map_stdGaussian_projection S
  have hdim : Module.finrank ℝ S = m := e.toLinearEquiv.finrank_eq.symm.trans (by simp [Euc])
  calc
    _ ≤ (gaussianVector n).real
        ((fun x : Fin n → ℝ ↦ P (WithLp.toLp 2 x)) ⁻¹' closedBall (inv z) (r / s)) :=
      measureReal_mono hsub
    _ = (stdGaussian S).real (closedBall (inv z) (r / s)) := by
      rw [← hmap]
      simp only [Measure.real, Measure.map_apply hf measurableSet_closedBall]
    _ ≤ _ := by
      have h := stdGaussian_ball_probability (E := S) (by rwa [hdim]) (inv z) (by positivity : 0 < r / s)
      rwa [hdim] at h

-- Find a positive-probability event with bounded row norms and a lower singular value bound.
private lemma gaussianVector_short_small_ball {n : ℕ} {s : ℝ} (hs : 0 < s) :
    (gaussianVector n).real {x | length x ≤ 2 * s * Real.sqrt n} ≤ (5 * s) ^ n := by
  let t := 1 / (4 * s ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have he : -(t * (2 * s * Real.sqrt n) ^ 2) = -(n : ℝ) := by
    unfold t
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    field_simp
    ring
  have hscale : (Real.sqrt (1 + 2 * t))⁻¹ ≤ Real.sqrt 2 * s := by
    have h₁ : (2 * s ^ 2)⁻¹ ≤ 1 + 2 * t := by
      dsimp [t]
      rw [show 2 * (1 / (4 * s ^ 2)) = (2 * s ^ 2)⁻¹ by ring]
      linarith
    calc
      _ ≤ (Real.sqrt ((2 * s ^ 2)⁻¹))⁻¹ := by
        gcongr
      _ = _ := by rw [Real.sqrt_inv, inv_inv, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.sqrt_sq hs.le]
  calc
    _ ≤ ((Real.sqrt (1 + 2 * t))⁻¹) ^ n / Real.exp (-(t * (2 * s * Real.sqrt n) ^ 2)) := by
      convert gaussianVector_small_length (n := n) (2 * s * Real.sqrt n) t (by positivity) ht using 2
      ring
    _ ≤ (Real.sqrt 2 * s) ^ n / Real.exp (-(n : ℝ)) := by
      rw [he]
      gcongr
    _ ≤ _ := by
      rw [Real.exp_neg, show Real.exp (n : ℝ) = Real.exp 1 ^ n by
        rw [← Real.exp_nat_mul, mul_one], div_inv_eq_mul, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hs₂ : Real.sqrt 2 ≤ 3 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h1 : Real.sqrt 2 * Real.exp 1 ≤ 5 := by
        calc
          _ ≤ (3 / 2 : ℝ) * 3 := by gcongr; exact Real.exp_one_lt_three.le
          _ ≤ _ := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

private noncomputable def minSingularConstant : ℝ := 1 / 100000

private lemma minSingularConstant_pos : 0 < minSingularConstant := by
  norm_num [minSingularConstant]

private lemma gaussianMatrix_min_singular_bad {n k : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ n) :
    ∃ bad : Set (Fin n → Fin k → ℝ), MeasurableSet bad ∧
      (∀ A ∉ bad, ∀ v : Euc k, minSingularConstant * Real.sqrt n * ‖v‖ ≤ ‖asCLM A v‖) ∧
      (gaussianMatrix n k).real bad ≤ 1 / 4 := by
  let s := minSingularConstant
  have hs : 0 < s := minSingularConstant_pos
  have hn : 2 ≤ n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, hunit, hcover, hcard⟩ := exists_sphere_net (E := Euc k) (r := s / 8) (by positivity)
  obtain ⟨bad₀, hbad₀, hop, hprob₀⟩ := gaussianMatrix_opNorm_bad n k
  let a := 2 * s * Real.sqrt (n : ℝ)
  let event (v : Euc k) := {A : Fin n → Fin k → ℝ | ‖asCLM A v‖ ≤ a}
  let bad₁ := ⋃ v ∈ N, event v
  refine ⟨bad₀ ∪ bad₁, hbad₀.union
    (N.measurableSet_biUnion (fun v _ ↦ measurableSet_le (continuous_norm_asCLM_apply v).measurable
      measurable_const)), ?_, ?_⟩
  · intro A hA z
    have hA₀ : A ∉ bad₀ := fun h ↦ hA (Or.inl h)
    have hN (v : Euc k) (hv : v ∈ N) : a < ‖asCLM A v‖ :=
      lt_of_not_ge fun hc ↦ hA (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hv, hc⟩))
    have hunit' (v : Euc k) (hv : ‖v‖ = 1) : s * Real.sqrt n ≤ ‖asCLM A v‖ := by
      obtain ⟨w, hw, hd⟩ := hcover v hv
      have hup := (asCLM A).dist_le_opNorm v w
      have hup' : dist (asCLM A w) (asCLM A v) ≤ s * Real.sqrt n := by
        rw [dist_comm]
        refine hup.trans ((mul_le_mul (hop A hA₀) hd dist_nonneg (by positivity)).trans_eq ?_)
        ring
      have ht := dist_triangle (asCLM A w) (asCLM A v) 0
      simp only [dist_zero_right] at ht
      linarith [hN w hw]
    by_cases hz : z = 0
    · simp [hz]
    · have hNz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hscale : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hNz.ne']
      have hl := hunit' (‖z‖⁻¹ • z) hscale
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at hl
      exact (le_div_iff₀ hNz).mp hl
  · apply (measureReal_union_le _ _).trans
    have hp₀ : (gaussianMatrix n k).real bad₀ ≤ 1 / 8 := by
      refine (hprob₀.trans (gaussian_op_tail_bound (by omega : k ≤ n))).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0 < (1 / 8 : ℝ))]
      norm_num
      refine (show (8 : ℝ) ≤ Real.exp 4 by
        linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hp₁ : (gaussianMatrix n k).real bad₁ ≤ 1 / 8 := by
      have hp (v : Euc k) (hv : v ∈ N) :
          (gaussianMatrix n k).real (event v) ≤ (5 * s) ^ n := by
        have h := measureReal_mulVec_unit (n := n) v (hunit v hv)
          {x | length x ≤ a} (measurableSet_le continuous_length.measurable measurable_const)
        unfold event
        simp_rw [norm_asCLM_eq_length]
        change (gaussianMatrix n k).real {A | (Matrix.of A).mulVec (WithLp.ofLp v) ∈
          {x | length x ≤ a}} ≤ _
        rw [h]
        exact gaussianVector_short_small_ball hs
      have hC : (N.card : ℝ) ≤ (17 / s) ^ k := by
        refine (show (N.card : ℝ) ≤ (1 + 2 / (s / 8)) ^ k by simpa [Euc] using hcard).trans ?_
        apply pow_le_pow_left₀ (by positivity)
        dsimp [s]
        norm_num [minSingularConstant]
      calc
        _ ≤ ∑ v ∈ N, (gaussianMatrix n k).real (event v) := measureReal_biUnion_finset_le N _
        _ ≤ ∑ _v ∈ N, (5 * s) ^ n := Finset.sum_le_sum fun v hv ↦ hp v hv
        _ ≤ (17 / s) ^ k * (5 * s) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hC (by positivity)
        _ ≤ (425 * s) ^ k := by
          have hbase : 0 ≤ 5 * s := by positivity
          have hs1 : 5 * s ≤ 1 := by norm_num [s, minSingularConstant]
          have hpw : (5 * s) ^ n ≤ (5 * s) ^ (2 * k) := pow_le_pow_of_le_one hbase hs1 hkn
          apply (mul_le_mul_of_nonneg_left hpw (by positivity)).trans_eq
          rw [pow_mul, ← mul_pow]
          congr 1
          field_simp
          ring
        _ ≤ 1 / 8 := by
          have hbase : 425 * s ≤ 1 := by norm_num [s, minSingularConstant]
          calc
            _ ≤ (425 * s) ^ 1 := pow_le_pow_of_le_one (by positivity) hbase hk
            _ ≤ _ := by norm_num [s, minSingularConstant]
    linarith

private lemma gaussianMatrix_row_bound_bad {n k : ℕ} (hn : 0 < n) :
    ∃ bad : Set (Fin n → Fin k → ℝ), MeasurableSet bad ∧
      (∀ A ∉ bad, ∀ i, length (A i) ≤ 4 * Real.sqrt (k + Real.log (Real.exp 1 * n))) ∧
      (gaussianMatrix n k).real bad ≤ 1 / 8 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let B := (k : ℝ) + Real.log (Real.exp 1 * n)
  have hBeq : B = k + 1 + Real.log n := by
    unfold B
    rw [Real.log_mul (Real.exp_ne_zero _) hn'.ne', Real.log_exp]
    ring
  have hB : 0 ≤ B := by rw [hBeq]; linarith [Real.log_nonneg hn₁]
  let a := 4 * Real.sqrt B
  let event (i : Fin n) := {A : Fin n → Fin k → ℝ | a ≤ length (A i)}
  let bad := ⋃ i, event i
  have hrow (i : Fin n) : MeasurableSet (event i) :=
    measurableSet_le measurable_const (continuous_length.measurable.comp (measurable_pi_apply i))
  refine ⟨bad, MeasurableSet.iUnion hrow, ?_, ?_⟩
  · intro A hA i
    exact le_of_not_ge fun h ↦ hA (Set.mem_iUnion.mpr ⟨i, h⟩)
  · have hp (i : Fin n) : (gaussianMatrix n k).real (event i) ≤ (Real.sqrt 2) ^ k / Real.exp (4 * B) := by
      have he := (measurePreserving_eval (fun _ : Fin n ↦ gaussianVector k) i).map_eq
      have hmeas : MeasurableSet {x : Fin k → ℝ | a ≤ length x} :=
        measurableSet_le measurable_const continuous_length.measurable
      have h₁ : (gaussianMatrix n k).real (event i) =
          (gaussianVector k).real {x | a ≤ length x} := by
        rw [← he]
        have hm : Measurable (Function.eval i : (Fin n → Fin k → ℝ) → Fin k → ℝ) :=
          measurable_pi_apply i
        simp only [Measure.real, Measure.map_apply hm hmeas]
        rfl
      rw [h₁, show Real.exp (4 * B) = Real.exp (a ^ 2 / 4) by
        unfold a; rw [mul_pow, Real.sq_sqrt hB]; congr 1; ring]
      exact gaussianVector_large_length a (by positivity)
    calc
      _ ≤ ∑ i : Fin n, (gaussianMatrix n k).real (event i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, (Real.sqrt 2) ^ k / Real.exp (4 * B) := Finset.sum_le_sum fun i _ ↦ hp i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs : Real.sqrt 2 ≤ Real.exp (4 : ℝ) := by
          have h1 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith [Real.add_one_le_exp (4 : ℝ)]
        have ht : (Real.sqrt 2) ^ k ≤ Real.exp (4 * k) := by
          rw [mul_comm (4 : ℝ), Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
        have heq : Real.exp (4 * B) =
            Real.exp (4 * k) * Real.exp 4 * (n : ℝ) ^ 4 := by
          rw [hBeq, show (4 : ℝ) * (k + 1 + Real.log n) = (4 * k + 4) + 4 * Real.log n by ring,
            Real.exp_add, Real.exp_add]
          have hf : Real.exp (4 * Real.log n) = (n : ℝ) ^ 4 := by
            simpa only [Nat.cast_ofNat, Real.exp_log hn'] using
              (Real.exp_nat_mul (n := 4) (x := Real.log n))
          rw [hf]
        calc
          _ ≤ (n : ℝ) * (Real.exp (4 * k) / Real.exp (4 * B)) := by gcongr
          _ = 1 / (Real.exp 4 * n ^ 3) := by
            rw [heq]
            field_simp
          _ ≤ _ := by
            apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
            have he : (8 : ℝ) ≤ Real.exp 4 := by
              linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
            calc
              (8 : ℝ) ≤ Real.exp 4 * 1 := by simpa using he
              _ ≤ _ := by gcongr; exact one_le_pow₀ hn₁

-- Choose the size of the multiset averages and use the cover to bound the width from below.
private noncomputable def widthLog (n k : ℕ) : ℝ := Real.log (Real.exp 1 * n / k)

private lemma widthLog_ge_one {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : 1 ≤ widthLog n k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (k : ℝ) ≤ n := by exact_mod_cast hkn
  rw [widthLog, mul_div_assoc, Real.log_mul (Real.exp_ne_zero _) (div_pos (hk'.trans_le h) hk').ne',
    Real.log_exp]
  linarith [Real.log_nonneg ((one_le_div₀ hk').2 h)]

private lemma widthLog_add_log {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    widthLog n k + Real.log k = Real.log (Real.exp 1 * n) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  rw [widthLog, Real.log_div (by positivity : Real.exp 1 * (n : ℝ) ≠ 0) hk'.ne']
  ring

private lemma exp_widthLog {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    Real.exp (widthLog n k) = Real.exp 1 * n / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  exact Real.exp_log (by positivity)

private lemma symmetric_card_exp_bound {n k m : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hm : 0 < m) (hmlo : (k : ℝ) / (2 * widthLog n k) ≤ m)
    (hmhi : (m : ℝ) ≤ k / widthLog n k) :
    (Fintype.card (Sym (Fin n × Bool) m) : ℝ) ≤ Real.exp (6 * k) := by
  let L := widthLog n k
  have hL₁ : 1 ≤ L := widthLog_ge_one hk hkn
  have hL : 0 < L := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let M := n * 2 + m - 1
  have hcard : Fintype.card (Sym (Fin n × Bool) m) = M.choose m := by
    simp [Sym.card_sym_eq_choose, M]
  have hM : (M : ℝ) ≤ 2 * n + m := by
    exact_mod_cast (show M ≤ 2 * n + m by dsimp [M]; omega)
  have hr : 1 ≤ (n : ℝ) / k := (one_le_div₀ hk').2 (by exact_mod_cast hkn)
  have hLexp := exp_widthLog hk hkn
  have hratio : (M : ℝ) / m ≤ 5 * (n / k) * L := by
    have hkm : (k : ℝ) ≤ m * (2 * L) := (div_le_iff₀ (by positivity)).mp hmlo
    have hN : (n : ℝ) ≤ (n / k) * m * (2 * L) := by
      have h := mul_le_mul_of_nonneg_left hkm (show 0 ≤ (n : ℝ) / k by positivity)
      have heq : (n : ℝ) / k * k = n := div_mul_cancel₀ _ hk'.ne'
      rw [heq] at h
      nlinarith
    have hprod : (1 : ℝ) ≤ (n / k) * L := one_le_mul_of_one_le_of_one_le hr hL₁
    apply (div_le_iff₀ hm').2
    nlinarith [mul_le_mul_of_nonneg_right hprod hm'.le]
  have hbase : Real.exp 1 * (M : ℝ) / m ≤ Real.exp (6 * L) := by
    calc
      _ = Real.exp 1 * ((M : ℝ) / m) := by ring
      _ ≤ Real.exp 1 * (5 * (n / k) * L) := mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ = Real.exp L * (5 * L) := by
        change Real.exp L = Real.exp 1 * n / k at hLexp
        rw [hLexp]
        ring
      _ ≤ Real.exp L * Real.exp (5 * L) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (5 * L)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpow : ((m : ℝ) ^ m / (m.factorial : ℝ)) ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) hm'.le m
  rw [hcard]
  calc
    _ ≤ (M : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m M
    _ = ((M : ℝ) / m) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((M : ℝ) / m) ^ m * Real.exp m := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (Real.exp 1 * (M : ℝ) / m) ^ m := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
    _ ≤ Real.exp (6 * L) ^ m := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := (le_div_iff₀ hL).mp hmhi
      linarith

private lemma scaledHull_finite_cover {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Fin n → Fin k → ℝ)
    (hrows : ∀ i, length (A i) ≤ 4 * Real.sqrt (k + Real.log (Real.exp 1 * n)))
    {u : ℝ} (hu : 0 < u) :
    ∃ c : Finset (Euc k), (c.card : ℝ) ≤ Real.exp (6 * k) ∧
      scaledHull A u ⊆ ⋃ z ∈ c, closedBall z (32 * u * Real.sqrt (widthLog n k)) := by
  classical
  let L := widthLog n k
  have hL₁ : 1 ≤ L := widthLog_ge_one hk hkn
  have hL : 0 < L := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : L + Real.log k = Real.log (Real.exp 1 * n) := widthLog_add_log hk hkn
  have hlogk : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hk'
  have hnorm (i : Fin n × Bool) : ‖u • signedRow A i‖ = u * length (A i.1) := by
    rw [norm_smul, Real.norm_of_nonneg hu.le, signedRow]
    split <;> simp [norm_toLp_eq_length]
  by_cases hlarge : 2 * L ≤ k
  · let m := ⌊(k : ℝ) / L⌋₊
    have htwo : (2 : ℝ) ≤ k / L := (le_div_iff₀ hL).2 hlarge
    have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmlo : (k : ℝ) / (2 * L) ≤ m := by
      have h := Nat.lt_floor_add_one ((k : ℝ) / L)
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h' : (k : ℝ) / L ≤ 2 * m := by linarith
      apply (div_le_iff₀ (by positivity : 0 < 2 * L)).2
      nlinarith [(div_le_iff₀ hL).mp h']
    have hmhi : (m : ℝ) ≤ k / L := Nat.floor_le (by positivity)
    let f : Fin n × Bool → Euc k := fun i ↦ u • signedRow A i
    let R := 8 * u * Real.sqrt (k : ℝ)
    have hR : 0 ≤ R := by positivity
    have hf (i) : ‖f i‖ ≤ R := by
      change ‖u • signedRow A i‖ ≤ _
      rw [hnorm]
      have hr := hrows i.1
      rw [← hlog] at hr
      have harg : (k : ℝ) + (L + Real.log k) ≤ 4 * k := by linarith
      have hs : Real.sqrt ((k : ℝ) + (L + Real.log k)) ≤ 2 * Real.sqrt k := by
        refine (Real.sqrt_le_sqrt harg).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
        norm_num
      unfold R
      nlinarith [mul_le_mul_of_nonneg_left hr hu.le,
        mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * u by positivity)]
    let centers := (Finset.univ : Finset (Sym (Fin n × Bool) m)).image (multisetAverage f)
    refine ⟨centers, ?_, ?_⟩
    · have hcard : centers.card ≤ Fintype.card (Sym (Fin n × Bool) m) :=
        (Finset.card_image_le : centers.card ≤ (Finset.univ : Finset (Sym (Fin n × Bool) m)).card).trans_eq
          (Finset.card_univ)
      exact (show (centers.card : ℝ) ≤ Fintype.card (Sym (Fin n × Bool) m) by
        exact_mod_cast hcard).trans (symmetric_card_exp_bound hk hkn hm hmlo hmhi)
    · have hrad : 2 * R / Real.sqrt m ≤ 32 * u * Real.sqrt L := by
        have hmk : (k : ℝ) ≤ m * (2 * L) := (div_le_iff₀ (by positivity)).mp hmlo
        have hs : Real.sqrt k ≤ 2 * Real.sqrt L * Real.sqrt m := by
          have hr : (k : ℝ) ≤ 4 * L * m := by nlinarith
          refine (Real.sqrt_le_sqrt hr).trans_eq ?_
          rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * L), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
          norm_num
        unfold R
        apply (div_le_iff₀ (Real.sqrt_pos.mpr hm')).2
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * u by positivity)]
      intro z hz
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (convexHull_average_cover f hR hf hm hz)
      refine Set.mem_iUnion₂.mpr ⟨multisetAverage f b, Finset.mem_image.mpr ⟨b, by simp, rfl⟩, ?_⟩
      exact closedBall_subset_closedBall hrad hb
  · have harg : (k : ℝ) + (L + Real.log k) ≤ 5 * L := by linarith
    have hR (i : Fin n × Bool) : ‖u • signedRow A i‖ ≤ 32 * u * Real.sqrt L := by
      rw [hnorm]
      have hr := hrows i.1
      rw [← hlog] at hr
      have hs : Real.sqrt ((k : ℝ) + (L + Real.log k)) ≤ 8 * Real.sqrt L := by
        refine (Real.sqrt_le_sqrt (show (k : ℝ) + (L + Real.log k) ≤ 64 * L by linarith)).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (64 : ℝ))]
        norm_num
      nlinarith [mul_le_mul_of_nonneg_left hr hu.le,
        mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * u by positivity)]
    refine ⟨{0}, by simp, ?_⟩
    have hsub : scaledHull A u ⊆ closedBall 0 (32 * u * Real.sqrt L) :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mpr (hR i))
        (convex_closedBall _ _)
    simpa using hsub

private noncomputable def lowerConstant : ℝ := minSingularConstant / (2048 * Real.exp 6)

private lemma lowerConstant_pos : 0 < lowerConstant := by
  unfold lowerConstant
  have := minSingularConstant_pos
  positivity

private noncomputable def widthScale (n k : ℕ) := Real.sqrt ((k : ℝ) / widthLog n k)

private lemma zero_mem_scaledHull {n k : ℕ} (hn : 0 < n) (A : Fin n → Fin k → ℝ) (u : ℝ) :
    0 ∈ scaledHull A u := by
  let r : Euc k := u • WithLp.toLp 2 (A ⟨0, hn⟩)
  have hp : r ∈ scaledHull A u := by
    exact subset_convexHull ℝ _ ⟨(⟨0, hn⟩, true), by simp [signedRow, r]⟩
  have hm : -r ∈ scaledHull A u := by
    exact subset_convexHull ℝ _ ⟨(⟨0, hn⟩, false), by simp [signedRow, r, smul_neg]⟩
  rw [← midpoint_self_neg (R := ℝ) (x := r)]
  exact (convex_convexHull ℝ _).midpoint_mem hp hm

private lemma gaussianVector_length_sq_integrable (n : ℕ) :
    Integrable (fun x ↦ length x ^ 2) (gaussianVector n) := by
  simp_rw [length_sq]
  exact integrable_finsetSum _ fun i _ ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (gaussian_sq_integrable 1)

private lemma gaussianVector_length_sq_integral (n : ℕ) :
    (∫ x, length x ^ 2 ∂gaussianVector n) = n := by
  simp_rw [length_sq]
  rw [integral_finsetSum]
  · have hint (i : Fin n) : (∫ x : Fin n → ℝ, (x i) ^ 2 ∂gaussianVector n) = 1 := by
      let eval (x : Fin n → ℝ) := x i
      have h := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)
      change (∫ x, (eval x) ^ 2 ∂gaussianVector n) = 1
      rw [← integral_map h.aemeasurable (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2) _),
        h.map_eq, gaussian_sq_integral]
      rfl
    simp [hint]
  · intro i _
    exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (gaussian_sq_integrable 1)

private lemma gaussianVector_length_gt_two_sqrt {n : ℕ} (hn : 0 < n) :
    (gaussianVector n).real {x | 2 * Real.sqrt n < length x} ≤ 1 / 4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (∫ x, length x ^ 2 ∂gaussianVector n) / (4 * n) := by
      refine measureReal_event_le_integral (gaussianVector_length_sq_integrable n)
        (fun _ ↦ sq_nonneg _) (by positivity) ?_
      intro x hx
      change 2 * Real.sqrt n < length x at hx
      have hs : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ length x ^ 2 := by
        gcongr
      norm_num [mul_pow, Real.sq_sqrt hn'.le] at hs
      exact hs
    _ = _ := by rw [gaussianVector_length_sq_integral]; field_simp

private lemma integral_sectionSupport_fixed {n k : ℕ} (A : Fin n → Fin k → ℝ) :
    Integrable (fun x ↦ sectionSupport (Matrix.of A) x) (gaussianVector n) := by
  refine (integrable_const (Real.sqrt n)).mono'
    (measurable_sectionSupport.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sectionSupport_nonneg (Matrix.of A) x)]
  exact sectionSupport_le_sqrt (Matrix.of A) x

private lemma conditional_sectionSupport_lower {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (A : Fin n → Fin k → ℝ)
    (hsing : ∀ v : Euc k, minSingularConstant * Real.sqrt n * ‖v‖ ≤ ‖asCLM A v‖)
    (hrows : ∀ i, length (A i) ≤ 4 * Real.sqrt (k + Real.log (Real.exp 1 * n))) :
    2 * lowerConstant * widthScale n k ≤
      ∫ x, sectionSupport (Matrix.of A) x ∂gaussianVector n := by
  have hn := hk.trans_le hkn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let s := minSingularConstant * Real.sqrt (n : ℝ)
  have hs : 0 < s := mul_pos minSingularConstant_pos (Real.sqrt_pos.mpr hn')
  let L := widthLog n k
  have hL : 0 < L := zero_lt_one.trans_le (widthLog_ge_one hk hkn)
  let scale := widthScale n k
  have hscale : 0 < scale := Real.sqrt_pos.mpr (div_pos hk' hL)
  let u := s * scale / (256 * Real.exp 6)
  have hu : 0 < u := by unfold u; positivity
  let a := u / (2 * Real.sqrt (n : ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  let q := 32 * u * Real.sqrt L
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨centers, hcard, hcover⟩ := scaledHull_finite_cover hk hkn A hrows hu
  let Y (x : Fin n → ℝ) := (asCLM A).adjoint (WithLp.toLp 2 x)
  have hY : Measurable Y := by unfold Y; fun_prop
  let B := Y ⁻¹' scaledHull A u
  let T := {x : Fin n → ℝ | 2 * Real.sqrt n < length x}
  have hB : MeasurableSet B := hY ((Set.finite_range _).isClosed_convexHull ℝ).measurableSet
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_length.measurable
  have he : 2 * (q / s) / Real.sqrt (k : ℝ) = 1 / (4 * Real.exp 6) := by
    unfold q u scale widthScale
    rw [Real.sqrt_div hk'.le]
    change 2 * (32 * (s * (Real.sqrt ↑k / Real.sqrt L) / (256 * Real.exp 6)) *
      Real.sqrt L / s) / Real.sqrt (k : ℝ) = _
    field_simp [hs.ne', (Real.sqrt_pos.mpr hk').ne', (Real.sqrt_pos.mpr hL).ne',
      (Real.exp_pos (6 : ℝ)).ne']
    ring
  have hb : (gaussianVector n).real B ≤ 1 / 4 := by
    have hsub : B ⊆ ⋃ y ∈ centers, {x | Y x ∈ closedBall y q} := by
      intro x hx
      obtain ⟨y, hy, hm⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hm⟩
    calc
      _ ≤ ∑ y ∈ centers, (gaussianVector n).real {x | Y x ∈ closedBall y q} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le centers _)
      _ ≤ ∑ _y ∈ centers, (1 / (4 * Real.exp 6)) ^ k := by
        apply Finset.sum_le_sum
        intro y _
        have hc := gaussian_adjoint_ball (asCLM A) hk hs hsing y hq
        rwa [he] at hc
      _ ≤ Real.exp (6 * k) * (1 / (4 * Real.exp 6)) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / 4) ^ k := by
        rw [mul_comm (6 : ℝ), Real.exp_nat_mul, ← mul_pow]
        congr 1
        field_simp
      _ ≤ _ := by
        have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num) hk
        simpa only [pow_one] using hp
  let G := (B ∪ T)ᶜ
  have hG : MeasurableSet G := (hB.union hT).compl
  have hprob : 1 / 2 ≤ (gaussianVector n).real G := by
    change 1 / 2 ≤ (gaussianVector n).real (B ∪ T)ᶜ
    rw [measureReal_compl (hB.union hT), probReal_univ]
    linarith [(measureReal_union_le B T).trans
      (add_le_add hb (gaussianVector_length_gt_two_sqrt hn))]
  have hpoint (x : Fin n → ℝ) (hx : x ∈ G) : a ≤ sectionSupport (Matrix.of A) x := by
    have hxB : Y x ∉ scaledHull A u := fun h ↦ hx (Or.inl h)
    have hxT : length x ≤ 2 * Real.sqrt n := le_of_not_gt fun h ↦ hx (Or.inr h)
    have hlength : 0 < length x := by
      refine (length_nonneg x).lt_of_ne' fun hzero ↦ ?_
      have hx0 : (WithLp.toLp 2 x : Euc n) = 0 := by
        apply norm_eq_zero.mp
        exact (norm_toLp_eq_length x).trans hzero
      exact hxB (by simpa [Y, hx0] using zero_mem_scaledHull hn A u)
    exact (div_le_div_of_nonneg_left hu.le hlength hxT).trans
      (sectionSupport_lower_outside_hull hn A x hu hlength hxB)
  have hh : a / 2 = 2 * lowerConstant * scale := by
    unfold a u s lowerConstant
    field_simp [(Real.sqrt_pos.mpr hn').ne', (Real.exp_pos (6 : ℝ)).ne']
    ring
  rw [← hh]
  calc
    _ ≤ ((gaussianVector n).real G) * a := by linarith [mul_le_mul_of_nonneg_right hprob ha]
    _ = ∫ x, G.indicator (fun _ ↦ a) x ∂gaussianVector n := by
      rw [integral_indicator_const a hG, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hG) (integral_sectionSupport_fixed A)
      intro x
      by_cases hx : x ∈ G
      · simpa only [Set.indicator_of_mem hx] using hpoint x hx
      · simpa only [Set.indicator_of_notMem hx] using sectionSupport_nonneg (Matrix.of A) x

private lemma expectedWidth_lower_balanced {n k : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ n) :
    lowerConstant * widthScale n k ≤ expectedWidth n k := by
  have hkn' : k ≤ n := by omega
  have hn := hk.trans_le hkn'
  obtain ⟨bad₀, hb₀, hs, hp₀⟩ := gaussianMatrix_min_singular_bad hk hkn
  obtain ⟨bad₁, hb₁, hr, hp₁⟩ := gaussianMatrix_row_bound_bad hn
  let G := (bad₀ ∪ bad₁)ᶜ
  have hG : MeasurableSet G := (hb₀.union hb₁).compl
  have hprob : 1 / 2 ≤ (gaussianMatrix n k).real G := by
    change 1 / 2 ≤ (gaussianMatrix n k).real (bad₀ ∪ bad₁)ᶜ
    rw [measureReal_compl (hb₀.union hb₁), probReal_univ]
    linarith [(measureReal_union_le bad₀ bad₁).trans (add_le_add hp₀ hp₁)]
  let t := 2 * lowerConstant * widthScale n k
  have ht : 0 ≤ t := by unfold t; have := lowerConstant_pos; unfold widthScale; positivity
  calc
    _ ≤ (gaussianMatrix n k).real G * t := by unfold t; nlinarith [mul_le_mul_of_nonneg_right hprob ht]
    _ = ∫ A, G.indicator (fun _ ↦ t) A ∂gaussianMatrix n k := by
      rw [integral_indicator_const t hG, smul_eq_mul]
    _ ≤ _ := by
      unfold expectedWidth
      apply integral_mono ((integrable_const _).indicator hG)
        (integrable_sectionSupport ((gaussianMatrix n k).prod (gaussianVector n))).integral_prod_left
      intro A
      by_cases hA : A ∈ G
      · rw [Set.indicator_of_mem hA]
        exact conditional_sectionSupport_lower hk hkn' A (hs A fun h ↦ hA (Or.inl h))
          (hr A fun h ↦ hA (Or.inr h))
      · rw [Set.indicator_of_notMem hA]
        exact integral_nonneg fun _ ↦ sectionSupport_nonneg _ _

-- Couple different dimensions by omitting columns and handle the one-dimensional endpoint.
private def omitLast {n k : ℕ} (A : Fin n → Fin (k + 1) → ℝ) : Fin n → Fin k → ℝ :=
  fun i j ↦ A i j.castSucc

private lemma measurePreserving_omitLast (n k : ℕ) :
    MeasurePreserving (omitLast (n := n) (k := k)) (gaussianMatrix n (k + 1)) (gaussianMatrix n k) := by
  have hrow : MeasurePreserving (fun x : Fin (k + 1) → ℝ ↦ fun j : Fin k ↦ x j.castSucc)
      (gaussianVector (k + 1)) (gaussianVector k) := by
    convert measurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ ↦ gaussianReal 0 1) (Fin.last k)) using 1
    ext x j
    simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
  exact measurePreserving_pi (fun _ ↦ gaussianVector (k + 1)) (fun _ ↦ gaussianVector k) (fun _ ↦ hrow)

private lemma sectionSupport_omitLast_le {n k : ℕ} (A : Fin n → Fin (k + 1) → ℝ) (x : Fin n → ℝ) :
    sectionSupport (Matrix.of (omitLast A)) x ≤ sectionSupport (Matrix.of A) x := by
  unfold sectionSupport
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have heq : (Matrix.of A).mulVec (Fin.snoc v (0 : ℝ)) = (Matrix.of (omitLast A)).mulVec v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, omitLast]
  exact le_csSup (valueSet_bddAbove _ _) ⟨Fin.snoc v 0, by rw [heq]; exact ⟨hv, rfl⟩⟩

private lemma expectedWidth_mono (n : ℕ) : Monotone (expectedWidth n) := by
  apply monotone_nat_of_le_succ
  intro k
  let F (A : Fin n → Fin k → ℝ) :=
    ∫ x, sectionSupport (Matrix.of A) x ∂gaussianVector n
  let G (A : Fin n → Fin (k + 1) → ℝ) :=
    ∫ x, sectionSupport (Matrix.of A) x ∂gaussianVector n
  have hF : Integrable F (gaussianMatrix n k) :=
    (integrable_sectionSupport ((gaussianMatrix n k).prod (gaussianVector n))).integral_prod_left
  have hG : Integrable G (gaussianMatrix n (k + 1)) :=
    (integrable_sectionSupport ((gaussianMatrix n (k + 1)).prod (gaussianVector n))).integral_prod_left
  have hp := measurePreserving_omitLast n k
  change (∫ A, F A ∂gaussianMatrix n k) ≤ ∫ A, G A ∂gaussianMatrix n (k + 1)
  calc
    _ = ∫ A, F (omitLast A) ∂gaussianMatrix n (k + 1) := by
      rw [← hp.map_eq]
      exact integral_map hp.aemeasurable (hp.map_eq ▸ hF.aestronglyMeasurable)
    _ ≤ _ := by
      apply integral_mono (hp.integrable_comp_of_integrable hF) hG
      exact fun A ↦ integral_mono (integral_sectionSupport_fixed (omitLast A))
        (integral_sectionSupport_fixed A) (sectionSupport_omitLast_le A)

private lemma sectionSupport_one_ae (A : Fin 1 → Fin 1 → ℝ) (hA : A 0 0 ≠ 0) :
    ∀ᵐ x ∂gaussianVector 1, sectionSupport (Matrix.of A) x = 1 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hx : ∀ᵐ x : Fin 1 → ℝ ∂gaussianVector 1, x 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ ↦ gaussianReal 0 1) 0 0
  filter_upwards [hx] with x hx₀
  apply le_antisymm
  · simpa using sectionSupport_le_sqrt (Matrix.of A) x
  · apply le_csSup (valueSet_bddAbove (Matrix.of A) x)
    let ε : ℝ := if 0 ≤ x 0 then 1 else -1
    let v : Fin 1 → ℝ := fun _ ↦ ε / A 0 0
    have hv (i : Fin 1) : (Matrix.of A).mulVec v i = ε := by
      have hi : i = 0 := Subsingleton.elim _ _
      simp [Matrix.mulVec, dotProduct, hi, v, mul_div_cancel₀, hA]
    refine ⟨v, fun i ↦ ?_, ?_⟩
    · rw [hv]
      dsimp only [ε]
      split <;> norm_num
    · simp only [value, hv, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      rw [eq_div_iff (abs_ne_zero.mpr hx₀), one_mul]
      by_cases h : 0 ≤ x 0
      · simp [ε, h, abs_of_nonneg h]
      · simp [ε, h, abs_of_neg (lt_of_not_ge h)]

private lemma expectedWidth_one : expectedWidth 1 1 = 1 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hx : ∀ᵐ x : Fin 1 → ℝ ∂gaussianVector 1, x 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ ↦ gaussianReal 0 1) 0 0
  have hrow := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianVector 1) 0
  have hA : ∀ᵐ A : Fin 1 → Fin 1 → ℝ ∂gaussianMatrix 1 1, A 0 0 ≠ 0 :=
    hrow.quasiMeasurePreserving.ae hx
  unfold expectedWidth
  calc
    _ = ∫ _A : Fin 1 → Fin 1 → ℝ, (1 : ℝ) ∂gaussianMatrix 1 1 := by
      apply integral_congr_ae
      filter_upwards [hA] with A hA'
      exact (integral_congr_ae (sectionSupport_one_ae A hA')).trans (by simp)
    _ = _ := by simp

private lemma widthScale_le_four_half {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n) :
    widthScale n k ≤ 4 * widthScale n (n / 2) := by
  let l := n / 2
  have hl : 0 < l := by omega
  have hln : l ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : (n : ℝ) ≤ 3 * l := by exact_mod_cast (show n ≤ 3 * l by omega)
  have h₂ : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hL₁ : 1 ≤ widthLog n k := widthLog_ge_one hk hkn
  have hL₂ : 0 < widthLog n l := zero_lt_one.trans_le (widthLog_ge_one hl hln)
  have hlog : widthLog n l ≤ 4 := by
    have hdiv : (n : ℝ) / l ≤ 3 := (div_le_iff₀ hl').2 (by linarith)
    rw [widthLog, mul_div_assoc, Real.log_mul (Real.exp_ne_zero _) (div_pos hn' hl').ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (div_pos hn' hl')]
  have hfrac : k / widthLog n k ≤ 16 * (l / widthLog n l) := by
    calc
      _ ≤ (k : ℝ) := (div_le_self hk'.le hL₁)
      _ ≤ 3 * l := h₂.trans h₁
      _ ≤ 16 * (l / widthLog n l) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hL₂).2 (by nlinarith [mul_le_mul_of_nonneg_right hlog hl'.le])
  unfold widthScale
  refine (Real.sqrt_le_sqrt hfrac).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (16 : ℝ))]
  norm_num [l]

private lemma expectedWidth_lower_full :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k ≤ n →
      c * Real.sqrt ((k : ℝ) / Real.log (Real.exp 1 * n / k)) ≤ expectedWidth n k := by
  refine ⟨lowerConstant / 4, by have := lowerConstant_pos; positivity, ?_⟩
  intro n k hk hkn
  change lowerConstant / 4 * widthScale n k ≤ _
  have hC := lowerConstant_pos
  by_cases hn : 2 ≤ n
  · by_cases h : 2 * k ≤ n
    · exact (mul_le_mul_of_nonneg_right (by linarith : lowerConstant / 4 ≤ lowerConstant)
        (Real.sqrt_nonneg _)).trans (expectedWidth_lower_balanced hk h)
    · have hl : 0 < n / 2 := by omega
      have hlk : n / 2 ≤ k := by omega
      have hln : 2 * (n / 2) ≤ n := by omega
      calc
        _ ≤ lowerConstant * widthScale n (n / 2) := by
          linarith [mul_le_mul_of_nonneg_left (widthScale_le_four_half hn hk hkn)
            (show 0 ≤ lowerConstant / 4 by positivity)]
        _ ≤ expectedWidth n (n / 2) := expectedWidth_lower_balanced hl hln
        _ ≤ _ := expectedWidth_mono n hlk
  · have he : n = 1 := by omega
    have hk₁ : k = 1 := by omega
    rw [he, hk₁, expectedWidth_one]
    norm_num [widthScale, widthLog, lowerConstant, minSingularConstant]
    have h₁ := Real.one_le_exp (by norm_num : 0 ≤ (6 : ℝ))
    apply (div_le_iff₀ (show 0 < (4 : ℝ) by norm_num)).2
    apply (div_le_iff₀ (by positivity : 0 < 2048 * Real.exp 6)).2
    linarith

end OMA.X_mo_490776

theorem OMA.solution : type_of% @OMA.S_mo_490776.main := by
  obtain ⟨c, hc, hl⟩ := OMA.X_mo_490776.expectedWidth_lower_full
  obtain ⟨C, hC, hu⟩ := OMA.X_mo_490776.expectedWidth_upper_full
  exact ⟨c, C, hc, hC, fun n k hk hkn ↦ ⟨hl n k hk hkn, hu n k hk hkn⟩⟩
