import OMAStatements.S_mo_495492

-- Problem: mo-495492 (statement written in this run, statements/mo-495492.lean)
-- Credit: @julianibarz

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
open OMA.S_mo_495492

namespace CovarianceBound

private abbrev Entries (m k : ℕ) := (Fin (m + 1 + k) × Fin (m + 1)) → ℝ

private noncomputable def scales (m k : ℕ) (t : ℝ) :
    Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ :=
  diagonal fun i => if i.val < m + 1 then 1 else t

private def topBlock {m k : ℕ} (z : Entries m k) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => z (Fin.castAdd k i, j)

private noncomputable def dataMatrix {m k : ℕ} (t : ℝ) (z : Entries m k) :
    Matrix (Fin (m + 1 + k)) (Fin (m + 1)) ℝ :=
  scales m k t * Matrix.of (fun i j => z (i, j))

private noncomputable def testVector {m k : ℕ} (z : Entries m k) : Fin (m + 1) → ℝ :=
  (topBlock z)⁻¹.mulVec (Pi.single 0 1)

private noncomputable def sampleLower {m k : ℕ} (t : ℝ) (z : Entries m k) : ℝ :=
  let X := dataMatrix t z
  let G := X.transpose * X
  let A := X.transpose * scales m k t * X
  (((G⁻¹ * A).mulVec (testVector z)) 0) ^ 2 / normSq (X.mulVec (testVector z))

private lemma scales_pos (m k : ℕ) {t : ℝ} (ht : 0 < t) : (scales m k t).PosDef := by
  rw [scales, Matrix.posDef_diagonal_iff]
  intro i
  split <;> positivity

private lemma continuous_scales (m k : ℕ) : Continuous (scales m k) := by
  unfold scales
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  split <;> fun_prop

private lemma continuous_block (m k : ℕ) : Continuous (topBlock (m := m) (k := k)) := by
  apply continuous_matrix
  intro i j
  exact continuous_apply _

private lemma measurable_inv_entry {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {n : ℕ} {F : α → Matrix (Fin n) (Fin n) ℝ} (hF : Continuous F)
    (i j : Fin n) : Measurable (fun x => (F x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hF.matrix_det.measurable.inv).mul ((hF.matrix_adjugate.matrix_elem i j).measurable)

private lemma measurable_sampleLower (m k : ℕ) (t : ℝ) :
    Measurable (sampleLower (m := m) (k := k) t) := by
  let X := dataMatrix (m := m) (k := k) t
  let G := fun z => (X z).transpose * X z
  let A := fun z => (X z).transpose * scales m k t * X z
  have hX : Continuous X := by
    unfold X dataMatrix
    apply Continuous.matrix_mul continuous_const
    exact continuous_matrix (fun _ _ => continuous_apply _)
  have hA : Continuous A := (hX.matrix_transpose.matrix_mul continuous_const).matrix_mul hX
  have hV (i : Fin (m + 1)) : Measurable (fun z : Entries m k => testVector z i) := by
    simp only [testVector, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_inv_entry (continuous_block m k) i j).mul measurable_const
  have hG := measurable_inv_entry (F := G) (hX.matrix_transpose.matrix_mul hX)
  change Measurable (fun z =>
    ((((G z)⁻¹ * A z).mulVec (testVector z)) 0) ^ 2 / normSq ((X z).mulVec (testVector z)))
  simp only [normSq, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  apply Measurable.div
  · apply Measurable.pow_const
    exact Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => (hG 0 j).mul (hA.matrix_elem j i).measurable).mul (hV i)
  · exact Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => (hX.matrix_elem i j).measurable.mul (hV j)).pow_const 2

private lemma sampleLower_le {m k : ℕ} (t : ℝ) (z : Entries m k) :
    ENNReal.ofReal (sampleLower t z) ≤ statistic (scales m k t) z := by
  unfold sampleLower dataMatrix statistic
  dsimp only
  apply le_iSup_of_le (testVector z)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (Finset.single_le_sum (f := fun _ => _ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (m + 1)))) ?_
  apply le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)

private lemma dataMatrix_cast {m k : ℕ} (z : Entries m k) (i j : Fin (m + 1)) :
    dataMatrix 0 z (Fin.castAdd k i) j = topBlock z i j := by
  have h : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  simp [dataMatrix, scales, Matrix.diagonal_mul, h, topBlock]

private lemma dataMatrix_tail {m k : ℕ} (z : Entries m k) (i : Fin k) (j : Fin (m + 1)) :
    dataMatrix 0 z (Fin.natAdd (m + 1) i) j = 0 := by
  have h : ¬ m + 1 + (i : ℕ) ≤ m := by omega
  simp [dataMatrix, scales, Matrix.diagonal_mul, h]

private lemma gram_zero {m k : ℕ} (z : Entries m k) :
    (dataMatrix 0 z).transpose * dataMatrix 0 z = (topBlock z).transpose * topBlock z := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_add, dataMatrix_cast, dataMatrix_tail]

private lemma weighted_zero {m k : ℕ} (z : Entries m k) :
    (dataMatrix 0 z).transpose * scales m k 0 * dataMatrix 0 z =
      (dataMatrix 0 z).transpose * dataMatrix 0 z := by
  rw [Matrix.mul_assoc]
  congr 1
  ext i j
  simp only [scales, Matrix.diagonal_mul, dataMatrix]
  by_cases hi : i.val < m + 1 <;> simp [hi]

private lemma denominator_zero {m k : ℕ} (z : Entries m k) (hz : (topBlock z).det ≠ 0) :
    normSq ((dataMatrix 0 z).mulVec (testVector z)) = 1 := by
  have hmul : (topBlock z).mulVec (testVector z) = Pi.single 0 1 := by
    rw [testVector, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz),
      Matrix.one_mulVec]
  have hcast (i : Fin (m + 1)) :
      (dataMatrix 0 z).mulVec (testVector z) (Fin.castAdd k i) = (Pi.single (M := fun _ : Fin (m + 1) => ℝ) 0 1) i := by
    rw [← hmul]
    simp [Matrix.mulVec, dotProduct, dataMatrix_cast]
  have htail (i : Fin k) :
      (dataMatrix 0 z).mulVec (testVector z) (Fin.natAdd (m + 1) i) = 0 := by
    simp [Matrix.mulVec, dotProduct, dataMatrix_tail]
  unfold normSq
  rw [Fin.sum_univ_add]
  simp [hcast, htail, Pi.single_apply]

private lemma gram_det_ne {m k : ℕ} (z : Entries m k) (hz : (topBlock z).det ≠ 0) :
    ((dataMatrix 0 z).transpose * dataMatrix 0 z).det ≠ 0 := by
  simpa only [gram_zero, Matrix.det_mul, Matrix.det_transpose] using mul_ne_zero hz hz

private lemma continuous_sampleLowerAtZero {m k : ℕ} (z : Entries m k)
    (hz : (topBlock z).det ≠ 0) : ContinuousAt (fun t => sampleLower t z) 0 := by
  let X := fun t => dataMatrix t z
  let G := fun t => (X t).transpose * X t
  let A := fun t => (X t).transpose * scales m k t * X t
  have hX : Continuous X := (continuous_scales m k).matrix_mul continuous_const
  have hG : Continuous G := hX.matrix_transpose.matrix_mul hX
  have hA : Continuous A := (hX.matrix_transpose.matrix_mul (continuous_scales m k)).matrix_mul hX
  have hInv : ContinuousAt (fun t => (G t)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (G 0) ?_).comp hG.continuousAt
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (gram_det_ne z hz)
  let P := fun t => (G t)⁻¹ * A t
  have hP : ContinuousAt P 0 :=
    hInv.mul (show ContinuousAt A 0 from hA.continuousAt)
  let numerator := fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
    (M.mulVec (testVector z) 0) ^ 2
  have hn : Continuous numerator :=
    ((continuous_apply 0).comp (continuous_id.matrix_mulVec continuous_const)).pow 2
  have hnP : ContinuousAt (numerator ∘ P) 0 :=
    (show ContinuousAt numerator (P 0) from hn.continuousAt).comp hP
  let denominator := fun t => normSq ((X t).mulVec (testVector z))
  have hd : Continuous denominator := by
    have hv := hX.matrix_mulVec (B := fun _ => testVector z) continuous_const
    unfold denominator normSq
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).pow 2
  have hd₀ : denominator 0 ≠ 0 := by
    change normSq ((dataMatrix 0 z).mulVec (testVector z)) ≠ 0
    rw [denominator_zero z hz]
    exact one_ne_zero
  change ContinuousAt (fun t => (numerator ∘ P) t / denominator t) 0
  exact hnP.div (show ContinuousAt denominator 0 from hd.continuousAt) hd₀

private lemma sampleLower_zero {m k : ℕ} (z : Entries m k) (hz : (topBlock z).det ≠ 0) :
    sampleLower 0 z = ((topBlock z).adjugate 0 0 / (topBlock z).det) ^ 2 := by
  unfold sampleLower
  dsimp only
  rw [weighted_zero, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gram_det_ne z hz)),
    Matrix.one_mulVec, denominator_zero z hz, div_one, testVector, Matrix.inv_def,
    Ring.inverse_eq_inv]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, div_eq_mul_inv, mul_comm]

private noncomputable abbrev gaussians (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

private def fill {ι : Type*} [DecidableEq ι] (p : ι)
    (r : {i // i ≠ p} → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if h : i = p then t else r ⟨i, h⟩

private lemma gaussian_fibers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂gaussians ι) =
      ∫⁻ r, (∫⁻ t, f (fill p r t) ∂gaussianReal 0 1) ∂gaussians {i // i ≠ p} := by
  let q : ι → Prop := fun i => i ≠ p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) q
  let j₀ : {i // ¬ q i} := ⟨p, by simp [q]⟩
  have he : MeasurePreserving e
      (gaussians ι) ((gaussians {i // q i}).prod (gaussians {i // ¬ q i})) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) q
  rw [← (he.symm e).lintegral_comp hf]
  rw [lintegral_prod (fun x => f (e.symm x)) (hf.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro r
  have hr : Measurable (fun t => f (fill p r t)) := by
    apply hf.comp
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i = p
    · simpa only [fill, dif_pos hi] using (measurable_id' : Measurable (fun t : ℝ => t))
    · simpa only [fill, dif_neg hi] using
        (measurable_const : Measurable (fun _ : ℝ => r ⟨i, hi⟩))
  rw [← (measurePreserving_eval (fun _ : {i // ¬ q i} => gaussianReal 0 1) j₀).lintegral_comp hr]
  apply lintegral_congr
  intro s
  congr 1
  funext i
  change ((Equiv.piEquivPiSubtypeProd q (fun _ => ℝ)).symm (r, s)) i = fill p r (s j₀) i
  by_cases hi : i = p
  · subst i
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, q, fill, j₀]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, q, fill, hi]

private lemma gaussians_open (ι : Type*) [Fintype ι] :
    (gaussians ι).IsOpenPosMeasure := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    ⟨fun U hU hne hzero =>
      hU.measure_ne_zero (volume : Measure ℝ) hne
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)⟩
  unfold gaussians
  infer_instance

private lemma scalarPole (a : ℝ) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((t - a)⁻¹ ^ 2) ∂gaussianReal 0 1) = ⊤ := by
  let f : ℝ → ℝ := fun x => x⁻¹ ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hf₀ (x : ℝ) : 0 ≤ f x := sq_nonneg _
  have hpole : (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x)) = ⊤ := by
    by_contra h
    have hi : IntegrableOn f (Ioo (0 : ℝ) 1) :=
      ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀)).2
        (lt_top_iff_ne_top.mpr h)⟩
    have hr : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 1) := by
      apply hi.congr_fun _ measurableSet_Ioo
      intro x hx
      change f x = x ^ (-(2 : ℝ))
      rw [Real.rpow_neg hx.1.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      simp [f, inv_pow]
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hr
    norm_num at this
  let p : ℝ → ℝ := fun x => gaussianPDFReal 0 1 (x + a)
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  obtain ⟨u, hu, hmin⟩ :=
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_isMinOn
      (nonempty_Icc.mpr zero_le_one) hp.continuousOn
  have hc : 0 < ENNReal.ofReal (p u) := ENNReal.ofReal_pos.mpr
    (gaussianPDFReal_pos _ _ _ one_ne_zero)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  let g : ℝ → ℝ≥0∞ := fun t => gaussianPDF 0 1 t * ENNReal.ofReal ((t - a)⁻¹ ^ 2)
  change (∫⁻ t, g t) = ⊤
  have hg : Measurable g := (measurable_gaussianPDF _ _).mul (by fun_prop)
  rw [← (measurePreserving_add_right (volume : Measure ℝ) a).lintegral_comp hg]
  apply top_unique
  calc
    ⊤ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (p u) * ENNReal.ofReal (f x) := by
      rw [lintegral_const_mul _ (by exact ENNReal.measurable_ofReal.comp hf), hpole,
        ENNReal.mul_top hc.ne']
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, g (x + a) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      have hpx : p u ≤ p x := hmin hx'
      simpa [g, p, gaussianPDF, f] using
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpx) (ENNReal.ofReal (f x)))
    _ ≤ ∫⁻ x, g (x + a) := lintegral_mono' Measure.restrict_le_self le_rfl

private noncomputable def poleLower {m k : ℕ} (z : Entries m k) : ℝ≥0∞ :=
  ENNReal.ofReal (((topBlock z).adjugate 0 0 / (topBlock z).det) ^ 2)

private lemma measurable_poleLower (m k : ℕ) :
    Measurable (poleLower (m := m) (k := k)) := by
  have h := continuous_block m k
  exact ENNReal.measurable_ofReal.comp
    ((((h.matrix_adjugate.matrix_elem 0 0).measurable).div h.matrix_det.measurable).pow_const 2)

private def pivot (m k : ℕ) : Fin (m + 1 + k) × Fin (m + 1) := (Fin.castAdd k 0, 0)

private lemma cofactor_fixed {m k : ℕ}
    (r : {i // i ≠ pivot m k} → ℝ) (s t : ℝ) (j : Fin (m + 1)) :
    (topBlock (fill (pivot m k) r s)).adjugate j 0 =
      (topBlock (fill (pivot m k) r t)).adjugate j 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext i l
  by_cases hi : i = 0
  · subst i
    simp
  · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
    have hne : (Fin.castAdd k i, l) ≠ pivot m k := by
      simp [pivot, hi]
    simp [topBlock, fill, hne]

private lemma det_affine {m k : ℕ} (r : {i // i ≠ pivot m k} → ℝ) (t : ℝ) :
    (topBlock (fill (pivot m k) r t)).det =
      t * (topBlock (fill (pivot m k) r 0)).adjugate 0 0 +
      (topBlock (fill (pivot m k) r 0)).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ 0,
    Matrix.det_eq_sum_mul_adjugate_row (topBlock (fill (pivot m k) r 0)) 0]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [cofactor_fixed r t 0]
  have hdiag (s : ℝ) : topBlock (fill (pivot m k) r s) 0 0 = s := by
    simp [topBlock, fill, pivot]
  have hoff (j : Fin m) : topBlock (fill (pivot m k) r t) 0 j.succ =
      topBlock (fill (pivot m k) r 0) 0 j.succ := by
    have hne : (Fin.castAdd k (0 : Fin (m + 1)), j.succ) ≠ pivot m k := by
      simp [pivot]
    simp [topBlock, fill, hne]
  simp only [hdiag, zero_mul, zero_add, hoff]

private lemma pole_integral_top (m k : ℕ) :
    (∫⁻ z, poleLower (m := m) (k := k) z ∂standardEntries (m + 1 + k) (m + 1)) = ⊤ := by
  let p := pivot m k
  let c : ({i // i ≠ p} → ℝ) → ℝ := fun r => (topBlock (fill p r 0)).adjugate 0 0
  let U : Set ({i // i ≠ p} → ℝ) := {r | c r ≠ 0}
  have hc : Continuous c := by
    have hfill : Continuous (fun r : {i // i ≠ p} → ℝ => fill p r 0) := by
      apply continuous_pi
      intro i
      by_cases hi : i = p
      · simpa [fill, hi] using (continuous_const : Continuous (fun _ : {i // i ≠ p} → ℝ => (0 : ℝ)))
      · simpa [fill, hi] using (continuous_apply (⟨i, hi⟩ : {i // i ≠ p}) :
          Continuous (fun r : {i // i ≠ p} → ℝ => r ⟨i, hi⟩))
    exact ((continuous_block m k).comp hfill).matrix_adjugate.matrix_elem 0 0
  have hU : IsOpen U := isOpen_compl_singleton.preimage hc
  have hUne : U.Nonempty := by
    let z : Entries m k := fun i => if i.1.val = i.2.val then 1 else 0
    let r : {i // i ≠ p} → ℝ := fun i => z i
    have hz : topBlock z = 1 := by
      ext i j
      simp [topBlock, z, Matrix.one_apply, Fin.ext_iff]
    have hfill : fill p r (z p) = z := by
      funext i
      by_cases hi : i = p
      · subst i; simp [fill]
      · simp [fill, hi, r]
    refine ⟨r, ?_⟩
    change (topBlock (fill p r 0)).adjugate 0 0 ≠ 0
    rw [cofactor_fixed r 0 (z p), hfill, hz, Matrix.adjugate_one]
    simp
  change (∫⁻ z, poleLower (m := m) (k := k) z ∂gaussians _) = ⊤
  rw [gaussian_fibers p _ (measurable_poleLower m k)]
  let _ := gaussians_open {i // i ≠ p}
  let g : ({i // i ≠ p} → ℝ) → ℝ≥0∞ := fun r =>
    ∫⁻ t, poleLower (m := m) (k := k) (fill p r t) ∂gaussianReal 0 1
  change (∫⁻ r, g r ∂gaussians _) = ⊤
  have hg (r) (hr : r ∈ U) : g r = ⊤ := by
    let b := (topBlock (fill p r 0)).det
    have hcr : c r ≠ 0 := hr
    unfold g
    convert scalarPole (-(b / c r)) using 1
    apply lintegral_congr
    intro t
    unfold poleLower
    rw [cofactor_fixed r t 0, det_affine]
    change ENNReal.ofReal ((c r / (t * c r + b)) ^ 2) =
      ENNReal.ofReal (((t - -(b / c r))⁻¹) ^ 2)
    have hfac : t * c r + b = c r * (t + b / c r) := by
      field_simp
    rw [hfac, div_mul_cancel_left₀ hcr, sub_neg_eq_add]
  apply top_unique
  calc
    ⊤ = ∫⁻ r, U.indicator (fun _ => (⊤ : ℝ≥0∞)) r ∂gaussians _ := by
      rw [lintegral_indicator hU.measurableSet, lintegral_const, Measure.restrict_apply_univ,
        ENNReal.top_mul (hU.measure_ne_zero _ hUne)]
    _ ≤ ∫⁻ r, g r ∂gaussians _ := lintegral_mono fun r => by
      by_cases hr : r ∈ U
      · simp [hr, hg r hr]
      · simp [hr]

private lemma exists_scale (m k : ℕ) (B : ℝ≥0) :
    ∃ t : ℝ, 0 < t ∧
      (B : ℝ≥0∞) < ∫⁻ z, statistic (scales m k t) z ∂standardEntries (m + 1 + k) (m + 1) := by
  let μ := standardEntries (m + 1 + k) (m + 1)
  let f : ℝ → Entries m k → ℝ≥0∞ := fun t z => ENNReal.ofReal (sampleLower t z)
  let l := 𝓝[>] (0 : ℝ)
  have hpoint (z : Entries m k) : poleLower z ≤ liminf (fun t => f t z) l := by
    by_cases hz : (topBlock z).det = 0
    · simp [poleLower, hz]
    · have hcont := continuous_sampleLowerAtZero z hz
      have hval := sampleLower_zero z hz
      have hlim : Tendsto (fun t => f t z) l (𝓝 (f 0 z)) :=
        (ENNReal.continuous_ofReal.continuousAt.comp hcont).continuousWithinAt
      rw [hlim.liminf_eq]
      simp [f, poleLower, hval]
  have hFatou : (∫⁻ z, liminf (fun t => f t z) l ∂μ) ≤
      liminf (fun t => ∫⁻ z, f t z ∂μ) l :=
    lintegral_liminf_le (fun t => ENNReal.measurable_ofReal.comp (measurable_sampleLower m k t))
  by_contra! h
  have hupper : ∀ᶠ t in l, (∫⁻ z, f t z ∂μ) ≤ (B : ℝ≥0∞) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact (lintegral_mono (sampleLower_le t)).trans (h t ht)
  have hbound : (⊤ : ℝ≥0∞) ≤ (B : ℝ≥0∞) := calc
    ⊤ = ∫⁻ z, poleLower z ∂μ := (pole_integral_top m k).symm
    _ ≤ ∫⁻ z, liminf (fun t => f t z) l ∂μ := lintegral_mono hpoint
    _ ≤ liminf (fun t => ∫⁻ z, f t z ∂μ) l := hFatou
    _ ≤ (B : ℝ≥0∞) := liminf_le_of_frequently_le' hupper.frequently
  exact ENNReal.coe_ne_top (top_le_iff.mp hbound)

end CovarianceBound

open CovarianceBound

theorem OMA.solution : type_of% @OMA.S_mo_495492.main := by
  intro n d hn hd B
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd.le
  obtain ⟨t, ht, hB⟩ := exists_scale m k B
  exact ⟨scales m k t, scales_pos m k ht, hB⟩
