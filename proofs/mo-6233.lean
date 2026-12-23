import OMAStatements.S_mo_6233

open Filter MeasureTheory Metric Set Matrix WithLp OMA.S_mo_6233
open scoped BigOperators ENNReal NNReal Topology

private theorem polarLIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) :
    (∫⁻ v, f v ∂μ) =
      ∫⁻ y : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((y.2 : ℝ) • (y.1 : E))
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let e := homeomorphUnitSphereProd E
  let g := fun y : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((y.2 : ℝ) • (y.1 : E))
  calc
    _ = ∫⁻ v : ({(0 : E)}ᶜ : Set E), f v ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    _ = ∫⁻ v : ({(0 : E)}ᶜ : Set E), g (e v) ∂μ.comap Subtype.val := by
      congr 1
      ext v
      change f v.val = f ((e.symm (e v)).val)
      rw [e.symm_apply_apply]
    _ = _ := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb e.measurableEmbedding g

private theorem polarFactors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞)
    (A : sphere (0 : E) 1 → ℝ≥0∞) (B : Ioi (0 : ℝ) → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B)
    (he : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)), f (r.val • u.val) = A u * B r) :
    (∫⁻ v, f v ∂μ) =
      (∫⁻ u, A u ∂μ.toSphere) *
      ∫⁻ r, B r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  rw [polarLIntegral μ]
  convert lintegral_prod_mul (μ := μ.toSphere)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)) hA.aemeasurable hB.aemeasurable using 1
  exact lintegral_congr (fun ⟨u, r⟩ => he u r)

private theorem gammaLIntegral {a : ℝ} (ha : 0 < a) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (a - 1) * Real.exp (-x))) =
      ENNReal.ofReal (Real.Gamma a) := by
  rw [Real.Gamma_eq_integral ha, ofReal_integral_eq_lintegral_ofReal]
  · simp only [mul_comm (Real.exp _)]
  · exact Real.GammaIntegral_convergent ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.out.le _)

private theorem radialGamma (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r.val) ^ (a - 1 - (n : ℝ)) * Real.exp (-r.val))
      ∂Measure.volumeIoiPow n) = ENNReal.ofReal (Real.Gamma a) := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  change (∫⁻ r : Ioi (0 : ℝ), (fun x : ℝ => ENNReal.ofReal (x ^ n) *
    ENNReal.ofReal (x ^ (a - 1 - n) * Real.exp (-x))) r.val ∂volume.comap Subtype.val) = _
  rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) (s := Ioi 0) measurableSet_Ioi
    (fun x : ℝ => ENNReal.ofReal (x ^ n) *
      ENNReal.ofReal (x ^ (a - 1 - n) * Real.exp (-x))), ← gammaLIntegral ha]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.out.le _), ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add hr.out, show (n : ℝ) + (a - 1 - n) = a - 1 by ring]

private abbrev coords (d : ℕ) := Fin d → ℝ

private def coordTotal {d : ℕ} (y : coords d) : ℝ := ∑ i, y i

private def positiveCone (d : ℕ) : Set (coords d) := {y | ∀ i, 0 < y i}

private theorem measurable_positiveCone (d : ℕ) : MeasurableSet (positiveCone d) := by
  have he : positiveCone d = ⋂ i : Fin d, {y : coords d | 0 < y i} := by
    ext y
    simp [positiveCone]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)

private noncomputable def shiftDirection {d : ℕ} (A : Finset (Fin d)) (p : ℝ) : coords d :=
    fun i => if i ∈ A then p else 0

private theorem total_direction {d : ℕ} (A : Finset (Fin d)) (p : ℝ) :
    coordTotal (shiftDirection A p) = (A.card : ℝ) * p := by
  classical
  simp [coordTotal, shiftDirection]

private noncomputable def shiftMap {d : ℕ} (A : Finset (Fin d)) (p q : ℝ) :
    coords d →ₗ[ℝ] coords d :=
  Matrix.toLin' (q • (1 + Matrix.replicateCol Unit (fun i => shiftDirection A p i / q) *
    Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ))))

private theorem shiftMap_apply {d : ℕ} (A : Finset (Fin d)) (p q : ℝ) (hq : q ≠ 0)
    (y : coords d) (i : Fin d) :
    shiftMap A p q y i = q * y i + shiftDirection A p i * coordTotal y := by
  change ((q • (1 + Matrix.replicateCol Unit (fun i => shiftDirection A p i / q) *
      Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ)))) *ᵥ y) i = _
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hrow : (Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ)) *ᵥ y) () = coordTotal y := by
    simp [Matrix.mulVec, dotProduct, coordTotal]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  have hcol : (Matrix.replicateCol Unit (fun i => shiftDirection A p i / q) *ᵥ
      (Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ)) *ᵥ y)) i =
      shiftDirection A p i / q * coordTotal y := by
    simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, coordTotal]
  rw [hcol]
  field_simp

private theorem shiftMap_total {d : ℕ} (A : Finset (Fin d)) (p q : ℝ)
    (hq : q ≠ 0) (hqp : q + (A.card : ℝ) * p = 1) (y : coords d) :
    coordTotal (shiftMap A p q y) = coordTotal y := by
  unfold coordTotal at ⊢
  simp only [shiftMap_apply A p q hq, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  change q * coordTotal y + coordTotal (shiftDirection A p) * coordTotal y = _
  rw [total_direction, ← add_mul, hqp, one_mul]
  rfl

private theorem shiftMap_det {d : ℕ} (A : Finset (Fin d)) (p q : ℝ) (hd : 0 < d)
    (hq : q ≠ 0) (hqp : q + (A.card : ℝ) * p = 1) :
    LinearMap.det (shiftMap A p q) = q ^ (d - 1) := by
  rw [shiftMap, LinearMap.det_toLin', Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  unfold dotProduct
  simp only [one_mul, ← Finset.sum_div]
  change q ^ d * (1 + coordTotal (shiftDirection A p) / q) = _
  rw [total_direction]
  nth_rw 1 [show d = (d - 1) + 1 by omega]
  rw [pow_succ]
  have he : (A.card : ℝ) * p = 1 - q := by linarith
  rw [he]
  field_simp
  ring

private def shiftedCone {d : ℕ} (A : Finset (Fin d)) (p : ℝ) :
    Set (coords d) := {y | y ∈ positiveCone d ∧ ∀ i ∈ A, p * coordTotal y < y i}

private theorem shiftMap_image {d : ℕ} (A : Finset (Fin d)) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hqp : q + (A.card : ℝ) * p = 1) :
    shiftMap A p q '' positiveCone d = shiftedCone A p := by
  classical
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ∀ i, 0 < z i := hz
    have hs : 0 ≤ coordTotal z := Finset.sum_nonneg fun i _ => (hz' i).le
    simp only [shiftedCone, mem_ofPred_eq, positiveCone, shiftMap_total A p q hq.ne' hqp]
    constructor
    · intro i
      rw [shiftMap_apply _ _ _ hq.ne']
      have hh := hz' i
      by_cases hi : i ∈ A <;> simp [shiftDirection, hi] <;> positivity
    · intro i hi
      rw [shiftMap_apply _ _ _ hq.ne']
      simp only [shiftDirection, if_pos hi]
      linarith [mul_pos hq (hz' i)]
  · rintro ⟨hy, hA⟩
    let z : coords d := fun i => (y i - shiftDirection A p i * coordTotal y) / q
    have hz : coordTotal z = coordTotal y := by
      unfold coordTotal at ⊢
      simp only [z, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (coordTotal y - coordTotal (shiftDirection A p) * coordTotal y) / q = _
      rw [total_direction]
      apply (div_eq_iff hq.ne').mpr
      have he : (A.card : ℝ) * p = 1 - q := by linarith
      rw [he]
      unfold coordTotal
      ring
    refine ⟨z, ?_, ?_⟩
    · change ∀ i, 0 < z i
      intro i
      have hy' : 0 < y i := hy i
      by_cases hi : i ∈ A
      · exact div_pos (by simpa [shiftDirection, hi] using sub_pos.mpr (hA i hi)) hq
      · simpa [z, shiftDirection, hi] using div_pos hy' hq
    · ext i
      rw [shiftMap_apply _ _ _ hq.ne', hz]
      dsimp only [z]
      field_simp
      ring

private theorem shifted_lintegral {d : ℕ} (A : Finset (Fin d)) (p q : ℝ) (hd : 0 < d)
    (hp : 0 ≤ p) (hq : 0 < q) (hqp : q + (A.card : ℝ) * p = 1)
    (f : coords d → ℝ≥0∞) :
    (∫⁻ y in shiftedCone A p, f y) =
      ENNReal.ofReal (q ^ (d - 1)) * ∫⁻ y in positiveCone d, f (shiftMap A p q y) := by
  let L : coords d →L[ℝ] coords d := (shiftMap A p q).toContinuousLinearMap
  have hinj : Function.Injective L := by
    change Function.Injective (shiftMap A p q)
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    have hh := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
    rw [shiftMap_det _ _ _ hd hq.ne' hqp] at hh
    exact (pow_pos hq _).ne' hh
  rw [← shiftMap_image _ _ _ hp hq hqp]
  change (∫⁻ y in L '' positiveCone d, f y) = _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurable_positiveCone d)
    (fun y _ => L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn f]
  change (∫⁻ y in positiveCone d, ENNReal.ofReal |LinearMap.det (shiftMap A p q)| *
      f (shiftMap A p q y)) = _
  rw [shiftMap_det _ _ _ hd hq.ne' hqp, abs_of_nonneg (by positivity)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_fin_product {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ y : Fin n → ℝ, ∏ i, f i (y i)) = ∏ i, ∫⁻ s, f i s := by
  induction n with
  | zero =>
    change (∫⁻ y : Fin 0 → ℝ, ∏ i, f i (y i) ∂Measure.pi (fun _ => volume)) = _
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
    calc
      _ = ∫⁻ y : ℝ × (Fin n → ℝ), f 0 y.1 * ∏ j : Fin n, f j.succ (y.2 j)
          ∂(volume.prod volume) := by
        change (∫⁻ y : Fin (n + 1) → ℝ, ∏ i, f i (y i) ∂Measure.pi (fun _ => volume)) = _
        rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding e.symm)]
        apply lintegral_congr
        intro y
        change (∏ i : Fin (n + 1), f i (e.symm y i)) = _
        simp [e, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      _ = _ := by
        have hprod : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
          Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
        rw [lintegral_prod_mul (g := fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j))
          (hf 0).aemeasurable hprod.aemeasurable, ih _ (fun j => hf j.succ), Fin.prod_univ_succ]

private theorem pi_density {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (f i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y => ∏ i, f i (y i)) := by
  classical
  refine (Measure.pi_eq (μ := fun i : Fin n => (volume : Measure ℝ).withDensity (f i))
    (μ' := (volume : Measure (Fin n → ℝ)).withDensity (fun y => ∏ i, f i (y i)))
    (fun s hs => ?_))
  rw [withDensity_apply _ (.univ_pi hs)]
  simp_rw [withDensity_apply _ (hs _), ← lintegral_indicator (hs _)]
  rw [← lintegral_indicator (.univ_pi hs), ← lintegral_fin_product _ (fun i =>
    (hf i).indicator (hs i))]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ univ.pi s
  · rw [indicator_of_mem hy]
    exact Finset.prod_congr rfl fun i _ =>
      (indicator_of_mem (by simpa using (mem_univ_pi.mp hy i)) _).symm
  · rw [indicator_of_notMem hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by simpa [mem_univ_pi] using hy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

private noncomputable def gaussWeight (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(y ^ 2)))

private noncomputable def gammaWeight (a : ℝ) (y : ℝ) : ℝ≥0∞ :=
    (Ioi (0 : ℝ)).indicator (fun z => ENNReal.ofReal (z ^ (a - 1) * Real.exp (-z))) y

private theorem gaussWeight_measurable : Measurable gaussWeight := by unfold gaussWeight; fun_prop

private theorem gammaWeight_measurable (a : ℝ) : Measurable (gammaWeight a) := by
  unfold gammaWeight
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

private theorem squareWeight (g : ℝ → ℝ≥0∞) (_hg : Measurable g) :
    (∫⁻ y, gaussWeight y * g (y ^ 2)) =
      ∫⁻ y, gammaWeight (1 / 2) y * g y := by
  let f := fun y : ℝ => gaussWeight y * g (y ^ 2)
  have he (y : ℝ) : f (-y) = f y := by simp [f, gaussWeight]
  have hsplit : (∫⁻ y, f y) = (∫⁻ y in Iio (0 : ℝ), f y) + ∫⁻ y in Ioi (0 : ℝ), f y := by
    calc
      _ = ∫⁻ y in Iio (0 : ℝ) ∪ Ioi (0 : ℝ), f y := by
        rw [Iio_union_Ioi, restrict_compl_singleton]
      _ = _ := lintegral_union measurableSet_Ioi (by
        rw [Set.disjoint_left]
        intro y hy hy'
        exact lt_asymm (show y < 0 from hy) (show 0 < y from hy'))
  have hneg : (∫⁻ y in Iio (0 : ℝ), f y) = ∫⁻ y in Ioi (0 : ℝ), f y := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding f (Ioi (0 : ℝ))
    simpa [he] using h.symm
  have himg : (fun y : ℝ => y ^ 2) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact sq_pos_of_pos hy.out
    · intro hx
      exact ⟨Real.sqrt x, Real.sqrt_pos.2 hx, Real.sq_sqrt hx.out.le⟩
  have hinj : InjOn (fun y : ℝ => y ^ 2) (Ioi 0) := by
    intro x hx y hy h
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    exact (mul_self_inj_of_nonneg hx'.le hy'.le).mp (by simpa only [pow_two] using h)
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun y : ℝ => y ^ 2)
    (f' := fun y => 2 * y) measurableSet_Ioi
    (fun y _ => by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt) hinj
    (fun y => ENNReal.ofReal (y ^ ((1 / 2 : ℝ) - 1) * Real.exp (-y)) * g y)
  rw [himg] at hsub
  change (∫⁻ y, f y) = _
  rw [hsplit, hneg]
  have haux : (∫⁻ y, gammaWeight (1 / 2) y * g y) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ ((1 / 2 : ℝ) - 1) * Real.exp (-y)) * g y := by
    rw [← lintegral_indicator measurableSet_Ioi]
    simp only [gammaWeight, indicator_mul_left]
  rw [haux, hsub, ← two_mul, ← lintegral_const_mul' (μ := volume.restrict (Ioi 0)) 2 f (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  have hy₀ : 0 < y := hy
  rw [abs_of_pos (by positivity : 0 < 2 * y)]
  have he' : (y ^ 2) ^ ((1 / 2 : ℝ) - 1) = y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.out.le]
    rw [show (↑(2 : ℕ) : ℝ) * (1 / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]
  rw [he', ← mul_assoc (ENNReal.ofReal (2 * y)), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * y)]
  have hp : (2 * y) * (y⁻¹ * Real.exp (-(y ^ 2))) = 2 * Real.exp (-(y ^ 2)) := by
    field_simp [hy.out.ne']
  rw [hp, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [f, gaussWeight, mul_assoc]

private theorem squareWeight_map :
    (volume.withDensity gaussWeight).map (fun y : ℝ => y ^ 2) =
      volume.withDensity (gammaWeight (1 / 2)) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _
    gaussWeight_measurable (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (gammaWeight_measurable _) hg]
  exact squareWeight g hg

private theorem gaussWeight_lintegral :
    (∫⁻ y, gaussWeight y) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hg : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  unfold gaussWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have h := integral_gaussian (1 : ℝ)
  simp only [neg_mul, one_mul, div_one] at h
  rw [h]

private theorem coordinateSquares_map (d : ℕ) :
    ((volume : Measure (Fin d → ℝ)).withDensity (fun y => ∏ i, gaussWeight (y i))).map
      (fun (y : Fin d → ℝ) i => (y i) ^ 2) =
      volume.withDensity (fun y => ∏ i, gammaWeight (1 / 2) (y i)) := by
  let : IsFiniteMeasure (volume.withDensity gaussWeight) := by
    apply isFiniteMeasure_withDensity
    rw [gaussWeight_lintegral]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.withDensity (gammaWeight (1 / 2))) :=
    squareWeight_map ▸ (inferInstance : IsFiniteMeasure
      ((volume.withDensity gaussWeight).map (fun y : ℝ => y ^ 2)))
  rw [← pi_density (fun _ : Fin d => gaussWeight) (fun _ => gaussWeight_measurable),
    ← pi_density (fun _ : Fin d => gammaWeight (1 / 2)) (fun _ => gammaWeight_measurable _)]
  rw [← squareWeight_map, Measure.pi_map_pi (fun i => (show Measurable (fun y : ℝ => y ^ 2)
    by fun_prop).aemeasurable)]

private abbrev LOne (d : ℕ) := PiLp 1 (fun _ : Fin d => ℝ)

private noncomputable def oneVolume (d : ℕ) : Measure (LOne d) :=
  Measure.map (WithLp.toLp 1) (volume : Measure (coords d))

private theorem oneVolume_haar (d : ℕ) : (oneVolume d).IsAddHaarMeasure :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).symm.isAddHaarMeasure_map volume

private theorem toLOne_preserving (d : ℕ) :
    MeasurePreserving (WithLp.toLp 1 : coords d → LOne d) volume (oneVolume d) :=
  ⟨(PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).symm.continuous.measurable, rfl⟩

private theorem lOne_finrank (d : ℕ) : Module.finrank ℝ (LOne d) = d := by
  rw [(PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).finrank_eq, Module.finrank_pi_fintype]
  simp

private theorem lOne_nontrivial {d : ℕ} (hd : 0 < d) : Nontrivial (LOne d) :=
  (not_subsingleton_iff_nontrivial.mp fun h =>
    (ne_of_gt hd) ((lOne_finrank d).symm.trans (Module.finrank_zero_iff.mpr h)))

private abbrev OneSphere (d : ℕ) := sphere (0 : LOne d) 1

private def positiveSurface (d : ℕ) : Set (OneSphere d) :=
  {u | (WithLp.ofLp u.val) ∈ positiveCone d}

private theorem measurable_positiveSurface (d : ℕ) : MeasurableSet (positiveSurface d) := by
  exact (measurable_positiveCone d).preimage
    ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).continuous.measurable.comp measurable_subtype_coe)

private theorem positiveSurface_total {d : ℕ} (u : OneSphere d) (hu : u ∈ positiveSurface d) :
    coordTotal (WithLp.ofLp u.val) = 1 := by
  have hn := mem_sphere_zero_iff_norm.mp u.prop
  rw [PiLp.norm_eq_sum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hn
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at hn
  rw [← hn]
  exact Finset.sum_congr rfl fun i _ =>
    (Real.norm_of_nonneg (show 0 < u.val i from hu i).le).symm

private theorem positiveSurface_coord {d : ℕ} (u : OneSphere d) (hu : u ∈ positiveSurface d)
    (i : Fin d) : u.val i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(show 0 < u.val i from hu i).le, ?_⟩
  rw [← positiveSurface_total u hu]
  exact Finset.single_le_sum (fun j _ => (show 0 < u.val j from hu j).le) (Finset.mem_univ i)

/-- Positive L1 polar coordinates for a homogeneous weight. -/
private theorem positive_polar {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ) (e : ℝ)
    (ha : 0 < (d : ℝ) + (∑ i, w i) + e)
    (g : coords d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y in positiveCone d, ENNReal.ofReal
      (Real.exp (-coordTotal y) * coordTotal y ^ e * ∏ i, y i ^ w i) *
        g (fun i => y i / coordTotal y)) =
      (∫⁻ u in positiveSurface d, ENNReal.ofReal (∏ i, u.val i ^ w i) * g (ofLp u.val)
        ∂(oneVolume d).toSphere) *
      ENNReal.ofReal (Real.Gamma ((d : ℝ) + (∑ i, w i) + e)) := by
  classical
  let : Nontrivial (LOne d) := lOne_nontrivial hd
  let : (oneVolume d).IsAddHaarMeasure := oneVolume_haar d
  let a := (d : ℝ) + (∑ i, w i) + e
  let D := fun y : coords d => ENNReal.ofReal
    (Real.exp (-coordTotal y) * coordTotal y ^ e * ∏ i, y i ^ w i) *
      g (fun i => y i / coordTotal y)
  let H := fun z : LOne d => (positiveCone d).indicator D (ofLp z)
  let A := fun u : OneSphere d =>
    (positiveSurface d).indicator (fun u => ENNReal.ofReal (∏ i, u.val i ^ w i) *
      g (ofLp u.val)) u
  let B := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ (a - 1 - ((d - 1 : ℕ) : ℝ)) *
    Real.exp (-r.val))
  have hA : Measurable A := by
    refine Measurable.indicator ?_ (measurable_positiveSurface d)
    refine Measurable.mul (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ =>
      Measurable.pow_const ?_ (w i))) ?_
    · exact ((measurable_pi_apply i).comp
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).continuous.measurable).comp
          measurable_subtype_coe
    · exact hg.comp ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).continuous.measurable.comp
        measurable_subtype_coe)
  have he (u : OneSphere d) (r : Ioi (0 : ℝ)) : H (r.val • u.val) = A u * B r := by
    have hr : 0 < (r : ℝ) := r.prop
    have hm : ofLp (r.val • u.val) ∈ positiveCone d ↔ u ∈ positiveSurface d := by
      change (∀ i, 0 < r.val * u.val i) ↔ ∀ i, 0 < u.val i
      exact forall_congr' (fun i => mul_pos_iff_of_pos_left hr)
    by_cases hu : u ∈ positiveSurface d
    · have hpos (i : Fin d) : 0 < u.val i := hu i
      have ht : coordTotal (ofLp (r.val • u.val)) = r := by
        change (∑ i : Fin d, r.val * u.val i) = r.val
        rw [← Finset.mul_sum]
        change r.val * coordTotal (ofLp u.val) = _
        rw [positiveSurface_total u hu, mul_one]
      have hnorm : (fun i => ofLp (r.val • u.val) i / coordTotal (ofLp (r.val • u.val))) =
          ofLp u.val := by
        funext i
        rw [ht]
        change r.val * u.val i / r.val = u.val i
        exact mul_div_cancel_left₀ _ hr.ne'
      have hprod : (∏ i : Fin d, (r.val * u.val i) ^ w i) =
          r.val ^ (∑ i, w i) * ∏ i : Fin d, u.val i ^ w i := by
        have hx (i : Fin d) := Real.mul_rpow (z := w i) hr.le (hpos i).le
        simp_rw [hx, Finset.prod_mul_distrib]
        rw [Real.rpow_sum_of_pos hr]
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) hd)
      have hexp : a - 1 - ((d - 1 : ℕ) : ℝ) = (∑ i, w i) + e := by
        rw [hsub]
        dsimp only [a]
        ring
      dsimp only [H, A]
      rw [indicator_of_mem (hm.mpr hu), indicator_of_mem hu]
      dsimp only [D, B]
      rw [hnorm, ht, hexp]
      change ENNReal.ofReal (Real.exp (-r.val) * r.val ^ e *
        ∏ i : Fin d, (r.val * u.val i) ^ w i) * g (ofLp u.val) = _
      rw [hprod, Real.rpow_add hr]
      conv_rhs =>
        rw [mul_right_comm, ← ENNReal.ofReal_mul
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hpos i).le _)]
      have hc : Real.exp (-r.val) * r.val ^ e *
        (r.val ^ (∑ i, w i) * ∏ i : Fin d, u.val i ^ w i) =
        (∏ i : Fin d, u.val i ^ w i) * (r.val ^ (∑ i, w i) * r.val ^ e * Real.exp (-r.val)) := by
        ring
      rw [hc]
    · simp [H, A, indicator_of_notMem (mt hm.mp hu), indicator_of_notMem hu]
  calc
    _ = ∫⁻ z, H z ∂oneVolume d := by
      rw [← (toLOne_preserving d).lintegral_comp_emb
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.measurableEmbedding,
        ← lintegral_indicator (measurable_positiveCone d)]
    _ = _ := by
      rw [polarFactors (oneVolume d) H A B hA (by dsimp only [B]; fun_prop) he,
        lOne_finrank, radialGamma (d - 1) ha]
      rw [← lintegral_indicator (measurable_positiveSurface d)]


private theorem gammaWeight_mass {a : ℝ} (ha : 0 < a) :
    (∫⁻ y, gammaWeight a y) = ENNReal.ofReal (Real.Gamma a) := by
  unfold gammaWeight
  exact (lintegral_indicator measurableSet_Ioi _).trans (gammaLIntegral ha)

private theorem gammaWeight_prod {d : ℕ} (a : Fin d → ℝ) (y : coords d) :
    (∏ i, gammaWeight (a i) (y i)) =
      (positiveCone d).indicator (fun z => ENNReal.ofReal
        (Real.exp (-coordTotal z) * ∏ i : Fin d, z i ^ (a i - 1))) y := by
  classical
  by_cases hy : y ∈ positiveCone d
  · rw [indicator_of_mem hy]
    have hi (i : Fin d) : 0 < y i := hy i
    have hg (i : Fin d) : gammaWeight (a i) (y i) =
        ENNReal.ofReal (y i ^ (a i - 1) * Real.exp (-y i)) :=
      indicator_of_mem (show y i ∈ Ioi 0 from hi i) _
    simp_rw [hg]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hi i).le _) (Real.exp_pos _).le), Finset.prod_mul_distrib]
    simp only [← Real.exp_sum, ← Finset.sum_neg_distrib, coordTotal, mul_comm]
  · rw [indicator_of_notMem hy]
    have hn : ∃ i : Fin d, ¬ 0 < y i := by
      change ¬ (∀ i, 0 < y i) at hy
      simpa using hy
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (indicator_of_notMem (show y i ∉ Ioi 0 from hi) _)

private abbrev PositiveUnit (d : ℕ) := ↥(positiveSurface d)

private noncomputable def positiveHaar (d : ℕ) : Measure (PositiveUnit d) :=
  (oneVolume d).toSphere.comap Subtype.val

private def pCoord {d : ℕ} (u : PositiveUnit d) : coords d := ofLp u.val.val

private theorem pCoord_measurable (d : ℕ) : Measurable (@pCoord d) :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d => ℝ)).continuous.measurable.comp
    (measurable_subtype_coe.comp measurable_subtype_coe)

private theorem pCoord_unit {d : ℕ} (u : PositiveUnit d) (i : Fin d) :
    pCoord u i ∈ Icc (0 : ℝ) 1 := positiveSurface_coord u.val u.prop i

private noncomputable def angularWeight {d : ℕ} (w : Fin d → ℝ) (u : PositiveUnit d) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, pCoord u i ^ w i)

private theorem angularWeight_measurable {d : ℕ} (w : Fin d → ℝ) : Measurable (angularWeight w) :=
  (Finset.measurable_prod _ fun i _ =>
    ((measurable_pi_apply i).comp (pCoord_measurable d)).pow_const (w i)).ennreal_ofReal

private theorem angular_integral {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ)
    (hw : ∀ i, 0 < w i + 1) :
    (∫⁻ u, angularWeight w u ∂positiveHaar d) =
      (∏ i, ENNReal.ofReal (Real.Gamma (w i + 1))) /
        ENNReal.ofReal (Real.Gamma ((d : ℝ) + ∑ i, w i)) := by
  have ha : 0 < (d : ℝ) + ∑ i, w i := by
    have hs : (0 : ℝ) < ∑ i : Fin d, (w i + 1) :=
      Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    simpa [Finset.sum_add_distrib, add_comm] using hs
  have he := positive_polar hd w 0 (by simpa using ha) (fun _ => 1) measurable_const
  simp only [Real.rpow_zero, mul_one, add_zero] at he
  rw [← lintegral_subtype_comap (measurable_positiveSurface d)] at he
  change (∫⁻ y in positiveCone d, ENNReal.ofReal
      (Real.exp (-coordTotal y) * ∏ i : Fin d, y i ^ w i)) =
      (∫⁻ u, angularWeight w u ∂positiveHaar d) *
      ENNReal.ofReal (Real.Gamma ((d : ℝ) + ∑ i, w i)) at he
  rw [← lintegral_indicator (measurable_positiveCone d)] at he
  have hp (y : coords d) := gammaWeight_prod (fun i => w i + 1) y
  simp only [add_sub_cancel_right] at hp
  simp_rw [← hp] at he
  rw [lintegral_fin_product _ (fun i => gammaWeight_measurable _)] at he
  simp_rw [gammaWeight_mass (hw _)] at he
  rw [he, ENNReal.mul_div_cancel_right (by
    exact (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha)).ne') ENNReal.ofReal_ne_top]

private theorem gamma_rising (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = Real.Gamma a * rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have he : rising a (n + 1) = rising a n * (a + n) :=
      Finset.prod_range_succ (fun i => a + (i : ℝ)) n
    rw [he, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    ring

private noncomputable def baseWeight {d : ℕ} (A : Finset (Fin d)) (i : Fin d) : ℝ :=
  if i ∈ A then 0 else -(1 / 2)

private noncomputable def shape {d : ℕ} (A : Finset (Fin d)) : ℝ := ((d : ℝ) + (A.card : ℝ)) / 2

private theorem shape_pos {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) : 0 < shape A := by
  unfold shape
  positivity

private theorem weight_sum {d : ℕ} (A : Finset (Fin d)) :
    (d : ℝ) + ∑ i, baseWeight A i = shape A := by
  have he (i : Fin d) : baseWeight A i = (if i ∈ A then (1 / 2 : ℝ) else 0) - 1 / 2 := by
    by_cases hi : i ∈ A <;> simp [baseWeight, hi]
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_ite_mem_eq, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, shape]
  ring

private theorem weight_gamma_prod {d : ℕ} (A : Finset (Fin d)) :
    (∏ i, ENNReal.ofReal (Real.Gamma (baseWeight A i + 1))) =
      ENNReal.ofReal ((Real.sqrt Real.pi) ^ (d - A.card)) := by
  classical
  have h (i : Fin d) :
      ENNReal.ofReal (Real.Gamma (baseWeight A i + 1)) =
        if i ∈ Aᶜ then ENNReal.ofReal (Real.sqrt Real.pi) else 1 := by
    by_cases hi : i ∈ A
    · simp [baseWeight, hi, Real.Gamma_one]
    · rw [baseWeight, if_neg hi, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.Gamma_one_half_eq]
      simp [hi]
  simp_rw [h, Fintype.prod_ite_mem, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

private noncomputable def angularMass {d : ℕ} (A : Finset (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt Real.pi) ^ (d - A.card)) / ENNReal.ofReal (Real.Gamma (shape A))

private theorem angularMass_ne_zero {d : ℕ} (_hd : 0 < d) (A : Finset (Fin d)) :
    angularMass A ≠ 0 := by
  simp [angularMass, Real.sqrt_pos.2 Real.pi_pos]

private theorem angularMass_ne_top {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) :
    angularMass A ≠ ∞ := by
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by
    simp [ENNReal.ofReal_eq_zero, not_le, Real.Gamma_pos_of_pos (shape_pos hd A)])

private theorem angularMass_eq {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) :
    (∫⁻ u, angularWeight (baseWeight A) u ∂positiveHaar d) = angularMass A := by
  rw [angular_integral hd _ (fun i => by unfold baseWeight; split <;> norm_num),
    weight_sum, weight_gamma_prod]
  rfl

private noncomputable def angleMeasure {d : ℕ} (A : Finset (Fin d)) : Measure (PositiveUnit d) :=
  (angularMass A)⁻¹ • (positiveHaar d).withDensity (angularWeight (baseWeight A))

private theorem angleMeasure_finite {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) :
    IsFiniteMeasure (angleMeasure A) := by
  constructor
  suffices hh : angleMeasure A Set.univ = 1 by rw [hh]; exact ENNReal.one_lt_top
  rw [angleMeasure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, angularMass_eq hd, ENNReal.inv_mul_cancel
      (angularMass_ne_zero hd A) (angularMass_ne_top hd A)]

private theorem angle_lintegral {d : ℕ} (A : Finset (Fin d)) (f : PositiveUnit d → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ u, f u ∂angleMeasure A) =
      (angularMass A)⁻¹ * ∫⁻ u, angularWeight (baseWeight A) u * f u ∂positiveHaar d := by
  unfold angleMeasure
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
    (angularWeight_measurable _) hf]
  rfl

private theorem natural_angle_moment {d : ℕ} (hd : 0 < d)
    (A : Finset (Fin d)) (b : Fin d → ℕ) (hb : ∀ i ∉ A, b i = 0) :
    (∫ u, ∏ i : Fin d, pCoord u i ^ b i ∂angleMeasure A) =
      (∏ i : Fin d, (b i).factorial : ℝ) / rising (shape A) (∑ i, b i) := by
  classical
  have hme : Measurable (fun u : PositiveUnit d => ∏ i : Fin d, pCoord u i ^ b i) :=
    Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply i).comp (pCoord_measurable d)).pow_const (b i)
  have hn (u : PositiveUnit d) : 0 ≤ ∏ i : Fin d, pCoord u i ^ b i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (pCoord_unit u i).1 _
  have he (u : PositiveUnit d) :
      angularWeight (baseWeight A) u * ENNReal.ofReal (∏ i : Fin d, pCoord u i ^ b i) =
        angularWeight (fun i => baseWeight A i + b i) u := by
    unfold angularWeight
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (pCoord_unit u i).1 _), ← Finset.prod_mul_distrib]
    apply congrArg ENNReal.ofReal
    apply Finset.prod_congr rfl
    intro i _
    exact (Real.rpow_natCast _ _).symm ▸
      (Real.rpow_add (show 0 < pCoord u i from u.prop i) _ _).symm
  have ha (i : Fin d) : 0 < baseWeight A i + (b i : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (b i)
    unfold baseWeight
    split <;> linarith
  have hg (i : Fin d) :
      Real.Gamma (baseWeight A i + (b i : ℝ) + 1) =
        Real.Gamma (baseWeight A i + 1) * (b i).factorial := by
    by_cases hi : i ∈ A
    · simp [baseWeight, hi, Real.Gamma_nat_eq_factorial]
    · simp [hb i hi]
  have harg : (d : ℝ) + ∑ i, (baseWeight A i + (b i : ℝ)) =
      shape A + ((∑ i, b i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, ← add_assoc, weight_sum, Nat.cast_sum]
  have ht (i : Fin d) : 0 ≤ Real.Gamma (baseWeight A i + 1) := by
    apply (Real.Gamma_pos_of_pos _).le
    unfold baseWeight
    split <;> norm_num
  have h := integral_toReal (μ := angleMeasure A) hme.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simp_rw [ENNReal.toReal_ofReal (hn _)] at h
  rw [h, angle_lintegral _ _ hme.ennreal_ofReal]
  simp_rw [he]
  rw [angular_integral hd _ ha, harg, gamma_rising _ (shape_pos hd A)]
  simp_rw [hg, ENNReal.ofReal_mul (ht _), Finset.prod_mul_distrib, weight_gamma_prod]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  have hs : 0 < Real.Gamma (shape A) := Real.Gamma_pos_of_pos (shape_pos hd A)
  have hz : 0 < (Real.sqrt Real.pi) ^ (d - A.card) := pow_pos (Real.sqrt_pos.2 Real.pi_pos) _
  have hr : 0 < rising (shape A) (∑ i, b i) := Finset.prod_pos fun i _ => by
    have hsh := shape_pos hd A
    positivity
  simp only [angularMass, ENNReal.toReal_div, ENNReal.toReal_ofReal hz.le,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal (mul_pos hs hr).le]
  field_simp

private noncomputable def selectedIndex {d : ℕ} (A : Finset (Fin d)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm

private theorem selected_moments {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) (b : Fin A.card → ℕ) :
    (∫ u, ∏ i : Fin A.card, pCoord u (selectedIndex A i).val ^ b i ∂angleMeasure A) =
      (∏ i : Fin A.card, (b i).factorial : ℝ) / rising (shape A) (∑ i, b i) := by
  classical
  let idx := selectedIndex A
  let B : Fin d → ℕ := fun i => if h : i ∈ A then b (idx.symm ⟨i, h⟩) else 0
  have hb (i : Fin d) (hi : i ∉ A) : B i = 0 := dif_neg hi
  have hback (i : Fin A.card) : B (idx i).val = b i := by
    simp [B]
  have hp (f : Fin d → ℝ) (hf : ∀ i ∉ A, f i = 1) :
      (∏ i : Fin d, f i) = ∏ i : Fin A.card, f (idx i).val := by
    rw [idx.prod_comp (fun i : A => f i.val), Finset.prod_coe_sort]
    exact (Finset.prod_subset A.subset_univ (fun i _ hi => hf i hi)).symm
  have hsum : (∑ i : Fin d, B i) = ∑ i : Fin A.card, b i := by
    calc
      _ = ∑ i ∈ A, B i := (Finset.sum_subset A.subset_univ (fun i _ hi => hb i hi)).symm
      _ = ∑ i : A, B i.val := (Finset.sum_coe_sort A _).symm
      _ = _ := by rw [← idx.sum_comp (fun i : A => B i.val)]; simp [hback]
  have hg (u : PositiveUnit d) : (∏ i : Fin d, pCoord u i ^ B i) =
      ∏ i : Fin A.card, pCoord u (idx i).val ^ b i := by
    rw [hp (fun i => pCoord u i ^ B i) (fun i hi => by rw [hb i hi, pow_zero])]
    simp only [hback]
  have ht := natural_angle_moment hd A B hb
  rw [hsum, hp (fun i => ((B i).factorial : ℝ)) (fun i hi => by rw [hb i hi]; norm_num)] at ht
  simpa only [hg, hback] using ht

private theorem half_multichoose (n : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    have h₁ (m : ℕ) :=
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) m
    have h₂ : ((n + 1 : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) (n + 1) =
        ((n : ℝ) + 1 / 2) * Ring.multichoose (1 / 2 : ℝ) n := by
      have h := h₁ (n + 1)
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, ← h₁, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ,
        Nat.cast_mul] at h
      have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
      apply mul_left_cancel₀ hn.ne'
      push_cast
      simp only [pow_one, Polynomial.smeval_natCast, Nat.cast_add, Nat.cast_one, pow_zero, nsmul_eq_mul, mul_one] at h
      linear_combination h
    have hc : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
    rw [h₂, ih, pow_succ]
    push_cast
    calc
      ((↑n + 1 / 2) * (↑n.centralBinom / (4 : ℝ) ^ n)) =
          ((2 * (2 * ↑n + 1) * ↑n.centralBinom) / ((4 : ℝ) ^ n * 4)) := by ring
      _ = _ := by rw [← hc, mul_div_assoc]

private theorem half_binomial_hasSum {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun n : ℕ => (Nat.centralBinom n : ℝ) * (z / 4) ^ n)
      ((1 - z) ^ (-(1 / 2) : ℝ)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum
    (y := z) (by simpa [Metric.mem_eball, edist_eq_enorm_sub, ← ENNReal.ofReal_one,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg hz, ENNReal.ofReal_lt_ofReal_iff] using hz')
  simp only [zero_add, div_eq_mul_inv, one_mul, ← Real.rpow_neg (by linarith : 0 ≤ 1 - z)] at h
  have e : (fun n : ℕ => FormalMultilinearSeries.ofScalars ℝ
      (fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n) n (fun _ => z)) =
      (fun n : ℕ => (Nat.centralBinom n : ℝ) * (z / 4) ^ n) := by
    funext n
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, ← Ring.multichoose_eq,
      half_multichoose, div_pow]
    ring
  simpa only [← e, one_div] using h

private theorem half_binomial_rectangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i < 1) :
    Tendsto (fun M : ℕ => ∑ m : ι → Fin (M + 1),
      ∏ i : ι, (Nat.centralBinom (m i).val : ℝ) * (z i / 4) ^ (m i).val)
      atTop (𝓝 (∏ i : ι, (1 - z i) ^ (-(1 / 2) : ℝ))) := by
  classical
  have he (M : ℕ) :
      (∑ m : ι → Fin (M + 1), ∏ i : ι, (Nat.centralBinom (m i).val : ℝ) *
        (z i / 4) ^ (m i).val) =
        ∏ i : ι, ∑ n ∈ Finset.range (M + 1), (Nat.centralBinom n : ℝ) * (z i / 4) ^ n := by
    calc
      _ = ∏ i : ι, ∑ n : Fin (M + 1), (Nat.centralBinom n.val : ℝ) * (z i / 4) ^ n.val :=
        (Fintype.prod_sum (κ := fun _ : ι => Fin (M + 1)) fun i n =>
          (Nat.centralBinom n.val : ℝ) * (z i / 4) ^ n.val).symm
      _ = _ := Finset.prod_congr rfl fun i _ =>
        Fin.sum_univ_eq_sum_range (fun n => (Nat.centralBinom n : ℝ) * (z i / 4) ^ n) _
  simp_rw [he]
  exact tendsto_finsetProd (s := Finset.univ) fun i _ =>
    ((half_binomial_hasSum (hz i) (hz' i)).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

private theorem half_binomial_partial_le {z r : ℝ} (hz : 0 ≤ z) (hzr : z ≤ r) (hr : r < 1)
    (M : ℕ) :
    (∑ n : Fin (M + 1), (Nat.centralBinom n.val : ℝ) * (z / 4) ^ n.val) ≤ 1 / (1 - r) := by
  have hr₀ := hz.trans hzr
  rw [Fin.sum_univ_eq_sum_range (fun n => (Nat.centralBinom n : ℝ) * (z / 4) ^ n)]
  calc
    _ ≤ ∑ n ∈ Finset.range (M + 1), r ^ n := by
      apply Finset.sum_le_sum
      intro n _
      rw [div_pow, ← mul_div_assoc]
      calc
        _ ≤ ((4 : ℝ) ^ n * z ^ n) / (4 : ℝ) ^ n := by
          gcongr
          exact_mod_cast Nat.centralBinom_le_four_pow n
        _ = z ^ n := by field_simp
        _ ≤ r ^ n := by gcongr
    _ ≤ _ := by
      rw [one_div]
      exact (hasSum_geometric_of_lt_one hr₀ hr).summable.sum_le_tsum _
        (fun _ _ => by positivity) |>.trans_eq (hasSum_geometric_of_lt_one hr₀ hr).tsum_eq

private theorem integrable_monomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {j : ℕ} (u : Fin j → Ω → ℝ) (hu : ∀ i, Measurable (u i))
    (hunit : ∀ ω i, u i ω ∈ Icc 0 1) (b : Fin j → ℕ) :
    Integrable (fun ω => ∏ i : Fin j, u i ω ^ b i) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · exact (Finset.measurable_prod _ fun i _ => (hu i).pow_const _).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hunit ω i).1 _)]
      exact Finset.prod_le_one (fun i _ => pow_nonneg (hunit ω i).1 _) (fun i _ =>
        pow_le_one₀ (hunit ω i).1 (hunit ω i).2)

private theorem expand_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {j : ℕ} (a : ℝ) (u : Fin j → Ω → ℝ)
    (hu : ∀ i, Measurable (u i)) (hunit : ∀ ω i, u i ω ∈ Icc 0 1)
    (hmoment : ∀ b : Fin j → ℕ, (∫ ω, ∏ i : Fin j, u i ω ^ b i ∂μ) =
      (∏ i : Fin j, (b i).factorial : ℝ) / rising a (∑ i, b i))
    (m : Fin j → ℕ) :
    (∫ ω, ∏ i : Fin j, (1 - u i ω) ^ m i ∂μ) = momentFactor j a m := by
  classical
  let c := fun b : (i : Fin j) → Fin (m i + 1) =>
    (-1 : ℝ) ^ (∑ i : Fin j, (b i).val) * ∏ i : Fin j, ((m i).choose (b i).val : ℝ)
  have he (ω : Ω) : (∏ i : Fin j, (1 - u i ω) ^ m i) =
      ∑ b : (i : Fin j) → Fin (m i + 1), c b * ∏ i : Fin j, u i ω ^ (b i).val := by
    calc
      _ = ∏ i : Fin j, ∑ b : Fin (m i + 1), (-u i ω) ^ b.val * ((m i).choose b.val : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Fin.sum_univ_eq_sum_range (fun b => (-u i ω) ^ b * ((m i).choose b : ℝ)),
          show 1 - u i ω = -u i ω + 1 by ring, add_pow]
        simp
      _ = _ := by
        rw [Fintype.prod_sum (κ := fun i : Fin j => Fin (m i + 1))]
        apply Finset.sum_congr rfl
        intro b _
        simp only [c, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [show -u i ω = (-1 : ℝ) * u i ω by ring, mul_pow]
        ring
  have hi (b : (i : Fin j) → Fin (m i + 1)) :
      Integrable (fun ω => c b * ∏ i : Fin j, u i ω ^ (b i).val) μ :=
    (integrable_monomial u hu hunit (fun i => (b i).val)).const_mul (c b)
  simp_rw [he]
  rw [integral_finsetSum _ (fun b _ => hi b)]
  simp_rw [integral_const_mul, hmoment]
  unfold momentFactor
  apply Finset.sum_congr rfl
  intro b _
  simp only [c, Finset.prod_mul_distrib]
  ring

private theorem series_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {j : ℕ} {a r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (u : Fin j → Ω → ℝ) (hu : ∀ i, Measurable (u i)) (hunit : ∀ ω i, u i ω ∈ Icc 0 1)
    (hmoment : ∀ b : Fin j → ℕ, (∫ ω, ∏ i : Fin j, u i ω ^ b i ∂μ) =
      (∏ i : Fin j, (b i).factorial : ℝ) / rising a (∑ i, b i)) :
    Tendsto (fun M : ℕ => ∑ m : Fin j → Fin (M + 1),
      (∏ i : Fin j, (Nat.centralBinom (m i).val : ℝ) * (r / 4) ^ (m i).val) *
      momentFactor j a (fun i => (m i).val)) atTop
      (𝓝 (∫ ω, ∏ i : Fin j, (1 - r * (1 - u i ω)) ^ (-(1 / 2) : ℝ) ∂μ)) := by
  classical
  let F := fun (M : ℕ) (ω : Ω) => ∑ m : Fin j → Fin (M + 1),
    ∏ i : Fin j, (Nat.centralBinom (m i).val : ℝ) * (r * (1 - u i ω) / 4) ^ (m i).val
  have hnonneg (ω : Ω) (i : Fin j) : 0 ≤ r * (1 - u i ω) :=
    mul_nonneg hr (sub_nonneg.mpr (hunit ω i).2)
  have hle (ω : Ω) (i : Fin j) : r * (1 - u i ω) ≤ r := by
    have := (hunit ω i).1
    nlinarith
  have hlim : Tendsto (fun M : ℕ => ∫ ω, F M ω ∂μ) atTop
      (𝓝 (∫ ω, ∏ i : Fin j, (1 - r * (1 - u i ω)) ^ (-(1 / 2) : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 / (1 - r)) ^ j) ?_ ?_ (integrable_const _) ?_
    · apply Eventually.of_forall
      intro M
      refine (Finset.measurable_sum _ fun m _ => Finset.measurable_prod _ fun i _ => ?_).aestronglyMeasurable
      exact measurable_const.mul ((((measurable_const.sub (hu i)).const_mul _).div_const _).pow_const _)
    · apply Eventually.of_forall
      intro M
      apply Eventually.of_forall
      intro ω
      rw [show F M ω = ∏ i : Fin j, ∑ n : Fin (M + 1),
        (Nat.centralBinom n.val : ℝ) * (r * (1 - u i ω) / 4) ^ n.val from
          (Fintype.prod_sum (κ := fun _ : Fin j => Fin (M + 1)) fun i n =>
            (Nat.centralBinom n.val : ℝ) * (r * (1 - u i ω) / 4) ^ n.val).symm]
      have hpos (i : Fin j) : 0 ≤ ∑ n : Fin (M + 1),
          (Nat.centralBinom n.val : ℝ) * (r * (1 - u i ω) / 4) ^ n.val := by
        apply Finset.sum_nonneg
        intro n _
        have := hnonneg ω i
        positivity
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hpos i),
        show (1 / (1 - r)) ^ j = ∏ _i : Fin j, 1 / (1 - r) by simp]
      exact Finset.prod_le_prod (fun i _ => hpos i) fun i _ =>
        half_binomial_partial_le (hnonneg ω i) (hle ω i) hr' M
    · exact Eventually.of_forall fun ω => half_binomial_rectangular _
        (hnonneg ω) (fun i => (hle ω i).trans_lt hr')
  have he (M : ℕ) : (∫ ω, F M ω ∂μ) = ∑ m : Fin j → Fin (M + 1),
      (∏ i : Fin j, (Nat.centralBinom (m i).val : ℝ) * (r / 4) ^ (m i).val) *
      momentFactor j a (fun i => (m i).val) := by
    have hp (ω : Ω) (m : Fin j → Fin (M + 1)) :
        (∏ i : Fin j, (Nat.centralBinom (m i).val : ℝ) *
          (r * (1 - u i ω) / 4) ^ (m i).val) =
        (∏ i : Fin j, (Nat.centralBinom (m i).val : ℝ) * (r / 4) ^ (m i).val) *
          ∏ i : Fin j, (1 - u i ω) ^ (m i).val := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [show r * (1 - u i ω) / 4 = r / 4 * (1 - u i ω) by ring, mul_pow, mul_assoc]
    have hme (i : Fin j) : Measurable (fun ω => 1 - u i ω) := measurable_const.sub (hu i)
    have hco (ω : Ω) (i : Fin j) : 1 - u i ω ∈ Icc 0 1 := by
      constructor <;> linarith [(hunit ω i).1, (hunit ω i).2]
    dsimp only [F]
    simp_rw [hp]
    rw [integral_finsetSum _ (fun (m : Fin j → Fin (M + 1)) _ =>
      (integrable_monomial _ hme hco (fun i => (m i).val)).const_mul _)]
    simp_rw [integral_const_mul, expand_moments a u hu hunit hmoment]
  simpa only [he] using hlim

open Finset

private def tailCount (l s : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (s + 1), (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) * (s.choose (l + t + 1) : ℤ)

private theorem tailCount_first (l : ℕ) : tailCount l (l + 1) = 1 := by
  unfold tailCount
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 < l + t + 1)]
    simp
  · simp

private theorem tailCount_step {l s : ℕ} (h : l < s) : tailCount l (s + 1) = tailCount l s := by
  unfold tailCount
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : s + 1 < l + (s + 1) + 1)]
  simp only [Int.natCast_zero, mul_zero, add_zero]
  simp_rw [Nat.choose_succ_succ', Int.natCast_add, mul_add, Finset.sum_add_distrib]
  suffices hzero : (∑ t ∈ Finset.range (s + 1), (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) *
      (s.choose (l + t) : ℤ)) = 0 by rw [hzero, zero_add]
  have hterm (t : ℕ) : (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) * (s.choose (l + t) : ℤ) =
      (s.choose l : ℤ) * ((-1 : ℤ) ^ t * ((s - l).choose t : ℤ)) := by
    have hc := Nat.choose_mul (n := s) (k := l + t) (s := l) (by omega)
    rw [Nat.add_sub_cancel_left] at hc
    have hc' := congrArg (fun n : ℕ => (n : ℤ)) hc
    push_cast at hc'
    calc
      _ = (-1 : ℤ) ^ t * ((s.choose (l + t) : ℤ) * ((l + t).choose l : ℤ)) := by ring
      _ = _ := by rw [hc']; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hr : (∑ t ∈ Finset.range (s + 1), (-1 : ℤ) ^ t * ((s-l).choose t : ℤ)) =
      ∑ t ∈ Finset.range (s-l+1), (-1 : ℤ) ^ t * ((s-l).choose t : ℤ) := by
    symm
    have hs : Finset.range (s-l+1) ⊆ Finset.range (s+1) := Finset.range_mono (Nat.add_le_add_right (Nat.sub_le _ _) 1)
    apply Finset.sum_subset hs
    intro t ht hnt
    simp only [Finset.mem_range] at ht hnt
    rw [Nat.choose_eq_zero_of_lt (by omega : s-l < t)]
    simp
  rw [hr]
  have ha := add_pow (-1 : ℤ) 1 (s - l)
  have hn : s - l ≠ 0 := by omega
  simp [zero_pow hn] at ha
  rw [← ha, mul_zero]

private theorem tailCount_answer (l s : ℕ) :
    tailCount l s = if l < s then 1 else 0 := by
  induction s with
  | zero => simp [tailCount]
  | succ s ih =>
    by_cases h : l < s
    · rw [tailCount_step h, ih, if_pos h, if_pos (by omega : l < s+1)]
    · by_cases he : s = l
      · subst s
        rw [tailCount_first, if_pos (by omega : l < l+1)]
      · rw [if_neg (by omega : ¬ l < s+1)]
        apply Finset.sum_eq_zero
        intro t ht
        rw [Nat.choose_eq_zero_of_lt (by omega : s+1 < l + t + 1)]
        simp

private theorem countSubsets {V : Type*} [Fintype V] [DecidableEq V] (E : Finset V) (j : ℕ) :
    (∑ A ∈ (univ : Finset V).powersetCard j, if A ⊆ E then (1 : ℤ) else 0) =
      (E.card.choose j : ℤ) := by
  classical
  rw [← Finset.sum_filter]
  have h : ((univ : Finset V).powersetCard j).filter (fun A => A ⊆ E) =
      E.powersetCard j := by
    ext A
    simp [Finset.mem_powersetCard, and_comm]
  rw [h]
  simp

private theorem thresholdCount {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset V) (l : ℕ) :
    (if l < E.card then (1 : ℤ) else 0) =
      ∑ t ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ t * ((l + t).choose l : ℤ) *
        ∑ A ∈ (univ : Finset V).powersetCard (l + t + 1), if A ⊆ E then (1 : ℤ) else 0 := by
  classical
  simp_rw [countSubsets]
  rw [← tailCount_answer]
  unfold tailCount
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Finset.card_le_univ E) 1))
  intro t ht hv
  have ht' : E.card < l + t + 1 := by
    simp only [Finset.mem_range] at hv
    omega
  rw [Nat.choose_eq_zero_of_lt ht']
  simp

private theorem thresholdCountIcc {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset V) (k : ℕ) (hk : 0 < k) :
    (if E.card < k then (1 : ℝ) else 0) =
      1 + ∑ j ∈ Finset.Icc k (Fintype.card V),
        (-1 : ℝ) ^ (j + k - 1) * ((j - 1).choose (k - 1) : ℝ) *
          ∑ A ∈ (Finset.univ : Finset V).powersetCard j, if A ⊆ E then 1 else 0 := by
  classical
  have h := congrArg (fun z : ℤ => (z : ℝ)) (thresholdCount E (k - 1))
  push_cast at h
  have hterm (t : ℕ) :
      (-1 : ℝ) ^ ((k + t) + k - 1) * (((k + t) - 1).choose (k - 1) : ℝ) *
        (∑ A ∈ (Finset.univ : Finset V).powersetCard (k + t), if A ⊆ E then 1 else 0) =
      -((-1 : ℝ) ^ t * (((k - 1) + t).choose (k - 1) : ℝ) *
        ∑ A ∈ (Finset.univ : Finset V).powersetCard ((k - 1) + t + 1), if A ⊆ E then 1 else 0) := by
    rw [show (k + t) + k - 1 = t + (2 * (k - 1) + 1) by omega,
      pow_add, pow_succ, pow_mul,
      show (k + t) - 1 = (k - 1) + t by omega,
      show (k - 1) + t + 1 = k + t by omega]
    norm_num
  have hs : (∑ j ∈ Finset.Icc k (Fintype.card V),
        (-1 : ℝ) ^ (j + k - 1) * ((j - 1).choose (k - 1) : ℝ) *
          ∑ A ∈ (Finset.univ : Finset V).powersetCard j, if A ⊆ E then 1 else 0) =
      ∑ t ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℝ) ^ ((k + t) + k - 1) * (((k + t) - 1).choose (k - 1) : ℝ) *
          (∑ A ∈ (Finset.univ : Finset V).powersetCard (k + t), if A ⊆ E then 1 else 0) := by
    let s := (Finset.range (Fintype.card V + 1)).filter (fun t => k + t ≤ Fintype.card V)
    calc
      _ = ∑ t ∈ s,
        (-1 : ℝ) ^ ((k + t) + k - 1) * (((k + t) - 1).choose (k - 1) : ℝ) *
          (∑ A ∈ (Finset.univ : Finset V).powersetCard (k + t), if A ⊆ E then 1 else 0) := by
        symm
        refine Finset.sum_bij (fun t _ => k + t) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht
          simp only [s, mem_filter, Finset.mem_range] at ht
          exact Finset.mem_Icc.mpr ⟨by omega, ht.2⟩
        · intro t _ u _ hu
          omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          refine ⟨j - k, ?_, by omega⟩
          simp only [s, mem_filter, Finset.mem_range]
          omega
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro t ht hnt
        have hlarge : Fintype.card V < k + t := by simp [ht] at hnt; omega
        have hzero : (Finset.univ : Finset V).powersetCard (k + t) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simpa using hlarge)
        rw [hzero]
        simp
  rw [hs]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← h]
  by_cases he : E.card < k
  · have : ¬ k - 1 < E.card := by omega
    simp [he, this]
  · have : k - 1 < E.card := by omega
    simp [he, this]

private def jointEvent {d : ℕ} (A : Finset (Fin d)) (x : ℝ) :
    Set (sphere (0 : Ambient d) 1) := {u | ∀ i ∈ A, x < |u.val i|}

private theorem jointEvent_measurable {d : ℕ} (A : Finset (Fin d)) (x : ℝ) :
    MeasurableSet (jointEvent A x) := by
  have h : jointEvent A x = ⋂ i ∈ A, {u : sphere (0 : Ambient d) 1 | x < |u.val i|} := by
    ext u
    simp [jointEvent]
  rw [h]
  exact MeasurableSet.biInter (Finset.countable_toSet A) fun i _ =>
    measurableSet_lt measurable_const (by fun_prop)

private theorem cdfEvent_measurable (d k : ℕ) (x : ℝ) :
    MeasurableSet {u : sphere (0 : Ambient d) 1 | exceeds d u.val x < k} := by
  classical
  have he : {u : sphere (0 : Ambient d) 1 | exceeds d u.val x < k} =
      (⋃ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, jointEvent A x)ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
    have hf : ¬ exceeds d u.val x < k ↔
        ∃ A, A ∈ (Finset.univ : Finset (Fin d)).powersetCard k ∧ u ∈ jointEvent A x := by
      rw [not_lt]
      unfold exceeds
      constructor
      · intro hu
        obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq hu
        exact ⟨A, by simp [Finset.mem_powersetCard, hc], fun i hi => (mem_filter.mp (hA hi)).2⟩
      · rintro ⟨A, hA, hu⟩
        rw [← (Finset.mem_powersetCard.mp hA).2]
        exact Finset.card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hu i hi⟩
    simp only [exists_prop, ← hf, not_not]

  rw [he]
  exact (MeasurableSet.biUnion (Finset.countable_toSet _) fun A _ => jointEvent_measurable A x).compl

private theorem cdf_of_joint_limits (d k : ℕ) (hk : 0 < k) (x : ℝ)
    (htotal : (volume : Measure (Ambient d)).toSphere.real Set.univ ≠ 0)
    (hjoint : ∀ A : Finset (Fin d), k ≤ A.card →
      Tendsto (fun M => jointPartial d A.card M (x ^ 2)) atTop
        (𝓝 ((volume : Measure (Ambient d)).toSphere.real (jointEvent A x) /
          (volume : Measure (Ambient d)).toSphere.real Set.univ))) :
    Tendsto (fun M => cdfPartial d k M x) atTop (𝓝 (cdf d k x)) := by
  classical
  let σ : Measure (sphere (0 : Ambient d) 1) := (volume : Measure (Ambient d)).toSphere
  let w := fun j : ℕ => (-1 : ℝ) ^ (j + k - 1) * ((j - 1).choose (k - 1) : ℝ)
  let c := fun j : ℕ => (Finset.univ : Finset (Fin d)).powersetCard j
  let B : Set (sphere (0 : Ambient d) 1) := {u | exceeds d u.val x < k}
  let f := fun A : Finset (Fin d) => (jointEvent A x).indicator (fun _ => (1 : ℝ))
  have hpt (u : sphere (0 : Ambient d) 1) :
      B.indicator (fun _ => (1 : ℝ)) u =
        1 + ∑ j ∈ Finset.Icc k d, w j * ∑ A ∈ c j, f A u := by
    have h := thresholdCountIcc (Finset.univ.filter fun i : Fin d => x < |u.val i|) k hk
    have he (A : Finset (Fin d)) : A ⊆ Finset.univ.filter (fun i : Fin d => x < |u.val i|) ↔
        u ∈ jointEvent A x := by simp [Finset.subset_iff, jointEvent]
    simp_rw [he] at h
    simpa only [B, w, c, f, indicator, exceeds, Fintype.card_fin, mem_ofPred_eq] using h
  have hf (A : Finset (Fin d)) : Integrable (f A) σ :=
    (integrable_const _).indicator (jointEvent_measurable A x)
  have hsum (j : ℕ) : Integrable (fun u => w j * ∑ A ∈ c j, f A u) σ :=
    (integrable_finsetSum _ (fun A _ => hf A)).const_mul _
  have hB : cdf d k x = 1 + ∑ j ∈ Finset.Icc k d,
      w j * ∑ A ∈ c j, σ.real (jointEvent A x) / σ.real Set.univ := by
    have he := integral_congr_ae (μ := σ) (Eventually.of_forall hpt)
    rw [integral_indicator (cdfEvent_measurable d k x),
      integral_const, integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hsum j)),
      integral_const, integral_finsetSum _ (fun j _ => hsum j)] at he
    simp only [smul_eq_mul, mul_one] at he
    simp_rw [integral_const_mul, integral_finsetSum _ (fun A _ => hf A)] at he
    have hfa (A : Finset (Fin d)) : ∫ u, f A u ∂σ = σ.real (jointEvent A x) := by
      simp only [f, integral_indicator (jointEvent_measurable A x), integral_const,
        smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    simp_rw [hfa, measureReal_def, Measure.restrict_apply_univ] at he
    change σ.real B / σ.real Set.univ = _
    rw [show σ.real B = σ.real Set.univ + ∑ j ∈ Finset.Icc k d,
      w j * ∑ A ∈ c j, σ.real (jointEvent A x) by exact he,
      add_div, div_self htotal, Finset.sum_div]
    simp_rw [mul_div_assoc, Finset.sum_div]
  have hstart (M : ℕ) : cdfPartial d k M x =
      1 + ∑ j ∈ Finset.Icc k d, w j * ∑ A ∈ c j, jointPartial d A.card M (x ^ 2) := by
    unfold cdfPartial
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h (A : Finset (Fin d)) (hA : A ∈ c j) : A.card = j := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_congr rfl (fun A hA => congrArg (fun l => jointPartial d l M (x ^ 2)) (h A hA)),
      Finset.sum_const, nsmul_eq_mul, show (c j).card = d.choose j by simp [c], mul_assoc]
  simp_rw [hstart, hB]
  apply tendsto_const_nhds.add
  apply tendsto_finsetSum
  intro j hj
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro A hA
  apply hjoint
  rw [(Finset.mem_powersetCard.mp hA).2]
  exact (Finset.mem_Icc.mp hj).1


private noncomputable def gammaRaw (d : ℕ) : Measure (coords d) :=
  volume.withDensity (fun y => ∏ i : Fin d, gammaWeight (1 / 2) (y i))

private def allAbove {d : ℕ} (A : Finset (Fin d)) (p : ℝ) : Set (coords d) :=
  {y | ∀ i ∈ A, p * coordTotal y < y i}

private theorem allAbove_measurable {d : ℕ} (A : Finset (Fin d)) (p : ℝ) :
    MeasurableSet (allAbove A p) := by
  have he : allAbove A p = ⋂ i ∈ A, {y : coords d | p * coordTotal y < y i} := by
    ext y
    simp [allAbove]
  rw [he]
  refine MeasurableSet.biInter A.countable_toSet fun i _ =>
    measurableSet_lt ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).const_mul p)
      (measurable_pi_apply i)

private theorem gammaRaw_mass (d : ℕ) :
    gammaRaw d Set.univ = ENNReal.ofReal ((Real.sqrt Real.pi) ^ d) := by
  unfold gammaRaw
  rw [← coordinateSquares_map d, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fin_product
    (fun _ => gaussWeight) (fun _ => gaussWeight_measurable)]
  simp only [gaussWeight_lintegral, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (Real.sqrt_nonneg _) _).symm

private def sqCoords {d : ℕ} (v : Ambient d) : coords d := fun i => v i ^ 2

private theorem sqCoords_total {d : ℕ} (v : Ambient d) : coordTotal (sqCoords v) = ‖v‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq v).symm

private theorem gauss_sphere_factor {d : ℕ} (hd : 0 < d) (B : Set (coords d))
    (hB : MeasurableSet B) (U : Set (sphere (0 : Ambient d) 1)) (hU : MeasurableSet U)
    (hconic : ∀ (u : sphere (0 : Ambient d) 1) (r : Ioi (0 : ℝ)),
      sqCoords (r.val • u.val) ∈ B ↔ u ∈ U) :
    gammaRaw d B = (volume : Measure (Ambient d)).toSphere U *
      ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r.val ^ 2))) ∂Measure.volumeIoiPow (d - 1) := by
  let : Nontrivial (Ambient d) := by
    rw [← not_subsingleton_iff_nontrivial, ← Module.finrank_zero_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd.ne'
  let W := fun v : Ambient d => ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2)))
  let H := fun v : Ambient d => (sqCoords ⁻¹' B).indicator W v
  let X := U.indicator (fun _ => (1 : ℝ≥0∞))
  let R := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (-(r.val ^ 2)))
  have hsq : Measurable (fun (y : coords d) i => (y i) ^ 2) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).pow_const _
  have hprod (y : coords d) : ∏ i, gaussWeight (y i) = W (toLp 2 y) := by
    unfold W
    simp only [gaussWeight, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]
  have hweighted : gammaRaw d B = ∫⁻ v, H v := by
    unfold gammaRaw
    rw [← coordinateSquares_map d, Measure.map_apply hsq hB, withDensity_apply _ (hB.preimage hsq),
      ← lintegral_indicator (hB.preimage hsq)]
    rw [← (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph.measurableEmbedding]
    apply lintegral_congr
    intro y
    change ( (fun (z : coords d) i => z i ^ 2) ⁻¹' B).indicator (fun z => ∏ i, gaussWeight (z i)) y = _
    by_cases hy : sqCoords (toLp 2 y) ∈ B
    · rw [indicator_of_mem (show y ∈ (fun (z : coords d) i => z i ^ 2) ⁻¹' B from hy),
        show H (toLp 2 y) = W (toLp 2 y) from
          indicator_of_mem (show toLp 2 y ∈ sqCoords ⁻¹' B from hy) W]
      exact hprod y
    · rw [indicator_of_notMem (show y ∉ (fun (z : coords d) i => z i ^ 2) ⁻¹' B from hy)]
      exact (indicator_of_notMem (show toLp 2 y ∉ sqCoords ⁻¹' B from hy) W).symm
  have hp (u : sphere (0 : Ambient d) 1) (r : Ioi (0 : ℝ)) :
      H (r.val • u.val) = X u * R r := by
    have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.prop
    have hr : 0 < r.val := r.prop
    by_cases hx : u ∈ U
    · have hpre : r.val • u.val ∈ sqCoords ⁻¹' B := (hconic u r).mpr hx
      simp only [H, X, R, W, indicator_of_mem hpre, indicator_of_mem hx, one_mul, norm_smul,
        Real.norm_of_nonneg hr.le, hu, mul_one]
    · have hpre : r.val • u.val ∉ sqCoords ⁻¹' B := mt (hconic u r).mp hx
      simp [H, X, indicator_of_notMem hpre, indicator_of_notMem hx]
  rw [hweighted, polarFactors volume H X R (measurable_const.indicator hU) (by dsimp only [R]; fun_prop) hp,
    finrank_euclideanSpace_fin]
  simp [X, R, lintegral_indicator_const hU]

private theorem spherical_nonzero {d : ℕ} (hd : 0 < d) :
    (volume : Measure (Ambient d)).toSphere.real Set.univ ≠ 0 := by
  let : Nontrivial (Ambient d) := by
    rw [← not_subsingleton_iff_nontrivial, ← Module.finrank_zero_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact hd.ne'
  rw [measureReal_def]
  exact ENNReal.toReal_ne_zero.mpr ⟨by
    exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (volume : Measure (Ambient d))),
    measure_ne_top _ _⟩

private theorem gammaRaw_allAbove {d : ℕ} (A : Finset (Fin d)) (p : ℝ) :
    gammaRaw d (allAbove A p) =
      ∫⁻ y in shiftedCone A p, ENNReal.ofReal
        (Real.exp (-coordTotal y) * ∏ i : Fin d, y i ^ (-(1 / 2) : ℝ)) := by
  unfold gammaRaw
  rw [withDensity_apply _ (allAbove_measurable A p)]
  simp_rw [gammaWeight_prod (fun _ => (1 / 2 : ℝ)),
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, lintegral_indicator
      (measurable_positiveCone d), Measure.restrict_restrict (measurable_positiveCone d)]
  rfl

private theorem sphere_joint_ratio {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) {x : ℝ} (hx : 0 ≤ x) :
    (volume : Measure (Ambient d)).toSphere.real (jointEvent A x) /
      (volume : Measure (Ambient d)).toSphere.real Set.univ =
      (gammaRaw d (allAbove A (x ^ 2))).toReal / (Real.sqrt Real.pi) ^ d := by
  let σ : Measure (sphere (0 : Ambient d) 1) := (volume : Measure (Ambient d)).toSphere
  let K := ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r.val ^ 2))) ∂Measure.volumeIoiPow (d - 1)
  have he := gauss_sphere_factor hd (allAbove A (x ^ 2)) (allAbove_measurable A _)
    (jointEvent A x) (jointEvent_measurable A _) (by
      intro u r
      change (∀ i ∈ A, x ^ 2 * coordTotal (sqCoords (r.val • u.val)) < (r.val * u.val i) ^ 2) ↔ _
      rw [sqCoords_total, norm_smul, Real.norm_of_nonneg r.prop.out.le,
        mem_sphere_zero_iff_norm.mp u.prop, mul_one]
      unfold jointEvent
      simp only [mem_ofPred_eq, mul_pow]
      apply forall₂_congr
      intro i hi
      have hr : 0 < r.val := r.prop
      rw [mul_comm (x ^ 2), mul_lt_mul_iff_right₀ (sq_pos_of_pos hr), ← sq_abs (u.val i)]
      exact sq_lt_sq₀ hx (abs_nonneg _))
  have htotal := gauss_sphere_factor hd Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    (fun _ _ => by simp)
  have h1 := congrArg ENNReal.toReal he
  have h2 := congrArg ENNReal.toReal htotal
  simp only [gammaRaw_mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (pow_nonneg (Real.sqrt_nonneg _) _), ← measureReal_def] at h1 h2
  change ((gammaRaw d) (allAbove A (x ^ 2))).toReal = σ.real (jointEvent A x) * K.toReal at h1
  change (Real.sqrt Real.pi) ^ d = σ.real Set.univ * K.toReal at h2
  rw [h1]
  apply (div_eq_div_iff (spherical_nonzero hd) (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _).ne').mpr
  rw [h2]
  ring


private noncomputable def kernel {d : ℕ} (A : Finset (Fin d)) (r : ℝ) (z : coords d) : ℝ :=
  ∏ i : Fin A.card, (1 - r * (1 - z (selectedIndex A i).val)) ^ (-(1 / 2) : ℝ)

private theorem kernel_measurable {d : ℕ} (A : Finset (Fin d)) (r : ℝ) :
    Measurable (kernel A r) := by
  unfold kernel
  refine Finset.measurable_prod _ fun i _ => ?_
  let k := (selectedIndex A i).val
  have h₁ : Measurable (fun z : coords d => 1 - z k) :=
    measurable_const.sub (measurable_pi_apply k)
  have h₂ : Measurable (fun z : coords d => r * (1 - z k)) := h₁.const_mul r
  have h₃ : Measurable (fun z : coords d => 1 - r * (1 - z k)) := measurable_const.sub h₂
  exact h₃.pow_const (-(1 / 2) : ℝ)

private theorem kernel_nonneg {d : ℕ} (A : Finset (Fin d)) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (z : coords d) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ kernel A r z := by
  unfold kernel
  apply Finset.prod_nonneg
  intro i _
  apply Real.rpow_nonneg
  have := mul_nonneg hr (hz (selectedIndex A i).val).1
  linarith

private theorem shift_weight {d : ℕ} (A : Finset (Fin d)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqp : q + (A.card : ℝ) * p = 1)
    (y : coords d) (hy : y ∈ positiveCone d) (hd : 0 < d) :
    Real.exp (-coordTotal (shiftMap A p q y)) *
        (∏ i : Fin d, (shiftMap A p q y i) ^ (-(1 / 2) : ℝ)) =
      (q ^ (-(((d - A.card : ℕ) : ℝ) / 2)) * (p + q) ^ (-((A.card : ℝ) / 2))) *
        (Real.exp (-coordTotal y) * coordTotal y ^ (-((A.card : ℝ) / 2)) *
          ∏ i : Fin d, y i ^ baseWeight A i) *
        kernel A (q / (p + q)) (fun i => y i / coordTotal y) := by
  classical
  let S := coordTotal y
  let h := p + q
  let r := q / h
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : 0 < S := Finset.sum_pos (fun i _ => hy i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hpos (i : Fin d) : 0 < y i := hy i
  have hf (i : Fin d) :
      0 < 1 - r * (1 - y i / S) := by
    have hr : r < 1 := (div_lt_one hh).mpr (by dsimp [h]; linarith)
    have hnon := mul_nonneg (div_nonneg hq.le hh.le) (div_nonneg (hpos i).le hs.le)
    linarith
  have hmap (i : Fin d) :
      shiftMap A p q y i = if i ∈ A then S * h * (1 - r * (1 - y i / S)) else q * y i := by
    rw [shiftMap_apply _ _ _ hq.ne']
    by_cases hi : i ∈ A
    · simp only [shiftDirection, hi, if_true]
      change q * y i + p * S = _
      dsimp only [r, h]
      field_simp [hs.ne', hh.ne']
      ring
    · simp [shiftDirection, hi]
  have hprodA : (∏ i ∈ A, (shiftMap A p q y i) ^ (-(1 / 2) : ℝ)) =
      S ^ (-((A.card : ℝ) / 2)) * h ^ (-((A.card : ℝ) / 2)) *
        kernel A r (fun i => y i / S) := by
    have hi (i : Fin d) (hi : i ∈ A) :
        shiftMap A p q y i ^ (-(1 / 2) : ℝ) =
          S ^ (-(1 / 2) : ℝ) * h ^ (-(1 / 2) : ℝ) *
            (1 - r * (1 - y i / S)) ^ (-(1 / 2) : ℝ) := by
      rw [hmap, if_pos hi, Real.mul_rpow (mul_nonneg hs.le hh.le) (hf i).le,
        Real.mul_rpow hs.le hh.le]
    rw [Finset.prod_congr rfl hi, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    have hmul : (-(1 / 2) : ℝ) * (A.card : ℝ) = -((A.card : ℝ) / 2) := by ring
    rw [hmul]
    congr 1
    exact (Finset.prod_coe_sort A (fun i => (1 - r * (1 - y i / S)) ^ (-(1 / 2) : ℝ))).symm.trans
      ((selectedIndex A).prod_comp (fun i : A => (1 - r * (1 - y i.val / S)) ^ (-(1 / 2) : ℝ))).symm
  have hprodAc : (∏ i ∈ Aᶜ, (shiftMap A p q y i) ^ (-(1 / 2) : ℝ)) =
      q ^ (-(((d - A.card : ℕ) : ℝ) / 2)) * ∏ i : Fin d, y i ^ baseWeight A i := by
    have hi (i : Fin d) (hi : i ∈ Aᶜ) :
        shiftMap A p q y i ^ (-(1 / 2) : ℝ) =
          q ^ (-(1 / 2) : ℝ) * y i ^ (-(1 / 2) : ℝ) := by
      rw [hmap, if_neg (Finset.mem_compl.mp hi), Real.mul_rpow hq.le (hpos i).le]
    rw [Finset.prod_congr rfl hi, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_compl, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have hm : (-(1 / 2) : ℝ) * ((d - A.card : ℕ) : ℝ) = -(((d - A.card : ℕ) : ℝ) / 2) := by ring
    rw [hm]
    have h' (i : Fin d) : y i ^ baseWeight A i =
        if i ∈ Aᶜ then y i ^ (-(1 / 2) : ℝ) else 1 := by
      by_cases hi : i ∈ A <;> simp [baseWeight, hi]
    simp_rw [h', Fintype.prod_ite_mem]
  rw [shiftMap_total _ _ _ hq.ne' hqp, ← Finset.prod_mul_prod_compl A, hprodA, hprodAc]
  change Real.exp (-S) * _ = q ^ _ * h ^ _ * _ * kernel A r _
  ring

private theorem gamma_algebra {d : ℕ} (hd : 0 < d) (A : Finset (Fin d))
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q ^ (d - 1) * (q ^ (-(((d - A.card : ℕ) : ℝ) / 2)) *
        (p + q) ^ (-((A.card : ℝ) / 2))) *
        (angularMass A).toReal * Real.Gamma ((d : ℝ) / 2) / ((Real.sqrt Real.pi) ^ d) =
      (Real.Gamma ((d : ℝ) / 2) / ((Real.sqrt Real.pi) ^ A.card * Real.Gamma (shape A))) *
        q ^ (shape A - 1) * (p + q) ^ (-((A.card : ℝ) / 2)) := by
  have hda : A.card ≤ d := by simpa using Finset.card_le_univ A
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hΓ := Real.Gamma_pos_of_pos (shape_pos hd A)
  have he : (((d - 1 : ℕ) : ℝ) + -(((d - A.card : ℕ) : ℝ) / 2)) = shape A - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_sub hda]
    unfold shape
    push_cast
    ring
  have hπ' : (Real.sqrt Real.pi) ^ d =
      (Real.sqrt Real.pi) ^ (d - A.card) * (Real.sqrt Real.pi) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hda]
  rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hq, he, angularMass, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (pow_nonneg hπ.le _), ENNReal.toReal_ofReal hΓ.le, hπ']
  field_simp

private theorem joint_as_angle {d : ℕ} (hd : 0 < d) (A : Finset (Fin d)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqp : q + (A.card : ℝ) * p = 1) :
    (gammaRaw d (allAbove A p)).toReal / (Real.sqrt Real.pi) ^ d =
      (Real.Gamma ((d : ℝ) / 2) / ((Real.sqrt Real.pi) ^ A.card * Real.Gamma (shape A))) *
        q ^ (shape A - 1) * (p + q) ^ (-((A.card : ℝ) / 2)) *
        (∫ u, kernel A (q / (p + q)) (pCoord u) ∂angleMeasure A) := by
  let g := fun y : coords d => ENNReal.ofReal (kernel A (q / (p + q)) y)
  let K := q ^ (-(((d - A.card : ℕ) : ℝ) / 2)) * (p + q) ^ (-((A.card : ℝ) / 2))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg (by positivity) _)
  have hge : 0 ≤ q / (p + q) := by positivity
  have hglt : q / (p + q) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hg : Measurable g := (kernel_measurable A _).ennreal_ofReal
  have ha : (d : ℝ) + (∑ i, baseWeight A i) + (-((A.card : ℝ) / 2)) = (d : ℝ) / 2 := by
    rw [weight_sum, shape]
    ring
  have hD := positive_polar hd (baseWeight A) (-((A.card : ℝ) / 2))
    (show 0 < _ by rw [ha]; positivity) g hg
  rw [ha, ← lintegral_subtype_comap (measurable_positiveSurface d)] at hD
  change _ = (∫⁻ u, angularWeight (baseWeight A) u * g (pCoord u) ∂positiveHaar d) *
      ENNReal.ofReal (Real.Gamma ((d : ℝ) / 2)) at hD
  have hfactor :
      gammaRaw d (allAbove A p) =
        ENNReal.ofReal (q ^ (d - 1)) * ENNReal.ofReal K *
          ((∫⁻ u, angularWeight (baseWeight A) u * g (pCoord u) ∂positiveHaar d) *
            ENNReal.ofReal (Real.Gamma ((d : ℝ) / 2))) := by
    rw [gammaRaw_allAbove, shifted_lintegral _ _ _ hd hp.le hq hqp, mul_assoc]
    rw [← hD]
    congr 1
    rw [← lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun (measurable_positiveCone d)
    intro y hy
    dsimp only
    rw [shift_weight A hp hq hqp y hy hd]
    have hy' (i : Fin d) : 0 < y i := hy i
    have hs : 0 < coordTotal y := Finset.sum_pos (fun i _ => hy' i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hprod : 0 ≤ ∏ i : Fin d, y i ^ baseWeight A i :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hy' i).le _)
    have hweight : 0 ≤ Real.exp (-coordTotal y) * coordTotal y ^ (-((A.card : ℝ) / 2)) *
        ∏ i : Fin d, y i ^ baseWeight A i :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _)) hprod
    rw [ENNReal.ofReal_mul (mul_nonneg hK hweight), ENNReal.ofReal_mul hK, mul_assoc]
  have hm := integral_toReal (μ := angleMeasure A)
    (hg.comp (pCoord_measurable d)).aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  change (∫ u, (g (pCoord u)).toReal ∂angleMeasure A) = _ at hm
  have hgto (u : PositiveUnit d) : (g (pCoord u)).toReal = kernel A (q / (p + q)) (pCoord u) :=
    ENNReal.toReal_ofReal (kernel_nonneg A hge hglt _ (pCoord_unit u))
  simp_rw [hgto] at hm
  rw [angle_lintegral _ _ (hg.comp (pCoord_measurable d)), ENNReal.toReal_mul, ENNReal.toReal_inv] at hm
  have hmatch :
      (∫⁻ u, angularWeight (baseWeight A) u * g (pCoord u) ∂positiveHaar d).toReal =
        (angularMass A).toReal * (∫ u, kernel A (q / (p + q)) (pCoord u) ∂angleMeasure A) := by
    rw [hm, ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr
      ⟨angularMass_ne_zero hd A, angularMass_ne_top hd A⟩), one_mul]
    rfl
  rw [hfactor]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq.le _), ENNReal.toReal_ofReal hK,
    ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).le, hmatch]
  have hh := gamma_algebra hd A hp hq
  linear_combination hh * (∫ u, kernel A (q / (p + q)) (pCoord u) ∂angleMeasure A)


private theorem shiftedCone_zero {d : ℕ} (A : Finset (Fin d)) :
    shiftedCone A 0 = positiveCone d := by
  ext y
  constructor
  · intro hy
    exact hy.1
  · intro hy
    exact ⟨hy, fun i _ => by simpa using (hy i : 0 < y i)⟩

private theorem shiftedCone_empty {d : ℕ} (A : Finset (Fin d)) {p : ℝ} (hA : 0 < A.card)
    (hp : 1 ≤ (A.card : ℝ) * p) : shiftedCone A p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy, hh⟩
  have hn (i : Fin d) : 0 < y i := hy i
  have hs : 0 ≤ coordTotal y := Finset.sum_nonneg fun i _ => (hn i).le
  have hsum : (∑ i ∈ A, p * coordTotal y) < ∑ i ∈ A, y i :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hA) hh
  have hbound : (∑ i ∈ A, y i) ≤ coordTotal y :=
    Finset.sum_le_sum_of_subset_of_nonneg A.subset_univ (fun i _ _ => (hn i).le)
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  linarith [mul_le_mul_of_nonneg_right hp hs]

private theorem jointPartial_limit {d : ℕ} (hd : 0 < d) (A : Finset (Fin d))
    (hA : 0 < A.card) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun M => jointPartial d A.card M (x ^ 2)) atTop
      (𝓝 ((volume : Measure (Ambient d)).toSphere.real (jointEvent A x) /
        (volume : Measure (Ambient d)).toSphere.real Set.univ)) := by
  classical
  rw [sphere_joint_ratio hd A hx]
  have hs : 0 < (Real.sqrt Real.pi) ^ d := pow_pos (Real.sqrt_pos.2 Real.pi_pos) _
  by_cases hx₀ : x ^ 2 = 0
  · have he : gammaRaw d (allAbove A (x ^ 2)) = gammaRaw d Set.univ := by
      have hset : allAbove (∅ : Finset (Fin d)) 0 = Set.univ := by simp [allAbove]
      rw [hx₀, gammaRaw_allAbove, shiftedCone_zero, ← shiftedCone_zero (∅ : Finset (Fin d)),
        ← gammaRaw_allAbove, hset]
    rw [he, gammaRaw_mass, ENNReal.toReal_ofReal hs.le, div_self hs.ne']
    simpa only [jointPartial, hx₀, or_true, if_true] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)))
  · by_cases hlarge : 1 ≤ (A.card : ℝ) * x ^ 2
    · simp [gammaRaw_allAbove, shiftedCone_empty A hA hlarge, jointPartial, hx₀, hA.ne',
        hlarge]
    · let q : ℝ := 1 - (A.card : ℝ) * x ^ 2
      have hq : 0 < q := sub_pos.mpr (lt_of_not_ge hlarge)
      have hp : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hx₀)
      have hqp : q + (A.card : ℝ) * x ^ 2 = 1 := by dsimp [q]; ring
      rw [joint_as_angle hd A hp hq hqp]
      let : IsFiniteMeasure (angleMeasure A) := angleMeasure_finite hd A
      let r := q / (x ^ 2 + q)
      have hr : 0 ≤ r := by dsimp only [r]; positivity
      have hr' : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      let u := fun (i : Fin A.card) (v : PositiveUnit d) => pCoord v (selectedIndex A i).val
      have hu (i : Fin A.card) : Measurable (u i) :=
        (measurable_pi_apply _).comp (pCoord_measurable d)
      have hb (v : PositiveUnit d) (i : Fin A.card) : u i v ∈ Set.Icc (0 : ℝ) 1 :=
        pCoord_unit v _
      have h := series_of_moments hr hr' u hu hb (selected_moments hd A)
      have hc := h.const_mul
        (Real.Gamma ((d : ℝ) / 2) / ((Real.sqrt Real.pi) ^ A.card * Real.Gamma (shape A)) *
          q ^ (shape A - 1) * (x ^ 2 + q) ^ (-((A.card : ℝ) / 2)))
      simpa only [jointPartial, hA.ne', hx₀, or_self, if_false, ge_iff_le, hlarge,
        shape, q, r, u, kernel, Nat.centralBinom] using hc

theorem OMA.solution : type_of% @OMA.S_mo_6233.main := by
  intro d k hk x hx
  have hd : 0 < d := by omega
  apply cdf_of_joint_limits d k hk.1 x (spherical_nonzero hd)
  intro A hA
  exact jointPartial_limit hd A (by omega) hx.1
