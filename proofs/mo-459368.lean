import OMAStatements.S_mo_459368

namespace OMA_mo_459368

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

open OMA.S_mo_459368

/-! ### Part 1: Spectral diagonalization of `(A * C)ᵀ * (A * C)` -/

private lemma part1 (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin n)
      (Q : Matrix (Fin n) (Fin n) ℝ) (weight : Fin r → ℝ),
      Q.transpose * Q = 1 ∧ (∀ i, 0 < weight i) ∧
      let R := Matrix.of (fun (i : Fin n) (j : Fin r ⊕ Fin s) => (C * Q) i (e j))
      (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight) := by
  classical
  let B : Matrix (Fin m) (Fin n) ℝ := A * C
  let M : Matrix (Fin n) (Fin n) ℝ := B.transpose * B
  have hM : M.IsHermitian := by
    change M.conjTranspose = M
    simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  let Q : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQ_unit : Q.transpose * Q = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hM.eigenvectorUnitary.prop
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ_unit_r : Q * Q.transpose = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hM.eigenvectorUnitary.prop
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Q.transpose * M * Q = Matrix.diagonal hM.eigenvalues := by
    have hspec := hM.spectral_theorem
    have hM_eq : M = Q * Matrix.diagonal hM.eigenvalues * Q.transpose := by
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc] using hspec
    calc Q.transpose * M * Q
        = Q.transpose * (Q * Matrix.diagonal hM.eigenvalues * Q.transpose) * Q := by
          conv_lhs => rw [hM_eq]
      _ = (Q.transpose * Q) * Matrix.diagonal hM.eigenvalues * (Q.transpose * Q) := by
          simp only [mul_assoc]
      _ = Matrix.diagonal hM.eigenvalues := by rw [hQ_unit, one_mul, mul_one]
  have heig_nonneg : ∀ k : Fin n, 0 ≤ hM.eigenvalues k := by
    intro k
    have hkk : hM.eigenvalues k = (Q.transpose * M * Q) k k := by
      rw [hdiag, Matrix.diagonal_apply_eq]
    rw [hkk]
    have hprod : Q.transpose * M * Q = (B * Q).transpose * (B * Q) := by
      simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.mul_apply]
    refine Finset.sum_nonneg (fun i _ => ?_)
    simp only [Matrix.transpose_apply]
    exact mul_self_nonneg _
  let posSet : Finset (Fin n) := Finset.univ.filter (fun k => 0 < hM.eigenvalues k)
  let zerSet : Finset (Fin n) := Finset.univ.filter (fun k => ¬ 0 < hM.eigenvalues k)
  let r : ℕ := posSet.card
  let s : ℕ := zerSet.card
  let ePos : Fin r ≃ {k : Fin n // k ∈ posSet} :=
    (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eZer : Fin s ≃ {k : Fin n // k ∈ zerSet} :=
    (Fintype.equivFinOfCardEq (by simp [s])).symm
  let e : Fin r ⊕ Fin s ≃ Fin n :=
    { toFun := Sum.elim (fun i => (ePos i).1) (fun j => (eZer j).1)
      invFun := fun k =>
        if hk : 0 < hM.eigenvalues k then
          Sum.inl (ePos.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
        else
          Sum.inr (eZer.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
      left_inv := fun x => by
        cases x with
        | inl i =>
          have hi : 0 < hM.eigenvalues (ePos i).1 := (Finset.mem_filter.mp (ePos i).2).2
          simp [hi]
        | inr j =>
          have hj : ¬ 0 < hM.eigenvalues (eZer j).1 := (Finset.mem_filter.mp (eZer j).2).2
          simp [hj]
      right_inv := fun k => by
        by_cases hk : 0 < hM.eigenvalues k <;> simp [hk] }
  let weight : Fin r → ℝ := fun i => hM.eigenvalues (e (Sum.inl i))
  refine ⟨r, s, e, Q, weight, hQ_unit, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (ePos i).2).2
  · intro R
    ext j₁ j₂
    have hAR : ∀ (p : Fin m) (j : Fin r ⊕ Fin s), (A * R) p j = (B * Q) p (e j) := by
      intro p j
      simp only [Matrix.mul_apply, R, Matrix.of_apply, B]
      calc ∑ k : Fin n, A p k * ∑ l : Fin n, C k l * Q l (e j)
          = ∑ k : Fin n, ∑ l : Fin n, A p k * (C k l * Q l (e j)) := by
            refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
        _ = ∑ l : Fin n, ∑ k : Fin n, (A p k * C k l) * Q l (e j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))
        _ = ∑ l : Fin n, (∑ k : Fin n, A p k * C k l) * Q l (e j) := by
            refine Finset.sum_congr rfl (fun l _ => (Finset.sum_mul _ _ _).symm)
    have hLHS : ((A * R).transpose * (A * R)) j₁ j₂ = (Q.transpose * M * Q) (e j₁) (e j₂) := by
      have hprod : Q.transpose * M * Q = (B * Q).transpose * (B * Q) := by
        simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hprod, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Matrix.transpose_apply, hAR]
    rw [hLHS, hdiag, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte]
      cases j₁ with
      | inl i => rfl
      | inr j =>
        have hle : ¬ 0 < hM.eigenvalues (e (Sum.inr j)) := (Finset.mem_filter.mp (eZer j).2).2
        have hge : 0 ≤ hM.eigenvalues (e (Sum.inr j)) := heig_nonneg _
        change hM.eigenvalues (e (Sum.inr j)) = 0
        linarith
    · have hne : e j₁ ≠ e j₂ := fun h => h12 (e.injective h)
      simp [h12, hne]

/-! ### Part 2: Measure-theoretic infrastructure -/

private instance instIsProbabilityMeasure_standard (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (standard ι) := by
  unfold standard
  infer_instance

private lemma standard_eq_withDensity (r : ℕ) :
    standard (Fin r) =
      (volume : Measure (Fin r → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin r, gaussianPDFReal 0 1 (x i))) := by
  unfold standard
  refine Measure.pi_eq (μ := fun _ : Fin r => gaussianReal 0 1) (fun s hs => ?_)
  have hmeas_f : Measurable (fun x : Fin r → ℝ =>
      ENNReal.ofReal (∏ i : Fin r, gaussianPDFReal 0 1 (x i))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
    exact (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_ofReal : ∀ x : Fin r → ℝ,
      ENNReal.ofReal (∏ i : Fin r, gaussianPDFReal 0 1 (x i)) =
        ∏ i : Fin r, ENNReal.ofReal (gaussianPDFReal 0 1 (x i)) := fun x =>
    ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))
  simp_rw [hprod_ofReal]
  have hset : ∫⁻ x in Set.univ.pi s, ∏ i : Fin r, ENNReal.ofReal (gaussianPDFReal 0 1 (x i))
      ∂(volume : Measure (Fin r → ℝ)) =
      ∫⁻ x : Fin r → ℝ, ENNReal.ofReal (∏ i : Fin r, (s i).indicator (gaussianPDFReal 0 1) (x i))
      ∂(volume : Measure (Fin r → ℝ)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [hset]
  have hint_i : ∀ i : Fin r, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume :=
    fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint_prod : Integrable (fun x : Fin r → ℝ => ∏ i : Fin r, (s i).indicator (gaussianPDFReal 0 1) (x i))
      (volume : Measure (Fin r → ℝ)) :=
    Integrable.fintype_prod hint_i
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _)))]
  rw [integral_fintype_prod_volume_eq_prod (fun i t => (s i).indicator (gaussianPDFReal 0 1) t)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (hint_i i)
    (ae_of_all _ (fun t => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) _))]
  have hind : (fun t : ℝ => ENNReal.ofReal ((s i).indicator (gaussianPDFReal 0 1) t)) =
      (s i).indicator (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) := by
    ext t
    by_cases ht : t ∈ s i <;> simp [ht]
  rw [hind, lintegral_indicator (hs i), gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs i)]
  rfl

private lemma gaussianPDFReal_prod (r : ℕ) (x : Fin r → ℝ) :
    (∏ i : Fin r, gaussianPDFReal 0 1 (x i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ r * Real.exp (-energy x / 2) := by
  have h1 : ∀ i : Fin r, gaussianPDFReal 0 1 (x i) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x i) ^ 2 / 2) := by
    intro i
    simp [gaussianPDFReal_def]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  unfold energy
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma integral_standard_eq_volume {r : ℕ} (F : (Fin r → ℝ) → ℝ) :
    ∫ x, F x ∂(standard (Fin r)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
        ∫ x : Fin r → ℝ, Real.exp (-energy x / 2) * F x ∂volume := by
  rw [standard_eq_withDensity r]
  have hmeas : Measurable (fun x : Fin r → ℝ => ∏ i : Fin r, gaussianPDFReal 0 1 (x i)) :=
    Finset.measurable_prod Finset.univ (fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  have hnonneg : ∀ x : Fin r → ℝ, 0 ≤ ∏ i : Fin r, gaussianPDFReal 0 1 (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul, gaussianPDFReal_prod, mul_assoc]
  rw [integral_const_mul]

private lemma measurePreserving_sumElim (r s : ℕ) :
    MeasurePreserving (fun p : (Fin r → ℝ) × (Fin s → ℝ) => Sum.elim p.1 p.2)
      ((standard (Fin r)).prod (standard (Fin s))) (standard (Fin r ⊕ Fin s)) := by
  let e : (Fin r → ℝ) × (Fin s → ℝ) ≃ (Fin r ⊕ Fin s → ℝ) :=
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin s) ℝ).symm
  have he_meas : Measurable (fun p : (Fin r → ℝ) × (Fin s → ℝ) => Sum.elim p.1 p.2) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    cases j with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr k => exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨he_meas, ?_⟩
  symm
  refine Measure.pi_eq (fun t ht => ?_)
  rw [Measure.map_apply he_meas (MeasurableSet.univ_pi ht)]
  have hpre : (fun p : (Fin r → ℝ) × (Fin s → ℝ) => Sum.elim p.1 p.2) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun i => t (Sum.inl i)) ×ˢ Set.univ.pi (fun k => t (Sum.inr k)) := by
    ext ⟨x, w⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
  rw [hpre, Measure.prod_prod]
  unfold standard
  rw [Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]

private lemma measurePreserving_diagScale {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 0 < c i) :
    Measure.map (fun y : Fin r → ℝ => fun i => y i / c i) (volume : Measure (Fin r → ℝ)) =
      ENNReal.ofReal (∏ i : Fin r, c i) • (volume : Measure (Fin r → ℝ)) := by
  have hmeas : Measurable (fun y : Fin r → ℝ => fun i => y i / c i) :=
    measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div measurable_const)
  have hprod_pos : 0 < ∏ i : Fin r, c i := Finset.prod_pos (fun i _ => hc i)
  have hinv_eq : (ENNReal.ofReal (∏ i : Fin r, c i))⁻¹ •
      Measure.map (fun y : Fin r → ℝ => fun i => y i / c i) (volume : Measure (Fin r → ℝ)) =
      (volume : Measure (Fin r → ℝ)) := by
    symm
    change Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) = _
    refine Measure.pi_eq (μ := fun _ : Fin r => (volume : Measure ℝ)) (fun s hs => ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : Fin r → ℝ => fun i => y i / c i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun t : ℝ => t / c i) ⁻¹' s i) := by
      ext y; simp
    rw [hpre]
    have hvol : (volume : Measure (Fin r → ℝ))
        (Set.univ.pi (fun i => (fun t : ℝ => t / c i) ⁻¹' s i)) =
        ∏ i : Fin r, volume ((fun t : ℝ => t / c i) ⁻¹' s i) := by
      change Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
    rw [hvol]
    have hterm : ∀ i : Fin r, volume ((fun t : ℝ => t / c i) ⁻¹' s i) =
        ENNReal.ofReal (c i) * volume (s i) := by
      intro i
      have hpre_i : (fun t : ℝ => t / c i) ⁻¹' s i = (fun t : ℝ => (c i)⁻¹ * t) ⁻¹' s i := by
        ext t; simp [div_eq_inv_mul]
      rw [hpre_i, Real.volume_preimage_mul_left (inv_ne_zero (hc i).ne')]
      simp [abs_of_pos (hc i)]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc i).le),
      ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hprod_pos).ne'
        ENNReal.ofReal_ne_top, one_mul]
  calc Measure.map (fun y : Fin r → ℝ => fun i => y i / c i) (volume : Measure (Fin r → ℝ))
      = ENNReal.ofReal (∏ i : Fin r, c i) • ((ENNReal.ofReal (∏ i : Fin r, c i))⁻¹ •
          Measure.map (fun y : Fin r → ℝ => fun i => y i / c i) (volume : Measure (Fin r → ℝ))) := by
        rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hprod_pos).ne'
          ENNReal.ofReal_ne_top, one_smul]
    _ = ENNReal.ofReal (∏ i : Fin r, c i) • (volume : Measure (Fin r → ℝ)) := by rw [hinv_eq]

private lemma integral_diagScale {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 0 < c i)
    (F : (Fin r → ℝ) → ℝ) :
    ∫ x : Fin r → ℝ, F x ∂volume =
      (∏ i : Fin r, (c i)⁻¹) * ∫ y : Fin r → ℝ, F (fun i => y i / c i) ∂volume := by
  let e : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) :=
    { toFun := fun y i => y i / c i
      invFun := fun x i => c i * x i
      left_inv := fun y => funext (fun i => mul_div_cancel₀ (y i) (hc i).ne')
      right_inv := fun x => funext (fun i => mul_div_cancel_left₀ (x i) (hc i).ne')
      measurable_toFun := measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div measurable_const)
      measurable_invFun := measurable_pi_iff.mpr (fun i => measurable_const.mul (measurable_pi_apply i)) }
  have hmap : Measure.map e (volume : Measure (Fin r → ℝ)) =
      ENNReal.ofReal (∏ i : Fin r, c i) • (volume : Measure (Fin r → ℝ)) :=
    measurePreserving_diagScale c hc
  have hint := e.measurableEmbedding.integral_map (μ := (volume : Measure (Fin r → ℝ))) (g := F)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal
    (Finset.prod_nonneg (fun i _ => (hc i).le)), smul_eq_mul] at hint
  have hprod_pos : 0 < ∏ i : Fin r, c i := Finset.prod_pos (fun i _ => hc i)
  have hinv : (∏ i : Fin r, (c i)⁻¹) * (∏ i : Fin r, c i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => inv_mul_cancel₀ (hc i).ne')
  calc ∫ x : Fin r → ℝ, F x ∂volume
      = 1 * ∫ x : Fin r → ℝ, F x ∂volume := (one_mul _).symm
    _ = ((∏ i : Fin r, (c i)⁻¹) * (∏ i : Fin r, c i)) * ∫ x : Fin r → ℝ, F x ∂volume := by
        rw [hinv]
    _ = (∏ i : Fin r, (c i)⁻¹) * ((∏ i : Fin r, c i) * ∫ x : Fin r → ℝ, F x ∂volume) := by
        rw [mul_assoc]
    _ = (∏ i : Fin r, (c i)⁻¹) * ∫ y : Fin r → ℝ, F (fun i => y i / c i) ∂volume := by
        rw [hint]; rfl

private lemma integral_pi_eq_polar {r : ℕ} (hr : 0 < r) (F : (Fin r → ℝ) → ℝ) :
    ∫ y : Fin r → ℝ, F y ∂volume =
      ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ),
        F (fun i => p.2.1 * p.1.1.ofLp i)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
          (Measure.volumeIoiPow (r - 1))) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)
  have hstep1 : ∫ y : Fin r → ℝ, F y ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin r), F y.ofLp ∂volume := by
    have := hmp1.integral_comp (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm.measurableEmbedding F
    exact this.symm
  rw [hstep1]
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin r))) ({0} : Set (EuclideanSpace ℝ (Fin r))) = 0 :=
    measure_singleton 0
  have hcompl : ∫ y : EuclideanSpace ℝ (Fin r), F y.ofLp ∂volume =
      ∫ y : ↑(({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ), F y.1.ofLp
        ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val) := by
    have hemb : MeasurableEmbedding (Subtype.val : ↑(({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ) →
        EuclideanSpace ℝ (Fin r)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl
    have hmap := hemb.integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val)
      (g := fun y : EuclideanSpace ℝ (Fin r) => F y.ofLp)
    rw [map_comap_subtype_coe (measurableSet_singleton 0).compl,
      Measure.restrict_eq_self_of_ae_mem (s := ({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ)
        (compl_mem_ae_iff.mpr hzero)] at hmap
    exact hmap
  rw [hcompl]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp
  have hmp2 := MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin r))))
  rw [hdim] at hmp2
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ) → ℝ :=
    fun p => F (fun i => p.2.1 * p.1.1.ofLp i)
  have hcomp := hmp2.integral_comp (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin r))).measurableEmbedding Φ
  rw [← hcomp]
  congr 1
  ext ⟨y, hy⟩
  simp only [Φ, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
  congr 1
  ext i
  have hy_ne : y ≠ 0 := hy
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
  change y.ofLp i = ‖y‖ * ((‖y‖⁻¹ • y).ofLp i)
  simp [mul_inv_cancel_left₀ hnorm]

private lemma integrable_pi_iff_polar {r : ℕ} (hr : 0 < r) (F : (Fin r → ℝ) → ℝ) :
    Integrable F (volume : Measure (Fin r → ℝ)) ↔
      Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ) =>
          F (fun i => p.2.1 * p.1.1.ofLp i))
        ((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
          (Measure.volumeIoiPow (r - 1))) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)
  have h1 : Integrable F (volume : Measure (Fin r → ℝ)) ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin r) => F y.ofLp) volume := by
    have := hmp1.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin r → ℝ)).symm.measurableEmbedding
      (g := F)
    exact this.symm
  rw [h1]
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin r))) ({0} : Set (EuclideanSpace ℝ (Fin r))) = 0 :=
    measure_singleton 0
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin r) => F y.ofLp) volume ↔
      Integrable (fun y : ↑(({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ) => F y.1.ofLp)
        ((volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val) := by
    have hemb : MeasurableEmbedding (Subtype.val : ↑(({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ) →
        EuclideanSpace ℝ (Fin r)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl
    have hmap := hemb.integrable_map_iff (μ := (volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val)
      (g := fun y : EuclideanSpace ℝ (Fin r) => F y.ofLp)
    rw [map_comap_subtype_coe (measurableSet_singleton 0).compl,
      Measure.restrict_eq_self_of_ae_mem (s := ({0} : Set (EuclideanSpace ℝ (Fin r)))ᶜ)
        (compl_mem_ae_iff.mpr hzero)] at hmap
    exact hmap
  rw [h2]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp
  have hmp2 := MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin r))))
  rw [hdim] at hmp2
  have h3 := hmp2.integrable_comp_emb
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin r))).measurableEmbedding
    (g := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ) =>
      F (fun i => p.2.1 * p.1.1.ofLp i))
  rw [← h3]
  refine iff_of_eq (congr_arg (fun f => Integrable f _) ?_)
  ext ⟨y, hy⟩
  simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe]
  congr 1
  ext i
  have hy_ne : y ≠ 0 := hy
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
  change y.ofLp i = ‖y‖ * ((‖y‖⁻¹ • y).ofLp i)
  simp [mul_inv_cancel_left₀ hnorm]

/-! ### Part 3: Properties of `angularWeight`, `direction`, and `conditionalAverage` -/

private lemma measurable_energy {ι : Type*} [Fintype ι] :
    Measurable (energy : (ι → ℝ) → ℝ) :=
  Finset.measurable_sum Finset.univ (fun i _ => (measurable_pi_apply i).pow_const 2)

private lemma measurable_direction {r : ℕ} (i : Fin r) :
    Measurable (fun z : Fin r → ℝ => direction z i) :=
  (measurable_pi_apply i).div (Real.continuous_sqrt.measurable.comp measurable_energy)

private lemma measurable_angularWeight {r : ℕ} (weight : Fin r → ℝ) (a : ℝ) :
    Measurable (angularWeight weight a) := by
  unfold angularWeight
  refine Real.measurable_exp.comp (Measurable.const_mul ?_ _)
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  exact ((measurable_direction i).pow_const 2).div_const (weight i)

private lemma angularWeight_pos {r : ℕ} (weight : Fin r → ℝ) (a : ℝ) (z : Fin r → ℝ) :
    0 < angularWeight weight a z :=
  Real.exp_pos _

private lemma angularWeight_le_one {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    {a : ℝ} (ha : 0 ≤ a) (z : Fin r → ℝ) :
    angularWeight weight a z ≤ 1 := by
  unfold angularWeight
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ i : Fin r, (direction z i) ^ 2 / weight i :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
  have hneg : -(a / 2) ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hneg hsum

private lemma energy_unitSphere {r : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
    energy u.1.ofLp = 1 := by
  have hnorm : ‖u.1‖ = 1 := by simp
  have hsq : ‖u.1‖ ^ 2 = ∑ i : Fin r, (u.1.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  unfold energy
  rw [← hsq, hnorm, one_pow]

private lemma direction_smul_unitSphere {r : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) {t : ℝ} (ht : 0 < t) (i : Fin r) :
    direction (fun j => t * u.1.ofLp j) i = u.1.ofLp i := by
  unfold direction
  have he : energy (fun j => t * u.1.ofLp j) = t ^ 2 := by
    unfold energy
    simp_rw [mul_pow, ← Finset.mul_sum]
    have hu : ∑ j : Fin r, (u.1.ofLp j) ^ 2 = 1 := energy_unitSphere u
    rw [hu, mul_one]
  rw [he, Real.sqrt_sq ht.le, mul_div_cancel_left₀ _ ht.ne']

private lemma direction_unitSphere {r : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (i : Fin r) :
    direction u.1.ofLp i = u.1.ofLp i := by
  have h := direction_smul_unitSphere u zero_lt_one i
  simpa using h

private lemma angularWeight_smul_unitSphere {r : ℕ} (weight : Fin r → ℝ) (a : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) {t : ℝ} (ht : 0 < t) :
    angularWeight weight a (fun j => t * u.1.ofLp j) = angularWeight weight a u.1.ofLp := by
  unfold angularWeight
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [direction_smul_unitSphere u ht i, direction_unitSphere u i]

private lemma exp_neg_half_energy_div_eq_angularWeight {r : ℕ} (weight : Fin r → ℝ)
    (hw : ∀ i, 0 < weight i) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (ρ : ℝ) :
    Real.exp (-energy (fun i => ρ * u.1.ofLp i / Real.sqrt (weight i)) / 2) =
      angularWeight weight (ρ ^ 2) u.1.ofLp := by
  unfold angularWeight energy
  congr 1
  simp_rw [direction_unitSphere u]
  have hterm : ∀ i : Fin r, (ρ * u.1.ofLp i / Real.sqrt (weight i)) ^ 2 =
      ρ ^ 2 * ((u.1.ofLp i) ^ 2 / weight i) := by
    intro i
    rw [div_pow, mul_pow, Real.sq_sqrt (hw i).le]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma part2a {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (a : ℝ) (ha : 0 ≤ a) :
    0 < ∫ z, angularWeight weight a z ∂(standard (Fin r)) := by
  have hint : Integrable (angularWeight weight a) (standard (Fin r)) := by
    refine Integrable.of_bound (measurable_angularWeight weight a).aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (angularWeight_pos weight a z)]
    exact angularWeight_le_one weight hw ha z
  rw [integral_pos_iff_support_of_nonneg (fun z => (angularWeight_pos weight a z).le) hint]
  have hsupp : Function.support (angularWeight weight a) = Set.univ := by
    ext z
    simp [(angularWeight_pos weight a z).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma integral_standard_homogeneous_polar {r : ℕ} (hr : 0 < r)
    (Φ : (Fin r → ℝ) → ℝ)
    (hΦ_hom : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (t : ℝ),
      0 < t → Φ (fun i => t * u.1.ofLp i) = Φ u.1.ofLp) :
    ∫ z, Φ z ∂(standard (Fin r)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
        (∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2) ∂(Measure.volumeIoiPow (r - 1))) *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, Φ u.1.ofLp
          ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere)) := by
  rw [integral_standard_eq_volume Φ, integral_pi_eq_polar hr]
  have hpol : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ),
      Real.exp (-energy (fun i => p.2.1 * p.1.1.ofLp i) / 2) *
        Φ (fun i => p.2.1 * p.1.1.ofLp i) =
      Φ p.1.1.ofLp * Real.exp (-p.2.1 ^ 2 / 2) := by
    intro ⟨u, t⟩
    have he : energy (fun i => t.1 * u.1.ofLp i) = t.1 ^ 2 := by
      unfold energy
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [show ∑ i : Fin r, (u.1.ofLp i) ^ 2 = 1 from energy_unitSphere u, mul_one]
    rw [he, hΦ_hom u t.1 t.2, mul_comm]
  simp_rw [hpol]
  rw [integral_prod_mul
    (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 => Φ u.1.ofLp)
    (g := fun t : Set.Ioi (0 : ℝ) => Real.exp (-t.1 ^ 2 / 2))]
  ring

private lemma radial_integral_pos {r : ℕ} (hr : 0 < r) :
    0 < ∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2) ∂(Measure.volumeIoiPow (r - 1)) := by
  have h1 := integral_standard_homogeneous_polar hr (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
  simp only [integral_const, probReal_univ, one_smul] at h1
  have hpos_lhs : (0 : ℝ) < 1 := zero_lt_one
  rw [h1] at hpos_lhs
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ r :=
    pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) r
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hS_nonneg : 0 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.real Set.univ) :=
    ENNReal.toReal_nonneg
  have hrad_nonneg : 0 ≤ ∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2)
      ∂(Measure.volumeIoiPow (r - 1)) :=
    integral_nonneg (fun t => (Real.exp_pos _).le)
  by_contra hle
  push Not at hle
  have h0 : ∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2) ∂(Measure.volumeIoiPow (r - 1)) = 0 :=
    le_antisymm hle hrad_nonneg
  rw [h0, mul_zero, zero_mul] at hpos_lhs
  exact lt_irrefl 0 hpos_lhs

private lemma conditionalAverage_eq_sphere_ratio {n r s : ℕ} (hr : 0 < r)
    (R : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ) (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (test : (Fin n → ℝ) → ℝ) (ht_cont : Continuous test) (ht_bdd : BoundedTest test)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let H : (Fin r → ℝ) → ℝ := fun x =>
      ∫ w, test (R.mulVec (Sum.elim x w)) ∂(standard (Fin s))
    conditionalAverage R weight (ρ ^ 2) test =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        angularWeight weight (ρ ^ 2) u.1.ofLp *
          H (fun i => ρ * u.1.ofLp i / Real.sqrt (weight i))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere)) /
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        angularWeight weight (ρ ^ 2) u.1.ofLp
        ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere)) := by
  intro H
  obtain ⟨M, hM⟩ := ht_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hH_bdd : ∀ x : Fin r → ℝ, |H x| ≤ M := by
    intro x
    calc |∫ w, test (R.mulVec (Sum.elim x w)) ∂(standard (Fin s))|
        ≤ ∫ w, |test (R.mulVec (Sum.elim x w))| ∂(standard (Fin s)) := abs_integral_le_integral_abs
      _ ≤ ∫ _w, M ∂(standard (Fin s)) := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
            (integrable_const M) (ae_of_all _ (fun w => hM _))
      _ = M := by simp
  have hH_meas : Measurable H := by
    have hcont_joint : Continuous (fun p : (Fin r → ℝ) × (Fin s → ℝ) =>
        test (R.mulVec (Sum.elim p.1 p.2))) := by
      refine ht_cont.comp ((Matrix.mulVecLin R).continuous_of_finiteDimensional.comp ?_)
      refine continuous_pi (fun j => ?_)
      cases j with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr k => exact (continuous_apply k).comp continuous_snd
    exact hcont_joint.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hnum_meas : Measurable (fun z : Fin r → ℝ =>
      angularWeight weight (ρ ^ 2) z *
        H (fun i => Real.sqrt (ρ ^ 2) * direction z i / Real.sqrt (weight i))) := by
    refine (measurable_angularWeight weight (ρ ^ 2)).mul (hH_meas.comp ?_)
    refine measurable_pi_iff.mpr (fun i => ?_)
    exact ((measurable_direction i).const_mul _).div_const _
  have hnum_bdd : ∃ C : ℝ, ∀ z : Fin r → ℝ,
      |angularWeight weight (ρ ^ 2) z *
        H (fun i => Real.sqrt (ρ ^ 2) * direction z i / Real.sqrt (weight i))| ≤ C := by
    refine ⟨M, fun z => ?_⟩
    rw [abs_mul, abs_of_pos (angularWeight_pos weight (ρ ^ 2) z)]
    calc angularWeight weight (ρ ^ 2) z * |H _|
        ≤ 1 * M := mul_le_mul (angularWeight_le_one weight hw (sq_nonneg ρ) z) (hH_bdd _)
          (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hnum_hom : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (t : ℝ), 0 < t →
      angularWeight weight (ρ ^ 2) (fun i => t * u.1.ofLp i) *
        H (fun i => Real.sqrt (ρ ^ 2) * direction (fun j => t * u.1.ofLp j) i / Real.sqrt (weight i)) =
      angularWeight weight (ρ ^ 2) u.1.ofLp *
        H (fun i => Real.sqrt (ρ ^ 2) * direction u.1.ofLp i / Real.sqrt (weight i)) := by
    intro u t ht
    rw [angularWeight_smul_unitSphere weight (ρ ^ 2) u ht]
    congr 2
    ext i
    rw [direction_smul_unitSphere u ht i, direction_unitSphere u i]
  have hnum_eq := integral_standard_homogeneous_polar hr
    (fun z : Fin r → ℝ => angularWeight weight (ρ ^ 2) z *
      H (fun i => Real.sqrt (ρ ^ 2) * direction z i / Real.sqrt (weight i))) hnum_hom
  have hden_eq := integral_standard_homogeneous_polar hr (angularWeight weight (ρ ^ 2))
    (fun u t ht => angularWeight_smul_unitSphere weight (ρ ^ 2) u ht)
  unfold conditionalAverage
  change (∫ z, angularWeight weight (ρ ^ 2) z *
      H (fun i => Real.sqrt (ρ ^ 2) * direction z i / Real.sqrt (weight i))
      ∂(standard (Fin r))) /
    (∫ z, angularWeight weight (ρ ^ 2) z ∂(standard (Fin r))) = _
  rw [hnum_eq, hden_eq]
  have hconst_ne : (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
      (∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2) ∂(Measure.volumeIoiPow (r - 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero r (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'))
      (radial_integral_pos hr).ne'
  rw [mul_div_mul_left _ _ hconst_ne]
  congr 1
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  refine congr_arg (fun v => angularWeight weight (ρ ^ 2) u.1.ofLp * H v) ?_
  ext i
  rw [Real.sqrt_sq hρ.le, direction_unitSphere u i]

private lemma sphere_angularWeight_integral_pos {r : ℕ} (hr : 0 < r)
    (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i) (a : ℝ) (ha : 0 ≤ a) :
    0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      angularWeight weight a u.1.ofLp
      ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere) := by
  have hpos := part2a weight hw a ha
  have heq := integral_standard_homogeneous_polar hr (angularWeight weight a)
    (fun u t ht => angularWeight_smul_unitSphere weight a u ht)
  rw [heq] at hpos
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
      (∫ t : Set.Ioi (0 : ℝ), Real.exp (-t.1 ^ 2 / 2) ∂(Measure.volumeIoiPow (r - 1))) :=
    mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) r) (radial_integral_pos hr)
  exact pos_of_mul_pos_right hpos hc_pos.le

private lemma power_eq_weighted_sum {n m r s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ)
    (weight : Fin r → ℝ)
    (hAR : (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight))
    (z : Fin r ⊕ Fin s → ℝ) :
    energy ((A * R).mulVec z) = ∑ i : Fin r, weight i * (z (Sum.inl i)) ^ 2 := by
  have h1 : energy ((A * R).mulVec z) = dotProduct z (((A * R).transpose * (A * R)).mulVec z) := by
    unfold energy
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
    calc ∑ k : Fin m, (∑ j, (A * R) k j * z j) * (∑ l, (A * R) k l * z l)
        = ∑ k : Fin m, ∑ j, ∑ l, z j * ((A * R) k j * (A * R) k l * z l) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
      _ = ∑ j, z j * ∑ l, (∑ k : Fin m, (A * R) k j * (A * R) k l) * z l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
  rw [h1, hAR]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, observedWeights,
    Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma integrable_exp_neg_half_energy {r : ℕ} :
    Integrable (fun x : Fin r → ℝ => Real.exp (-energy x / 2))
      (volume : Measure (Fin r → ℝ)) := by
  have h1 : (fun x : Fin r → ℝ => Real.exp (-energy x / 2)) =
      fun x => (Real.sqrt (2 * Real.pi)) ^ r * ∏ i : Fin r, gaussianPDFReal 0 1 (x i) := by
    ext x
    rw [gaussianPDFReal_prod, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_pow, one_mul]
  rw [h1]
  refine Integrable.const_mul ?_ _
  have hint_one : Integrable (fun _ : Fin r → ℝ => (1 : ℝ)) (standard (Fin r)) :=
    integrable_const 1
  rw [standard_eq_withDensity r] at hint_one
  have hmeas : Measurable (fun x : Fin r → ℝ => (∏ i : Fin r, gaussianPDFReal 0 1 (x i)).toNNReal) :=
    (Finset.measurable_prod Finset.univ (fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))).real_toNNReal
  have hnonneg : ∀ x : Fin r → ℝ, 0 ≤ ∏ i : Fin r, gaussianPDFReal 0 1 (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i))
  have hcoe : (fun x : Fin r → ℝ => ENNReal.ofReal (∏ i : Fin r, gaussianPDFReal 0 1 (x i))) =
      fun x => ((∏ i : Fin r, gaussianPDFReal 0 1 (x i)).toNNReal : ℝ≥0∞) := by
    ext x; rfl
  rw [hcoe, integrable_withDensity_iff_integrable_smul₀ hmeas.aemeasurable] at hint_one
  refine hint_one.congr (ae_of_all _ (fun x => ?_))
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hnonneg x)]

private lemma part2b (n m r s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ) (weight : Fin r → ℝ)
    (hr : 0 < r) (hw : ∀ i, 0 < weight i)
    (hAR : (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight))
    (g : ℝ → ℝ) (h : (Fin n → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : BoundedTest g)
    (hh_cont : Continuous h) (hh_bdd : BoundedTest h) :
    let power := fun z => energy ((A * R).mulVec z)
    (∫ z, g (power z) * h (R.mulVec z) ∂(standard (Fin r ⊕ Fin s))) =
    (∫ z, g (power z) * conditionalAverage R weight (power z) h
      ∂(standard (Fin r ⊕ Fin s))) := by
  intro power
  obtain ⟨Mg, hMg⟩ := hg_bdd
  obtain ⟨Mh, hMh⟩ := hh_bdd
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg _) (hMg 0)
  have hMh0 : 0 ≤ Mh := le_trans (abs_nonneg _) (hMh 0)
  let Q : (Fin r → ℝ) → ℝ := fun x => ∑ i : Fin r, weight i * (x i) ^ 2
  have hpow : ∀ (x : Fin r → ℝ) (w : Fin s → ℝ), power (Sum.elim x w) = Q x := fun x w => by
    simp only [power, power_eq_weighted_sum A R weight hAR, Sum.elim_inl, Q]
  let H : (Fin r → ℝ) → ℝ := fun x => ∫ w, h (R.mulVec (Sum.elim x w)) ∂(standard (Fin s))
  -- Step 1: Reduce both sides to integrals over `standard (Fin r)` via `measurePreserving_sumElim`
  have hmp := measurePreserving_sumElim r s
  have hemb : MeasurableEmbedding (fun p : (Fin r → ℝ) × (Fin s → ℝ) => Sum.elim p.1 p.2) := by
    let e : (Fin r → ℝ) × (Fin s → ℝ) ≃ᵐ (Fin r ⊕ Fin s → ℝ) :=
      { toEquiv := (Equiv.sumArrowEquivProdArrow (Fin r) (Fin s) ℝ).symm
        measurable_toFun := hmp.measurable
        measurable_invFun := Measurable.prodMk
          (measurable_pi_iff.mpr (fun i => measurable_pi_apply (Sum.inl i)))
          (measurable_pi_iff.mpr (fun k => measurable_pi_apply (Sum.inr k))) }
    exact e.measurableEmbedding
  have hLHS_r : (∫ z, g (power z) * h (R.mulVec z) ∂(standard (Fin r ⊕ Fin s))) =
      ∫ x, g (Q x) * H x ∂(standard (Fin r)) := by
    rw [← hmp.integral_comp hemb]
    have hcont_joint : Continuous (fun p : (Fin r → ℝ) × (Fin s → ℝ) =>
        g (power (Sum.elim p.1 p.2)) * h (R.mulVec (Sum.elim p.1 p.2))) := by
      refine (hg_cont.comp ?_).mul (hh_cont.comp ?_)
      · have hQ_cont : Continuous (fun p : (Fin r → ℝ) × (Fin s → ℝ) => Q p.1) :=
          continuous_finsetSum Finset.univ (fun i _ =>
            continuous_const.mul (((continuous_apply i).comp continuous_fst).pow 2))
        simpa only [hpow] using hQ_cont
      · refine (Matrix.mulVecLin R).continuous_of_finiteDimensional.comp (continuous_pi (fun j => ?_))
        cases j with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr k => exact (continuous_apply k).comp continuous_snd
    have hint_joint : Integrable (fun p : (Fin r → ℝ) × (Fin s → ℝ) =>
        g (power (Sum.elim p.1 p.2)) * h (R.mulVec (Sum.elim p.1 p.2)))
        ((standard (Fin r)).prod (standard (Fin s))) := by
      refine Integrable.of_bound hcont_joint.aestronglyMeasurable (Mg * Mh) (ae_of_all _ (fun p => ?_))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMg _) (hMh _) (abs_nonneg _) hMg0
    rw [integral_prod _ hint_joint]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp_rw [hpow x, integral_const_mul]
    rfl
  have hRHS_r : (∫ z, g (power z) * conditionalAverage R weight (power z) h
      ∂(standard (Fin r ⊕ Fin s))) =
      ∫ x, g (Q x) * conditionalAverage R weight (Q x) h ∂(standard (Fin r)) := by
    rw [← hmp.integral_comp hemb]
    have hconst : (fun p : (Fin r → ℝ) × (Fin s → ℝ) =>
        g (power (Sum.elim p.1 p.2)) * conditionalAverage R weight (power (Sum.elim p.1 p.2)) h) =
        fun p => (g (Q p.1) * conditionalAverage R weight (Q p.1) h) * (1 : ℝ) := by
      ext ⟨x, w⟩; simp [hpow]
    rw [hconst, integral_prod_mul
      (f := fun x : Fin r → ℝ => g (Q x) * conditionalAverage R weight (Q x) h)
      (g := fun _ : Fin s → ℝ => (1 : ℝ))]
    simp
  rw [hLHS_r, hRHS_r]
  -- Step 2: Rewrite both `standard (Fin r)` integrals via Gaussian density, diagonal scaling, and polar coordinates
  rw [integral_standard_eq_volume, integral_standard_eq_volume]
  congr 1
  let c : Fin r → ℝ := fun i => Real.sqrt (weight i)
  have hc : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (hw i)
  conv_lhs => rw [integral_diagScale c hc]
  conv_rhs => rw [integral_diagScale c hc]
  congr 1
  conv_lhs => rw [integral_pi_eq_polar hr]
  conv_rhs => rw [integral_pi_eq_polar hr]
  -- Step 3: Simplify `Q (fun i => ρ * u i / √(weight i)) = ρ^2` and apply Fubini on `sphere × Ioi 0`
  have hQ_polar : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) (ρ : ℝ),
      Q (fun i => ρ * u.1.ofLp i / c i) = ρ ^ 2 := by
    intro u ρ
    unfold Q
    have hterm : ∀ i : Fin r, weight i * (ρ * u.1.ofLp i / c i) ^ 2 = ρ ^ 2 * (u.1.ofLp i) ^ 2 := by
      intro i
      rw [div_pow, mul_pow]
      have hcsq : (c i) ^ 2 = weight i := Real.sq_sqrt (hw i).le
      rw [hcsq]
      field_simp [(hw i).ne']
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show ∑ i : Fin r, (u.1.ofLp i) ^ 2 = 1 from energy_unitSphere u, mul_one]
  -- Integrability on `sphere × Ioi 0` for LHS and RHS
  have hH_meas : Measurable H := by
    have hcont_joint : Continuous (fun p : (Fin r → ℝ) × (Fin s → ℝ) =>
        h (R.mulVec (Sum.elim p.1 p.2))) := by
      refine hh_cont.comp ((Matrix.mulVecLin R).continuous_of_finiteDimensional.comp ?_)
      refine continuous_pi (fun j => ?_)
      cases j with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr k => exact (continuous_apply k).comp continuous_snd
    exact hcont_joint.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hH_bdd : ∀ x : Fin r → ℝ, |H x| ≤ Mh := by
    intro x
    calc |∫ w, h (R.mulVec (Sum.elim x w)) ∂(standard (Fin s))|
        ≤ ∫ w, |h (R.mulVec (Sum.elim x w))| ∂(standard (Fin s)) := abs_integral_le_integral_abs
      _ ≤ ∫ _w, Mh ∂(standard (Fin s)) :=
          integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
            (integrable_const Mh) (ae_of_all _ (fun w => hMh _))
      _ = Mh := by simp
  have hca_bdd : ∀ a : ℝ, 0 ≤ a → |conditionalAverage R weight a h| ≤ Mh := by
    intro a ha
    unfold conditionalAverage
    have hden_pos : 0 < ∫ z, angularWeight weight a z ∂(standard (Fin r)) := part2a weight hw a ha
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |∫ z, angularWeight weight a z *
            (∫ w, h (R.mulVec (Sum.elim (fun i =>
              Real.sqrt a * direction z i / Real.sqrt (weight i)) w))
              ∂(standard (Fin s))) ∂(standard (Fin r))|
        ≤ ∫ z, |angularWeight weight a z *
            H (fun i => Real.sqrt a * direction z i / Real.sqrt (weight i))|
            ∂(standard (Fin r)) := abs_integral_le_integral_abs
      _ ≤ ∫ z, Mh * angularWeight weight a z ∂(standard (Fin r)) := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) ?_
            (ae_of_all _ (fun z => ?_))
          · refine Integrable.const_mul ?_ Mh
            refine Integrable.of_bound (measurable_angularWeight weight a).aestronglyMeasurable 1
              (ae_of_all _ (fun z => by
                rw [Real.norm_eq_abs, abs_of_pos (angularWeight_pos weight a z)]
                exact angularWeight_le_one weight hw ha z))
          · dsimp only
            rw [abs_mul, abs_of_pos (angularWeight_pos weight a z), mul_comm Mh]
            exact mul_le_mul_of_nonneg_left (hH_bdd _) (angularWeight_pos weight a z).le
      _ = Mh * ∫ z, angularWeight weight a z ∂(standard (Fin r)) := integral_const_mul _ _
  have hQ_meas : Measurable Q :=
    Finset.measurable_sum Finset.univ (fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).pow_const 2))
  have hQ_nonneg : ∀ x : Fin r → ℝ, 0 ≤ Q x := fun x =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  -- Integrability of LHS integrand in polar coordinates
  have hint_exp_y : Integrable (fun y : Fin r → ℝ => Real.exp (-energy (fun i => y i / c i) / 2))
      (volume : Measure (Fin r → ℝ)) := by
    let e : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) :=
      { toFun := fun y i => y i / c i
        invFun := fun x i => c i * x i
        left_inv := fun y => funext (fun i => mul_div_cancel₀ (y i) (hc i).ne')
        right_inv := fun x => funext (fun i => mul_div_cancel_left₀ (x i) (hc i).ne')
        measurable_toFun := measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div measurable_const)
        measurable_invFun := measurable_pi_iff.mpr (fun i => measurable_const.mul (measurable_pi_apply i)) }
    have hmap : Measure.map e (volume : Measure (Fin r → ℝ)) =
        ENNReal.ofReal (∏ i : Fin r, c i) • (volume : Measure (Fin r → ℝ)) :=
      measurePreserving_diagScale c hc
    have hsmul_int : Integrable (fun x : Fin r → ℝ => Real.exp (-energy x / 2))
        (ENNReal.ofReal (∏ i : Fin r, c i) • (volume : Measure (Fin r → ℝ))) :=
      integrable_exp_neg_half_energy.smul_measure ENNReal.ofReal_ne_top
    rw [← hmap] at hsmul_int
    exact e.measurableEmbedding.integrable_map_iff.mp hsmul_int
  have hint_LHS_pol : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ) =>
        Real.exp (-energy (fun i => p.2.1 * p.1.1.ofLp i / c i) / 2) *
          (g (Q (fun i => p.2.1 * p.1.1.ofLp i / c i)) *
            H (fun i => p.2.1 * p.1.1.ofLp i / c i)))
      ((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
        (Measure.volumeIoiPow (r - 1))) := by
    rw [← integrable_pi_iff_polar hr (fun y =>
      Real.exp (-energy (fun i => y i / c i) / 2) *
        (g (Q (fun i => y i / c i)) * H (fun i => y i / c i)))]
    refine Integrable.mono' (hint_exp_y.const_mul (Mg * Mh)) ?_ (ae_of_all _ (fun y => ?_))
    · have hy_meas : Measurable (fun y : Fin r → ℝ => fun i => y i / c i) :=
        measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div measurable_const)
      exact ((Real.measurable_exp.comp ((measurable_energy.comp hy_meas).neg.div_const 2)).mul
        ((hg_cont.measurable.comp (hQ_meas.comp hy_meas)).mul (hH_meas.comp hy_meas))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, mul_comm (Mg * Mh)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMg _) (hH_bdd _) (abs_nonneg _) hMg0) (Real.exp_pos _).le
  have hint_RHS_pol : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Set.Ioi (0 : ℝ) =>
        Real.exp (-energy (fun i => p.2.1 * p.1.1.ofLp i / c i) / 2) *
          (g (Q (fun i => p.2.1 * p.1.1.ofLp i / c i)) *
            conditionalAverage R weight (Q (fun i => p.2.1 * p.1.1.ofLp i / c i)) h))
      ((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
        (Measure.volumeIoiPow (r - 1))) := by
    rw [← integrable_pi_iff_polar hr (fun y =>
      Real.exp (-energy (fun i => y i / c i) / 2) *
        (g (Q (fun i => y i / c i)) * conditionalAverage R weight (Q (fun i => y i / c i)) h))]
    refine Integrable.mono' (hint_exp_y.const_mul (Mg * Mh)) ?_ (ae_of_all _ (fun y => ?_))
    · have hy_meas : Measurable (fun y : Fin r → ℝ => fun i => y i / c i) :=
        measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).div measurable_const)
      have hca_meas : Measurable (fun a : ℝ => conditionalAverage R weight a h) := by
        unfold conditionalAverage
        have hnum_joint : Measurable (fun p : ℝ × (Fin r → ℝ) =>
            angularWeight weight p.1 p.2 *
              H (fun i => Real.sqrt p.1 * direction p.2 i / Real.sqrt (weight i))) := by
          have haw : Measurable (fun p : ℝ × (Fin r → ℝ) => angularWeight weight p.1 p.2) := by
            unfold angularWeight
            refine Real.measurable_exp.comp ((measurable_fst.div_const 2).neg.mul ?_)
            exact Finset.measurable_sum Finset.univ (fun i _ =>
              (((measurable_direction i).comp measurable_snd).pow_const 2).div_const (weight i))
          refine haw.mul (hH_meas.comp (measurable_pi_iff.mpr (fun i => ?_)))
          exact ((Real.continuous_sqrt.measurable.comp measurable_fst).mul
            ((measurable_direction i).comp measurable_snd)).div_const _
        have hden_joint : Measurable (fun p : ℝ × (Fin r → ℝ) => angularWeight weight p.1 p.2) := by
          unfold angularWeight
          refine Real.measurable_exp.comp ((measurable_fst.div_const 2).neg.mul ?_)
          exact Finset.measurable_sum Finset.univ (fun i _ =>
            (((measurable_direction i).comp measurable_snd).pow_const 2).div_const (weight i))
        exact hnum_joint.stronglyMeasurable.integral_prod_right.measurable.div
          hden_joint.stronglyMeasurable.integral_prod_right.measurable
      exact ((Real.measurable_exp.comp ((measurable_energy.comp hy_meas).neg.div_const 2)).mul
        ((hg_cont.measurable.comp (hQ_meas.comp hy_meas)).mul
          (hca_meas.comp (hQ_meas.comp hy_meas)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, mul_comm (Mg * Mh)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMg _) (hca_bdd _ (hQ_nonneg _)) (abs_nonneg _) hMg0) (Real.exp_pos _).le
  rw [integral_prod_symm _ hint_LHS_pol, integral_prod_symm _ hint_RHS_pol]
  refine integral_congr_ae (ae_of_all _ (fun ρ => ?_))
  have hLHS_inner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Real.exp (-energy (fun i => ρ.1 * u.1.ofLp i / c i) / 2) *
        (g (Q (fun i => ρ.1 * u.1.ofLp i / c i)) *
          H (fun i => ρ.1 * u.1.ofLp i / c i)) =
      g (ρ.1 ^ 2) *
        (angularWeight weight (ρ.1 ^ 2) u.1.ofLp *
          H (fun i => ρ.1 * u.1.ofLp i / Real.sqrt (weight i))) := by
    intro u
    rw [hQ_polar u ρ.1, exp_neg_half_energy_div_eq_angularWeight weight hw u ρ.1]
    ring
  have hRHS_inner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Real.exp (-energy (fun i => ρ.1 * u.1.ofLp i / c i) / 2) *
        (g (Q (fun i => ρ.1 * u.1.ofLp i / c i)) *
          conditionalAverage R weight (Q (fun i => ρ.1 * u.1.ofLp i / c i)) h) =
      (g (ρ.1 ^ 2) * conditionalAverage R weight (ρ.1 ^ 2) h) *
        angularWeight weight (ρ.1 ^ 2) u.1.ofLp := by
    intro u
    rw [hQ_polar u ρ.1, exp_neg_half_energy_div_eq_angularWeight weight hw u ρ.1]
    ring
  simp_rw [hLHS_inner, hRHS_inner, integral_const_mul]
  rw [mul_assoc]
  congr 1
  have hca := conditionalAverage_eq_sphere_ratio hr R weight hw h hh_cont ⟨Mh, hMh⟩ ρ.1 ρ.2
  dsimp only at hca
  have hden_pos := sphere_angularWeight_integral_pos hr weight hw (ρ.1 ^ 2) (sq_nonneg ρ.1)
  rw [hca, div_mul_cancel₀ _ hden_pos.ne']

end OMA_mo_459368

theorem OMA.solution : type_of% @OMA.S_mo_459368.main := by
  refine ⟨OMA_mo_459368.part1, ?_⟩
  intro n m r s A R weight hr hw hAR
  exact ⟨OMA_mo_459368.part2a weight hw, OMA_mo_459368.part2b n m r s A R weight hr hw hAR⟩

