import OMAStatements.S_mo_384617

open OMA.S_mo_384617
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Bundle ContDiff Manifold Pointwise RealInnerProductSpace Topology

namespace OMA.P_mo_384617

noncomputable def e0 : Euc 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))

noncomputable def f0 : Fib 1 := WithLp.toLp 2 (fun _ => (1 : ℂ))

@[simp] lemma e0_zero : e0 0 = 1 := rfl
@[simp] lemma f0_zero : f0 0 = 1 := rfl

lemma euc1_eq_smul (v : Euc 1) : v = (v 0) • e0 := by
  ext i
  fin_cases i
  simp [e0]

lemma fib1_eq_smul (w : Fib 1) : w = (w 0) • f0 := by
  ext i
  fin_cases i
  simp [f0]

lemma fib1_ne_zero_iff (w : Fib 1) : w ≠ 0 ↔ w 0 ≠ 0 := by
  constructor
  · intro hw h0
    apply hw
    ext i; fin_cases i; exact h0
  · intro h0 hw
    apply h0
    simp [hw]

lemma norm_euc1 (v : Euc 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

lemma norm_fib1 (w : Fib 1) : ‖w‖ = ‖w 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_one]

lemma inner_euc1 (u v : Euc 1) : inner ℝ u v = u 0 * v 0 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_one, mul_comm]

noncomputable def isoR : ℝ ≃ᵢ Euc 1 where
  toFun x := WithLp.toLp 2 (fun _ => x)
  invFun p := p 0
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, show WithLp.toLp 2 (fun _ : Fin 1 => x) - WithLp.toLp 2 (fun _ : Fin 1 => y) =
      WithLp.toLp 2 (fun _ => x - y) from rfl, norm_euc1]
    simp [Real.dist_eq]

@[simp] lemma isoR_apply (x : ℝ) : isoR x = x • e0 := by
  ext i; fin_cases i; simp [isoR, e0]

@[simp] lemma isoR_symm_apply (p : Euc 1) : isoR.symm p = p 0 := rfl

noncomputable def isoRL : ℝ →L[ℝ] Euc 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight e0

@[simp] lemma isoRL_apply (x : ℝ) : isoRL x = isoR x := by
  simp [isoRL]

lemma hasDerivAt_isoR (x : ℝ) : HasDerivAt (isoR : ℝ → Euc 1) e0 x := by
  have h : (isoR : ℝ → Euc 1) = isoRL := by ext1 y; simp
  rw [h]
  simpa [isoRL] using isoRL.hasFDerivAt.hasDerivAt

lemma map_volume_isoR :
    Measure.map isoR volume = (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) := by
  have hmp : MeasurePreserving isoR (Measure.hausdorffMeasure (1 : ℝ))
      (Measure.hausdorffMeasure (1 : ℝ)) :=
    isoR.measurePreserving_hausdorffMeasure 1
  rw [hausdorffMeasure_real] at hmp
  exact hmp.map_eq

lemma sFinite_hausdorff_euc1 :
    SFinite (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) := by
  have hfin : (1 : ℝ) = ((Module.finrank ℝ (Euc 1) : ℕ) : ℝ) := by
    simp [finrank_euclideanSpace_fin]
  rw [hfin]
  infer_instance

lemma hausdorff_ball_pos (p0 : Euc 1) {δ : ℝ} (hδ : 0 < δ) :
    0 < Measure.hausdorffMeasure (1 : ℝ) (Metric.ball p0 δ) := by
  have hfin : (1 : ℝ) = ((Module.finrank ℝ (Euc 1) : ℕ) : ℝ) := by
    simp [finrank_euclideanSpace_fin]
  rw [hfin]
  exact Metric.isOpen_ball.measure_pos _ ⟨p0, Metric.mem_ball_self hδ⟩

lemma hausdorff_ne_zero :
    (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) ≠ 0 := by
  intro h0
  have hpos := hausdorff_ball_pos 0 zero_lt_one
  simp [h0] at hpos

lemma hausdorff_compact_lt_top {K : Set (Euc 1)} (hK : IsCompact K) :
    Measure.hausdorffMeasure (1 : ℝ) K < ⊤ := by
  have hfin : (1 : ℝ) = ((Module.finrank ℝ (Euc 1) : ℕ) : ℝ) := by
    simp [finrank_euclideanSpace_fin]
  rw [hfin]
  exact hK.measure_lt_top

noncomputable def Qsub : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

noncomputable def rep (t : ℝ) : ℝ := Quotient.out (QuotientAddGroup.mk t : ℝ ⧸ Qsub)

lemma sub_rep_mem_Qsub (t : ℝ) : ∃ q : ℚ, (q : ℝ) = t - rep t := by
  have hmk : (QuotientAddGroup.mk (rep t) : ℝ ⧸ Qsub) = QuotientAddGroup.mk t :=
    Quotient.out_eq (QuotientAddGroup.mk t : ℝ ⧸ Qsub)
  rw [eq_comm, QuotientAddGroup.eq] at hmk
  have hmem : t - rep t ∈ Qsub := by
    simpa [sub_eq_neg_add] using Qsub.neg_mem hmk
  exact AddMonoidHom.mem_range.mp hmem

noncomputable def qPart (t : ℝ) : ℚ :=
  Classical.choose (sub_rep_mem_Qsub t)

lemma qPart_spec (t : ℝ) : (qPart t : ℝ) = t - rep t :=
  Classical.choose_spec (sub_rep_mem_Qsub t)

lemma rep_mem_range (t : ℝ) : rep t ∈ Set.range rep := ⟨t, rfl⟩

lemma rep_eq_of_sub_mem {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.range rep) (hs₂ : s₂ ∈ Set.range rep)
    (hdiff : s₁ - s₂ ∈ Qsub) : s₁ = s₂ := by
  rcases hs₁ with ⟨t₁, rfl⟩
  rcases hs₂ with ⟨t₂, rfl⟩
  have h1 : (QuotientAddGroup.mk (rep t₁) : ℝ ⧸ Qsub) = QuotientAddGroup.mk t₁ := Quotient.out_eq _
  have h2 : (QuotientAddGroup.mk (rep t₂) : ℝ ⧸ Qsub) = QuotientAddGroup.mk t₂ := Quotient.out_eq _
  have hq : (QuotientAddGroup.mk (rep t₁) : ℝ ⧸ Qsub) = QuotientAddGroup.mk (rep t₂) := by
    rw [QuotientAddGroup.eq]
    simpa [sub_eq_neg_add] using Qsub.neg_mem hdiff
  rw [h1, h2] at hq
  simp [rep, hq]

noncomputable def valQ (q : ℚ) : ℂ :=
  ((1 : ℂ) + Complex.I * (q : ℝ)) / (Real.sqrt (1 + (q : ℝ) ^ 2) : ℝ)

lemma norm_valQ (q : ℚ) : ‖valQ q‖ = 1 := by
  have hpos : 0 < 1 + (q : ℝ) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (q : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [valQ, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnum : ‖(1 : ℂ) + Complex.I * (q : ℝ)‖ = Real.sqrt (1 + (q : ℝ) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [hnum, div_self hsq]

lemma valQ_inj : Function.Injective valQ := by
  intro q₁ q₂ h
  have h1 : 0 < Real.sqrt (1 + (q₁ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (1 + (q₂ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [valQ, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_add] at hre him
  have hdiv : (q₁ : ℝ) = (q₂ : ℝ) := by
    have hq1 : (q₁ : ℝ) = ((q₁ : ℝ) / Real.sqrt (1 + (q₁ : ℝ) ^ 2)) /
        (1 / Real.sqrt (1 + (q₁ : ℝ) ^ 2)) := by field_simp [h1.ne']
    have hq2 : (q₂ : ℝ) = ((q₂ : ℝ) / Real.sqrt (1 + (q₂ : ℝ) ^ 2)) /
        (1 / Real.sqrt (1 + (q₂ : ℝ) ^ 2)) := by field_simp [h2.ne']
    rw [hq1, hq2, him, hre]
  exact Rat.cast_injective hdiv

lemma not_aestronglyMeasurable_valQ_Ioo {a b : ℝ} (hab : a < b) :
    ¬ AEStronglyMeasurable (fun t => valQ (qPart t)) (volume.restrict (Set.Ioo a b)) := by
  intro hm
  set μ := volume.restrict (Set.Ioo a b)
  set m := hm.mk (fun t => valQ (qPart t))
  have hm_meas : Measurable m := hm.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ t ∂μ, valQ (qPart t) = m t := hm.ae_eq_mk
  have hnull : μ {t | valQ (qPart t) ≠ m t} = 0 := ae_iff.mp hae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  have hN_vol : volume (N ∩ Set.Ioo a b) = 0 := by
    rwa [Measure.restrict_apply hN_meas] at hN_zero
  let A : ℚ → Set ℝ := fun q => (Set.Ioo a b ∩ m ⁻¹' {valQ q}) \ N
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q =>
    (measurableSet_Ioo.inter (hm_meas (measurableSet_singleton (valQ q)))).diff hN_meas
  have hA_zero : ∀ q : ℚ, volume (A q) = 0 := by
    intro q
    let T : ℕ → Set ℝ := fun k => (((1 : ℝ) / ((k : ℝ) + 1) - (q : ℝ)) +ᵥ A q)
    have hT_meas : ∀ k, MeasurableSet (T k) := fun k => by
      dsimp only [T]; exact (hA_meas q).const_vadd _
    have hT_vol : ∀ k, volume (T k) = volume (A q) := fun k => by
      dsimp only [T]; rw [measure_vadd]
    have hT_sub : ∀ k, T k ⊆ Set.Ioo (a - (q : ℝ)) (b - (q : ℝ) + 1) := by
      intro k x hx
      rcases hx with ⟨y, hy, rfl⟩
      have hyI : y ∈ Set.Ioo a b := hy.1.1
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hk2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      constructor <;> simp only [vadd_eq_add] <;> linarith [hyI.1, hyI.2]
    have hT_disj : Pairwise (fun k₁ k₂ => Disjoint (T k₁) (T k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, hxy⟩
      have hy1_eq : valQ (qPart y₁) = m y₁ := by
        by_contra hcon
        exact hy₁.2 (hN_sub hcon)
      have hy2_eq : valQ (qPart y₂) = m y₂ := by
        by_contra hcon
        exact hy₂.2 (hN_sub hcon)
      have hq1 : qPart y₁ = q := valQ_inj (hy1_eq.trans hy₁.1.2)
      have hq2 : qPart y₂ = q := valQ_inj (hy2_eq.trans hy₂.1.2)
      have hr1 : y₁ - (q : ℝ) = rep y₁ := by rw [← hq1, qPart_spec]; ring
      have hr2 : y₂ - (q : ℝ) = rep y₂ := by rw [← hq2, qPart_spec]; ring
      have hsub : rep y₁ - rep y₂ ∈ Qsub := by
        have heq : rep y₁ - rep y₂ =
            ((1 : ℝ) / ((k₂ : ℝ) + 1) - (1 : ℝ) / ((k₁ : ℝ) + 1)) := by
          simp only [vadd_eq_add] at hxy
          linarith
        rw [heq]
        have hqdiff : (((1 : ℚ) / ((k₂ : ℚ) + 1) - (1 : ℚ) / ((k₁ : ℚ) + 1) : ℚ) : ℝ) =
            (1 : ℝ) / ((k₂ : ℝ) + 1) - (1 : ℝ) / ((k₁ : ℝ) + 1) := by
          push_cast; rfl
        rw [← hqdiff]
        rw [Qsub, AddMonoidHom.mem_range]
        exact ⟨_, rfl⟩
      have hreq := rep_eq_of_sub_mem (rep_mem_range y₁) (rep_mem_range y₂) hsub
      have heq2 : (1 : ℝ) / ((k₁ : ℝ) + 1) = 1 / ((k₂ : ℝ) + 1) := by
        simp only [vadd_eq_add] at hxy
        linarith
      have heq3 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
        simpa using congrArg Inv.inv heq2
      exact hne (Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂))
    have hsum_le : (∑' k : ℕ, volume (T k)) ≤ volume (Set.Ioo (a - (q : ℝ)) (b - (q : ℝ) + 1)) := by
      rw [← measure_iUnion hT_disj hT_meas]
      exact measure_mono (Set.iUnion_subset hT_sub)
    have hfin : volume (Set.Ioo (a - (q : ℝ)) (b - (q : ℝ) + 1)) < ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hsum_eq : (∑' _ : ℕ, volume (A q)) = ∑' k : ℕ, volume (T k) :=
      tsum_congr fun k => (hT_vol k).symm
    have hsum_lt : (∑' _ : ℕ, volume (A q)) < ⊤ := by
      rw [hsum_eq]
      exact lt_of_le_of_lt hsum_le hfin
    by_contra hnz
    have htop : (∑' _ : ℕ, volume (A q)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hnz
    rw [htop] at hsum_lt
    exact lt_irrefl ⊤ hsum_lt
  have hcover : Set.Ioo a b ⊆ (N ∩ Set.Ioo a b) ∪ ⋃ q : ℚ, A q := by
    intro t ht
    by_cases htN : t ∈ N
    · exact Or.inl ⟨htN, ht⟩
    · refine Or.inr (Set.mem_iUnion.mpr ⟨qPart t, ?_⟩)
      have heq : valQ (qPart t) = m t := by
        by_contra hcon
        exact htN (hN_sub hcon)
      exact ⟨⟨ht, heq.symm⟩, htN⟩
  have hvol_le : volume (Set.Ioo a b) ≤
      volume (N ∩ Set.Ioo a b) + ∑' q : ℚ, volume (A q) := by
    calc volume (Set.Ioo a b)
        ≤ volume ((N ∩ Set.Ioo a b) ∪ ⋃ q : ℚ, A q) := measure_mono hcover
      _ ≤ volume (N ∩ Set.Ioo a b) + volume (⋃ q : ℚ, A q) := measure_union_le _ _
      _ ≤ volume (N ∩ Set.Ioo a b) + ∑' q : ℚ, volume (A q) := by
          gcongr; exact measure_iUnion_le _
  have hzero : volume (Set.Ioo a b) ≤ 0 := by
    simpa [hN_vol, hA_zero] using hvol_le
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  exact hpos.not_ge hzero

noncomputable def hDef (p : Euc 1) : Fib 1 →ₗ[ℂ] Fib 1 →ₗ⋆[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => x 0 * starRingEnd ℂ (y 0)
      map_add' := fun y₁ y₂ => by simp [mul_add]
      map_smul' := fun c y => by
        simp only [PiLp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := by ext y; simp [add_mul]
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, RingHom.id_apply]
    ring

@[simp] lemma hDef_apply (p : Euc 1) (x y : Fib 1) :
    hDef p x y = x 0 * starRingEnd ℂ (y 0) := rfl

lemma hnorm_hDef (p : Euc 1) (x : Fib 1) : hnorm hDef p x = ‖x 0‖ := by
  rw [hnorm, hDef_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

noncomputable def lcDef (p : Euc 1) (v : TangentSpace (𝓡 1) p)
    (Y : ∀ q : Euc 1, TangentSpace (𝓡 1) q) : TangentSpace (𝓡 1) p :=
  fderiv ℝ (fun q : Euc 1 => (Y q : Euc 1)) p (v : Euc 1)

noncomputable def covDef (p : Euc 1) (v : TangentSpace (𝓡 1) p)
    (s : Euc 1 → Fib 1) : Fib 1 :=
  fderiv ℝ s p (v : Euc 1)

noncomputable def HDef (s : Euc 1 → Fib 1) (p : Euc 1) : Fib 1 :=
  fderiv ℝ (fun q => fderiv ℝ s q e0) p e0

lemma isSmoothSec_trivial_iff (s : Euc 1 → Fib 1) :
    IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) s ↔ ContDiff ℝ ∞ s := by
  have h1 : IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) s ↔
      ContMDiff (𝓡 1) 𝓘(ℝ, Fib 1) ∞ s := by
    rw [IsSmoothSec, ← contMDiffOn_univ]
    have htriv : trivializationAt (Fib 1) (Bundle.Trivial (Euc 1) (Fib 1)) (0 : Euc 1) =
        Bundle.Trivial.trivialization (Euc 1) (Fib 1) := rfl
    rw [(trivializationAt (Fib 1) (Bundle.Trivial (Euc 1) (Fib 1)) (0 : Euc 1)).contMDiffOn_section_iff
      isOpen_univ (by rw [htriv]; exact subset_rfl)]
    rw [htriv, contMDiffOn_univ]
    rfl
  rw [h1, contMDiff_iff_contDiff]

lemma isSmoothVF_euc1_iff (X : ∀ q : Euc 1, TangentSpace (𝓡 1) q) :
    IsSmoothVF 1 (Euc 1) X ↔ ContDiff ℝ ∞ (fun q : Euc 1 => (X q : Euc 1)) := by
  rw [IsSmoothVF]
  exact contMDiff_vectorSpace_iff_contDiff

lemma isSmoothHermitian_hDef :
    IsSmoothHermitian 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) hDef := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p u v
    simp [mul_comm]
  · intro p u
    rw [hDef_apply, Complex.mul_conj]
    simp [Complex.normSq_nonneg]
  · intro p u hu
    rw [hDef_apply, Complex.mul_conj] at hu
    simp only [Complex.ofReal_re, Complex.normSq_eq_zero] at hu
    ext i
    fin_cases i
    exact hu
  · intro s₁ s₂ hs₁ hs₂
    rw [isSmoothSec_trivial_iff] at hs₁ hs₂
    rw [contMDiff_iff_contDiff]
    have hproj : ContDiff ℝ ∞ (fun w : Fib 1 => w 0) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff
    have hs1_0 : ContDiff ℝ ∞ (fun p => s₁ p 0) := hproj.comp hs₁
    have hs2_0 : ContDiff ℝ ∞ (fun p => s₂ p 0) := hproj.comp hs₂
    have hconj : ContDiff ℝ ∞ (fun p => starRingEnd ℂ (s₂ p 0)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hs2_0
    exact hs1_0.mul hconj

lemma contDiff_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {X : E → E} (hg : ContDiff ℝ ∞ g) (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ g p (X p)) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  exact hf.clm_apply hX

lemma isLeviCivita_lcDef : IsLeviCivita 1 (Euc 1) lcDef := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v₁ v₂ Y
    exact (fderiv ℝ (fun q => (Y q : Euc 1)) p).map_add _ _
  · intro p a v Y
    exact (fderiv ℝ (fun q => (Y q : Euc 1)) p).map_smul _ _
  · intro p v Y₁ Y₂ hY₁ hY₂
    rw [isSmoothVF_euc1_iff] at hY₁ hY₂
    let v' : Euc 1 := v
    let Y1f : Euc 1 → Euc 1 := fun q => Y₁ q
    let Y2f : Euc 1 → Euc 1 := fun q => Y₂ q
    change fderiv ℝ (Y1f + Y2f) p v' = fderiv ℝ Y1f p v' + fderiv ℝ Y2f p v'
    rw [fderiv_add (hY₁.differentiable (by simp) p) (hY₂.differentiable (by simp) p)]
    rfl
  · intro p v f Y hf hY
    rw [contMDiff_iff_contDiff] at hf
    rw [isSmoothVF_euc1_iff] at hY
    let v' : Euc 1 := v
    let Yf : Euc 1 → Euc 1 := fun q => Y q
    have hfd : fderiv ℝ (fun q => f q • Yf q) p =
        f p • fderiv ℝ Yf p + (fderiv ℝ f p).smulRight (Yf p) :=
      fderiv_smul (hf.differentiable (by simp) p) (hY.differentiable (by simp) p)
    have hmf : id (α := ℝ) (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f p v) = fderiv ℝ f p v' := by
      change (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f p) v = fderiv ℝ f p v'
      rw [mfderiv_eq_fderiv]; rfl
    rw [hmf]
    change fderiv ℝ (fun q => f q • Yf q) p v' = (fderiv ℝ f p v') • Yf p + f p • fderiv ℝ Yf p v'
    rw [hfd]
    simp [add_comm]
  · intro X Y hX hY
    rw [isSmoothVF_euc1_iff] at hX hY ⊢
    exact contDiff_fderiv_apply hY hX
  · intro p v Y Z hY hZ
    rw [isSmoothVF_euc1_iff] at hY hZ
    let v' : Euc 1 := v
    let Yf : Euc 1 → Euc 1 := fun q => Y q
    let Zf : Euc 1 → Euc 1 := fun q => Z q
    have h1 : HasFDerivAt Yf (fderiv ℝ Yf p) p := (hY.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt Zf (fderiv ℝ Zf p) p := (hZ.differentiable (by simp) p).hasFDerivAt
    have hi := h1.inner ℝ h2
    have hmf : id (α := ℝ) (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun q => inner ℝ (Y q) (Z q)) p v) =
        fderiv ℝ (fun q => inner ℝ (Yf q) (Zf q)) p v' := by
      change (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun q => inner ℝ (Yf q) (Zf q)) p) v =
        fderiv ℝ (fun q => inner ℝ (Yf q) (Zf q)) p v'
      rw [mfderiv_eq_fderiv]; rfl
    rw [hmf, hi.fderiv]
    change (fderivInnerCLM ℝ (Yf p, Zf p) ∘SL (fderiv ℝ Yf p).prod (fderiv ℝ Zf p)) v' =
      inner ℝ (fderiv ℝ Yf p v') (Zf p) + inner ℝ (Yf p) (fderiv ℝ Zf p v')
    simp [add_comm]
  · intro X Y hX hY f hf p
    rw [isSmoothVF_euc1_iff] at hX hY
    rw [contMDiff_iff_contDiff] at hf
    simp only [mfderiv_eq_fderiv, lcDef]
    have hf1 : DifferentiableAt ℝ f p := hf.differentiable (by simp) _
    have hf2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
    let Xf : Euc 1 → Euc 1 := fun q => X q
    let Yf : Euc 1 → Euc 1 := fun q => Y q
    have hX1 : DifferentiableAt ℝ Xf p := hX.differentiable (by simp) _
    have hY1 : DifferentiableAt ℝ Yf p := hY.differentiable (by simp) _
    have hA := hf2.hasFDerivAt.clm_apply hY1.hasFDerivAt
    have hB := hf2.hasFDerivAt.clm_apply hX1.hasFDerivAt
    change fderiv ℝ f p (fderiv ℝ Yf p (Xf p) - fderiv ℝ Xf p (Yf p)) =
      fderiv ℝ (fun q => fderiv ℝ f q (Yf q)) p (Xf p) -
      fderiv ℝ (fun q => fderiv ℝ f q (Xf q)) p (Yf p)
    rw [hA.fderiv, hB.fderiv]
    have hsymm : fderiv ℝ (fderiv ℝ f) p (Xf p) (Yf p) = fderiv ℝ (fderiv ℝ f) p (Yf p) (Xf p) :=
      (hf.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq _ _
    simp only [add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, map_sub]
    rw [hsymm]
    abel

lemma deriv_comp_isoR {s : Euc 1 → Fib 1} (hs : ContDiff ℝ ∞ s) (x : ℝ) :
    deriv (fun y => s (isoR y) 0) x = (fderiv ℝ s (isoR x) e0) 0 := by
  have hs_diff : HasFDerivAt s (fderiv ℝ s (isoR x)) (isoR x) :=
    (hs.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun y => s (isoR y)) (fderiv ℝ s (isoR x) e0) x :=
    hs_diff.comp_hasDerivAt x (hasDerivAt_isoR x)
  have hproj : HasFDerivAt (fun w : Fib 1 => w 0)
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ) (s (isoR x)) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).hasFDerivAt
  exact (hproj.comp_hasDerivAt x hcomp).deriv

lemma deriv_deriv_comp_isoR {s : Euc 1 → Fib 1} (hs : ContDiff ℝ ∞ s) (x : ℝ) :
    deriv (deriv (fun y => s (isoR y) 0)) x = (HDef s (isoR x)) 0 := by
  have hfun : deriv (fun y => s (isoR y) 0) = fun y => (fderiv ℝ s (isoR y) e0) 0 := by
    ext y; exact deriv_comp_isoR hs y
  rw [hfun]
  have hs1 : ContDiff ℝ ∞ (fun q => fderiv ℝ s q e0) :=
    contDiff_fderiv_apply hs contDiff_const
  have hs1_diff : HasFDerivAt (fun q => fderiv ℝ s q e0)
      (fderiv ℝ (fun q => fderiv ℝ s q e0) (isoR x)) (isoR x) :=
    (hs1.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun y => fderiv ℝ s (isoR y) e0) (HDef s (isoR x)) x :=
    hs1_diff.comp_hasDerivAt x (hasDerivAt_isoR x)
  have hproj : HasFDerivAt (fun w : Fib 1 => w 0)
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ) (fderiv ℝ s (isoR x) e0) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).hasFDerivAt
  exact (hproj.comp_hasDerivAt x hcomp).deriv

lemma ibp_real {f₁ f₂ : ℝ → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hc₁ : IsCompact (closure {x : ℝ | f₁ x ≠ 0}))
    (hc₂ : IsCompact (closure {x : ℝ | f₂ x ≠ 0})) :
    ∫ x : ℝ, (deriv (deriv f₁) x) * starRingEnd ℂ (f₂ x) =
    ∫ x : ℝ, f₁ x * starRingEnd ℂ (deriv (deriv f₂) x) := by
  have hbd : Bornology.IsBounded (closure {x : ℝ | f₁ x ≠ 0} ∪ closure {x : ℝ | f₂ x ≠ 0}) :=
    (hc₁.union hc₂).isBounded
  obtain ⟨R₀, hR₀⟩ := hbd.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by dsimp [R]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hvan1 : ∀ x, R ≤ |x| → f₁ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ closure {x : ℝ | f₁ x ≠ 0} ∪ closure {x : ℝ | f₂ x ≠ 0} :=
      Or.inl (subset_closure hne)
    have hb := mem_ball_zero_iff.mp (hR₀ hmem)
    rw [Real.norm_eq_abs] at hb
    dsimp [R] at hx
    linarith [le_max_left R₀ 1]
  have hvan2 : ∀ x, R ≤ |x| → f₂ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ closure {x : ℝ | f₁ x ≠ 0} ∪ closure {x : ℝ | f₂ x ≠ 0} :=
      Or.inr (subset_closure hne)
    have hb := mem_ball_zero_iff.mp (hR₀ hmem)
    rw [Real.norm_eq_abs] at hb
    dsimp [R] at hx
    linarith [le_max_left R₀ 1]
  have hderiv_van : ∀ (C : ℝ) (g : ℝ → ℂ), (∀ x, C < |x| → g x = 0) →
      ∀ x, C < |x| → deriv g x = 0 := by
    intro C g hg x hx
    have hev : g =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : ℝ | C < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hg y hy
    rw [hev.deriv_eq]
    simp
  have hf1_d_van : ∀ x, R < |x| → deriv f₁ x = 0 := hderiv_van R f₁ (fun x hx => hvan1 x hx.le)
  have hf2_d_van : ∀ x, R < |x| → deriv f₂ x = 0 := hderiv_van R f₂ (fun x hx => hvan2 x hx.le)
  let M := R + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hsupp1 : Function.support (fun x => deriv (deriv f₁) x * starRingEnd ℂ (f₂ x)) ⊆
      Set.Ioc (-M) M := by
    intro x hx
    by_contra hnot
    have habs : R ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      dsimp [M] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [Function.mem_support, hvan2 x habs] at hx
  have hsupp2 : Function.support (fun x => f₁ x * starRingEnd ℂ (deriv (deriv f₂) x)) ⊆
      Set.Ioc (-M) M := by
    intro x hx
    by_contra hnot
    have habs : R ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      dsimp [M] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [Function.mem_support, hvan1 x habs] at hx
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp1,
      ← intervalIntegral.integral_eq_integral_of_support_subset hsupp2]
  have hf1_d : ContDiff ℝ ∞ (deriv f₁) := by
    have : deriv f₁ = fun x => fderiv ℝ f₁ x 1 := by ext x; rfl
    rw [this]
    exact (hf₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hf2_d : ContDiff ℝ ∞ (deriv f₂) := by
    have : deriv f₂ = fun x => fderiv ℝ f₂ x 1 := by ext x; rfl
    rw [this]
    exact (hf₂.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hconj : ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g →
      deriv (fun x => starRingEnd ℂ (g x)) = fun x => starRingEnd ℂ (deriv g x) := by
    intro g hg
    ext x
    have h1 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      ((hg.differentiable (by simp) x).hasDerivAt)).deriv
    simpa [Function.comp_def] using h1
  have hstep1 : ∀ (a b : ℝ → ℂ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ x, M ≤ |x| → a x * b x = 0) →
      ∫ x in (-M)..M, deriv a x * b x = - ∫ x in (-M)..M, a x * deriv b x := by
    intro a b ha hb hvan
    have hab_diff : ∀ x ∈ Set.uIcc (-M) M,
        HasDerivAt (fun y => a y * b y) (deriv a x * b x + a x * deriv b x) x := by
      intro x _
      exact (ha.differentiable (by simp) x).hasDerivAt.mul
        (hb.differentiable (by simp) x).hasDerivAt
    have hint1 : IntervalIntegrable (fun x => deriv a x * b x) volume (-M) M := by
      have hda : Continuous (deriv a) := by
        have : deriv a = fun x => fderiv ℝ a x 1 := by ext x; rfl
        rw [this]
        exact ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      change IntervalIntegrable (deriv a * b) volume (-M) M
      exact (hda.mul hb.continuous).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x => a x * deriv b x) volume (-M) M := by
      have hdb : Continuous (deriv b) := by
        have : deriv b = fun x => fderiv ℝ b x 1 := by ext x; rfl
        rw [this]
        exact ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      change IntervalIntegrable (a * deriv b) volume (-M) M
      exact (ha.continuous.mul hdb).intervalIntegrable _ _
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hab_diff (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hsub
    have hM0 : a M * b M - a (-M) * b (-M) = 0 := by
      rw [hvan M (by rw [abs_of_nonneg hM_pos.le]),
          hvan (-M) (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]
    rw [hM0] at hsub
    exact eq_neg_of_add_eq_zero_left hsub
  have hc2 : ContDiff ℝ ∞ (fun x => starRingEnd ℂ (f₂ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf₂
  have hc2d : ContDiff ℝ ∞ (fun x => starRingEnd ℂ (deriv f₂ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf2_d
  have hs1 := hstep1 (deriv f₁) (fun x => starRingEnd ℂ (f₂ x)) hf1_d hc2 (by
    intro x hx
    dsimp [M] at hx
    simp [hvan2 x (by linarith)])
  have hs2 := hstep1 f₁ (fun x => starRingEnd ℂ (deriv f₂ x)) hf₁ hc2d (by
    intro x hx
    dsimp [M] at hx
    simp [hvan1 x (by linarith)])
  rw [hs1]
  have hrew1 : (fun x => deriv f₁ x * deriv (fun y => starRingEnd ℂ (f₂ y)) x) =
      (fun x => deriv f₁ x * starRingEnd ℂ (deriv f₂ x)) := by
    ext x; rw [hconj f₂ hf₂]
  have hrew2 : (fun x => f₁ x * deriv (fun y => starRingEnd ℂ (deriv f₂ y)) x) =
      (fun x => f₁ x * starRingEnd ℂ (deriv (deriv f₂) x)) := by
    ext x; rw [hconj (deriv f₂) hf2_d]
  rw [hrew1, hs2, neg_neg, hrew2]

lemma isGeneralizedLaplacian_HDef :
    IsGeneralizedLaplacian 1 1 (Euc 1) lcDef (Bundle.Trivial (Euc 1) (Fib 1)) hDef HDef HDef := by
  refine ⟨covDef, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v₁ v₂ s
    exact (fderiv ℝ s p).map_add _ _
  · intro p a v s
    let v' : Euc 1 := v
    change fderiv ℝ s p (a • v') = (a : ℂ) • fderiv ℝ s p v'
    rw [(fderiv ℝ s p).map_smul]
    rfl
  · intro p v s₁ s₂ hs₁ hs₂
    rw [isSmoothSec_trivial_iff] at hs₁ hs₂
    let v' : Euc 1 := v
    change fderiv ℝ (s₁ + s₂) p v' = fderiv ℝ s₁ p v' + fderiv ℝ s₂ p v'
    rw [fderiv_add (hs₁.differentiable (by simp) _) (hs₂.differentiable (by simp) _)]
    rfl
  · intro p v f s hf hs
    rw [contMDiff_iff_contDiff] at hf
    rw [isSmoothSec_trivial_iff] at hs
    have hsm := (hf.differentiable (by simp) p).hasFDerivAt.smul
      (hs.differentiable (by simp) p).hasFDerivAt
    let v' : Euc 1 := v
    have hmf : id (α := ℂ) (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f p v) = fderiv ℝ f p v' := by
      change (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f p) v = fderiv ℝ f p v'
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hmf]
    change fderiv ℝ (f • s) p v' = (fderiv ℝ f p v') • s p + f p • fderiv ℝ s p v'
    rw [hsm.fderiv]
    simp [add_comm]
  · intro X s hX hs
    rw [isSmoothVF_euc1_iff] at hX
    rw [isSmoothSec_trivial_iff] at hs ⊢
    exact contDiff_fderiv_apply hs hX
  · intro s _
    rw [isSmoothSec_trivial_iff]
    exact contDiff_const
  · intro p U E hU hpU hE hE_ortho s hs
    rw [Fin.sum_univ_one]
    simp only [LinearMap.zero_apply, add_zero]
    let V : Euc 1 → Euc 1 := fun q => E 0 q
    have hE0_cont : Continuous V :=
      ((isSmoothVF_euc1_iff (E 0)).mp (hE 0)).continuous
    have hdot_sq : ∀ q ∈ U, (V q 0) ^ 2 = 1 := by
      intro q hq
      have h1 := hE_ortho q hq 0 0
      simp only [↓reduceIte] at h1
      change inner ℝ (V q) (V q) = 1 at h1
      rw [inner_euc1] at h1
      linarith [sq (V q 0)]
    have hval_p : V p 0 = 1 ∨ V p 0 = -1 := sq_eq_one_iff.mp (hdot_sq p hpU)
    have hnhds : ∀ᶠ q in 𝓝 p, V q = V p := by
      have hopen : IsOpen {q ∈ U | |V q 0 - V p 0| < 1} :=
        hU.inter (isOpen_lt
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp hE0_cont).sub continuous_const).abs
          continuous_const)
      have hmem : p ∈ {q ∈ U | |V q 0 - V p 0| < 1} := by
        simp [hpU]
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have hq_sq := hdot_sq q hq.1
      have hq_eq : V q 0 = V p 0 := by
        rcases hval_p with hp | hp <;>
        · have hq_pm : V q 0 = 1 ∨ V q 0 = -1 := sq_eq_one_iff.mp hq_sq
          rcases hq_pm with hq1 | hq1
          · linarith [abs_lt.mp hq.2]
          · linarith [abs_lt.mp hq.2]
      ext i; fin_cases i; exact hq_eq
    have hlc0 : lcDef p (E 0 p) (E 0) = 0 := by
      change fderiv ℝ V p (V p) = 0
      rw [Filter.EventuallyEq.fderiv_eq hnhds]
      simp [fderiv_const_apply]
    have hcov0 : covDef p 0 s = 0 := (fderiv ℝ s p).map_zero
    rw [hlc0, hcov0, sub_zero]
    have hev : (fun q => covDef q (E 0 q) s) =ᶠ[𝓝 p] (fun q => fderiv ℝ s q (V p)) := by
      filter_upwards [hnhds] with q hq
      exact congrArg (fderiv ℝ s q) hq
    rw [covDef, hev.fderiv_eq]
    have hEp : V p = (V p 0) • e0 := euc1_eq_smul (V p)
    have hinner : fderiv ℝ (fun q => fderiv ℝ s q (V p)) p =
        (V p 0) • fderiv ℝ (fun q => fderiv ℝ s q e0) p := by
      have hfun : (fun q => fderiv ℝ s q (V p)) =
          fun q => (V p 0) • fderiv ℝ s q e0 := by
        ext q
        conv_lhs => rw [hEp, (fderiv ℝ s q).map_smul]
      rw [hfun]
      rw [isSmoothSec_trivial_iff] at hs
      have hdiff : DifferentiableAt ℝ (fun q => fderiv ℝ s q e0) p :=
        ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) _
      exact fderiv_const_smul hdiff (V p 0)
    change HDef s p = (fderiv ℝ (fun q => fderiv ℝ s q (V p)) p) (V p)
    rw [hinner]
    simp only [smul_apply]
    rw [show (fderiv ℝ (fun q => fderiv ℝ s q e0) p) (V p) =
        (V p 0) • (fderiv ℝ (fun q => fderiv ℝ s q e0) p) e0 by
      conv_lhs => rw [hEp, (fderiv ℝ (fun q => fderiv ℝ s q e0) p).map_smul]]
    rw [smul_smul, ← sq, hdot_sq p hpU, one_smul]
    rfl
  · intro s hs
    rw [isSmoothSec_trivial_iff] at hs ⊢
    exact contDiff_fderiv_apply (contDiff_fderiv_apply hs contDiff_const) contDiff_const
  · intro s₁ s₂ hs₁ hs₂ hc₁ hc₂
    rw [isSmoothSec_trivial_iff] at hs₁ hs₂
    rw [Nat.cast_one, ← map_volume_isoR]
    have hcont1 : Continuous (fun p : Euc 1 => hDef p (HDef s₁ p) (s₂ p)) := by
      have hH1 : ContDiff ℝ ∞ (HDef s₁) :=
        contDiff_fderiv_apply (contDiff_fderiv_apply hs₁ contDiff_const) contDiff_const
      have hp1 : Continuous (fun p : Euc 1 => (HDef s₁ p) 0) :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous.comp hH1.continuous
      have hp2 : Continuous (fun p : Euc 1 => (s₂ p) 0) :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous.comp hs₂.continuous
      change Continuous ((fun p : Euc 1 => (HDef s₁ p) 0) *
        (fun p : Euc 1 => starRingEnd ℂ ((s₂ p) 0)))
      exact hp1.mul (continuous_star.comp hp2)
    have hcont2 : Continuous (fun p : Euc 1 => hDef p (s₁ p) (HDef s₂ p)) := by
      have hH2 : ContDiff ℝ ∞ (HDef s₂) :=
        contDiff_fderiv_apply (contDiff_fderiv_apply hs₂ contDiff_const) contDiff_const
      have hp1 : Continuous (fun p : Euc 1 => (s₁ p) 0) :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous.comp hs₁.continuous
      have hp2 : Continuous (fun p : Euc 1 => (HDef s₂ p) 0) :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous.comp hH2.continuous
      change Continuous ((fun p : Euc 1 => (s₁ p) 0) *
        (fun p : Euc 1 => starRingEnd ℂ ((HDef s₂ p) 0)))
      exact hp1.mul (continuous_star.comp hp2)
    rw [integral_map isoR.continuous.measurable.aemeasurable hcont1.aestronglyMeasurable,
        integral_map isoR.continuous.measurable.aemeasurable hcont2.aestronglyMeasurable]
    let f₁ : ℝ → ℂ := fun x => s₁ (isoR x) 0
    let f₂ : ℝ → ℂ := fun x => s₂ (isoR x) 0
    have hiso_cd : ContDiff ℝ ∞ (isoR : ℝ → Euc 1) := by
      have : (isoR : ℝ → Euc 1) = isoRL := by ext1 x; simp
      rw [this]; exact isoRL.contDiff
    have hf1_cd : ContDiff ℝ ∞ f₁ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff.comp
        (hs₁.comp hiso_cd)
    have hf2_cd : ContDiff ℝ ∞ f₂ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff.comp
        (hs₂.comp hiso_cd)
    have hsub1 : closure {x : ℝ | f₁ x ≠ 0} ⊆ isoR ⁻¹' closure {p : Euc 1 | s₁ p ≠ 0} := by
      apply closure_minimal
      · intro x hx
        exact subset_closure (by intro h0; apply hx; simp [f₁, h0])
      · exact isClosed_closure.preimage isoR.continuous
    have hsub2 : closure {x : ℝ | f₂ x ≠ 0} ⊆ isoR ⁻¹' closure {p : Euc 1 | s₂ p ≠ 0} := by
      apply closure_minimal
      · intro x hx
        exact subset_closure (by intro h0; apply hx; simp [f₂, h0])
      · exact isClosed_closure.preimage isoR.continuous
    have hkc1 : IsCompact (closure {x : ℝ | f₁ x ≠ 0}) :=
      (isoR.toHomeomorph.isCompact_preimage.mpr hc₁).of_isClosed_subset isClosed_closure hsub1
    have hkc2 : IsCompact (closure {x : ℝ | f₂ x ≠ 0}) :=
      (isoR.toHomeomorph.isCompact_preimage.mpr hc₂).of_isClosed_subset isClosed_closure hsub2
    have hL : (fun x : ℝ => hDef (isoR x) (HDef s₁ (isoR x)) (s₂ (isoR x))) =
        fun x => deriv (deriv f₁) x * starRingEnd ℂ (f₂ x) := by
      ext x; simp only [hDef_apply]; rw [deriv_deriv_comp_isoR hs₁ x]
    have hR : (fun x : ℝ => hDef (isoR x) (s₁ (isoR x)) (HDef s₂ (isoR x))) =
        fun x => f₁ x * starRingEnd ℂ (deriv (deriv f₂) x) := by
      ext x; simp only [hDef_apply]; rw [deriv_deriv_comp_isoR hs₂ x]
    rw [hL, hR]
    exact ibp_real hf1_cd hf2_cd hkc1 hkc2

noncomputable def uDef (t : ℝ) (_ : Euc 1) : Fib 1 := valQ (qPart t) • f0

lemma uDef_l2 :
    ∀ (a b : ℝ) (K : Set (Euc 1)), 0 < a → a < b → IsCompact K →
      IntegrableOn (fun z : ℝ × Euc 1 => (hnorm hDef z.2 (uDef z.1 z.2)) ^ 2)
        (Set.Icc a b ×ˢ K) (volume.prod (Measure.hausdorffMeasure ((1 : ℕ) : ℝ))) := by
  intro a b K _ _ hK
  rw [Nat.cast_one]
  have : SFinite (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) := sFinite_hausdorff_euc1
  have heq : (fun z : ℝ × Euc 1 => (hnorm hDef z.2 (uDef z.1 z.2)) ^ 2) = fun _ => (1 : ℝ) := by
    ext z
    rw [hnorm_hDef, uDef]
    simp [norm_valQ]
  rw [heq, integrableOn_const_iff]
  refine Or.inr ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (hausdorff_compact_lt_top hK)

lemma smoothTimeSec_to_contDiffAt {φ : ℝ → Euc 1 → Fib 1}
    (hφ : IsSmoothTimeSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) φ)
    {z₀ : ℝ × Euc 1} (hz₀ : z₀ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Euc 1 => φ z.1 z.2) z₀ := by
  rw [IsSmoothTimeSec] at hφ
  have h1 := ((trivializationAt (Fib 1) (Bundle.Trivial (Euc 1) (Fib 1)) (0 : Euc 1)).contMDiffOn_iff
    (by intro z _; exact mem_baseSet_trivializationAt (Fib 1) (Bundle.Trivial (Euc 1) (Fib 1)) z.2)).mp hφ
  have hwithin := h1.2 z₀ hz₀
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1))) :=
    isOpen_Ioi.prod isOpen_univ
  have hat := hwithin.contMDiffAt (hopen.mem_nhds hz₀)
  have hid : ContMDiffAt 𝓘(ℝ, ℝ × Euc 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ id z₀ :=
    (ContinuousLinearMap.fst ℝ ℝ (Euc 1)).contMDiff.contMDiffAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ (Euc 1)).contMDiff.contMDiffAt
  exact (hat.comp z₀ hid).contDiffAt

lemma dtSec_trivial (φ : ℝ → Euc 1 → Fib 1) (t : ℝ) (p : Euc 1) :
    dtSec 1 φ t p = deriv (fun s => φ s p) t := by
  rw [dtSec, Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ p)]
  have htriv : trivializationAt (Fib 1) (Bundle.Trivial (Euc 1) (Fib 1)) p =
      Bundle.Trivial.trivialization (Euc 1) (Fib 1) := rfl
  rw [htriv, Bundle.Trivial.trivialization_symm_apply]
  rfl

lemma uDef_distributional :
    ∀ φ : ℝ → ∀ p : Euc 1, Bundle.Trivial (Euc 1) (Fib 1) p,
      IsSmoothTimeSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) φ →
      IsCompact (closure {z : ℝ × Euc 1 | φ z.1 z.2 ≠ 0}) →
      closure {z : ℝ × Euc 1 | φ z.1 z.2 ≠ 0} ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      ∫ z : ℝ × Euc 1,
        hDef z.2 (uDef z.1 z.2) (- dtSec 1 φ z.1 z.2 - HDef (φ z.1) z.2)
        ∂(volume.prod (Measure.hausdorffMeasure ((1 : ℕ) : ℝ))) = 0 := by
  intro φ hφ _ hsupp
  rw [Nat.cast_one]
  let ψ : ℝ × Euc 1 → Fib 1 := fun z => - dtSec 1 φ z.1 z.2 - HDef (φ z.1) z.2
  by_cases hzero : ∀ z, ψ z = 0
  · simp [ψ] at hzero
    simp [hzero]
  · push Not at hzero
    obtain ⟨z₀, hz₀_ne⟩ := hzero
    have hz₀_mem : z₀ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1)) := by
      by_contra hnot
      have hnot_cl : z₀ ∉ closure {z : ℝ × Euc 1 | φ z.1 z.2 ≠ 0} :=
        fun hc => hnot (hsupp hc)
      have hopen_c : IsOpen (closure {z : ℝ × Euc 1 | φ z.1 z.2 ≠ 0})ᶜ :=
        isClosed_closure.isOpen_compl
      have hnhds : ∀ᶠ z in 𝓝 z₀, φ z.1 z.2 = 0 := by
        filter_upwards [hopen_c.mem_nhds hnot_cl] with z hz
        by_contra hne
        exact hz (subset_closure hne)
      have hdt0 : dtSec 1 φ z₀.1 z₀.2 = 0 := by
        rw [dtSec_trivial]
        have hslice : (fun s => φ s z₀.2) =ᶠ[𝓝 z₀.1] 0 := by
          have hc : Continuous (fun s : ℝ => (s, z₀.2)) := continuous_id.prodMk continuous_const
          filter_upwards [hc.continuousAt.preimage_mem_nhds hnhds] with s hs
          exact hs
        rw [hslice.deriv_eq]; simp
      have hH0 : HDef (φ z₀.1) z₀.2 = 0 := by
        have hslice : (fun q => φ z₀.1 q) =ᶠ[𝓝 z₀.2] 0 := by
          have hc : Continuous (fun q : Euc 1 => (z₀.1, q)) := continuous_const.prodMk continuous_id
          filter_upwards [hc.continuousAt.preimage_mem_nhds hnhds] with q hq
          exact hq
        have hf0 : (fun q => fderiv ℝ (φ z₀.1) q e0) =ᶠ[𝓝 z₀.2] 0 := by
          filter_upwards [hslice.eventuallyEq_nhds] with q hq
          rw [hq.fderiv_eq]
          simp
        rw [HDef, hf0.fderiv_eq]
        simp
      exact hz₀_ne (by simp [ψ, hdt0, hH0])
    have hψ_cont : ContinuousOn ψ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1))) :=
        isOpen_Ioi.prod isOpen_univ
      rw [hopen.continuousOn_iff]
      intro z hz
      have hcd : ContDiffAt ℝ ∞ (fun w : ℝ × Euc 1 => φ w.1 w.2) z :=
        smoothTimeSec_to_contDiffAt hφ hz
      have hnhds : ψ =ᶠ[𝓝 z] fun w : ℝ × Euc 1 =>
          - (fderiv ℝ (fun u : ℝ × Euc 1 => φ u.1 u.2) w (1, 0)) -
            fderiv ℝ (fun u : ℝ × Euc 1 => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) u (0, e0)) w (0, e0) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hcdw : ContDiffAt ℝ ∞ (fun u : ℝ × Euc 1 => φ u.1 u.2) w :=
          smoothTimeSec_to_contDiffAt hφ hw
        have hdiff_w := hcdw.differentiableAt (by simp)
        have h1 : dtSec 1 φ w.1 w.2 = fderiv ℝ (fun u : ℝ × Euc 1 => φ u.1 u.2) w (1, 0) := by
          rw [dtSec_trivial]
          have hc : HasDerivAt (fun s : ℝ => (s, w.2)) (1, 0) w.1 :=
            (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
          exact (hdiff_w.hasFDerivAt.comp_hasDerivAt w.1 hc).deriv
        have h2 : HDef (φ w.1) w.2 =
            fderiv ℝ (fun u : ℝ × Euc 1 => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) u (0, e0)) w (0, e0) := by
          have hslice : ∀ q : Euc 1,
              fderiv ℝ (φ w.1) q e0 =
              fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) (w.1, q) (0, e0) := by
            intro q
            have hcdq : ContDiffAt ℝ ∞ (fun v : ℝ × Euc 1 => φ v.1 v.2) (w.1, q) :=
              smoothTimeSec_to_contDiffAt hφ ⟨hw.1, trivial⟩
            have hlin : HasFDerivAt (fun q' : Euc 1 => (w.1, q'))
                (ContinuousLinearMap.inr ℝ ℝ (Euc 1)) q :=
              (hasFDerivAt_const w.1 q).prodMk (hasFDerivAt_id q)
            have hcomp := (hcdq.differentiableAt (by simp)).hasFDerivAt.comp q hlin
            change (fderiv ℝ ((fun v : ℝ × Euc 1 => φ v.1 v.2) ∘ fun q' : Euc 1 => (w.1, q')) q) e0 = _
            rw [hcomp.fderiv]
            simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
              ContinuousLinearMap.inr_apply]
          have hslice_ev : (fun q => fderiv ℝ (φ w.1) q e0) =
              fun q => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) (w.1, q) (0, e0) :=
            funext hslice
          rw [HDef, hslice_ev]
          have hfd_cd : ContDiffAt ℝ ∞
              (fun u : ℝ × Euc 1 => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) u (0, e0)) w :=
            ((hcdw.fderiv_right (by simp)).clm_apply contDiffAt_const)
          have hlin : HasFDerivAt (fun q' : Euc 1 => (w.1, q'))
              (ContinuousLinearMap.inr ℝ ℝ (Euc 1)) w.2 :=
            (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
          have hcomp := (hfd_cd.differentiableAt (by simp)).hasFDerivAt.comp w.2 hlin
          change (fderiv ℝ ((fun u : ℝ × Euc 1 => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) u (0, e0)) ∘
            fun q' : Euc 1 => (w.1, q')) w.2) e0 = _
          rw [hcomp.fderiv]
          simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
            ContinuousLinearMap.inr_apply]
        simp [ψ, h1, h2]
      refine ContinuousAt.congr ?_ hnhds.symm
      have hfd1 : ContinuousAt (fun w : ℝ × Euc 1 =>
          fderiv ℝ (fun u : ℝ × Euc 1 => φ u.1 u.2) w (1, 0)) z :=
        ((hcd.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const)
      have hfd2 : ContinuousAt (fun w : ℝ × Euc 1 =>
          fderiv ℝ (fun u : ℝ × Euc 1 => fderiv ℝ (fun v : ℝ × Euc 1 => φ v.1 v.2) u (0, e0)) w (0, e0)) z :=
        (((hcd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fderiv_right
          (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
      exact hfd1.neg.sub hfd2
    have hopen_nz : IsOpen {z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1)) | ψ z ≠ 0} := by
      have hopen0 : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1))) :=
        isOpen_Ioi.prod isOpen_univ
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hcont_z : ContinuousAt ψ z := hψ_cont.continuousAt (hopen0.mem_nhds hz.1)
      exact Filter.inter_mem (hopen0.mem_nhds hz.1) (hcont_z.preimage_mem_nhds (isOpen_ne.mem_nhds hz.2))
    have hz₀_nz : z₀ ∈ {z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1)) | ψ z ≠ 0} :=
      ⟨hz₀_mem, hz₀_ne⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hU_sub⟩ :=
      isOpen_prod_iff.mp hopen_nz z₀.1 z₀.2 hz₀_nz
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU₁ z₀.1 hz₁
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU₂ z₀.2 hz₂
    let a := z₀.1 - r₁ / 2
    let b := z₀.1 + r₁ / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hIoo_sub : Set.Ioo a b ⊆ U₁ := by
      intro t ht
      apply hr₁_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [a, b] at ht
      constructor <;> linarith [ht.1, ht.2]
    have hbox_sub : Set.Ioo a b ×ˢ Metric.ball z₀.2 δ ⊆
        {z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1)) | ψ z ≠ 0} := by
      intro z hz
      exact hU_sub ⟨hIoo_sub hz.1, hδ_sub hz.2⟩
    by_contra hint_ne
    have hint : Integrable (fun z : ℝ × Euc 1 => hDef z.2 (uDef z.1 z.2) (ψ z))
        (volume.prod (Measure.hausdorffMeasure (1 : ℝ))) := by
      by_contra hnot
      exact hint_ne (integral_undef hnot)
    have : SFinite (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) := sFinite_hausdorff_euc1
    have hae_box : AEStronglyMeasurable
        (fun z : ℝ × Euc 1 => hDef z.2 (uDef z.1 z.2) (ψ z))
        ((volume.restrict (Set.Ioo a b)).prod
          ((Measure.hausdorffMeasure (1 : ℝ)).restrict (Metric.ball z₀.2 δ))) := by
      rw [Measure.prod_restrict]
      exact hint.aestronglyMeasurable.restrict
    have hψ_cont_box : ContinuousOn (fun z : ℝ × Euc 1 => (starRingEnd ℂ ((ψ z) 0))⁻¹)
        (Set.Ioo a b ×ˢ Metric.ball z₀.2 δ) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · refine continuous_star.comp_continuousOn ?_
        have hproj : Continuous (fun w : Fib 1 => w 0) :=
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
        exact hproj.comp_continuousOn (hψ_cont.mono (fun z hz => (hbox_sub hz).1))
      · intro z hz
        simp only [ne_eq, map_eq_zero]
        exact (fib1_ne_zero_iff (ψ z)).mp (hbox_sub hz).2
    have hinv_meas : AEStronglyMeasurable
        (fun z : ℝ × Euc 1 => (starRingEnd ℂ ((ψ z) 0))⁻¹)
        ((volume.restrict (Set.Ioo a b)).prod
          ((Measure.hausdorffMeasure (1 : ℝ)).restrict (Metric.ball z₀.2 δ))) := by
      rw [Measure.prod_restrict]
      exact hψ_cont_box.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
    have hprod_meas : AEStronglyMeasurable
        (fun z : ℝ × Euc 1 => valQ (qPart z.1))
        ((volume.restrict (Set.Ioo a b)).prod
          ((Measure.hausdorffMeasure (1 : ℝ)).restrict (Metric.ball z₀.2 δ))) := by
      have hmul := hae_box.mul hinv_meas
      refine hmul.congr ?_
      rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_ball) fun z hz => ?_
      have hne : starRingEnd ℂ ((ψ z) 0) ≠ 0 := by
        simp only [ne_eq, map_eq_zero]
        exact (fib1_ne_zero_iff (ψ z)).mp (hbox_sub hz).2
      simp only [Pi.mul_apply, hDef_apply, uDef, PiLp.smul_apply, smul_eq_mul, f0_zero, mul_one]
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hnu_nz : (Measure.hausdorffMeasure (1 : ℝ)).restrict (Metric.ball z₀.2 δ) ≠ 0 := by
      intro h0
      have hpos := hausdorff_ball_pos z₀.2 hδ
      have hval : ((Measure.hausdorffMeasure (1 : ℝ)).restrict (Metric.ball z₀.2 δ))
          (Metric.ball z₀.2 δ) = 0 := by simp [h0]
      rw [Measure.restrict_apply_self] at hval
      simp [hval] at hpos
    exact not_aestronglyMeasurable_valQ_Ioo hab (hprod_meas.of_comp_fst hnu_nz)

end OMA.P_mo_384617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384617.main) := by
  intro hmain
  have : IsContMDiffRiemannianBundle (𝓡 1) ∞ (Euc 1) (fun p : Euc 1 => TangentSpace (𝓡 1) p) :=
    ⟨(riemannianMetricVectorSpace (Euc 1)).inner,
      (riemannianMetricVectorSpace (Euc 1)).contMDiff.of_le le_top,
      fun _ _ _ => rfl⟩
  obtain ⟨u_reg, hu_smooth, hu_ae⟩ := hmain 1 (Euc 1) 1 (Bundle.Trivial (Euc 1) (Fib 1))
    OMA.P_mo_384617.hDef OMA.P_mo_384617.lcDef OMA.P_mo_384617.HDef OMA.P_mo_384617.HDef
    OMA.P_mo_384617.uDef
    le_rfl le_rfl
    OMA.P_mo_384617.isSmoothHermitian_hDef
    OMA.P_mo_384617.isLeviCivita_lcDef
    OMA.P_mo_384617.isGeneralizedLaplacian_HDef
    OMA.P_mo_384617.uDef_l2
    OMA.P_mo_384617.uDef_distributional
  have : SFinite (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1)) :=
    OMA.P_mo_384617.sFinite_hausdorff_euc1
  have hu_reg_cont : ContinuousOn (fun z : ℝ × Euc 1 => u_reg z.1 z.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Euc 1))) :=
      isOpen_Ioi.prod isOpen_univ
    rw [hopen.continuousOn_iff]
    intro z hz
    exact (OMA.P_mo_384617.smoothTimeSec_to_contDiffAt hu_smooth hz).continuousAt
  have hu_reg_meas : AEStronglyMeasurable (fun z : ℝ × Euc 1 => u_reg z.1 z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.hausdorffMeasure ((1 : ℕ) : ℝ))) := by
    rw [Nat.cast_one, Measure.restrict_prod_eq_prod_univ]
    exact hu_reg_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hu_meas : AEStronglyMeasurable (fun z : ℝ × Euc 1 => OMA.P_mo_384617.uDef z.1 z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.hausdorffMeasure ((1 : ℕ) : ℝ))) :=
    hu_reg_meas.congr hu_ae
  have hu0_meas : AEStronglyMeasurable
      (fun z : ℝ × Euc 1 => OMA.P_mo_384617.valQ (OMA.P_mo_384617.qPart z.1))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (Measure.hausdorffMeasure (1 : ℝ))) := by
    have hsub : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (Measure.hausdorffMeasure (1 : ℝ) : Measure (Euc 1))) ≤
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.hausdorffMeasure ((1 : ℕ) : ℝ))) := by
      rw [Nat.cast_one, Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Ioi_self le_rfl) le_rfl
    have hproj : Continuous (fun w : Fib 1 => w 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).continuous
    have hu_comp := hproj.comp_aestronglyMeasurable (hu_meas.mono_measure hsub)
    simpa [OMA.P_mo_384617.uDef] using hu_comp
  exact OMA.P_mo_384617.not_aestronglyMeasurable_valQ_Ioo zero_lt_one
    (hu0_meas.of_comp_fst OMA.P_mo_384617.hausdorff_ne_zero)
