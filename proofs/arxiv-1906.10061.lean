import OMAStatements.S_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set
open scoped NNReal ENNReal ContDiff

abbrev Plane := Space 2

def Admissible (Ω : Set Plane) (k : ℕ) (W : Submodule ℝ (Plane → ℝ)) : Prop :=
  Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1 ∧
  (∀ u ∈ W, ContDiff ℝ ∞ u) ∧ Function.Injective (fun u : W => Ω.domRestrict u.val)

lemma rayleigh_nonneg (Ω : Set Plane) (f : Plane → ℝ) : 0 ≤ rayleigh Ω f := by
  unfold rayleigh
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

lemma memLp_restrict_bounded {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Plane} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (f : Plane → E) (hf : Continuous f) : MemLp f 2 (volume.restrict Ω) := by
  have hcmp := hb.isCompact_closure
  have : IsFiniteMeasure ((volume : Measure Plane).restrict Ω) :=
    ⟨by simpa using (measure_mono (subset_closure : Ω ⊆ closure Ω)).trans_lt hcmp.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hcmp.image hf.norm).bddAbove
  exact MemLp.of_bound hf.aestronglyMeasurable C <| (ae_restrict_iff' hm).2 <|
    Filter.Eventually.of_forall fun x hx => hC ⟨x, subset_closure hx, rfl⟩

lemma norm_toLp_sq {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {μ : Measure Plane}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [ENNReal.toReal_ofNat, Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open MeasureTheory Set
open scoped ContDiff

lemma integral_sq_le_length_mul (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : Continuous f) :
    (∫ t in Icc a b, f t) ^ 2 ≤ (b - a) * ∫ t in Icc a b, (f t)^2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let c := (∫ t in Icc a b, f t) / (b-a)
  have hi : IntegrableOn f (Icc a b) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun t => (f t)^2) (Icc a b) :=
    (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hcon : IntegrableOn (fun _ : ℝ => c^2) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hp : 0 ≤ ∫ t in Icc a b, (f t - c)^2 := integral_nonneg fun _ => sq_nonneg _
  have he : (fun t => (f t - c)^2) = fun t => f t^2 - (2*c)*f t + c^2 := by
    funext t
    ring
  rw [he] at hp
  have hik := hi.const_mul (2*c)
  have his : IntegrableOn (fun t => f t^2 - (2*c)*f t) (Icc a b) := hi2.sub hik
  rw [integral_add his hcon, integral_sub hi2 hik, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hab, smul_eq_mul] at hp
  have hc : c * (b-a) = ∫ t in Icc a b, f t := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  have hrel : c * (∫ t in Icc a b, f t) ≤ ∫ t in Icc a b, (f t)^2 := by
    nlinarith [congrArg (c * ·) hc]
  have := mul_le_mul_of_nonneg_right hrel (sub_nonneg.mpr hab)
  calc
    _ = (c * (∫ t in Icc a b, f t)) * (b-a) := by rw [mul_right_comm, hc, pow_two]
    _ ≤ _ := by simpa [mul_comm] using this

lemma oscillation_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x - f y)^2 ≤ (b-a) * ∫ t in Icc a b, (deriv f t)^2 := by
  have hdc : Continuous (deriv f) := hf.continuous_deriv_one
  have hnorm (x y : ℝ) (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (f y - f x)^2 ≤ (b-a) * ∫ t in Icc a b, (deriv f t)^2 := by
    have he : f y - f x = ∫ t in Icc x y, deriv f t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
      symm
      exact intervalIntegral.integral_deriv_eq_sub
        (fun z _ => hf.differentiable (by simp) z) (hdc.intervalIntegrable x y)
    rw [he]
    refine (integral_sq_le_length_mul _ _ _ hxy hdc).trans ?_
    have hi : IntegrableOn (fun t => (deriv f t)^2) (Icc a b) :=
      (hdc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hle := setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _)) hsub.eventuallyLE
    have hnon : 0 ≤ ∫ t in Icc a b, (deriv f t)^2 := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul (by linarith [hx.1, hy.2]) hle (integral_nonneg fun _ => sq_nonneg _)
      (sub_nonneg.mpr (hx.1.trans hx.2))
  rcases le_total y x with h | h
  · exact hnorm y x h hy hx
  · rw [← neg_sub, neg_sq]
    exact hnorm x y h hx hy

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable def pairCoords : Plane ≃ᵐ ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.toMeasurableEquiv.trans
    MeasurableEquiv.finTwoArrow

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

lemma pt_coords (x y : ℝ) : pairCoords.symm (x, y) = pt x y := by
  change WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm (x, y)) = pt x y
  rfl

lemma continuous_pt : Continuous fun z : ℝ × ℝ => pt z.1 z.2 := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> first | exact continuous_fst | exact continuous_snd)

lemma pt_apply (x y : ℝ) : pt x y 0 = x ∧ pt x y 1 = y := ⟨rfl, rfl⟩

lemma pairCoords_apply (z : Plane) : pairCoords z = (z 0, z 1) := rfl

lemma measurePreserving_pairCoords_symm : MeasurePreserving pairCoords.symm := by
  apply (PiLp.volume_preserving_toLp (Fin 2)).comp
  exact (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow

def box (a b c d : ℝ) : Set Plane := {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}

lemma box_image (a b c d : ℝ) : pairCoords.symm ⁻¹' box a b c d = Icc a b ×ˢ Icc c d := by
  ext z
  rcases z with ⟨x, y⟩
  change pairCoords.symm (x,y) ∈ box a b c d ↔ (x,y) ∈ Icc a b ×ˢ Icc c d
  rw [pt_coords]
  rfl

lemma setIntegral_box {f : Plane → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ z in box a b c d, f z = ∫ x in Icc a b, ∫ y in Icc c d, f (pt x y) := by
  rw [← measurePreserving_pairCoords_symm.setIntegral_preimage_emb pairCoords.symm.measurableEmbedding,
    box_image]
  simp_rw [show (fun z => f (pairCoords.symm z)) = fun z => f (pt z.1 z.2) by
    funext z; rcases z with ⟨x,y⟩; rw [pt_coords]]
  exact setIntegral_prod _ ((hf.comp continuous_pt).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))

lemma integral_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set Plane} {f : Plane → E} (hΩ : MeasurableSet Ω) (hS : MeasurableSet S) (hOS : Ω ⊆ S)
    (hf : ∀ x ∉ Ω, f x = 0) :
    ∫ x in Ω, f x = ∫ x in S, f x := by
  rw [← integral_indicator hΩ, ← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ Ω
  · simp [hx, hOS hx]
  · by_cases hs : x ∈ S <;> simp [hx, hs, hf x hx]

lemma vertical_deriv {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    |deriv (fun t => u (pt x t)) y| ≤ ‖fderiv ℝ u (pt x y)‖ := by
  have hpt : (fun t => pt x t) = fun t => pt x 0 + t • pt 0 1 := by
    funext t
    ext i
    fin_cases i <;> simp [pt]
  have hp : HasDerivAt (fun t : ℝ => pt x 0 + t • pt 0 1) (pt 0 1) y := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id y).smul_const (pt 0 1)).const_add (pt x 0)
  have hn : ‖pt 0 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(0:ℝ)‖^2 + ‖(1:ℝ)‖^2) = 1
    simp
  have hD : HasDerivAt (fun t => u (pt x 0 + t • pt 0 1))
      (fderiv ℝ u (pt x y) (pt 0 1)) y := by
    have h := ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt y hp
    rw [← congrFun hpt y] at h
    exact h
  have hh := hD.deriv
  rw [← show (fun t => u (pt x t)) = (fun t => u (pt x 0 + t • pt 0 1)) from
    congrArg (fun f : ℝ → Plane => u ∘ f) hpt] at hh
  rw [hh, ← Real.norm_eq_abs]
  simpa only [hn, mul_one] using (fderiv ℝ u (pt x y)).le_opNorm (pt 0 1)

lemma neumann_upper {Ω : Set Plane} {k : ℕ} {B : ℝ} (W : Submodule ℝ (Plane → ℝ))
    (hW : Admissible Ω k W) (h : ∀ u : W, u ≠ 0 → rayleigh Ω u.val ≤ B) :
    neumann Ω k ≤ B := by
  have hn : 0 < Module.finrank ℝ W := by rw [hW.2.1]; omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hn
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  have hSup : sSup {b | ∃ u : W, u ≠ 0 ∧ b = rayleigh Ω u.val} ≤ B := by
    refine csSup_le (show {b | ∃ u : W, u ≠ 0 ∧ b = rayleigh Ω u.val}.Nonempty from
      ⟨rayleigh Ω u.val, u, hu, rfl⟩) ?_
    rintro b ⟨v, hv, rfl⟩
    exact h v hv
  have hb : BddBelow {a | ∃ W : Submodule ℝ (Plane → ℝ), Module.Finite ℝ W ∧
      Module.finrank ℝ W = k + 1 ∧ (∀ u ∈ W, ContDiff ℝ ∞ u) ∧
      Function.Injective (fun u : W => Ω.domRestrict u.val) ∧
      a = sSup {b | ∃ u : W, u ≠ 0 ∧ b = rayleigh Ω u.val}} := by
    refine ⟨0, ?_⟩
    rintro a ⟨V, hv, hd, hs, hi, rfl⟩
    exact Real.sSup_nonneg (by rintro b ⟨v, hv, rfl⟩; exact rayleigh_nonneg Ω v.val)
  have hgle : neumann Ω k ≤ sSup {b | ∃ u : W, u ≠ 0 ∧ b = rayleigh Ω u.val} :=
    csInf_le hb ⟨W, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, rfl⟩
  exact hgle.trans hSup

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set
open scoped ContDiff ENNReal

lemma measurable_box (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  ((PiLp.continuous_apply 2 _ 0).measurable isClosed_Icc.measurableSet).inter
    ((PiLp.continuous_apply 2 _ 1).measurable isClosed_Icc.measurableSet)

lemma slice_contDiff (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    ContDiff ℝ 1 (fun t => u (pt x t)) := by
  apply (hu.of_le (by simp)).comp
  have hpt : (fun t => pt x t) = fun t => pt x 0 + t • pt 0 1 := by
    funext t
    ext i
    fin_cases i <;> simp [pt]
  change ContDiff ℝ 1 (fun t => pt x t)
  rw [hpt]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/- A vertical slice starts at zero and lies in a strip of height one. -/
lemma dirichlet_energy {Ω : Set Plane} (hΩ : IsOpen Ω) (hc : Ω ⊆ box 0 1 0 1)
    (hfloor : ∀ x, pt x 0 ∉ Ω) {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (ht : tsupport u ⊆ Ω) :
    (∫ p in Ω, (u p)^2) ≤ ∫ p in Ω, ‖fderiv ℝ u p‖^2 := by
  rw [integral_extend hΩ.measurableSet (measurable_box 0 1 0 1) hc
      (fun p hp => by simp [image_eq_zero_of_notMem_tsupport (fun hh => hp (ht hh))]),
    integral_extend hΩ.measurableSet (measurable_box 0 1 0 1) hc
      (fun p hp => by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hh => hp (ht hh))]),
    setIntegral_box (f := fun x => u x ^ 2) (by fun_prop),
    setIntegral_box (f := fun x => ‖fderiv ℝ u x‖^2) ((hu.continuous_fderiv (by simp)).norm.pow 2)]
  let g := fun z : ℝ × ℝ => (u (pt z.1 z.2))^2
  let d := fun z : ℝ × ℝ => ‖fderiv ℝ u (pt z.1 z.2)‖^2
  have hg : Continuous g := (hu.continuous.comp continuous_pt).pow 2
  have hd : Continuous d := ((hu.continuous_fderiv (by simp)).comp continuous_pt).norm.pow 2
  have hgi := (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) :
    IntegrableOn g (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
  have hdi := (hd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) :
    IntegrableOn d (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
  apply setIntegral_mono_on (Integrable.integral_prod_left (by rwa [Measure.prod_restrict] :
    Integrable g ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))))
    (Integrable.integral_prod_left (by rwa [Measure.prod_restrict] :
    Integrable d ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))))
    isClosed_Icc.measurableSet
  intro x hx
  have infloor : u (pt x 0) = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hfloor x (ht hp))
  have hcont (y : ℝ) : Continuous fun t => d (y,t) := hd.comp (continuous_const.prodMk continuous_id)
  have hosc (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : g (x,y) ≤ ∫ t in Icc (0:ℝ) 1, d (x,t) := by
    have hh := oscillation_bound (fun t => u (pt x t)) (slice_contDiff u hu x) hy
      (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    simp only [infloor, sub_zero, sub_zero, one_mul] at hh
    refine hh.trans (setIntegral_mono_on
      (((slice_contDiff u hu x).continuous_deriv_one.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((hcont x).continuousOn.integrableOn_compact isCompact_Icc) isClosed_Icc.measurableSet ?_)
    intro t ht
    rw [← sq_abs (deriv (fun t => u (pt x t)) t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (vertical_deriv hu x t) _
  have hfixed : Continuous fun t => g (x,t) := hg.comp (continuous_const.prodMk continuous_id)
  calc
    (∫ y in Icc (0:ℝ) 1, g (x,y)) ≤ ∫ _ in Icc (0:ℝ) 1, ∫ t in Icc (0:ℝ) 1, d (x,t) :=
      setIntegral_mono_on (hfixed.continuousOn.integrableOn_compact isCompact_Icc)
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) isClosed_Icc.measurableSet hosc
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)]; simp

lemma firstDirichlet_ge_one {Ω : Set Plane} (hΩ : IsOpen Ω) (hn : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) (hc : Ω ⊆ box 0 1 0 1)
    (hfloor : ∀ x, pt x 0 ∉ Ω) : 1 ≤ firstDirichlet Ω := by
  unfold firstDirichlet
  apply le_csInf
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨u, ht, hs, hd, -, hp'⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hΩ.mem_nhds hp)
    exact ⟨_, u, hd, hs, ht, (by intro h; simp [h] at hp'), rfl⟩
  rintro a ⟨u, hu, hcompact, ht, hne, rfl⟩
  have hl := memLp_restrict_bounded hΩ.measurableSet hb u hu.continuous
  have hp : 0 < ∫ p in Ω, (u p)^2 := by
    have he : ∫ p in Ω, (u p)^2 = ‖hl.toLp u‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (norm_toLp_sq hl).symm
    rw [he]
    apply sq_pos_of_pos
    refine norm_pos_iff.mpr fun hz => ?_
    have hh := hl.coeFn_toLp
    rw [hz] at hh
    have hh' : (fun _ : Plane => (0:ℝ)) =ᵐ[volume.restrict Ω] u := by
      exact (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm.trans hh
    have heq := Measure.eqOn_open_of_ae_eq (μ := volume) hh' hΩ continuous_const.continuousOn
      hu.continuous.continuousOn
    apply hne
    funext p
    by_cases hp : p ∈ Ω
    · simpa using (heq hp).symm
    · exact image_eq_zero_of_notMem_tsupport (fun h => hp (ht h))
  exact (le_div_iff₀ hp).2 (by simpa using dirichlet_energy hΩ hc hfloor hu ht)

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set
open scoped ContDiff ENNReal

def openBox (a b c d : ℝ) : Set Plane := {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d}

lemma isOpen_openBox (a b c d : ℝ) : IsOpen (openBox a b c d) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

lemma isBounded_box (a b c d : ℝ) : Bornology.IsBounded (box a b c d) := by
  have h : box a b c d = pairCoords.symm '' (Icc a b ×ˢ Icc c d) := by
    rw [← box_image, pairCoords.symm.image_preimage]
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image continuous_pt).isBounded

lemma volume_box (a b c d : ℝ) : volume (box a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [← measurePreserving_pairCoords_symm.measure_preimage (measurable_box a b c d).nullMeasurableSet, box_image]
  exact (Measure.prod_prod _ _).trans (by rw [Real.volume_Icc, Real.volume_Icc])

lemma volume_openBox (a b c d : ℝ) : volume (openBox a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  have h : pairCoords.symm ⁻¹' openBox a b c d = Ioo a b ×ˢ Ioo c d := by
    ext z
    rcases z with ⟨x,y⟩
    change pairCoords.symm (x,y) ∈ openBox a b c d ↔ (x,y) ∈ Ioo a b ×ˢ Ioo c d
    rw [pt_coords]
    rfl
  rw [← measurePreserving_pairCoords_symm.measure_preimage (isOpen_openBox a b c d).measurableSet.nullMeasurableSet, h]
  exact (Measure.prod_prod _ _).trans (by rw [Real.volume_Ioo, Real.volume_Ioo])

lemma isConnected_openBox {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsConnected (openBox a b c d) := by
  have he : openBox a b c d = (fun z : ℝ × ℝ => pt z.1 z.2) '' (Ioo a b ×ˢ Ioo c d) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p 0,p 1), hp, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨⟨x,y⟩, hp, rfl⟩
      exact hp
  rw [he]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo hcd)).image _ continuous_pt.continuousOn

noncomputable def rwidth (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 1))

noncomputable def center {n : ℕ} (i : Fin n) : ℝ := 1/2 + (4*(i.val : ℝ) + 2) * rwidth n

noncomputable def room {n : ℕ} (i : Fin n) : Set Plane :=
  openBox (center i - rwidth n / 2) (center i + rwidth n / 2) 0 (rwidth n)

lemma rwidth_pos (n : ℕ) : 0 < rwidth n := by unfold rwidth; positivity

lemma rwidth_le (n : ℕ) : rwidth n ≤ 1/8 := by
  rw [rwidth, div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma center_bounds {n : ℕ} (i : Fin n) : 1/2 < center i - rwidth n ∧ center i + rwidth n < 1 := by
  have hd := rwidth_pos n
  have he : rwidth n * (8 * ((n : ℝ) + 1)) = 1 := by
    unfold rwidth
    exact div_mul_cancel₀ _ (by positivity)
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hip : 0 ≤ (i.val : ℝ) := by positivity
  unfold center
  constructor
  · nlinarith
  · nlinarith [mul_pos (by linarith : 0 < (n : ℝ) - i.val) hd]

lemma center_sep {n : ℕ} {i j : Fin n} (hij : i < j) :
    center i + rwidth n < center j - rwidth n := by
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hw := rwidth_pos n
  unfold center
  nlinarith [mul_nonneg (sub_nonneg.mpr hij') hw.le]

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal

def underRoof (h : ℝ → ℝ) : Set Plane :=
  {p | p 0 ∈ Ioo 0 1 ∧ 0 < p 1 ∧ p 1 < h (p 0)}

lemma roof_open (h : ℝ → ℝ) (hh : Continuous h) : IsOpen (underRoof h) := by
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1) (hh.comp (PiLp.continuous_apply 2 _ 0))))

lemma roof_connected {h : ℝ → ℝ} (hc : Continuous h) (hp : ∀ x, 0 < h x) :
    IsConnected (underRoof h) := by
  let f := fun q : ℝ × ℝ => pt q.1 (q.2 * h q.1)
  have he : underRoof h = f '' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨hx, hy, hh⟩
      refine ⟨(p 0, p 1 / h (p 0)), ⟨hx, div_pos hy (hp _), (div_lt_one (hp _)).2 hh⟩, ?_⟩
      dsimp [f]
      rw [div_mul_cancel₀ _ (hp _).ne']
      ext i
      fin_cases i <;> rfl
    · rintro ⟨⟨x,y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨hx, mul_pos hy.1 (hp _), mul_lt_of_lt_one_left (hp _) hy.2⟩
  rw [he]
  have hf : Continuous f := continuous_pt.comp (continuous_fst.prodMk (continuous_snd.mul
    (hc.comp continuous_fst)))
  exact ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo zero_lt_one)).image _ hf.continuousOn

lemma roof_box {h : ℝ → ℝ} (hh : ∀ x, h x ≤ 1) : underRoof h ⊆ box 0 1 0 1 :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le.trans (hh _)⟩

lemma dist_pt_sq (x y u v : ℝ) : dist (pt x y) (pt u v)^2 = (x-u)^2 + (y-v)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖x-u‖ ^ 2 + ‖y-v‖ ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs]

lemma dist_pt_le (x y u v : ℝ) : dist (pt x y) (pt u v) ≤ |x-u| + |y-v| := by
  have h := dist_pt_sq x y u v
  have hs : (0:ℝ) ≤ dist (pt x y) (pt u v) := dist_nonneg
  have hx := abs_nonneg (x-u)
  have hy := abs_nonneg (y-v)
  have he1 := sq_abs (x-u)
  have he2 := sq_abs (y-v)
  by_contra! hlo
  nlinarith [mul_nonneg hx hy, mul_pos (show 0 < dist (pt x y) (pt u v) + (|x-u|+|y-v|) by linarith)
    (sub_pos.mpr hlo)]

lemma roof_frontier_subset {h : ℝ → ℝ} (hh : Continuous h) (hb : ∀ x, h x ≤ 1) :
    frontier (underRoof h) ⊆
      ((fun y => pt 0 y) '' Icc 0 1 ∪ (fun y => pt 1 y) '' Icc 0 1) ∪
      ((fun x => pt x 0) '' Icc 0 1 ∪ (fun x => pt x (h x)) '' Icc 0 1) := by
  intro p hp
  have hmem := frontier_subset_closure hp
  have hclosed : IsClosed {p : Plane | p 0 ∈ Icc 0 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ h (p 0)} :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1) (hh.comp (PiLp.continuous_apply 2 _ 0))))
  have hsub : underRoof h ⊆ {p : Plane | p 0 ∈ Icc 0 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ h (p 0)} :=
    fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩
  obtain ⟨hx, hyl, hyu⟩ := closure_minimal hsub hclosed hmem
  have hy : p 1 ∈ Icc (0:ℝ) 1 := ⟨hyl, hyu.trans (hb _)⟩
  have hnot : p ∉ underRoof h := by
    have hg := hp.2
    rwa [(roof_open h hh).interior_eq] at hg
  have hpt : pt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  by_cases hx0 : p 0 = 0
  · left; left; exact ⟨p 1, hy, hx0 ▸ hpt⟩
  by_cases hx1 : p 0 = 1
  · left; right; exact ⟨p 1, hy, hx1 ▸ hpt⟩
  by_cases hy0 : p 1 = 0
  · right; left; exact ⟨p 0, hx, hy0 ▸ hpt⟩
  have hye : p 1 = h (p 0) := by
    by_contra hl
    apply hnot
    exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩,
      lt_of_le_of_ne hyl (Ne.symm hy0), lt_of_le_of_ne hyu hl⟩
  right; right
  refine ⟨p 0, hx, ?_⟩
  change pt (p 0) (h (p 0)) = p
  rwa [← hye]

lemma lipschitz_pt_graph {h : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K h) :
    LipschitzWith (1+K) (fun x => pt x (h x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hh := hK.dist_le_mul x y
  simp only [Real.dist_eq] at hh
  calc
    _ ≤ |x-y| + |h x - h y| := dist_pt_le ..
    _ ≤ _ := by rw [NNReal.coe_add, NNReal.coe_one, Real.dist_eq]; linarith

lemma roof_perimeter_upper {h : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K h)
    (hb : ∀ x, h x ≤ 1) :
    μH[(1:ℝ)] (frontier (underRoof h)) ≤ ENNReal.ofReal (4+K) := by
  have hV (x : ℝ) : LipschitzWith 1 (fun y => pt x y) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    simpa [Real.dist_eq] using dist_pt_le x y x z
  have hB : LipschitzWith 1 (fun x => pt x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using dist_pt_le x 0 y 0
  have hx (f : ℝ → Plane) {C : ℝ≥0} (hf : LipschitzWith C f) :
      μH[(1:ℝ)] (f '' Icc (0:ℝ) 1) ≤ (C : ℝ≥0∞) := by
    simpa [hausdorffMeasure_real, Real.volume_Icc] using
      hf.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) (Icc (0:ℝ) 1)
  calc
    _ ≤ μH[(1:ℝ)] ((fun y => pt 0 y) '' Icc 0 1 ∪ (fun y => pt 1 y) '' Icc 0 1) +
      μH[(1:ℝ)] ((fun x => pt x 0) '' Icc 0 1 ∪ (fun x => pt x (h x)) '' Icc 0 1) :=
      (measure_mono (roof_frontier_subset hK.continuous hb)).trans (measure_union_le _ _)
    _ ≤ (1+1) + (1+((1+K : ℝ≥0) : ℝ≥0∞)) :=
      add_le_add ((measure_union_le _ _).trans (add_le_add (hx _ (hV 0)) (hx _ (hV 1))))
        ((measure_union_le _ _).trans (add_le_add (hx _ hB) (hx _ (lipschitz_pt_graph hK))))
    _ = _ := by
      simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 4)
        K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      ring

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal

noncomputable def baseRoof (x : ℝ) : ℝ := max 0 (1/2 - 8 * |x-1/4|)

noncomputable def littleRoofs (n : ℕ) (x : ℝ) : ℝ :=
  min (rwidth n) (max 0 (3 * rwidth n - 4 * infDist x (Set.range (@center n))))

/- The roof adds a base chamber and evenly spaced rooms to a thin corridor. -/
noncomputable def totalRoof (n : ℕ) (ε x : ℝ) : ℝ := ε + max (baseRoof x) (littleRoofs n x)

lemma roof_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : ℝ) : 0 < totalRoof n ε x := by
  have hb : 0 ≤ baseRoof x := le_max_left _ _
  unfold totalRoof
  linarith [le_max_left (baseRoof x) (littleRoofs n x)]

lemma roof_le_one {ε : ℝ} (hε : ε ≤ 1/2) (n : ℕ) (x : ℝ) : totalRoof n ε x ≤ 1 := by
  have hb : baseRoof x ≤ 1/2 := max_le (by norm_num) (by linarith [abs_nonneg (x-1/4)])
  have hc : littleRoofs n x ≤ 1/2 := (min_le_left _ _).trans ((rwidth_le n).trans (by norm_num))
  unfold totalRoof
  linarith [max_le hb hc]

lemma baseRoof_zero {x : ℝ} (h : x ≤ 1/8 ∨ 3/8 ≤ x) : baseRoof x = 0 := by
  apply max_eq_left
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

lemma littleRoofs_zero {n : ℕ} (hn : 0 < n) {x : ℝ}
    (h : ∀ i : Fin n, 3 * rwidth n / 4 ≤ |x - center i|) : littleRoofs n x = 0 := by
  have hne : (Set.range (@center n)).Nonempty := ⟨_, ⟨⟨0,hn⟩,rfl⟩⟩
  have hh : 3 * rwidth n / 4 ≤ infDist x (Set.range (@center n)) :=
    (le_infDist hne).2 (by rintro y ⟨i,rfl⟩; simpa [Real.dist_eq] using h i)
  unfold littleRoofs
  rw [max_eq_left (by linarith), min_eq_right (rwidth_pos n).le]

lemma roof_flat_ends {n : ℕ} (hn : 0 < n) (ε : ℝ) {x : ℝ}
    (hx : x ≤ 1/8 ∨ 1- rwidth n / 4 ≤ x) : totalRoof n ε x = ε := by
  have hr := rwidth_pos n
  have hrb := rwidth_le n
  have hb : baseRoof x = 0 := baseRoof_zero (hx.imp id (fun hx => by linarith))
  have hR : littleRoofs n x = 0 := littleRoofs_zero hn (fun i => by
    have hci := center_bounds i
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith [hci.1])]
      linarith [hci.1]
    · rw [abs_of_nonneg (by linarith [hci.2])]
      linarith [hci.2])
  simp [totalRoof, hb, hR]

lemma room_inside_roof {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    room i ⊆ underRoof (totalRoof n ε) := by
  intro p hp
  have hj := center_bounds i
  have hw := rwidth_pos n
  have hdist := infDist_le_dist_of_mem (x := p 0) (Set.mem_range_self (f := @center n) i)
  rw [Real.dist_eq] at hdist
  have hap : |p 0 - center i| ≤ rwidth n/2 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hh : littleRoofs n (p 0) = rwidth n := by
    unfold littleRoofs
    exact min_eq_left (le_max_of_le_right (by linarith))
  exact ⟨⟨by linarith [hp.1.1, hj.1], by linarith [hp.1.2, hj.2]⟩, hp.2.1, by
    have ht := le_max_right (baseRoof (p 0)) (littleRoofs n (p 0))
    unfold totalRoof; linarith [hp.2.2]⟩

lemma roof_lipschitz (n : ℕ) (ε : ℝ) : LipschitzWith 8 (totalRoof n ε) := by
  have mulLip (C : ℝ≥0) : LipschitzWith C (fun x : ℝ => (C:ℝ)*x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg C.coe_nonneg]
    rfl
  have absLip : LipschitzWith 1 (abs : ℝ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub x y
  have h1 : LipschitzWith 8 baseRoof := by
    unfold baseRoof
    have he : LipschitzWith 1 (fun x : ℝ => x-1/4) := by
      simpa only [add_zero, id_eq] using (LipschitzWith.id (α := ℝ)).sub (LipschitzWith.const (1/4:ℝ))
    have hb : LipschitzWith 8 (fun x : ℝ => 8 * |x - 1/4|) := by
      simpa only [one_mul, mul_one, Function.comp_def, NNReal.coe_ofNat] using (mulLip 8).comp (absLip.comp he)
    simpa only [sup_of_le_right (by norm_num : (0:ℝ≥0) ≤ 8), zero_add] using
      (LipschitzWith.const (0:ℝ)).max ((LipschitzWith.const (1/2:ℝ)).sub hb)
  have h2 : LipschitzWith 4 (littleRoofs n) := by
    unfold littleRoofs
    have h : LipschitzWith 4 (fun x : ℝ => 4 * infDist x (Set.range (@center n))) := by
      simpa only [mul_one, Function.comp_def, NNReal.coe_ofNat] using (mulLip 4).comp
        (lipschitz_infDist_pt (Set.range (@center n)))
    simpa only [sup_of_le_right (by norm_num : (0:ℝ≥0) ≤ 4), zero_add] using
      (LipschitzWith.const (rwidth n)).min
        ((LipschitzWith.const (0:ℝ)).max ((LipschitzWith.const (3*rwidth n)).sub h))
  have hh := h1.max (h2.weaken (by norm_num : (4:ℝ≥0) ≤ 8))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := hh.dist_le_mul x y
  simp only [Real.dist_eq, totalRoof] at h ⊢
  rw [add_sub_add_left_eq_sub]
  simpa only [max_self] using h

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology

noncomputable def rotatePlane (c s : ℝ) (h : c^2 + s^2 = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := pt (c * p 0 - s * p 1) (s * p 0 + c * p 1)
  invFun p := pt (c * p 0 + s * p 1) (-s * p 0 + c * p 1)
  left_inv p := by
    ext i
    fin_cases i
    · change c * (c*p 0-s*p 1) + s*(s*p 0+c*p 1) = p 0
      linear_combination (p 0) * h
    · change -s * (c*p 0-s*p 1) + c*(s*p 0+c*p 1) = p 1
      linear_combination (p 1) * h
  right_inv p := by
    ext i
    fin_cases i
    · change c * (c*p 0+s*p 1) - s*(-s*p 0+c*p 1) = p 0
      linear_combination (p 0) * h
    · change s * (c*p 0+s*p 1) + c*(-s*p 0+c*p 1) = p 1
      linear_combination (p 1) * h
  map_add' p q := by
    ext i
    fin_cases i
    · change c*(p 0+q 0)-s*(p 1+q 1) = (c*p 0-s*p 1)+(c*q 0-s*q 1)
      ring
    · change s*(p 0+q 0)+c*(p 1+q 1) = (s*p 0+c*p 1)+(s*q 0+c*q 1)
      ring
  map_smul' r p := by
    ext i
    fin_cases i
    · change c*(r*p 0)-s*(r*p 1) = r*(c*p 0-s*p 1)
      ring
    · change s*(r*p 0)+c*(r*p 1) = r*(s*p 0+c*p 1)
      ring
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    change ‖c*p 0-s*p 1‖^2 + ‖s*p 0+c*p 1‖^2 = ‖p 0‖^2 + ‖p 1‖^2
    simp only [Real.norm_eq_abs, sq_abs]
    linear_combination ((p 0)^2+(p 1)^2)*h

lemma rotatePlane_apply (c s : ℝ) (h : c^2 + s^2 = 1) (p : Plane) :
    rotatePlane c s h p = pt (c * p 0 - s * p 1) (s * p 0 + c * p 1) := rfl

noncomputable def localRotation (p : Plane) (c s : ℝ) (h : c^2 + s^2 = 1) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.constVAdd ℝ Plane (-p)).trans (rotatePlane c s h).toAffineIsometryEquiv

lemma localRotation_apply (p : Plane) (c s : ℝ) (h : c^2 + s^2 = 1) (q : Plane) :
    localRotation p c s h q = pt (c * (q 0-p 0) - s * (q 1-p 1))
      (s * (q 0-p 0) + c * (q 1-p 1)) := by
  change rotatePlane c s h ((-p) + q) = _
  rw [rotatePlane_apply, show (-p)+q = q-p by abel]
  rfl

def ChartAt (Ω : Set Plane) (p : Plane) : Prop :=
  ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (r : ℝ) (K : ℝ≥0) (g : Space 1 → ℝ),
    0 < r ∧ LipschitzWith K g ∧ ∀ q ∈ ball p r, q ∈ Ω ↔ g (WithLp.toLp 2 (fun i => (e q) i.castSucc)) < (e q) (Fin.last 1)

lemma chart_of_eventually {Ω : Set Plane} {p : Plane} {K : ℝ≥0} (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (g : ℝ → ℝ) (hg : LipschitzWith K g)
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ g ((e q) 0) < (e q) 1) : ChartAt Ω p := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  have hpr : LipschitzWith 1 (fun x : Space 1 => x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hF : dist (x 0) (y 0) ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact PiLp.norm_apply_le (x-y) 0
    simpa only [NNReal.coe_one, one_mul] using hF
  exact ⟨e,r,K,(fun x => g (x 0)),hr, by simpa only [mul_one, Function.comp_def] using hg.comp hpr, hs⟩

lemma chart_lower {Ω : Set Plane} {p : Plane}
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ p 1 < q 1) : ChartAt Ω p := by
  apply chart_of_eventually (localRotation p 1 0 (by norm_num)) (fun _ => 0) (LipschitzWith.const _)
  filter_upwards [h] with q hq
  rw [localRotation_apply]
  change q ∈ Ω ↔ 0 < 0 * (q 0-p 0) + 1 * (q 1-p 1)
  simpa only [zero_mul, one_mul, zero_add, sub_pos] using hq

lemma chart_left {Ω : Set Plane} {p : Plane}
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ p 0 < q 0) : ChartAt Ω p := by
  apply chart_of_eventually (localRotation p 0 1 (by norm_num)) (fun _ => 0) (LipschitzWith.const _)
  filter_upwards [h] with q hq
  rw [localRotation_apply]
  change q ∈ Ω ↔ 0 < 1 * (q 0-p 0) + 0 * (q 1-p 1)
  simpa only [zero_mul, one_mul, add_zero, sub_pos] using hq

lemma chart_right {Ω : Set Plane} {p : Plane}
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ q 0 < p 0) : ChartAt Ω p := by
  apply chart_of_eventually (localRotation p 0 (-1) (by norm_num)) (fun _ => 0) (LipschitzWith.const _)
  filter_upwards [h] with q hq
  rw [localRotation_apply]
  change q ∈ Ω ↔ 0 < (-1) * (q 0-p 0) + 0 * (q 1-p 1)
  rw [hq]
  constructor <;> intro ht <;> linarith

lemma chart_upper {Ω : Set Plane} {p : Plane} {H : ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ q 1 < H (q 0)) : ChartAt Ω p := by
  have hg : LipschitzWith K (fun x => p 1 - H (p 0 - x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have he := hH.dist_le_mul (p 0-x) (p 0-y)
    simp only [Real.dist_eq] at he ⊢
    rw [show p 1 - H (p 0-x) - (p 1 - H (p 0-y)) = -(H (p 0-x) - H (p 0-y)) by ring,
      abs_neg]
    rwa [show p 0 - x - (p 0 - y) = -(x-y) by ring, abs_neg] at he
  apply chart_of_eventually (localRotation p (-1) 0 (by norm_num)) _ hg
  filter_upwards [h] with q hq
  rw [localRotation_apply]
  change q ∈ Ω ↔ p 1 - H (p 0 - ((-1)*(q 0-p 0)-0*(q 1-p 1))) <
    0*(q 0-p 0)+(-1)*(q 1-p 1)
  rw [show p 0 - ((-1)*(q 0-p 0)-0*(q 1-p 1)) = q 0 by ring, hq]
  constructor <;> intro ht <;> linarith

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology

lemma chart_corner {Ω : Set Plane} {p : Plane} (a b : ℝ) (ha : a^2=1) (hb : b^2=1)
    (h : ∀ᶠ q in 𝓝 p, q ∈ Ω ↔ 0 < a*(q 0-p 0) ∧ 0 < b*(q 1-p 1)) : ChartAt Ω p := by
  let t : ℝ := Real.sqrt (1/2)
  have ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have hts : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hrs : (b*t)^2+(a*t)^2 = 1 := by rw [mul_pow, mul_pow, ha, hb, hts]; ring
  have habs : |a*b*t| = t := by
    have ba : |a| = 1 := by nlinarith [sq_abs a, abs_nonneg a]
    have bb : |b| = 1 := by nlinarith [sq_abs b, abs_nonneg b]
    simp [abs_mul, ba, bb, abs_of_pos ht]
  have hl : LipschitzWith 1 (abs : ℝ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  apply chart_of_eventually (localRotation p (b*t) (a*t) hrs) abs hl
  filter_upwards [h] with q hq
  rw [hq, localRotation_apply]
  change (0 < a*(q 0-p 0) ∧ 0 < b*(q 1-p 1)) ↔ _
  let u := q 0-p 0
  let v := q 1-p 1
  change (0 < a*u ∧ 0 < b*v) ↔ |b*t*u - a*t*v| < a*t*u+b*t*v
  have he : b*t*u - a*t*v = (a*b*t)*(a*u-b*v) := by
    linear_combination (-b*t*u)*ha + (a*t*v)*hb
  rw [he, abs_mul, habs, show a*t*u+b*t*v = t*(a*u+b*v) by ring,
    mul_lt_mul_iff_right₀ ht, abs_lt]
  constructor <;> rintro ⟨hh, hh'⟩ <;> constructor <;> linarith

/- The only corner charts are at the ends, where the roof is locally flat. -/
lemma roof_lipschitzDomain {H : ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (hp : ∀ x, 0 < H x) (hb : ∀ x, H x ≤ 1) {ε : ℝ}
    (hl : ∀ᶠ x in 𝓝 (0:ℝ), H x = ε) (hr : ∀ᶠ x in 𝓝 (1:ℝ), H x = ε) :
    LipschitzDomain (d := 1) (underRoof H) := by
  refine ⟨roof_open H hH.continuous, roof_connected hH.continuous hp,
    (isBounded_box 0 1 0 1).subset (roof_box hb), ?_⟩
  intro p hpF
  change ChartAt (underRoof H) p
  have hco0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
  have hco1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
  have hevent (f g : Plane → ℝ) (hf : Continuous f) (hg : Continuous g) (h : f p < g p) :
      ∀ᶠ x in 𝓝 p, f x < g x := (isOpen_lt hf hg).mem_nhds h
  have hclosed : IsClosed {p : Plane | p 0 ∈ Icc 0 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ H (p 0)} :=
    (isClosed_Icc.preimage hco0).inter ((isClosed_le continuous_const hco1).inter
      (isClosed_le hco1 (hH.continuous.comp hco0)))
  have hsub : underRoof H ⊆ {p : Plane | p 0 ∈ Icc 0 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ H (p 0)} :=
    fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩
  obtain ⟨hx, hyl, hyu⟩ := closure_minimal hsub hclosed (frontier_subset_closure hpF)
  have hnot : p ∉ underRoof H := by
    have hn := hpF.2
    rwa [(roof_open H hH.continuous).interior_eq] at hn
  rcases eq_or_ne (p 0) 0 with hx0 | hx0
  · have hE : H (p 0) = ε := hx0 ▸ hl.self_of_nhds
    have hnear : ∀ᶠ q in 𝓝 p, H (q 0) = ε := by
      have ht := hco0.continuousAt (x := p)
      change Tendsto (fun q : Plane => q 0) (𝓝 p) (𝓝 (p 0)) at ht
      rw [hx0] at ht
      exact ht.eventually hl
    have hxR := hevent _ _ hco0 continuous_const (by linarith : p 0 < 1)
    rcases hyl.eq_or_lt with hy0 | hy0
    · apply chart_corner 1 1 (by norm_num) (by norm_num)
      filter_upwards [hnear, hxR, hevent _ _ hco1 continuous_const (by linarith [hp (p 0)] : p 1 < ε)] with q hq hxr hyr
      simp only [underRoof, mem_setOf_eq, mem_Ioo, hq, hxr, hyr, and_true, hx0, ← hy0, sub_zero, one_mul]
    · rcases hyu.eq_or_lt with hy1 | hy1
      · have hY := hy1.trans hE
        apply chart_corner 1 (-1) (by norm_num) (by norm_num)
        filter_upwards [hnear, hxR, hevent _ _ continuous_const hco1 hy0] with q hq hxr hxy
        simp only [underRoof, mem_setOf_eq, mem_Ioo, hq, hxr, hxy, and_true, true_and, hx0, sub_zero,
          one_mul, neg_one_mul, neg_sub, sub_pos, hY]
      · apply chart_left
        filter_upwards [hnear, hxR, hevent _ _ continuous_const hco1 hy0,
          hevent _ _ hco1 continuous_const (hy1.trans_le hE.le)] with q hq hxr hya hyb
        simp [underRoof, hx0, hq, hxr, hya, hyb]
  rcases eq_or_ne (p 0) 1 with hx1 | hx1
  · have hE : H (p 0) = ε := hx1 ▸ hr.self_of_nhds
    have hnear : ∀ᶠ q in 𝓝 p, H (q 0) = ε := by
      have ht := hco0.continuousAt (x := p)
      change Tendsto (fun q : Plane => q 0) (𝓝 p) (𝓝 (p 0)) at ht
      rw [hx1] at ht
      exact ht.eventually hr
    have hxL := hevent _ _ continuous_const hco0 (by linarith : 0 < p 0)
    rcases hyl.eq_or_lt with hy0 | hy0
    · apply chart_corner (-1) 1 (by norm_num) (by norm_num)
      filter_upwards [hnear, hxL, hevent _ _ hco1 continuous_const (by linarith [hp (p 0)] : p 1 < ε)] with q hq hxl hyr
      simp [underRoof, hq, hxl, hyr, hx1, ← hy0, sub_pos]
    · rcases hyu.eq_or_lt with hy1 | hy1
      · have hY := hy1.trans hE
        apply chart_corner (-1) (-1) (by norm_num) (by norm_num)
        filter_upwards [hnear, hxL, hevent _ _ continuous_const hco1 hy0] with q hq hxl hxy
        simp [underRoof, hq, hxl, hxy, hx1, hY, sub_pos]
      · apply chart_right
        filter_upwards [hnear, hxL, hevent _ _ continuous_const hco1 hy0,
          hevent _ _ hco1 continuous_const (hy1.trans_le hE.le)] with q hq hxl hya hyb
        simp [underRoof, hx1, hq, hxl, hya, hyb]
  have hxL := hevent _ _ continuous_const hco0 (lt_of_le_of_ne hx.1 hx0.symm)
  have hxR := hevent _ _ hco0 continuous_const (lt_of_le_of_ne hx.2 hx1)
  rcases hyl.eq_or_lt with hy0 | hy0
  · have ht' : p 1 < H (p 0) := by rw [← hy0]; exact hp _
    apply chart_lower
    filter_upwards [hxL, hxR, hevent _ _ hco1 (hH.continuous.comp hco0) ht'] with q hl hr ht
    change q 1 < H (q 0) at ht
    simp [underRoof, hl, hr, ht, ← hy0]
  · apply chart_upper hH
    filter_upwards [hxL, hxR, hevent _ _ continuous_const hco1 hy0] with q hl hr ht
    simp [underRoof, hl, hr, ht]

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology

noncomputable def roomsDomain (n : ℕ) (ε : ℝ) : Set Plane := underRoof (totalRoof n ε)

lemma rooms_lipschitzDomain {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    LipschitzDomain (d := 1) (roomsDomain n ε) := by
  apply roof_lipschitzDomain (roof_lipschitz n ε) (roof_pos hε n) (roof_le_one he n)
  · filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8)] with x hx
    exact roof_flat_ends hn ε (Or.inl hx.le)
  · filter_upwards [Ioi_mem_nhds (by linarith [rwidth_pos n] : 1-rwidth n/4 < 1)] with x hx
    exact roof_flat_ends hn ε (Or.inr hx.le)

lemma roof_perimeter_lower {H : ℝ → ℝ} (hH : Continuous H) (hp : ∀ x, 0 < H x) :
    1 ≤ μH[(1:ℝ)] (frontier (underRoof H)) := by
  have hs : (fun x => pt x 0) '' Ioo (0:ℝ) 1 ⊆ frontier (underRoof H) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨Metric.mem_closure_iff.2 ?_, ?_⟩
    · intro r hr
      let y := min (r/2) (H x/2)
      have hy : 0 < y := lt_min (by linarith) (by linarith [hp x])
      have hyR : y < r := (min_le_left _ _).trans_lt (by linarith)
      have hyH : y < H x := (min_le_right _ _).trans_lt (by linarith [hp x])
      refine ⟨pt x y, ⟨hx,hy,hyH⟩, ?_⟩
      have hd := dist_pt_le x 0 x y
      have hdist : dist (pt x 0) (pt x y) ≤ y := by
        simpa [abs_of_neg (neg_neg_of_pos hy)] using hd
      exact hdist.trans_lt hyR
    · rw [(roof_open H hH).interior_eq]
      intro h
      exact lt_irrefl 0 h.2.1
  have hi : Isometry (fun x => pt x 0) := by
    apply Isometry.of_dist_eq
    intro x y
    have hd := dist_pt_sq x 0 y 0
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hd
    rw [Real.dist_eq]
    nlinarith [sq_abs (x-y), abs_nonneg (x-y), dist_nonneg (x := pt x 0) (y := pt y 0)]
  have hM := measure_mono (μ := μH[(1:ℝ)]) hs
  rw [hi.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Ioo] at hM
  simpa using hM

lemma rooms_ratio {n : ℕ} {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/2) :
    0 < isoperimetricRatio (d := 1) (roomsDomain n ε) ∧
      isoperimetricRatio (d := 1) (roomsDomain n ε) ≤ 9216 := by
  let Ω := roomsDomain n ε
  have hbox : Ω ⊆ box 0 1 0 1 := roof_box (roof_le_one he n)
  have hvU : volume Ω ≤ 1 := by
    simpa [volume_box] using measure_mono (μ := (volume : Measure Plane)) hbox
  have hvF : volume Ω ≠ ⊤ := ((hvU.trans_lt ENNReal.one_lt_top)).ne
  have hsub : openBox (1/4-1/32) (1/4+1/32) 0 (1/4) ⊆ Ω := by
    intro p hp
    have hx : |p 0-1/4| ≤ 1/32 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    refine ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.1, ?_⟩
    have hB : 1/4 ≤ baseRoof (p 0) := le_max_of_le_right (by linarith)
    have hM := le_max_left (baseRoof (p 0)) (littleRoofs n (p 0))
    unfold totalRoof
    linarith [hp.2.2]
  have hvL : (1:ℝ)/64 ≤ (volume Ω).toReal := by
    have hv := ENNReal.toReal_mono hvF (measure_mono (μ := (volume : Measure Plane)) hsub)
    norm_num [volume_openBox, ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hv ⊢
    exact hv
  have hpL : (1:ℝ≥0∞) ≤ μH[(1:ℝ)] (frontier Ω) :=
    roof_perimeter_lower (roof_lipschitz n ε).continuous (roof_pos hε n)
  have hpU : μH[(1:ℝ)] (frontier Ω) ≤ 12 := by
    have h := roof_perimeter_upper (roof_lipschitz n ε) (roof_le_one he n)
    have heq : (4:ℝ) + ((8:ℝ≥0):ℝ) = 12 := by norm_num
    simpa only [Ω, roomsDomain, heq, ENNReal.ofReal_ofNat] using h
  have hpF : μH[(1:ℝ)] (frontier Ω) ≠ ⊤ := ((hpU.trans_lt (by simp))).ne
  have hpLt : (1:ℝ) ≤ (μH[(1:ℝ)] (frontier Ω)).toReal := by
    simpa using ENNReal.toReal_mono hpF hpL
  have hpUt : (μH[(1:ℝ)] (frontier Ω)).toReal ≤ 12 := by
    simpa using ENNReal.toReal_mono (b := (12:ℝ≥0∞)) (by simp) hpU
  have hvP : 0 < (volume Ω).toReal := by linarith
  change 0 < isoperimetricRatio (d := 1) Ω ∧ isoperimetricRatio (d := 1) Ω ≤ _
  unfold isoperimetricRatio
  norm_num
  refine ⟨div_pos (by positivity) hvP, (div_le_iff₀ hvP).2 ?_⟩
  nlinarith

noncomputable def roomBump : ContDiffBump (0 : ℝ) where
  rIn := 3/4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma roomBump_one {x : ℝ} (hx : |x| ≤ 3/4) : roomBump x = 1 := by
  apply roomBump.one_of_mem_closedBall
  simpa [roomBump, Real.dist_eq] using hx

lemma roomBump_zero {x : ℝ} (hx : 1 ≤ |x|) : roomBump x = 0 := by
  apply roomBump.zero_of_le_dist
  simpa [roomBump, Real.dist_eq] using hx

lemma roomBump_deriv_zero {x : ℝ} (hx : |x| < 3/4 ∨ 1 < |x|) :
    deriv roomBump x = 0 := by
  rcases hx with hh | hh
  · have h := roomBump.eventuallyEq_one_of_mem_ball
      (show x ∈ ball 0 roomBump.rIn by simpa [roomBump, Real.dist_eq] using hh)
    exact ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq h).deriv
  · have h : roomBump =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hh] with y hy
      exact roomBump_zero hy.le
    exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h).deriv

lemma roomBump_bound : ∃ D : ℝ, 0 < D ∧ ∀ x, |deriv roomBump x| ≤ D := by
  obtain ⟨C,hC⟩ := (roomBump.contDiff.continuous_deriv_one).norm.bddAbove_range_of_hasCompactSupport
    (roomBump.hasCompactSupport.deriv.norm)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (mem_range_self x)).trans (le_max_right ..)

noncomputable def horizontal : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

lemma horizontal_norm : ‖horizontal‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  simpa [horizontal] using PiLp.norm_apply_le p 0

noncomputable def roomArg {n : ℕ} (i : Fin n) (p : Plane) : ℝ := (p 0 - center i) / rwidth n

noncomputable def roomMode {n : ℕ} (i : Fin n) (p : Plane) : ℝ := roomBump (roomArg i p)

lemma roomMode_smooth {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (roomMode i) :=
  roomBump.contDiff.comp ((horizontal.contDiff.sub contDiff_const).div_const _)

lemma roomMode_fderiv {n : ℕ} (i : Fin n) (p : Plane) :
    fderiv ℝ (roomMode i) p = (deriv roomBump (roomArg i p) / rwidth n) • horizontal := by
  have hArg : HasFDerivAt (roomArg i) ((rwidth n)⁻¹ • horizontal) p := by
    have h := (horizontal.hasFDerivAt (x := p).sub_const (center i)).const_smul (rwidth n)⁻¹
    have hf : roomArg i = (rwidth n)⁻¹ • (fun x : Plane => horizontal x - center i) := by
      funext q
      change (q 0 - center i) / rwidth n = (rwidth n)⁻¹ * (q 0 - center i)
      exact div_eq_inv_mul ..
    rw [hf]
    exact h
  have hB := ((roomBump.contDiff : ContDiff ℝ 1 roomBump).differentiable (by simp) (roomArg i p)).hasDerivAt
  have h := (hB.comp_hasFDerivAt p hArg).fderiv
  rw [show roomMode i = roomBump ∘ roomArg i from rfl, h]
  ext q
  simp [div_eq_mul_inv, mul_assoc]

lemma roomMode_zero {n : ℕ} {i : Fin n} {p : Plane} (hp : rwidth n < |p 0 - center i|) :
    roomMode i p = 0 := by
  apply roomBump_zero
  rw [roomArg, abs_div, abs_of_pos (rwidth_pos n)]
  exact (le_div_iff₀ (rwidth_pos n)).2 (by simpa using hp.le)

lemma roomMode_one {n : ℕ} {i : Fin n} {p : Plane} (hp : |p 0 - center i| ≤ rwidth n/2) :
    roomMode i p = 1 := by
  apply roomBump_one
  rw [roomArg, abs_div, abs_of_pos (rwidth_pos n)]
  exact (div_le_iff₀ (rwidth_pos n)).2 (by linarith [rwidth_pos n])

lemma roomMode_fderiv_zero {n : ℕ} {i : Fin n} {p : Plane}
    (hp : |p 0-center i| < 3*rwidth n/4 ∨ rwidth n < |p 0-center i|) :
    fderiv ℝ (roomMode i) p = 0 := by
  rw [roomMode_fderiv, roomBump_deriv_zero, zero_div, zero_smul]
  rw [roomArg, abs_div, abs_of_pos (rwidth_pos n)]
  exact hp.imp (fun h => (div_lt_iff₀ (rwidth_pos n)).2 (by linarith))
    (fun h => (lt_div_iff₀ (rwidth_pos n)).2 (by simpa using h))

lemma roomMode_fderiv_bound {n : ℕ} (i : Fin n) (p : Plane)
    {D : ℝ} (hD : ∀ x, |deriv roomBump x| ≤ D) :
    ‖fderiv ℝ (roomMode i) p‖ ≤ D / rwidth n := by
  rw [roomMode_fderiv, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (rwidth_pos n)]
  exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (rwidth_pos n).le) horizontal_norm).trans
    (div_le_div_of_nonneg_right (hD _) (rwidth_pos n).le)

end OMA.X_arxiv_1906_10061

namespace OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology

lemma room_separated {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x : ℝ}
    (hi : |x-center i| ≤ rwidth n) : rwidth n < |x-center j| := by
  have hi' := abs_le.mp hi
  by_contra! h
  have hj := abs_le.mp h
  rcases lt_or_gt_of_ne hij with hlt | hlt <;> linarith [center_sep hlt]

/- A mode varies only in the low corridor, where its horizontal coordinate is away from every room. -/
lemma room_gradient_supported {n : ℕ} (hn : 0 < n) {ε : ℝ} {i : Fin n} {p : Plane}
    (hp : p ∈ roomsDomain n ε)
    (hder : fderiv ℝ (roomMode i) p ≠ 0) :
    p ∈ box (center i-rwidth n) (center i+rwidth n) 0 ε := by
  have h1 : 3*rwidth n/4 ≤ |p 0-center i| :=
    not_lt.mp (fun h => hder (roomMode_fderiv_zero (Or.inl h)))
  have h2 : |p 0-center i| ≤ rwidth n :=
    not_lt.mp (fun h => hder (roomMode_fderiv_zero (Or.inr h)))
  obtain ⟨hxL,hxR⟩ := abs_le.mp h2
  have hb : baseRoof (p 0) = 0 := baseRoof_zero (Or.inr (by linarith [(center_bounds i).1]))
  have hl : littleRoofs n (p 0) = 0 := littleRoofs_zero hn (fun j => by
    by_cases hj : i = j
    · simpa [← hj] using h1
    · linarith [room_separated hj h2, rwidth_pos n])
  have ht : totalRoof n ε (p 0) = ε := by simp [totalRoof, hb, hl]
  exact ⟨⟨by linarith, by linarith⟩, hp.2.1.le, ht ▸ hp.2.2.le⟩

lemma continuous_integrableOn_bounded {s : Set Plane} (hb : Bornology.IsBounded s)
    {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f s :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma room_mass {n : ℕ} {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/2) (i : Fin n) :
    rwidth n ^ 2 ≤ ∫ p in roomsDomain n ε, (roomMode i p)^2 := by
  let Ω := roomsDomain n ε
  have hsub : room i ⊆ Ω := room_inside_roof he i
  have hb : Bornology.IsBounded Ω := (isBounded_box 0 1 0 1).subset (roof_box (roof_le_one hle n))
  have hv : (volume (room i)).toReal = rwidth n ^ 2 := by
    unfold room
    rw [volume_openBox, ENNReal.toReal_mul,
      show center i + rwidth n / 2 - (center i-rwidth n/2) = rwidth n by ring,
      sub_zero, ENNReal.toReal_ofReal (rwidth_pos n).le, pow_two]
  have hm : MeasurableSet (room i) := (isOpen_openBox ..).measurableSet
  have hI : (∫ p in room i, (roomMode i p)^2) = rwidth n^2 := by
    calc
      _ = ∫ _ in room i, (1:ℝ) := by
        apply integral_congr_ae
        apply (ae_restrict_iff' hm).2
        exact ae_of_all _ (fun p hp => by
          have hh : |p 0-center i| ≤ rwidth n/2 :=
            abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
          simp [roomMode_one hh])
      _ = _ := by rw [setIntegral_const]; simpa [Measure.real] using hv
  rw [← hI]
  exact setIntegral_mono_set
    (continuous_integrableOn_bounded hb ((roomMode_smooth i).continuous.pow 2))
    (ae_of_all _ fun p => sq_nonneg _) (ae_of_all _ hsub)

lemma room_energy {n : ℕ} (hn : 0 < n) {D ε : ℝ} (hD : 0 < D)
    (hbound : ∀ x, |deriv roomBump x| ≤ D) (he : 0 < ε)
    (hthin : ε ≤ rwidth n^3/(4*D^2)) (i : Fin n) :
    (∫ p in roomsDomain n ε, ‖fderiv ℝ (roomMode i) p‖^2) ≤ rwidth n^2 := by
  let Ω := roomsDomain n ε
  let T := box (center i-rwidth n) (center i+rwidth n) 0 ε
  let f := fun p => ‖fderiv ℝ (roomMode i) p‖^2
  let C := (D/rwidth n)^2
  have ho : MeasurableSet Ω := (roof_open _ (roof_lipschitz n ε).continuous).measurableSet
  have hm : MeasurableSet T := measurable_box ..
  have hv : (volume T).toReal = (2*rwidth n)*ε := by
    change (volume (box (center i-rwidth n) (center i+rwidth n) 0 ε)).toReal = _
    rw [volume_box, ENNReal.toReal_mul,
      show center i+rwidth n-(center i-rwidth n) = 2*rwidth n by ring, sub_zero,
      ENNReal.toReal_ofReal (by linarith [rwidth_pos n]), ENNReal.toReal_ofReal he.le]
  have ht : Bornology.IsBounded T := isBounded_box ..
  have hf : Continuous f := ((roomMode_smooth i).continuous_fderiv (by simp)).norm.pow 2
  have hzero (p : Plane) (hp : p ∈ Ω) (hpT : p ∉ T) : f p = 0 := by
    have hh : fderiv ℝ (roomMode i) p = 0 := by
      by_contra h
      exact hpT (room_gradient_supported hn hp h)
    simp [f, hh]
  calc
    _ = ∫ p in Ω, T.indicator f p := by
      apply integral_congr_ae
      apply (ae_restrict_iff' ho).2
      refine ae_of_all _ fun p hp => ?_
      change f p = T.indicator f p
      by_cases h : p ∈ T
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hzero p hp h]
    _ = ∫ p in T ∩ Ω, f p := by
      rw [integral_indicator hm, Measure.restrict_restrict hm]
    _ ≤ ∫ p in T, f p :=
      setIntegral_mono_set (continuous_integrableOn_bounded ht hf)
        (ae_of_all _ fun p => sq_nonneg _) (ae_of_all _ inter_subset_left)
    _ ≤ ∫ _ in T, C := by
      apply setIntegral_mono_on (continuous_integrableOn_bounded ht hf)
        (continuous_integrableOn_bounded ht continuous_const) hm
      intro p _
      exact pow_le_pow_left₀ (norm_nonneg _) (roomMode_fderiv_bound i p hbound) _
    _ = C * ((2*rwidth n)*ε) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hv, mul_comm]
    _ ≤ rwidth n^2 := by
      have hw := rwidth_pos n
      have hmul := (le_div_iff₀ (by positivity : 0 < 4*D^2)).1 hthin
      dsimp [C]
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hw)]
      nlinarith [mul_le_mul_of_nonneg_right hmul hw.le]

lemma sum_norm_sq_of_separated {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (v : ι → E) (h : ∀ i j, i ≠ j → v i = 0 ∨ v j = 0) :
    ‖∑ i, v i‖^2 = ∑ i, ‖v i‖^2 := by
  classical
  by_cases hn : ∃ i, v i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    have hz (j : ι) (hj : j ≠ i) := (h j i hj).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp)]
  · push_neg at hn
    simp [hn]

lemma integral_mode_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Plane} (hb : Bornology.IsBounded Ω) (v : ι → Plane → E)
    (hc : ∀ i, Continuous (v i)) (c : ι → ℝ)
    (hs : ∀ p i j, i ≠ j → v i p = 0 ∨ v j p = 0) :
    (∫ p in Ω, ‖∑ i, c i • v i p‖^2) = ∑ i, c i^2 * ∫ p in Ω, ‖v i p‖^2 := by
  classical
  calc
    _ = ∫ p in Ω, ∑ i, c i^2 * ‖v i p‖^2 := by
      congr 1
      funext p
      rw [sum_norm_sq_of_separated (fun i => c i • v i p) (fun i j hij => by
        rcases hs p i j hij with h | h
        · left; simp [h]
        · right; simp [h])]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    _ = _ := by
      let f (i : ι) (p : Plane) := c i^2 * ‖v i p‖^2
      have hf (i : ι) : IntegrableOn (f i) Ω :=
        continuous_integrableOn_bounded hb (continuous_const.mul ((hc i).norm.pow 2))
      change (∫ p in Ω, ∑ i, f i p) = _
      rw [integral_finsetSum Finset.univ (f := f) (fun i _ => hf i)]
      exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)

noncomputable def modeMap {n m : ℕ} (ι : Fin m → Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun c := ∑ i, c i • roomMode (ι i)
  map_add' c d := by
    change (∑ i, (c i+d i) • roomMode (ι i)) =
      (∑ i, c i • roomMode (ι i)) + ∑ i, d i • roomMode (ι i)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ i, (r*c i) • roomMode (ι i)) = r • ∑ i, c i • roomMode (ι i)
    simp only [mul_smul, Finset.smul_sum]

lemma modeMap_apply {n m : ℕ} (ι : Fin m → Fin n) (c : Fin m → ℝ) (p : Plane) :
    modeMap ι c p = ∑ i, c i • roomMode (ι i) p := by
  simp only [modeMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply]

lemma modeMap_smooth {n m : ℕ} (ι : Fin m → Fin n) (c : Fin m → ℝ) :
    ContDiff ℝ ∞ (modeMap ι c) := by
  rw [show modeMap ι c = fun p => ∑ i, c i • roomMode (ι i) p from funext (modeMap_apply ι c)]
  exact ContDiff.sum (s := Finset.univ)
    (fun i _ => (roomMode_smooth (ι i)).const_smul (c i))

lemma modeMap_fderiv {n m : ℕ} (ι : Fin m → Fin n) (c : Fin m → ℝ) (p : Plane) :
    fderiv ℝ (modeMap ι c) p = ∑ i, c i • fderiv ℝ (roomMode (ι i)) p := by
  have h := HasFDerivAt.sum (u := Finset.univ)
    (fun i _ => ((roomMode_smooth (ι i)).differentiable (by simp) p).hasFDerivAt.const_smul (c i))
  rw [show modeMap ι c = ∑ i, c i • roomMode (ι i) from rfl]
  exact h.fderiv

lemma modeMap_restrict_injective {n m : ℕ} {ε : ℝ} (he : 0 < ε)
    {ι : Fin m → Fin n} (hi : Function.Injective ι) :
    Function.Injective (fun c => (roomsDomain n ε).domRestrict (modeMap ι c)) := by
  intro c d h
  classical
  funext i
  let p := pt (center (ι i)) (rwidth n/2)
  have hw := rwidth_pos n
  have hpi : p 0 = center (ι i) := rfl
  have hp : p ∈ room (ι i) :=
    ⟨⟨by change center (ι i)-rwidth n/2 < center (ι i); linarith, by
      change center (ι i) < center (ι i)+rwidth n/2; linarith⟩, by
      change 0 < rwidth n/2; positivity, by change rwidth n/2 < rwidth n; linarith⟩
  have hP : p ∈ roomsDomain n ε := room_inside_roof he (ι i) hp
  have hI : |p 0-center (ι i)| ≤ rwidth n := by simp [hpi, hw.le]
  have hZ (j : Fin m) (hj : j ≠ i) : roomMode (ι j) p = 0 :=
    roomMode_zero (room_separated (fun h => hj (hi h).symm) hI)
  have hO : roomMode (ι i) p = 1 := roomMode_one (by rw [hpi, sub_self, abs_zero]; positivity)
  have hv (a : Fin m → ℝ) : modeMap ι a p = a i := by
    rw [modeMap_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hZ j hj]) (by simp)]
    simp [hO, smul_eq_mul]
  have hh : modeMap ι c p = modeMap ι d p := congrFun h ⟨p,hP⟩
  simpa only [hv] using hh

/- Disjoint horizontal supports make both quadratic forms diagonal in the modes. -/
lemma rooms_neumann {n : ℕ} (hn : 0 < n) {D ε : ℝ} (hD : 0 < D)
    (hbound : ∀ x, |deriv roomBump x| ≤ D) (he : 0 < ε) (hle : ε ≤ 1/2)
    (hthin : ε ≤ rwidth n^3/(4*D^2)) {k : ℕ} (hk : k < n) :
    neumann (roomsDomain n ε) k ≤ 1 := by
  let Ω := roomsDomain n ε
  let ι : Fin (k+1) → Fin n := Fin.castLE (Nat.succ_le_of_lt hk)
  have hi : Function.Injective ι := Fin.castLE_injective _
  have hri := modeMap_restrict_injective he hi
  have hin : Function.Injective (modeMap ι) := fun a b hab => hri (congrArg (Ω.domRestrict) hab)
  let W := (modeMap ι).range
  have hW : Admissible Ω k W := by
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · simpa [W, Module.finrank_fin_fun] using LinearMap.finrank_range_of_inj hin
    · rintro _ ⟨c,rfl⟩
      exact modeMap_smooth ι c
    · rintro ⟨u, ⟨c,hc⟩⟩ ⟨v, ⟨d,hd⟩⟩ h
      have h' : Ω.domRestrict u = Ω.domRestrict v := h
      rw [← hc, ← hd] at h'
      exact Subtype.ext (hc.symm.trans ((congrArg (modeMap ι) (hri h')).trans hd))
  apply neumann_upper W hW
  rintro ⟨u, ⟨c,rfl⟩⟩ hu
  change rayleigh Ω (modeMap ι c) ≤ 1
  have hb : Bornology.IsBounded Ω := (isBounded_box 0 1 0 1).subset (roof_box (roof_le_one hle n))
  have hsep (p : Plane) (i j : Fin (k+1)) (hij : i ≠ j) :
      rwidth n < |p 0-center (ι i)| ∨ rwidth n < |p 0-center (ι j)| := by
    by_cases h : rwidth n < |p 0-center (ι i)|
    · exact Or.inl h
    · exact Or.inr (room_separated (fun e => hij (hi e)) (not_lt.mp h))
  have hg : (∫ p in Ω, ‖fderiv ℝ (modeMap ι c) p‖^2) =
      ∑ i, c i^2 * ∫ p in Ω, ‖fderiv ℝ (roomMode (ι i)) p‖^2 := by
    simp only [modeMap_fderiv]
    exact integral_mode_sum hb _ (fun i => (roomMode_smooth _).continuous_fderiv (by simp)) c
      (fun p i j hij => (hsep p i j hij).imp
        (fun h => roomMode_fderiv_zero (Or.inr h)) (fun h => roomMode_fderiv_zero (Or.inr h)))
  have hm : (∫ p in Ω, (modeMap ι c p)^2) =
      ∑ i, c i^2 * ∫ p in Ω, (roomMode (ι i) p)^2 := by
    simpa only [modeMap_apply, Real.norm_eq_abs, sq_abs] using
      integral_mode_sum hb (fun i => roomMode (ι i)) (fun i => (roomMode_smooth _).continuous) c
        (fun p i j hij => (hsep p i j hij).imp roomMode_zero roomMode_zero)
  have hquot : (∫ p in Ω, ‖fderiv ℝ (modeMap ι c) p‖^2) ≤ ∫ p in Ω, (modeMap ι c p)^2 := by
    rw [hg, hm]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      ((room_energy hn hD hbound he hthin (ι i)).trans (room_mass he hle (ι i)))
      (sq_nonneg _)
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    have hcz : c = 0 := funext fun i => by_contra fun hi => h ⟨i,hi⟩
    apply hu
    apply Subtype.ext
    change modeMap ι c = 0
    rw [hcz, map_zero]
  have hp : 0 < ∫ p in Ω, (modeMap ι c p)^2 := by
    rw [hm]
    obtain ⟨i,hi⟩ := hc
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (by
      exact le_trans (sq_nonneg (rwidth n)) (room_mass he hle (ι j))))
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi)
        ((sq_pos_of_pos (rwidth_pos n)).trans_le (room_mass he hle (ι i)))⟩
  exact (div_le_one hp).2 hquot

end OMA.X_arxiv_1906_10061

open OMA.S_arxiv_1906_10061 OMA.X_arxiv_1906_10061 MeasureTheory Set
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_10061.main) := by
  intro h
  obtain ⟨c₁,c₂,hc₁,hc₂,hbounds⟩ := h 1 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (c₂*9216)
  have hnpos : 0 < n := by
    exact_mod_cast ((show (0:ℝ) < c₂*9216 by positivity).trans hn)
  obtain ⟨D,hD,hDb⟩ := roomBump_bound
  let ε := min (rwidth n/2) (rwidth n^3/(4*D^2))
  have he : 0 < ε := lt_min (by positivity [rwidth_pos n]) (by positivity [rwidth_pos n])
  have hsmall : ε ≤ 1/2 := (min_le_left _ _).trans (by linarith [rwidth_le n])
  let Ω := roomsDomain n ε
  have hdom : LipschitzDomain (d := 1) Ω := rooms_lipschitzDomain hnpos he hsmall
  have hrat := rooms_ratio (n := n) he hsmall
  have hmain := hbounds Ω hdom
  have hfirst : 1 ≤ firstDirichlet Ω :=
    firstDirichlet_ge_one hdom.1 hdom.2.1.nonempty hdom.2.2.1 (roof_box (roof_le_one hsmall n))
      (fun x hp => lt_irrefl (0:ℝ) hp.2.1)
  have hlow {k : ℕ} (hk : k < n) : neumann Ω k ≤ firstDirichlet Ω :=
    (rooms_neumann hnpos hD hDb he hsmall (min_le_right _ _) hk).trans hfirst
  have hpos : 0 < (eigenvalueCount Ω : ℝ) := (mul_pos hc₁ hrat.1).trans_le hmain.1
  have hpos' : 0 < eigenvalueCount Ω := by exact_mod_cast hpos
  let : Finite {k : ℕ // neumann Ω k ≤ firstDirichlet Ω} := (Nat.card_pos_iff.mp hpos').2
  let f (i : Fin n) : {k : ℕ // neumann Ω k ≤ firstDirichlet Ω} := ⟨i,hlow i.isLt⟩
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg Subtype.val hij)
  have hcard : n ≤ eigenvalueCount Ω := by
    simpa [eigenvalueCount] using Nat.card_le_card_of_injective f hf
  have hineq : (n:ℝ) ≤ (eigenvalueCount Ω : ℝ) := by exact_mod_cast hcard
  exact hn.not_ge (hineq.trans (hmain.2.trans (mul_le_mul_of_nonneg_left hrat.2 hc₂.le)))
