import OMAStatements.S_mo_439461

open OMA.S_mo_439461
open Set MeasureTheory Topology Filter

namespace OMA.P_mo_439461

noncomputable def e : Space := (1, 0, 0)

noncomputable def P : TangentLine :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight e, e, by norm_num [dot, e], by
    intro v
    simp [e, dot, ContinuousLinearMap.smulRight_apply]⟩

def j (p : ℝ × ℝ) : Space := (p.1, 0, p.2)

lemma cj : Continuous j := by
  unfold j
  fun_prop

lemma ej : IsClosedEmbedding j := by
  apply Function.LeftInverse.isClosedEmbedding (f := fun p : Space => (p.1, p.2.2))
  · intro p
    cases p
    rfl
  · fun_prop
  · exact cj

noncomputable def k (p : ℝ × ℝ) : Space × TangentLine := (j p, P)

lemma ck : Continuous k := cj.prodMk continuous_const

lemma ek : IsClosedEmbedding k := by
  apply Function.LeftInverse.isClosedEmbedding (f := fun p : Space × TangentLine => (p.1.1, p.1.2.2))
  · intro p
    cases p
    rfl
  · fun_prop
  · exact ck

def D : Set (ℝ × ℝ) := univ ×ˢ Ici 0

noncomputable def μ : Measure (ℝ × ℝ) := volume.restrict D

instance : IsLocallyFiniteMeasure μ := by
  unfold μ
  infer_instance

lemma closedD : IsClosed D := isClosed_univ.prod isClosed_Ici

lemma suppμ : μ.support = D := by
  apply subset_antisymm
  · exact Measure.support_subset_of_isClosed closedD (ae_restrict_mem closedD.measurableSet)
  · have h : (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) ⊆ μ.support := by
      intro p hp
      apply Measure.interior_inter_support (μ := (volume : Measure (ℝ × ℝ))) (s := D)
      rw [Measure.support_eq_univ]
      refine ⟨?_, mem_univ _⟩
      exact (isOpen_univ.prod (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))).subset_interior_iff.mpr (by
        intro q hq
        exact ⟨hq.1, mem_Ici.mpr (le_of_lt (mem_Ioi.mp hq.2))⟩) hp
    have hh := closure_minimal h (Measure.isClosed_support (μ := μ))
    simpa [closure_prod_eq, closure_Ioi, D] using hh

noncomputable def V : Varifold := μ.map k

lemma localV : IsLocallyFiniteMeasure V := by
  constructor
  intro z
  let r : Space × TangentLine → ℝ × ℝ := fun p => (p.1.1, p.1.2.2)
  have cr : Continuous r := by dsimp [r]; fun_prop
  obtain ⟨s, hz, hs, hf⟩ := μ.exists_isOpen_measure_lt_top (r z)
  refine ⟨r ⁻¹' s, (hs.preimage cr).mem_nhds hz, ?_⟩
  rw [V, Measure.map_apply ck.measurable (hs.preimage cr).measurableSet]
  convert hf using 2
  ext p
  rfl

lemma fstV : V.fst = μ.map j := by
  unfold V Measure.fst
  rw [Measure.map_map measurable_fst ck.measurable]
  rfl

lemma suppV : V.fst.support = j '' D := by
  rw [fstV]
  apply subset_antisymm
  · apply Measure.support_subset_of_isClosed (ej.isClosedMap D closedD)
    rw [mem_ae_iff, Measure.map_apply cj.measurable (ej.isClosedMap D closedD).isOpen_compl.measurableSet]
    apply measure_mono_null (t := Dᶜ)
    · intro p hp hD
      exact hp ⟨p, hD, rfl⟩
    · exact mem_ae_iff.mp (ae_restrict_mem closedD.measurableSet)
  · rintro _ ⟨p, hp, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hU hOpen
    rw [Measure.map_apply cj.measurable hOpen.measurableSet]
    have hp' : p ∈ μ.support := suppμ.symm ▸ hp
    exact (Measure.mem_support_iff_forall p).mp hp' _ ((hOpen.preimage cj).mem_nhds hU)

lemma compact_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {g : X → Y} (hg : IsClosedEmbedding g) {f : Y → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (f ∘ g) := by
  apply HasCompactSupport.of_support_subset_isCompact (hg.isCompact_preimage hf)
  intro x hx
  exact subset_tsupport f hx

lemma station : Stationary V := by
  intro f a hf hc
  have hv : Continuous (variation f a) := by
    unfold variation
    exact (hf.continuous_fderiv (by norm_num)).comp continuous_fst |>.clm_apply
      ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const)
  have hP (p : ℝ × ℝ) : variation f a (k p) = fderiv ℝ f (j p) (a.1 • e) := rfl
  have hcon : Continuous (fun p : Space => fderiv ℝ f p (a.1 • e)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi : Integrable (variation f a ∘ k) μ := by
    have he : variation f a ∘ k = (fun p : Space => fderiv ℝ f p (a.1 • e)) ∘ j := funext hP
    rw [he]
    exact (hcon.comp cj).integrable_of_hasCompactSupport (compact_comp ej (hc.fderiv_apply _ _))
  refine ⟨(integrable_map_measure hv.aestronglyMeasurable ck.measurable.aemeasurable).2 hi, ?_⟩
  rw [V, integral_map ck.measurable.aemeasurable hv.aestronglyMeasurable]
  have hm : μ = (volume : Measure ℝ).prod (volume.restrict (Ici 0)) := by
    simp [μ, D, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hm] at hi ⊢
  change (∫ p, (variation f a ∘ k) p ∂(volume.prod (volume.restrict (Ici 0)))) = 0
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  let g : ℝ → Space := fun x => (x, 0, t)
  have cg : Continuous g := by dsimp [g]; fun_prop
  have eg : IsClosedEmbedding g :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (by intro x; rfl) continuous_fst cg
  have hd (x : ℝ) : HasDerivAt (f ∘ g) (fderiv ℝ f (g x) e) x := by
    apply ((hf.differentiable (by norm_num) (g x)).hasFDerivAt).comp_hasDerivAt
    exact (hasDerivAt_id x).prodMk (hasDerivAt_const x (0, t))
  have hdi : Integrable (fun x => fderiv ℝ f (g x) e) := by
    exact (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp cg).integrable_of_hasCompactSupport
      (compact_comp eg (hc.fderiv_apply ℝ e))
  have hfi : Integrable (f ∘ g) := (hf.continuous.comp cg).integrable_of_hasCompactSupport (compact_comp eg hc)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd hdi hfi
  simp only [Function.comp_apply, hP, map_smul, smul_eq_mul]
  change (∫ x : ℝ, a.1 * fderiv ℝ f (g x) e) = 0
  rw [integral_const_mul, hz, mul_zero]

end OMA.P_mo_439461

open OMA.P_mo_439461

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439461.main) := by
  intro h
  have hc : IsConnected V.fst.support := by
    rw [suppV]
    exact (isConnected_univ.prod isConnected_Ici).image j cj.continuousOn
  have hs : V.fst.support ⊆ side := by
    rw [suppV]
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  have hz : j (0, 0) ∈ V.fst.support := by rw [suppV]; exact ⟨(0,0), ⟨mem_univ _, by simp⟩, rfl⟩
  have ho : j (0, 1) ∈ V.fst.support := by rw [suppV]; exact ⟨(0,1), ⟨mem_univ _, by simp⟩, rfl⟩
  rcases h V localV station hc hs with hd | hb
  · exact (Set.disjoint_left.mp hd hz) rfl
  · have := hb ho
    norm_num [barrier, j] at this
