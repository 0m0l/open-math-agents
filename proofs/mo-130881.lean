import OMAStatements.S_mo_130881

/-
Crux: For every n k : ℕ, every type M with TopologicalSpace M, T2Space M,
ChartedSpace (Model n) M and IsManifold (𝓘(ℝ, Model n)) ∞ M, every
g : Metric n M, and every a : smoothForms (M := M) (n := n) (k + 1),
there exists b : smoothForms (M := M) (n := n) k such that for every c : M,
x : Model n, and indices : Fin k → Fin n, if
x ∈ (extChartAt (𝓘(ℝ, Model n)) c).target then
formCoefficients b.val c x indices =
  codifferential (metricCoefficients g c) (formCoefficients a.val c) x indices.
-/

open scoped Manifold ContDiff ENNReal Matrix
open Set MeasureTheory OMA.S_mo_130881

noncomputable section

private abbrev modelChart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (c : M) :=
  extChartAt (𝓘(ℝ, Model n)) c

private lemma chartTarget_open {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (c : M) : IsOpen (modelChart (n := n) c).target :=
  isOpen_extChartAt_target c

private lemma model_sum_single {n : ℕ} (v : Model n) :
    (∑ j, v j • Pi.single j (1 : ℝ)) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply, smul_ite]

private lemma alternating_expand {n k : ℕ} (A : Model n [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin k → Model n) :
    A v = ∑ indices : Fin k → Fin n, (∏ j, v j (indices j)) *
      A (fun j ↦ Pi.single (indices j) 1) := by
  classical
  conv_lhs => rw [show v = (fun j ↦ ∑ i, v j i • Pi.single i (1 : ℝ)) from
    funext (fun j ↦ (model_sum_single (v j)).symm)]
  change A.toAlternatingMap.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  congr 1
  funext indices
  exact A.toAlternatingMap.toMultilinearMap.map_smul_univ _ _

private lemma alternating_basis_ext {n k : ℕ} {A B : Model n [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ indices : Fin k → Fin n, A (fun j ↦ Pi.single (indices j) 1) =
      B (fun j ↦ Pi.single (indices j) 1)) : A = B := by
  ext v
  rw [alternating_expand, alternating_expand B]
  simp only [h]

section
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private def chartForm (a : Form n k M) (c : M) (x : Model n) :
    Model n [⋀^Fin k]→L[ℝ] ℝ :=
  (a ((modelChart (n := n) c).symm x)).compContinuousLinearMap
    (tangentCoordChange (𝓘(ℝ, Model n)) c ((modelChart (n := n) c).symm x) ((modelChart (n := n) c).symm x))

private lemma chartForm_basis (a : Form n k M) (c : M) (x : Model n)
    (indices : Fin k → Fin n) :
    chartForm a c x (fun j ↦ Pi.single (indices j) 1) = formCoefficients a c x indices := rfl

private lemma chartForm_injective_at (c p : M) (hp : p ∈ (modelChart (n := n) c).source)
    {a b : Form n k M}
    (h : chartForm a c (modelChart (n := n) c p) = chartForm b c (modelChart (n := n) c p)) :
    a p = b p := by
  ext v
  let w : Fin k → Model n := fun i ↦ tangentCoordChange (𝓘(ℝ, Model n)) p c p (v i)
  have hw := DFunLike.congr_fun h w
  unfold chartForm at hw
  rw [(modelChart (n := n) c).left_inv hp] at hw
  change a p (fun i ↦ tangentCoordChange (𝓘(ℝ, Model n)) c p p (w i)) =
    b p (fun i ↦ tangentCoordChange (𝓘(ℝ, Model n)) c p p (w i)) at hw
  have hpp : p ∈ (modelChart (n := n) p).source := mem_extChartAt_source p
  have heq : (fun i ↦ tangentCoordChange (𝓘(ℝ, Model n)) c p p (w i)) = v := by
    funext i
    exact (tangentCoordChange_comp ⟨⟨hpp, hp⟩, hpp⟩).trans (tangentCoordChange_self hpp)
  rwa [heq] at hw

private lemma compactChartCover [CompactSpace M] : Nonempty (CompactChartCover n M) := by
  classical
  have h (c : M) : ∃ K : Set (Model n), IsCompact K ∧
      modelChart (n := n) c c ∈ interior K ∧ K ⊆ (modelChart (n := n) c).target := by
    simpa only [singleton_subset_iff] using
      exists_compact_between (isCompact_singleton (x := modelChart (n := n) c c))
        (chartTarget_open c) (singleton_subset_iff.mpr (mem_extChartAt_target c))
  choose K hKc hKm hKt using h
  let U : M → Set M := fun c ↦ (modelChart (n := n) c).source ∩ modelChart (n := n) c ⁻¹' interior (K c)
  have hU : ∀ c, IsOpen (U c) := fun c ↦ isOpen_extChartAt_preimage' c isOpen_interior
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro p _
    exact mem_iUnion.mpr ⟨p, mem_extChartAt_source p, hKm p⟩)
  let e := t.equivFin.symm
  refine ⟨⟨t.card, fun i ↦ (e i).val, fun i ↦ K (e i).val,
    fun i ↦ hKc _, fun i ↦ hKt _, ?_⟩⟩
  intro p
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht (mem_univ p))
  obtain ⟨hjt, hp⟩ := mem_iUnion.mp hj
  exact ⟨t.equivFin ⟨j, hjt⟩, by simpa [e, U] using hp⟩

private lemma compactMemLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hK : IsCompact K) [T2Space E] {f : E → ℝ} (hf : ContinuousOn f K) :
    MemLp f 2 (μ.restrict K) := by
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aemeasurable hK.isClosed.measurableSet).aestronglyMeasurable B
    ((ae_restrict_mem hK.isClosed.measurableSet).mono hB)

private lemma jetContinuous {f : Model n → ℝ} {U : Set (Model n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (r : ℕ) (v : Fin r → Model n) :
    ContinuousOn (fun x ↦ iteratedFDeriv ℝ r f x v) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := r)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl r) hU.uniqueDiffOn
  have he : Continuous (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ Model n) ℝ ↦ A v) := by
    fun_prop
  exact (he.comp_continuousOn h).congr
    (fun x hx ↦ congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ Model n) ℝ ↦ A v)
      (iteratedFDerivWithin_of_isOpen r hU hx).symm)

private lemma componentContDiff (a : smoothForms (M := M) (n := n) k) (c : M)
    (indices : Fin k → Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ formCoefficients a.val c x indices) (modelChart (n := n) c).target :=
  a.property c indices

private def jetsFun (C : CompactChartCover n M) (s : ℕ)
    (a : smoothForms (M := M) (n := n) k) : ChartJets C k s :=
  fun i indices r directions ↦
    let h := jetContinuous (chartTarget_open (C.center i))
      (componentContDiff a (C.center i) indices) r.val (fun j ↦ Pi.single (directions j) 1)
    (compactMemLp (μ := volume) (C.isCompact_region i) (h.mono (C.region_subset_target i))).toLp _

private lemma jetsFun_rep (C : CompactChartCover n M) (s : ℕ)
    (a : smoothForms (M := M) (n := n) k) :
    RepresentsJets C (fun i ↦ formCoefficients a.val (C.center i)) (jetsFun C s a) :=
  fun i indices r directions ↦ by
    unfold jetsFun
    apply MemLp.coeFn_toLp

private lemma represents_unique (C : CompactChartCover n M) (s : ℕ)
    {u : Fin C.count → Coefficients n k} {v w : ChartJets C k s}
    (hv : RepresentsJets C u v) (hw : RepresentsJets C u w) : v = w := by
  funext i indices r directions
  exact Lp.ext ((hv i indices r directions).trans (hw i indices r directions).symm)

private def jetEmbedding (C : CompactChartCover n M) (s : ℕ) :
    smoothForms (M := M) (n := n) k →ₗ[ℝ] ChartJets C k s where
  toFun := jetsFun C s
  map_add' a b := by
    apply represents_unique C s (jetsFun_rep C s (a + b))
    intro i indices r directions
    filter_upwards [Lp.coeFn_add (jetsFun C s a i indices r directions)
      (jetsFun C s b i indices r directions), jetsFun_rep C s a i indices r directions,
      jetsFun_rep C s b i indices r directions,
      ae_restrict_mem (C.isCompact_region i).isClosed.measurableSet] with x hadd ha hb hx
    have hxt := C.region_subset_target i hx
    have hopen := (chartTarget_open (C.center i)).mem_nhds hxt
    have hca := ((componentContDiff a (C.center i) indices).contDiffAt hopen).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl r.val)
    have hcb := ((componentContDiff b (C.center i) indices).contDiffAt hopen).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl r.val)
    change _ = iteratedFDeriv ℝ r.val
      ((fun y ↦ formCoefficients a.val (C.center i) y indices) +
        (fun y ↦ formCoefficients b.val (C.center i) y indices)) x _
    rw [iteratedFDeriv_add_apply hca hcb]
    simpa only [Pi.add_apply, ContinuousMultilinearMap.add_apply, ha, hb] using hadd
  map_smul' t a := by
    apply represents_unique C s (jetsFun_rep C s (t • a))
    intro i indices r directions
    filter_upwards [Lp.coeFn_smul t (jetsFun C s a i indices r directions),
      jetsFun_rep C s a i indices r directions,
      ae_restrict_mem (C.isCompact_region i).isClosed.measurableSet] with x hsmul ha hx
    have hopen := (chartTarget_open (C.center i)).mem_nhds (C.region_subset_target i hx)
    have hca := ((componentContDiff a (C.center i) indices).contDiffAt hopen).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl r.val)
    change _ = iteratedFDeriv ℝ r.val
      (t • (fun y ↦ formCoefficients a.val (C.center i) y indices)) x _
    rw [iteratedFDeriv_const_smul_apply hca]
    simpa only [Pi.smul_apply, ContinuousMultilinearMap.smul_apply, RingHom.id_apply, ha] using hsmul

private def sobolevEmbedding (C : CompactChartCover n M) (s : ℕ) :
    smoothForms (M := M) (n := n) k →ₗ[ℝ] Sobolev C k s :=
  (jetEmbedding C s).codRestrict _ fun a ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, jetsFun_rep C s a⟩)

private lemma sobolevEmbedding_inj (C : CompactChartCover n M) (s : ℕ) :
    Function.Injective (sobolevEmbedding (k := k) C s) := by
  intro a b hab
  have h : jetsFun C s a = jetsFun C s b := congrArg Subtype.val hab
  apply Subtype.ext
  funext p
  obtain ⟨i, hps, hpi⟩ := C.covers p
  apply chartForm_injective_at (C.center i) p hps
  apply alternating_basis_ext
  intro indices
  have ha := jetsFun_rep C s a i indices 0 (fun j ↦ Fin.elim0 j)
  have hb := jetsFun_rep C s b i indices 0 (fun j ↦ Fin.elim0 j)
  rw [h] at ha
  have hEq : (fun x ↦ formCoefficients a.val (C.center i) x indices) =ᵐ[volume.restrict (C.region i)]
      (fun x ↦ formCoefficients b.val (C.center i) x indices) := by
    filter_upwards [ha, hb] with x hax hbx
    have haz := iteratedFDeriv_zero_apply (𝕜 := ℝ)
      (f := fun y : Model n ↦ formCoefficients a.val (C.center i) y indices) (x := x)
      (fun j ↦ Fin.elim0 j)
    have hbz := iteratedFDeriv_zero_apply (𝕜 := ℝ)
      (f := fun y : Model n ↦ formCoefficients b.val (C.center i) y indices) (x := x)
      (fun j ↦ Fin.elim0 j)
    exact haz.symm.trans (hax.symm.trans (hbx.trans hbz))
  have hsub := interior_subset.trans (C.region_subset_target i)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hEq)
    isOpen_interior ((componentContDiff a (C.center i) indices).continuousOn.mono hsub)
    ((componentContDiff b (C.center i) indices).continuousOn.mono hsub) hpi

end

section
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private lemma chartForm_smooth (a : smoothForms (M := M) (n := n) k) (c : M) :
    ContDiffOn ℝ ∞ (chartForm a.val c) (modelChart (n := n) c).target := by
  let ev : (Model n [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin k → Fin n) → ℝ) :=
    { toFun := fun A indices ↦ A (fun j ↦ Pi.single (indices j) 1)
      map_add' := fun A B ↦ rfl
      map_smul' := fun t A ↦ rfl }
  have hev : Function.Injective ev := fun _ _ h ↦
    alternating_basis_ext (fun i ↦ congrFun h i)
  obtain ⟨R, hR⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hev)
  have hs : ContDiffOn ℝ ∞ (fun x ↦ ev (chartForm a.val c x)) (modelChart (n := n) c).target :=
    contDiffOn_pi.mpr (fun indices ↦ componentContDiff a c indices)
  refine (R.toContinuousLinearMap.contDiff.comp_contDiffOn hs).congr fun x hx ↦ ?_
  exact (DFunLike.congr_fun hR (chartForm a.val c x)).symm

private abbrev transition (c d : M) : Model n → Model n :=
  modelChart (n := n) d ∘ (modelChart (n := n) c).symm

private abbrev overlap (c d : M) : Set (Model n) :=
  ((modelChart (n := n) c).symm ≫ (modelChart (n := n) d)).source

private lemma overlap_mem (c d : M) {x : Model n} (hx : x ∈ (modelChart (n := n) c).target)
    (hy : (modelChart (n := n) c).symm x ∈ (modelChart (n := n) d).source) : x ∈ overlap (n := n) c d :=
  ⟨hx, hy⟩

private lemma overlap_open (c d : M) : IsOpen (overlap (n := n) c d) :=
  (continuousOn_extChartAt_symm (I := 𝓘(ℝ, Model n)) c).isOpen_inter_preimage
    (chartTarget_open c) (isOpen_extChartAt_source (I := 𝓘(ℝ, Model n)) d)

private lemma transition_maps (c d : M) :
    MapsTo (transition (n := n) c d) (overlap (n := n) c d) (modelChart (n := n) d).target :=
  fun _ hx ↦ (modelChart (n := n) d).map_source hx.2

private lemma transition_smooth (c d : M) : ContDiffOn ℝ ∞ (transition (n := n) c d) (overlap (n := n) c d) :=
  contDiffOn_ext_coord_change d c

private lemma transition_fderiv (c d : M) {x : Model n} (hx : x ∈ (modelChart (n := n) c).target) :
    fderiv ℝ (transition (n := n) c d) x =
      tangentCoordChange (𝓘(ℝ, Model n)) c d ((modelChart (n := n) c).symm x) := by
  rw [tangentCoordChange_def, (modelChart (n := n) c).right_inv hx]
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]

private lemma chartForm_transfer (a : Form n k M) (c d : M) {x : Model n}
    (hx : x ∈ overlap (n := n) c d) :
    chartForm a c x = (chartForm a d (transition (n := n) c d x)).compContinuousLinearMap
      (fderiv ℝ (transition (n := n) c d) x) := by
  have hxs : (modelChart (n := n) c).symm x ∈ (modelChart (n := n) c).source := (modelChart (n := n) c).map_target hx.1
  have hys : (modelChart (n := n) c).symm x ∈ (modelChart (n := n) d).source := hx.2
  have hself : (modelChart (n := n) c).symm x ∈ (modelChart (n := n) ((modelChart (n := n) c).symm x)).source :=
    mem_extChartAt_source _
  rw [transition_fderiv c d hx.1]
  have hm : (tangentCoordChange (𝓘(ℝ, Model n)) d ((modelChart (n := n) c).symm x)
      ((modelChart (n := n) c).symm x)).comp
      (tangentCoordChange (𝓘(ℝ, Model n)) c d ((modelChart (n := n) c).symm x)) =
      tangentCoordChange (𝓘(ℝ, Model n)) c ((modelChart (n := n) c).symm x)
        ((modelChart (n := n) c).symm x) := by
    ext v
    exact congrFun (tangentCoordChange_comp (v := v) ⟨⟨hxs, hys⟩, hself⟩) _
  unfold chartForm transition
  simp only [Function.comp_apply]
  rw [(modelChart (n := n) d).left_inv hys]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (fun w : Fin k → Model n ↦ a ((modelChart (n := n) c).symm x) w)
  funext j
  exact (DFunLike.congr_fun hm (v j)).symm

private lemma chartForm_extDerivative (a : smoothForms (M := M) (n := n) k) (c : M)
    {x : Model n} (hx : x ∈ (modelChart (n := n) c).target) (indices : Fin (k + 1) → Fin n) :
    extDeriv (chartForm a.val c) x (fun j ↦ Pi.single (indices j) 1) =
      exteriorDerivative (formCoefficients a.val c) x indices := by
  have ho := (chartTarget_open c).mem_nhds hx
  rw [extDeriv_apply ((chartForm_smooth a c).contDiffAt ho |>.differentiableAt (by simp))]
  unfold exteriorDerivative coordinateDeriv
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
  change (-1 : ℝ) ^ j.val * fderiv ℝ (fun y ↦ chartForm a.val c y
     (fun i ↦ Pi.single ((indices ∘ j.succAbove) i) 1)) x (Pi.single (indices j) 1) = _
  simp only [chartForm_basis]

private lemma chartForm_extTransfer (a : smoothForms (M := M) (n := n) k) (c d : M)
    {x : Model n} (hx : x ∈ overlap (n := n) c d) :
    extDeriv (chartForm a.val c) x =
      (extDeriv (chartForm a.val d) (transition (n := n) c d x)).compContinuousLinearMap
        (fderiv ℝ (transition (n := n) c d) x) := by
  have hloc := (overlap_open c d).mem_nhds hx
  have ht := (transition_smooth c d).contDiffAt hloc
  have hy := (chartTarget_open d).mem_nhds (transition_maps c d hx)
  have hd := ((chartForm_smooth a d).contDiffAt hy).differentiableAt (by simp)
  have he : chartForm a.val c =ᶠ[nhds x] fun y ↦
      (chartForm a.val d (transition (n := n) c d y)).compContinuousLinearMap
        (fderiv ℝ (transition (n := n) c d) y) :=
    Filter.eventually_of_mem hloc (fun _ hy ↦ chartForm_transfer a.val c d hy)
  rw [he.extDeriv_eq]
  exact extDeriv_pullback hd ht (by
    have hi : IsRCLikeNormedField ℝ := inferInstance
    rw [minSmoothness, if_pos hi]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)

private lemma chartForm_glue
    (A : M → Model n → Model n [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ (c d : M) (x : Model n), x ∈ overlap (n := n) c d →
      A c x = (A d (transition (n := n) c d x)).compContinuousLinearMap
        (fderiv ℝ (transition (n := n) c d) x)) :
    ∃ a : Form n k M, ∀ (c : M) (x : Model n), x ∈ (modelChart (n := n) c).target →
      chartForm a c x = A c x := by
  let a : Form n k M := fun p ↦ A p (modelChart (n := n) p p)
  refine ⟨a, fun c x hx ↦ ?_⟩
  let p := (modelChart (n := n) c).symm x
  have hp : p ∈ (modelChart (n := n) p).source := mem_extChartAt_source p
  have he := h c p x (overlap_mem c p hx hp)
  rw [transition_fderiv c p hx] at he
  exact he.symm

private lemma exteriorForm (a : smoothForms (M := M) (n := n) k) :
    ∃ b : smoothForms (M := M) (n := n) (k + 1), ∀ (c : M) (indices : Fin (k + 1) → Fin n),
      EqOn (fun x ↦ formCoefficients b.val c x indices)
        (fun x ↦ exteriorDerivative (formCoefficients a.val c) x indices) (modelChart (n := n) c).target := by
  obtain ⟨b, hb⟩ := chartForm_glue (fun c ↦ extDeriv (chartForm a.val c))
    (fun c d x hx ↦ chartForm_extTransfer a c d hx)
  have hcoeff (c : M) (indices : Fin (k + 1) → Fin n) :
      EqOn (fun x ↦ formCoefficients b c x indices)
        (fun x ↦ exteriorDerivative (formCoefficients a.val c) x indices)
        (modelChart (n := n) c).target := by
    intro x hx
    change formCoefficients b c x indices = _
    rw [← chartForm_basis, hb c x hx, chartForm_extDerivative a c hx]
  have hs (c : M) (indices : Fin (k + 1) → Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ exteriorDerivative (formCoefficients a.val c) x indices)
        (modelChart (n := n) c).target := by
    unfold exteriorDerivative coordinateDeriv
    refine ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ?_
    exact ((componentContDiff a c (indices ∘ j.succAbove)).fderiv_of_isOpen
      (chartTarget_open c) (by simp)).clm_apply contDiffOn_const
  exact ⟨⟨b, fun c indices ↦ (hs c indices).congr (hcoeff c indices)⟩, hcoeff⟩

end
section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private abbrev chartFrame (c p : M) : Model n →L[ℝ] TangentSpace (𝓘(ℝ, Model n)) p :=
  tangentCoordChange (𝓘(ℝ, Model n)) c p p

private lemma chartFrame_injective (c p : M) (hp : p ∈ (modelChart (n := n) c).source) :
    Function.Injective (chartFrame (n := n) c p) := by
  have hpp : p ∈ (modelChart (n := n) p).source := mem_extChartAt_source p
  have h (v : Model n) :
      tangentCoordChange (𝓘(ℝ, Model n)) p c p (chartFrame (n := n) c p v) = v :=
    (tangentCoordChange_comp ⟨⟨hp, hpp⟩, hp⟩).trans (tangentCoordChange_self hp)
  exact Function.LeftInverse.injective h

private lemma metric_smooth (g : Metric n M) (c : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ metricCoefficients g c x i j) (modelChart c).target := by
  let I := 𝓘(ℝ, Model n)
  let E : M → Type := TangentSpace I
  let e := trivializationAt (Model n) E c
  let v (i : Fin n) (p : M) : E p := e.symmL ℝ p (Pi.single i 1)
  have hs (i : Fin n) : ContMDiffOn I (I.prod 𝓘(ℝ, Model n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Model n) p (v i p)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff).mpr
    refine (contMDiffOn_const (c := (Pi.single i 1 : Model n))).congr ?_
    intro p hp
    dsimp [v]
    have hh := congrArg Prod.snd (e.apply_symm_apply' (x := (Pi.single i 1 : Model n)) hp)
    rw [e.symmL_apply hp]
    exact (congrArg (fun z ↦ (e z).2) (e.mk_symm hp (Pi.single i 1))).trans hh
  have hbase : e.baseSet = (modelChart (n := n) c).source := by
    rw [show e.baseSet = (chartAt (Model n) c).source from rfl, extChartAt_source]
  have hm : MapsTo (modelChart (n := n) c).symm (modelChart c).target e.baseSet := by
    rw [hbase]
    exact fun _ hx ↦ (modelChart c).map_target hx
  have hinner : ContMDiffOn I 𝓘(ℝ) ∞ (fun p ↦ g.inner p (v i p) (v j p)) e.baseSet := by
    intro p hp
    have htotal : ContMDiffWithinAt I (I.prod 𝓘(ℝ)) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.inner q (v i q) (v j q)))
        e.baseSet p := by
      apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model n) (F₂ := Model n)
      · exact (g.contMDiff p).contMDiffWithinAt
      · exact hs i p hp
      · exact hs j p hp
    exact (Bundle.contMDiffWithinAt_totalSpace.mp htotal).2
  refine ((hinner.comp (contMDiffOn_extChartAt_symm (I := I) c) hm).contDiffOn).congr ?_
  intro x hx
  have hp : (modelChart (n := n) c).symm x ∈ (chartAt (Model n) c).source := by
    have h := (modelChart (n := n) c).map_target hx
    rwa [extChartAt_source] at h
  have hv (l : Fin n) : v l ((modelChart (n := n) c).symm x) = chartVector c x l := by
    dsimp [v, e, E, I]
    rw [TangentBundle.symmL_trivializationAt_eq_core hp]
    rfl
  change metricCoefficients g c x i j = g.inner _ (v i _) (v j _)
  rw [hv, hv]
  rfl

private lemma metric_pair (g : Metric n M) (c : M) (x v w : Model n) :
    v ⬝ᵥ (metricCoefficients g c x *ᵥ w) =
      g.inner ((modelChart (n := n) c).symm x)
        (chartFrame (n := n) c ((modelChart (n := n) c).symm x) v)
        (chartFrame (n := n) c ((modelChart (n := n) c).symm x) w) := by
  have h (u : Model n) :
      chartFrame (n := n) c ((modelChart (n := n) c).symm x) u =
        ∑ i, u i • chartVector c x i := by
    conv_lhs => arg 2; rw [← model_sum_single u]
    simp only [map_sum, map_smul]
    rfl
  rw [h v, h w]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, metricCoefficients, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

private lemma metric_det_ne_zero (g : Metric n M) (c : M) {x : Model n}
    (hx : x ∈ (modelChart c).target) : (metricCoefficients g c x).det ≠ 0 := by
  classical
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact g.symm _ _ _
  · intro v hv
    rw [show star v = v by ext i; exact star_trivial (v i), metric_pair]
    exact g.pos _ _ (fun h ↦ hv ((chartFrame_injective c _ ((modelChart c).map_target hx))
      (h.trans (map_zero _).symm)))

end

private lemma det_smooth {n : ℕ} {U : Set (Model n)}
    {G : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U) :
    ContDiffOn ℝ ∞ (fun x ↦ (G x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hG (σ i) i)

private lemma inv_smooth {n : ℕ} {U : Set (Model n)}
    {G : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hdet : ∀ x ∈ U, (G x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U := by
  classical
  have hA : ContDiffOn ℝ ∞ (fun x ↦ ((G x).updateRow j (Pi.single i 1)).det) U := by
    apply det_smooth
    intro a b
    by_cases h : a = j
    · subst a
      simpa using (contDiffOn_const (c := (Pi.single i 1 : Model n) b) (s := U))
    · simpa [Matrix.updateRow_apply, h] using hG a b
  refine ((det_smooth hG).inv hdet |>.mul hA).congr fun x hx ↦ ?_
  have H := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j)
    (Matrix.nonsing_inv_apply (A := G x) (isUnit_iff_ne_zero.mpr (hdet x hx)))
  simpa [Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul] using H
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Bilinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

private def KoszulIdentity (g : Bilinear E) (D : E →L[ℝ] Bilinear E)
    (Γ : E →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ u v w, 2 * g (Γ u v) w = D u v w + D v u w - D w u v

private lemma koszul_transport {g₁ g₂ : Bilinear E} {D₁ D₂ : E →L[ℝ] Bilinear E}
    {Γ₁ Γ₂ H : E →L[ℝ] E →L[ℝ] E} (J : E ≃L[ℝ] E)
    (hg : ∀ u v, g₁ u v = g₂ (J u) (J v))
    (hD : ∀ u v w, D₁ u v w = D₂ (J u) (J v) (J w) +
      g₂ (H u v) (J w) + g₂ (J v) (H u w))
    (hs : ∀ u v, g₂ u v = g₂ v u) (hH : ∀ u v, H u v = H v u)
    (hnd : ∀ u, (∀ w, g₂ u w = 0) → u = 0)
    (h₁ : KoszulIdentity g₁ D₁ Γ₁) (h₂ : KoszulIdentity g₂ D₂ Γ₂)
    (u v : E) : J (Γ₁ u v) = Γ₂ (J u) (J v) + H u v := by
  apply sub_eq_zero.mp
  apply hnd
  intro w
  obtain ⟨z, rfl⟩ := J.surjective w
  have h := h₁ u v z
  rw [hg, hD u v z, hD v u z, hD z u v, ← hH u v, ← hH u z, ← hH v z,
    hs (J v) (H u z), hs (J u) (H v z)] at h
  have hh := h₂ (J u) (J v) (J z)
  simp only [map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
  linarith

private def pullMetric (g : Bilinear E) (J : E →L[ℝ] E) : Bilinear E :=
  ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip J)
    (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ) g J)

private lemma pullMetric_apply (g : Bilinear E) (J : E →L[ℝ] E) (u v : E) :
    pullMetric g J u v = g (J u) (J v) := rfl

private lemma fderiv_apply_fixed {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : F) (u : E) :
    fderiv ℝ (fun y ↦ f y v) x u = fderiv ℝ f x u v := by
  rw [fderiv_clm_apply hf (differentiableAt_const (c := v))]
  simp

set_option maxHeartbeats 600000 in
private lemma fderiv_pullMetric
    {φ : E → E} {g : E → Bilinear E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hJ : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hg : DifferentiableAt ℝ g (φ x))
    (hDiff : DifferentiableAt ℝ (fun y ↦ pullMetric (g (φ y)) (fderiv ℝ φ y)) x)
    (u v w : E) :
    fderiv ℝ (fun y ↦ pullMetric (g (φ y)) (fderiv ℝ φ y)) x u v w =
      fderiv ℝ g (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) (fderiv ℝ φ x w) +
      g (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) (fderiv ℝ φ x w) +
      g (φ x) (fderiv ℝ φ x v) (fderiv ℝ (fderiv ℝ φ) x u w) := by
  let J := fderiv ℝ φ
  have h₁ : DifferentiableAt ℝ (fun y ↦ g (φ y)) x := DifferentiableAt.comp (g := g) x hg hφ
  rw [← fderiv_apply_fixed hDiff v u, ← fderiv_apply_fixed
    (hDiff.clm_apply (differentiableAt_const v)) w u]
  change fderiv ℝ (fun y ↦ g (φ y) (J y v) (J y w)) x u = _
  have h₂ : DifferentiableAt ℝ (fun y ↦ J y v) x := hJ.clm_apply (differentiableAt_const v)
  have h₃ : DifferentiableAt ℝ (fun y ↦ J y w) x := hJ.clm_apply (differentiableAt_const w)
  have hcomp : fderiv ℝ (fun y ↦ g (φ y)) x = (fderiv ℝ g (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp (g := g) x hg hφ
  rw [fderiv_clm_apply (h₁.clm_apply h₂) h₃, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, fderiv_clm_apply h₁ h₂,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_apply_fixed hJ w u, hcomp]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  dsimp [J]
  rw [fderiv_apply_fixed (f := fderiv ℝ φ) hJ v u]
  ring

end

section

variable {n : ℕ}

private def metricMatrix (B : Bilinear (Model n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ B (Pi.single i 1) (Pi.single j 1)

private lemma bilinear_basis (B : Bilinear (Model n)) (u v : Model n) :
    B u v = ∑ i, ∑ j, u i * v j * metricMatrix B i j := by
  conv_lhs =>
    rw [← model_sum_single u, ← model_sum_single v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, metricMatrix,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))

private lemma bilinear_pair (B : Bilinear (Model n)) (u v : Model n) :
    B u v = u ⬝ᵥ (metricMatrix B *ᵥ v) := by
  rw [bilinear_basis]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def koszulVector (D : Model n →L[ℝ] Bilinear (Model n)) (u v : Model n) : Model n :=
  fun i ↦ (D u v (Pi.single i 1) + D v u (Pi.single i 1) - D (Pi.single i 1) u v) / 2

private def chartConnection (B : Bilinear (Model n)) (D : Model n →L[ℝ] Bilinear (Model n)) :
    Model n →L[ℝ] Model n →L[ℝ] Model n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ LinearMap.toContinuousLinearMap {
      toFun := fun v ↦ (metricMatrix B)⁻¹ *ᵥ koszulVector D u v
      map_add' := fun v w ↦ by
        rw [← Matrix.mulVec_add]
        congr 1
        ext i
        simp only [koszulVector, map_add, ContinuousLinearMap.add_apply, Pi.add_apply]
        ring
      map_smul' := fun t v ↦ by
        rw [← Matrix.mulVec_smul]
        congr 1
        ext i
        simp only [koszulVector, map_smul, ContinuousLinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
    map_add' := fun u v ↦ by
      ext w : 1
      change (metricMatrix B)⁻¹ *ᵥ koszulVector D (u + v) w =
        (metricMatrix B)⁻¹ *ᵥ koszulVector D u w + (metricMatrix B)⁻¹ *ᵥ koszulVector D v w
      rw [← Matrix.mulVec_add]
      congr 1
      ext i
      simp only [koszulVector, map_add, ContinuousLinearMap.add_apply, Pi.add_apply]
      ring
    map_smul' := fun t u ↦ by
      ext w : 1
      change (metricMatrix B)⁻¹ *ᵥ koszulVector D (t • u) w =
        t • ((metricMatrix B)⁻¹ *ᵥ koszulVector D u w)
      rw [← Matrix.mulVec_smul]
      congr 1
      ext i
      simp only [koszulVector, map_smul, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring }

private lemma chartConnection_koszul {B : Bilinear (Model n)} {D : Model n →L[ℝ] Bilinear (Model n)}
    (hs : ∀ u v, B u v = B v u) (hG : IsUnit (metricMatrix B).det) :
    KoszulIdentity B D (chartConnection B D) := by
  intro u v w
  rw [hs, bilinear_pair]
  change 2 * (w ⬝ᵥ (metricMatrix B *ᵥ ((metricMatrix B)⁻¹ *ᵥ koszulVector D u v))) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  conv_rhs => rw [← model_sum_single w]
  simp only [koszulVector, dotProduct, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

private lemma chartConnection_basis {B : Model n → Bilinear (Model n)} {x : Model n}
    (hB : DifferentiableAt ℝ B x) (hs : ∀ y u v, B y u v = B y v u)
    (l a b : Fin n) :
    chartConnection (B x) (fderiv ℝ B x) (Pi.single a 1) (Pi.single b 1) l =
      christoffel (fun y ↦ metricMatrix (B y)) x l a b := by
  have hD (i j r : Fin n) : coordinateDeriv (fun y ↦ metricMatrix (B y) i j) r x =
      fderiv ℝ B x (Pi.single r 1) (Pi.single i 1) (Pi.single j 1) := by
    unfold coordinateDeriv metricMatrix
    rw [fderiv_apply_fixed (hB.clm_apply (differentiableAt_const (Pi.single i (1 : ℝ) : Model n))), fderiv_apply_fixed hB]
  change ((metricMatrix (B x))⁻¹ *ᵥ koszulVector (fderiv ℝ B x) (Pi.single a 1) (Pi.single b 1)) l = _
  simp only [christoffel, Matrix.mulVec, dotProduct, koszulVector, hD]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hS (r i j : Fin n) : fderiv ℝ B x (Pi.single r 1) (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ B x (Pi.single r 1) (Pi.single j 1) (Pi.single i 1) := by
    rw [← hD, ← hD]
    congr 1
    funext y
    exact hs _ _ _
  rw [hS a j b, hS b j a]
  ring

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private def metricField (g : Metric n M) (c : M) (x : Model n) : Bilinear (Model n) :=
  pullMetric (g.inner ((modelChart (n := n) c).symm x))
    (chartFrame (n := n) c ((modelChart (n := n) c).symm x))

private lemma metricField_matrix (g : Metric n M) (c : M) (x : Model n) :
    metricMatrix (metricField g c x) = metricCoefficients g c x := rfl

private lemma metricField_symm (g : Metric n M) (c : M) (x u v : Model n) :
    metricField g c x u v = metricField g c x v u := g.symm _ _ _

private lemma metricField_smooth (g : Metric n M) (c : M) :
    ContDiffOn ℝ ∞ (metricField g c) (modelChart (n := n) c).target := by
  let proj (i : Fin n) : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let P (i j : Fin n) : Bilinear (Model n) := (proj i).smulRight (proj j)
  have hs : ContDiffOn ℝ ∞ (fun x ↦ ∑ i, ∑ j, metricCoefficients g c x i j • P i j)
      (modelChart (n := n) c).target := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    have hP : ContDiff ℝ ∞ (fun t : ℝ ↦ t • P i j) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := Bilinear (Model n))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (P i j))
    exact hP.comp_contDiffOn (metric_smooth g c i j)
  refine hs.congr fun x _ ↦ ?_
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [bilinear_basis]
  simp only [metricField_matrix, sum_apply, smul_apply, P, ContinuousLinearMap.smulRight_apply,
    proj, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))

private lemma metricField_nondegenerate (g : Metric n M) (c : M) {x : Model n}
    (hx : x ∈ (modelChart c).target) (u : Model n)
    (h : ∀ v, metricField g c x u v = 0) : u = 0 := by
  by_contra hu
  exact (ne_of_gt (g.pos _ _ (fun hz ↦ hu
    (chartFrame_injective c _ ((modelChart c).map_target hx) (hz.trans (map_zero _).symm))))) (h u)

private lemma chartFrame_transfer (c d : M) {x : Model n} (hx : x ∈ overlap (n := n) c d)
    (v : Model n) :
    chartFrame (n := n) c ((modelChart (n := n) c).symm x) v =
    chartFrame (n := n) d ((modelChart (n := n) c).symm x)
      (fderiv ℝ (transition (n := n) c d) x v) := by
  rw [transition_fderiv c d hx.1]
  let p := (modelChart (n := n) c).symm x
  have hp : p ∈ (modelChart (n := n) p).source := mem_extChartAt_source p
  exact (tangentCoordChange_comp (v := v) ⟨⟨(modelChart (n := n) c).map_target hx.1, hx.2⟩, hp⟩).symm

private lemma metricField_transfer (g : Metric n M) (c d : M) {x : Model n}
    (hx : x ∈ overlap (n := n) c d) :
    metricField g c x = pullMetric (metricField g d (transition (n := n) c d x))
      (fderiv ℝ (transition (n := n) c d) x) := by
  ext u v
  rw [pullMetric_apply]
  unfold metricField transition
  simp only [Function.comp_apply]
  erw [(modelChart (n := n) d).left_inv hx.2]
  change g.inner ((modelChart (n := n) c).symm x)
    (chartFrame (n := n) c ((modelChart (n := n) c).symm x) u)
    (chartFrame (n := n) c ((modelChart (n := n) c).symm x) v) =
    g.inner ((modelChart (n := n) c).symm x) _ _
  exact congrArg₂ (fun z w ↦ g.inner ((modelChart (n := n) c).symm x) z w)
    (chartFrame_transfer c d hx u) (chartFrame_transfer c d hx v)

private def transitionEquiv (c d : M) {x : Model n} (hx : x ∈ overlap (n := n) c d) :
    Model n ≃L[ℝ] Model n := by
  let p := (modelChart (n := n) c).symm x
  have hc : p ∈ (modelChart (n := n) c).source := (modelChart (n := n) c).map_target hx.1
  have hd : p ∈ (modelChart (n := n) d).source := hx.2
  refine ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (transition (n := n) c d) x)
    (tangentCoordChange (𝓘(ℝ, Model n)) d c p) ?_ ?_
  · intro v
    rw [transition_fderiv c d hx.1]
    exact (tangentCoordChange_comp (v := v) ⟨⟨hc, hd⟩, hc⟩).trans
      (tangentCoordChange_self hc)
  · intro v
    rw [transition_fderiv c d hx.1]
    exact (tangentCoordChange_comp (v := v) ⟨⟨hd, hc⟩, hd⟩).trans
      (tangentCoordChange_self hd)

private lemma chartConnection_transfer (g : Metric n M) (c d : M) {x : Model n}
    (hx : x ∈ overlap (n := n) c d) :
    ∀ u v, fderiv ℝ (transition (n := n) c d) x
        (chartConnection (metricField g c x) (fderiv ℝ (metricField g c) x) u v) =
      chartConnection (metricField g d (transition (n := n) c d x))
        (fderiv ℝ (metricField g d) (transition (n := n) c d x))
        (fderiv ℝ (transition (n := n) c d) x u) (fderiv ℝ (transition (n := n) c d) x v) +
      fderiv ℝ (fderiv ℝ (transition (n := n) c d)) x u v := by
  let φ := transition (n := n) c d
  have ho := (overlap_open c d).mem_nhds hx
  have ht := (transition_smooth c d).contDiffAt ho
  have hφ : DifferentiableAt ℝ φ x := ht.differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (ht.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have hd := transition_maps c d hx
  have hg := ((metricField_smooth g d).contDiffAt ((chartTarget_open d).mem_nhds hd)).differentiableAt (by simp)
  have he : metricField g c =ᶠ[nhds x] fun y ↦ pullMetric (metricField g d (φ y)) (fderiv ℝ φ y) :=
    Filter.eventually_of_mem ho (fun _ hx ↦ metricField_transfer g c d hx)
  apply koszul_transport (g₁ := metricField g c x) (g₂ := metricField g d (φ x))
    (D₁ := fderiv ℝ (metricField g c) x) (D₂ := fderiv ℝ (metricField g d) (φ x))
    (transitionEquiv c d hx)
  · intro u v
    rw [metricField_transfer g c d hx]
    rfl
  · intro u v w
    rw [he.fderiv_eq]
    have hc := ((metricField_smooth g c).contDiffAt ((chartTarget_open c).mem_nhds hx.1)).differentiableAt (by simp)
    exact fderiv_pullMetric hφ hJ hg (hc.congr_of_eventuallyEq he.symm) u v w
  · exact metricField_symm g d _
  · exact ht.isSymmSndFDerivAt (by
      rw [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
      exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  · exact metricField_nondegenerate g d hd
  · exact chartConnection_koszul (metricField_symm g c x)
      (isUnit_iff_ne_zero.mpr (metric_det_ne_zero g c hx.1))
  · exact chartConnection_koszul (metricField_symm g d _)
      (isUnit_iff_ne_zero.mpr (metric_det_ne_zero g d hd))

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

private abbrev Alt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

private def covDeriv (Γ : E →L[ℝ] E →L[ℝ] E) (α : E → Alt E k) (x : E) :
    E →L[ℝ] Alt E k :=
  fderiv ℝ α x -
    (α x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) ∘L Γ

private lemma covDeriv_apply (Γ : E →L[ℝ] E →L[ℝ] E) (α : E → Alt E k)
    (x u : E) (v : Fin k → E) :
    covDeriv Γ α x u v = fderiv ℝ α x u v - ∑ j, α x (Function.update v j (Γ u (v j))) := by
  classical
  simp only [covDeriv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext l
  by_cases h : l = j
  · subst l
    simp
  · simp [Function.update_of_ne h]

private lemma covDeriv_transport {φ : E → E} {α₁ α₂ : E → Alt E k} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hJ : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hα : DifferentiableAt ℝ α₂ (φ x))
    (he : α₁ =ᶠ[nhds x] fun y ↦
      (α₂ (φ y)).compContinuousLinearMap (fderiv ℝ φ y))
    {Γ₁ Γ₂ : E →L[ℝ] E →L[ℝ] E}
    (hΓ : ∀ u v, fderiv ℝ φ x (Γ₁ u v) =
      Γ₂ (fderiv ℝ φ x u) (fderiv ℝ φ x v) + fderiv ℝ (fderiv ℝ φ) x u v)
    (u : E) :
    covDeriv Γ₁ α₁ x u = (covDeriv Γ₂ α₂ (φ x) (fderiv ℝ φ x u)).compContinuousLinearMap
      (fderiv ℝ φ x) := by
  classical
  let J := fderiv ℝ φ x
  let H := fderiv ℝ (fderiv ℝ φ) x
  have hαx : α₁ x = (α₂ (φ x)).compContinuousLinearMap J := he.self_of_nhds
  have hD : fderiv ℝ α₁ x u =
      ((fderiv ℝ α₂ (φ x)) (J u)).compContinuousLinearMap J +
        (α₂ (φ x)).fderivCompContinuousLinearMap J (H u) := by
    rw [he.fderiv_eq]
    change fderiv ℝ (fun y ↦ ((α₂ ∘ φ) y).compContinuousLinearMap (fderiv ℝ φ y)) x u = _
    rw [fderiv_continuousAlternatingMapCompContinuousLinearMap
      (hα.comp x hφ) hJ, fderiv_comp x hα hφ]
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, covDeriv_apply, hD, hαx,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  have hslot (j : Fin k) :
      α₂ (φ x) (J ∘ Function.update v j (Γ₁ u (v j))) =
        α₂ (φ x) (Function.update (J ∘ v) j (Γ₂ (J u) (J (v j)))) +
        α₂ (φ x) (fun l ↦ Function.update (fun _ ↦ J) j (H u) l (v l)) := by
    rw [Function.comp_update, hΓ]
    let w := J ∘ v
    have hw : (fun l ↦ Function.update (fun _ ↦ J) j (H u) l (v l)) =
        Function.update w j (H u (v j)) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp
      · simp [w, Function.update_of_ne hl]
    rw [hw]
    exact (α₂ (φ x)).map_update_add w j _ _
  simp only [hslot, Finset.sum_add_distrib]
  dsimp [J]
  ring

end


section

variable {n k : ℕ}

private lemma fin_cons_comp {X Y : Type*} (f : X → Y) (a : X) (v : Fin k → X) :
    f ∘ (Fin.cons a v : Fin (k + 1) → X) = Fin.cons (f a) (f ∘ v) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl

private def contractForm (P : Matrix (Fin n) (Fin n) ℝ) (A : Model n →L[ℝ] Alt (Model n) (k + 1)) :
    Alt (Model n) k :=
  -(∑ a, ∑ b, P a b • (A (Pi.single a 1)).curryLeft (Pi.single b 1))

private lemma contractForm_apply (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Model n →L[ℝ] Alt (Model n) (k + 1)) (v : Fin k → Model n) :
    contractForm P A v = -(∑ a, ∑ b, P a b * A (Pi.single a 1) (Fin.cons (Pi.single b 1) v)) := by
  simp only [contractForm, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

private lemma matrix_pullMetric (B : Bilinear (Model n)) (J : Model n →L[ℝ] Model n) :
    metricMatrix (pullMetric B J) =
      (LinearMap.toMatrix' J.toLinearMap)ᵀ * metricMatrix B * LinearMap.toMatrix' J.toLinearMap := by
  ext i j
  simp only [metricMatrix, pullMetric_apply, Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  rw [bilinear_basis]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [metricMatrix]
  ring

private lemma matrix_inv_transport (B : Bilinear (Model n)) (J : Model n ≃L[ℝ] Model n) :
    let A := LinearMap.toMatrix' J.toContinuousLinearMap.toLinearMap
    A * (metricMatrix (pullMetric B J.toContinuousLinearMap))⁻¹ * Aᵀ = (metricMatrix B)⁻¹ := by
  intro A
  let S := LinearMap.toMatrix' J.symm.toContinuousLinearMap.toLinearMap
  have hAS : A * S = 1 := by
    dsimp [A, S]
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_one]
    congr 1
    apply LinearMap.ext
    intro v
    exact J.apply_symm_apply v
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAS
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  rw [matrix_pullMetric]
  change A * (Aᵀ * metricMatrix B * A)⁻¹ * Aᵀ = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hA, one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt, mul_one]

private lemma contract_sum (P : Matrix (Fin n) (Fin n) ℝ)
    (J : Model n →L[ℝ] Model n) (B : Bilinear (Model n)) :
    ∑ a, ∑ b, P a b * B (J (Pi.single a 1)) (J (Pi.single b 1)) =
      ∑ i, ∑ j, (LinearMap.toMatrix' J.toLinearMap * P *
        (LinearMap.toMatrix' J.toLinearMap)ᵀ) i j * metricMatrix B i j := by
  let f (a b i j : Fin n) :=
    P a b * (J (Pi.single a 1) i * J (Pi.single b 1) j * metricMatrix B i j)
  calc
    _ = ∑ a, ∑ b, ∑ i, ∑ j, f a b i j := by
      simp only [bilinear_basis B, Finset.mul_sum, f]
    _ = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, f p.1 p.2 q.1 q.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n, f p.1 p.2 q.1 q.2 :=
      Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ b, ∑ a, f a b i j := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ Fintype.sum_prod_type_right _))
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      change P a b * (J (Pi.single a 1) i * J (Pi.single b 1) j * metricMatrix B i j) =
        J (Pi.single a 1) i * P a b * J (Pi.single b 1) j * metricMatrix B i j
      ring

private lemma contractForm_transport
    {A₁ A₂ : Model n →L[ℝ] Alt (Model n) (k + 1)}
    (B : Bilinear (Model n)) (J : Model n ≃L[ℝ] Model n)
    (hA : ∀ u, A₁ u = (A₂ (J u)).compContinuousLinearMap J.toContinuousLinearMap) :
    contractForm (metricMatrix (pullMetric B J.toContinuousLinearMap))⁻¹ A₁ =
      (contractForm (metricMatrix B)⁻¹ A₂).compContinuousLinearMap J.toContinuousLinearMap := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, contractForm_apply, hA,
    fin_cons_comp]
  congr 1
  let b : Bilinear (Model n) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun u ↦ LinearMap.toContinuousLinearMap {
        toFun := fun w ↦ A₂ u (Fin.cons w (J ∘ v))
        map_add' := fun _ _ ↦ DFunLike.congr_fun (map_add (A₂ u).curryLeft _ _) _
        map_smul' := fun _ _ ↦ DFunLike.congr_fun (map_smul (A₂ u).curryLeft _ _) _ }
      map_add' := fun u w ↦ by
        ext a
        exact DFunLike.congr_fun (map_add A₂ u w) (Fin.cons a (J ∘ v))
      map_smul' := fun t u ↦ by
        ext a
        exact DFunLike.congr_fun (map_smul A₂ t u) (Fin.cons a (J ∘ v)) }
  change ∑ a, ∑ j, (metricMatrix (pullMetric B J.toContinuousLinearMap))⁻¹ a j *
    b (J (Pi.single a 1)) (J (Pi.single j 1)) = ∑ a, ∑ j, (metricMatrix B)⁻¹ a j * metricMatrix b a j
  calc
    _ = ∑ i, ∑ j, (LinearMap.toMatrix' J.toContinuousLinearMap.toLinearMap *
        (metricMatrix (pullMetric B J.toContinuousLinearMap))⁻¹ *
        (LinearMap.toMatrix' J.toContinuousLinearMap.toLinearMap)ᵀ) i j * metricMatrix b i j :=
      contract_sum _ J.toContinuousLinearMap b
    _ = _ := by rw [matrix_inv_transport B J]

end
private abbrev LocalLp {n : ℕ} (K : Set (Model n)) :=
  Lp ℝ 2 (volume.restrict K)

private lemma compactMul_mem {n : ℕ} {K : Set (Model n)} (hK : IsCompact K)
    {f : Model n → ℝ} (hf : ContinuousOn f K) (v : LocalLp K) :
    MemLp (fun x ↦ f x * v x) 2 (volume.restrict K) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine (Lp.memLp v).of_le_mul (c := B)
    ((hf.aemeasurable hK.isClosed.measurableSet).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) hK.isClosed.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)

private def compactMul {n : ℕ} {K : Set (Model n)} (hK : IsCompact K)
    (f : Model n → ℝ) (hf : ContinuousOn f K) : LocalLp K →L[ℝ] LocalLp K := by
  let L : LocalLp K →ₗ[ℝ] LocalLp K :=
    { toFun := fun v ↦ (compactMul_mem hK hf v).toLp _
      map_add' := fun v w ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (compactMul_mem hK hf (v + w)),
          MemLp.coeFn_toLp (compactMul_mem hK hf v), MemLp.coeFn_toLp (compactMul_mem hK hf w),
          Lp.coeFn_add v w, Lp.coeFn_add ((compactMul_mem hK hf v).toLp _)
            ((compactMul_mem hK hf w).toLp _)] with x hs hv hw hvw hsum
        change _ = _
        simp only [Pi.add_apply] at hvw hsum
        rw [hs, hsum, hvw, hv, hw, mul_add]
      map_smul' := fun t v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (compactMul_mem hK hf (t • v)),
          MemLp.coeFn_toLp (compactMul_mem hK hf v), Lp.coeFn_smul t v,
          Lp.coeFn_smul t ((compactMul_mem hK hf v).toLp _)] with x ht hv htv hsmul
        simp only [Pi.smul_apply, smul_eq_mul] at htv hsmul
        simp only [RingHom.id_apply]
        rw [ht, hsmul, htv, hv]
        ring }
  apply L.mkContinuousOfExistsBound
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨B, fun v ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [MemLp.coeFn_toLp (compactMul_mem hK hf v),
    ae_restrict_mem (μ := volume) hK.isClosed.measurableSet] with x hv hx
  change ‖((compactMul_mem hK hf v).toLp _) x‖ ≤ _
  rw [hv, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)

private lemma compactMul_ae {n : ℕ} {K : Set (Model n)} (hK : IsCompact K)
    (f : Model n → ℝ) (hf : ContinuousOn f K) (v : LocalLp K) :
    (compactMul hK f hf v : Model n → ℝ) =ᵐ[volume.restrict K] fun x ↦ f x * v x :=
  MemLp.coeFn_toLp (compactMul_mem hK hf v)

private lemma coeLp_sum {n : ℕ} {K : Set (Model n)} {ι : Type*}
    (f : ι → LocalLp K) (s : Finset ι) :
    ((∑ i ∈ s, f i : LocalLp K) : Model n → ℝ) =ᵐ[volume.restrict K]
      fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict K)
  | insert i s hi h =>
    simp only [Finset.sum_insert hi]
    exact (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add Filter.EventuallyEq.rfl h)
private inductive JetExpr {n : ℕ} (U : Set (Model n)) (k s : ℕ)
  | atom (indices : Fin k → Fin n) (r : Fin (s + 1)) (dirs : Fin r.val → Fin n)
  | zero
  | add (a b : JetExpr U k s)
  | sum (m : ℕ) (a : Fin m → JetExpr U k s)
  | scale (f : Model n → ℝ) (hf : ContDiffOn ℝ ∞ f U) (a : JetExpr U k s)

namespace JetExpr

variable {n k s : ℕ} {U : Set (Model n)}

private def eval (u : Coefficients n k) : JetExpr U k s → Model n → ℝ
  | .atom indices r dirs => fun x ↦
      iteratedFDeriv ℝ r.val (fun y ↦ u y indices) x (fun j ↦ Pi.single (dirs j) 1)
  | .zero => fun _ ↦ 0
  | .add a b => fun x ↦ eval u a x + eval u b x
  | .sum _ a => fun x ↦ ∑ i, eval u (a i) x
  | .scale f _ a => fun x ↦ f x * eval u a x

private def lift : JetExpr U k s → JetExpr U k (s + 1)
  | .atom indices r dirs => .atom indices r.castSucc dirs
  | .zero => .zero
  | .add a b => .add (lift a) (lift b)
  | .sum m a => .sum m fun i ↦ lift (a i)
  | .scale f hf a => .scale f hf (lift a)

private lemma lift_eval (u : Coefficients n k) (a : JetExpr U k s) :
    eval u (lift a) = eval u a := by
  induction a <;> simp_all [lift, eval]

private lemma coordinateDeriv_smooth (hU : IsOpen U) {f : Model n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (coordinateDeriv f i) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private def deriv (hU : IsOpen U) (i : Fin n) :
    JetExpr U k s → JetExpr U k (s + 1)
  | .atom indices r dirs => .atom indices r.succ (Fin.cons i dirs)
  | .zero => .zero
  | .add a b => .add (deriv hU i a) (deriv hU i b)
  | .sum m a => .sum m fun j ↦ deriv hU i (a j)
  | .scale f hf a => .add (.scale (coordinateDeriv f i) (coordinateDeriv_smooth hU hf i) (lift a))
      (.scale f hf (deriv hU i a))

private lemma eval_diff (hU : IsOpen U) (u : Coefficients n k)
    (hu : ∀ indices, ContDiffOn ℝ ∞ (fun x ↦ u x indices) U) (a : JetExpr U k s)
    {x : Model n} (hx : x ∈ U) : DifferentiableAt ℝ (eval u a) x := by
  induction a with
  | atom indices r dirs =>
    have h := ((hu indices).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := r.val) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl r.val)
    exact h.continuousMultilinear_apply_const (fun j ↦ Pi.single (dirs j) 1)
  | zero => exact differentiableAt_const 0
  | add a b ha hb => exact ha.add hb
  | sum m a ha => exact DifferentiableAt.fun_sum fun i _ ↦ ha i
  | scale f hf a ha =>
    exact ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).mul ha

private lemma deriv_eval (hU : IsOpen U) (u : Coefficients n k)
    (hu : ∀ indices, ContDiffOn ℝ ∞ (fun x ↦ u x indices) U) (i : Fin n)
    (a : JetExpr U k s) {x : Model n} (hx : x ∈ U) :
    eval u (deriv hU i a) x = coordinateDeriv (eval u a) i x := by
  have hd (b : JetExpr U k s) : DifferentiableAt ℝ (eval u b) x :=
    eval_diff hU u hu b hx
  induction a with
  | atom indices r dirs =>
    have h := ((hu indices).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := r.val) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl r.val)
    let v : Fin (r.val + 1) → Model n := fun j ↦ Pi.single (Fin.cons (α := fun _ ↦ Fin n) i dirs j) 1
    have ht : Fin.tail v = (fun j : Fin r.val ↦ Pi.single (dirs j) (1 : ℝ)) :=
      funext fun j ↦ by simp [v, Fin.tail]
    have hv : v 0 = Pi.single i 1 := by simp [v]
    change iteratedFDeriv ℝ (r.val + 1) (fun y ↦ u y indices) x v = _
    rw [h.iteratedFDeriv_succ_apply_left', ht, hv]
    rfl
  | zero => simp [eval, deriv, coordinateDeriv]
  | add a b ha hb =>
    simp [eval, deriv, ha, hb, coordinateDeriv, fderiv_fun_add (hd a) (hd b)]
  | sum m a ha =>
    simp [eval, deriv, ha, coordinateDeriv, fderiv_fun_sum (fun i _ ↦ hd (a i))]
  | scale f hf a ha =>
    have hdf : DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    simp [deriv, eval, lift_eval, ha, coordinateDeriv, fderiv_fun_mul hdf (hd a), mul_comm, add_comm]

end JetExpr

namespace JetExpr

variable {n k s l : ℕ} {U : Set (Model n)}

private def values (u : Coefficients n k) (e : (Fin l → Fin n) → JetExpr U k s) :
    Coefficients n l := fun x indices ↦ eval u (e indices) x

private def ext (hU : IsOpen U) (e : (Fin l → Fin n) → JetExpr U k s)
    (indices : Fin (l + 1) → Fin n) : JetExpr U k (s + 1) :=
  .sum (l + 1) fun j ↦
    .scale (fun _ ↦ (-1 : ℝ) ^ j.val) contDiffOn_const
      (deriv hU (indices j) (e (indices ∘ j.succAbove)))

private def cod (hU : IsOpen U) (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (hInv : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U)
    (hΓ : ∀ i j l, ContDiffOn ℝ ∞ (fun x ↦ christoffel G x i j l) U)
    (e : (Fin (l + 1) → Fin n) → JetExpr U k s)
    (indices : Fin l → Fin n) : JetExpr U k (s + 1) :=
  .scale (fun _ ↦ -1) contDiffOn_const (.sum n fun a ↦ .sum n fun b ↦
    let full := Fin.cons b indices
    .scale (fun x ↦ (G x)⁻¹ a b) (hInv a b)
      (.add (deriv hU a (e full))
        (.scale (fun _ ↦ -1) contDiffOn_const (.sum (l + 1) fun j ↦ .sum n fun m ↦
          .scale (fun x ↦ christoffel G x m a (full j)) (hΓ m a (full j))
            (lift (e (Function.update full j m)))))))

private lemma coordinateDeriv_congr (hU : IsOpen U) {f g : Model n → ℝ}
    (hfg : EqOn f g U) (i : Fin n) {x : Model n} (hx : x ∈ U) :
    coordinateDeriv f i x = coordinateDeriv g i x := by
  have h : f =ᶠ[nhds x] g := Filter.eventually_of_mem (hU.mem_nhds hx) hfg
  unfold coordinateDeriv
  rw [h.fderiv_eq]

private lemma ext_eq (hU : IsOpen U) (u : Coefficients n k)
    (hu : ∀ I, ContDiffOn ℝ ∞ (fun x ↦ u x I) U)
    (e : (Fin l → Fin n) → JetExpr U k s) (v : Coefficients n l)
    (h : ∀ I, EqOn (fun x ↦ values u e x I) (fun x ↦ v x I) U)
    (I : Fin (l + 1) → Fin n) :
    EqOn (fun x ↦ values u (ext hU e) x I) (fun x ↦ exteriorDerivative v x I) U := by
  intro x hx
  simp only [values] at h
  simp only [values, ext, eval, exteriorDerivative]
  apply Finset.sum_congr rfl
  intro j _
  rw [deriv_eval hU u hu _ _ hx, coordinateDeriv_congr hU (h _) _ hx]

set_option maxHeartbeats 600000 in
private lemma cod_eq (hU : IsOpen U) (u : Coefficients n k)
    (hu : ∀ I, ContDiffOn ℝ ∞ (fun x ↦ u x I) U)
    (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (hInv : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U)
    (hΓ : ∀ i j l, ContDiffOn ℝ ∞ (fun x ↦ christoffel G x i j l) U)
    (e : (Fin (l + 1) → Fin n) → JetExpr U k s) (v : Coefficients n (l + 1))
    (h : ∀ I, EqOn (fun x ↦ values u e x I) (fun x ↦ v x I) U)
    (I : Fin l → Fin n) :
    EqOn (fun x ↦ values u (cod hU G hInv hΓ e) x I)
      (fun x ↦ codifferential G v x I) U := by
  intro x hx
  simp only [values] at h
  simp only [values, cod, eval, codifferential, neg_one_mul, sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [deriv_eval hU u hu _ _ hx, coordinateDeriv_congr hU (h _) _ hx]
  suffices hs : (∑ j, ∑ m, christoffel G x m a (Fin.cons (α := fun _ ↦ Fin n) b I j) *
      eval u (lift (e (Function.update (Fin.cons (α := fun _ ↦ Fin n) b I) j m))) x) =
      ∑ j, ∑ m, christoffel G x m a (Fin.cons (α := fun _ ↦ Fin n) b I j) * v x (Function.update (Fin.cons (α := fun _ ↦ Fin n) b I) j m) by
    rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  rw [lift_eval]
  exact congrArg (christoffel G x m a (Fin.cons (α := fun _ ↦ Fin n) b I j) * ·) (h _ hx)

private def input (I : Fin k → Fin n) : JetExpr U k 0 := .atom I 0 Fin.elim0

private lemma input_eq (u : Coefficients n k) (I : Fin k → Fin n) :
    (fun x ↦ values u (input (U := U)) x I) = (fun x ↦ u x I) := by
  funext x
  exact iteratedFDeriv_zero_apply (𝕜 := ℝ) _

private def lap (hU : IsOpen U) (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (hInv : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U)
    (hΓ : ∀ i j l, ContDiffOn ℝ ∞ (fun x ↦ christoffel G x i j l) U) :
    (k : ℕ) → (Fin k → Fin n) → JetExpr U k 2
  | 0 => cod hU G hInv hΓ (ext hU input)
  | k + 1 => fun I ↦ .add
    (ext hU (cod hU G hInv hΓ (l := k) input) I)
    (cod hU G hInv hΓ (ext hU input) I)

private lemma lap_eq (hU : IsOpen U) (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (hInv : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U)
    (hΓ : ∀ i j l, ContDiffOn ℝ ∞ (fun x ↦ christoffel G x i j l) U) :
    ∀ (k : ℕ) (u : Coefficients n k) (hu : ∀ I, ContDiffOn ℝ ∞ (fun x ↦ u x I) U)
      (I : Fin k → Fin n),
      EqOn (fun x ↦ values u (lap hU G hInv hΓ k) x I)
        (fun x ↦ laplaceCoefficients G u x I) U := by
  intro k u hu I x hx
  have hin (i : Fin k → Fin n) :
      EqOn (fun y ↦ values u (input (U := U)) y i) (fun y ↦ u y i) U := by
    rw [input_eq]
    intro y hy
    rfl
  have hdd := cod_eq hU u hu G hInv hΓ _ _ (ext_eq hU u hu _ _ hin) I hx
  cases k with
  | zero =>
    simpa only [lap, laplaceCoefficients, exteriorOfCodifferential, zero_add] using hdd
  | succ k =>
    have hdc := ext_eq hU u hu _ _ (cod_eq hU u hu G hInv hΓ _ _ hin) I hx
    exact congrArg₂ (· + ·) hdc hdd

end JetExpr

section

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private def JetExpr.toLpMap (C : CompactChartCover n M) (i : Fin C.count) {s : ℕ} :
    JetExpr (modelChart (n := n) (C.center i)).target k s →
      ChartJets C k s →L[ℝ] LocalLp (C.region i)
  | .atom I r dirs =>
    { toFun := fun v ↦ v i I r dirs
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  | .zero => 0
  | .add a b => toLpMap C i a + toLpMap C i b
  | .sum m a => ∑ j : Fin m, toLpMap C i (a j)
  | .scale f hf a => (compactMul (C.isCompact_region i) f
      (hf.continuousOn.mono (C.region_subset_target i))).comp (toLpMap C i a)

private lemma JetExpr.toLpMap_ae (C : CompactChartCover n M) (i : Fin C.count) {s : ℕ}
    (a : smoothForms (M := M) (n := n) k)
    (e : JetExpr (modelChart (n := n) (C.center i)).target k s) :
    (toLpMap C i e (jetsFun C s a) : Model n → ℝ) =ᵐ[volume.restrict (C.region i)]
      eval (formCoefficients a.val (C.center i)) e := by
  induction e with
  | atom I r dirs => exact jetsFun_rep C s a i I r dirs
  | zero => exact Lp.coeFn_zero ℝ 2 _
  | add b c hb hc =>
    exact (Lp.coeFn_add _ _).trans (hb.add hc)
  | sum m b hb =>
    simp only [toLpMap, ContinuousLinearMap.sum_apply, eval]
    refine (coeLp_sum _ _).trans ?_
    filter_upwards [Filter.eventually_all.mpr hb] with x hx
    exact Finset.sum_congr rfl (fun j _ ↦ hx j)
  | scale f hf b hb =>
    simp only [toLpMap, eval, ContinuousLinearMap.comp_apply]
    exact (compactMul_ae (C.isCompact_region i) f
      (hf.continuousOn.mono (C.region_subset_target i))
      (toLpMap C i b (jetsFun C s a))).trans (Filter.EventuallyEq.rfl.mul hb)

private lemma christoffel_smooth {U : Set (Model n)} (hU : IsOpen U)
    {G : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U)
    (hInv : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ (G x)⁻¹ i j) U) (l a b : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ christoffel G x l a b) U := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦ (hInv l j).mul ?_)
  exact ((JetExpr.coordinateDeriv_smooth hU (hG j b) a).add
    (JetExpr.coordinateDeriv_smooth hU (hG j a) b)).sub
    (JetExpr.coordinateDeriv_smooth hU (hG a b) j)

private def chartLapExpr (g : Metric n M) (c : M) (I : Fin k → Fin n) :
    JetExpr (modelChart (n := n) c).target k 2 :=
  let ho := chartTarget_open (n := n) c
  let hs := metric_smooth g c
  let hi := inv_smooth hs fun _ hx ↦ metric_det_ne_zero g c hx
  JetExpr.lap ho (metricCoefficients g c) hi (christoffel_smooth ho hs hi) k I

private def ambientLaplacian (C : CompactChartCover n M) (g : Metric n M) :
    ChartJets C k 2 →L[ℝ] ChartJets C k 0 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun I ↦
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦
      JetExpr.toLpMap C i (chartLapExpr g (C.center i) I)

private lemma represents_orderZero (C : CompactChartCover n M)
    (u : Fin C.count → Coefficients n k) (v : ChartJets C k 0)
    (h : ∀ i I r dirs, (v i I r dirs : Model n → ℝ) =ᵐ[volume.restrict (C.region i)]
      fun x ↦ u i x I) :
    RepresentsJets C u v := by
  intro i I r dirs
  have hr : r = 0 := Fin.eq_zero r
  subst r
  refine (h i I 0 dirs).trans (Filter.EventuallyEq.of_eq ?_)
  funext x
  exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun y ↦ u i y I) (x := x)
    (fun j ↦ Pi.single (dirs j) 1)).symm

private lemma ambientLaplacian_rep (C : CompactChartCover n M) (g : Metric n M)
    (a : smoothForms (M := M) (n := n) k) :
    RepresentsJets C (fun i ↦ laplaceCoefficients (metricCoefficients g (C.center i))
      (formCoefficients a.val (C.center i))) (ambientLaplacian C g (jetsFun C 2 a)) := by
  apply represents_orderZero
  intro i I r dirs
  refine (JetExpr.toLpMap_ae C i a (chartLapExpr g (C.center i) I)).trans ?_
  filter_upwards [ae_restrict_mem (μ := volume) (C.isCompact_region i).isClosed.measurableSet]
    with x hx
  exact JetExpr.lap_eq _ _ _ _ k _ (componentContDiff a (C.center i)) I (C.region_subset_target i hx)

private lemma sobolev_eq_closure_range (C : CompactChartCover n M) (s : ℕ) :
    Sobolev C k s = (LinearMap.range (jetEmbedding C s)).topologicalClosure := by
  unfold Sobolev
  congr 1
  rw [← Submodule.span_eq (LinearMap.range (jetEmbedding C s))]
  congr 1
  ext v
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, represents_unique C s (jetsFun_rep C s a) ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, jetsFun_rep C s a⟩

private lemma represents_congr_on (C : CompactChartCover n M)
    {u w : Fin C.count → Coefficients n k} {v : ChartJets C k 0}
    (h : ∀ i I, EqOn (fun x ↦ u i x I) (fun x ↦ w i x I) (modelChart (n := n) (C.center i)).target)
    (hv : RepresentsJets C u v) :
    RepresentsJets C w v := by
  apply represents_orderZero
  intro i I r dirs
  have hr : r = 0 := Fin.eq_zero r
  subst r
  filter_upwards [hv i I 0 dirs,
    ae_restrict_mem (μ := volume) (C.isCompact_region i).isClosed.measurableSet] with x hvx hx
  exact hvx.trans ((iteratedFDeriv_zero_apply (𝕜 := ℝ) _).trans (h i I (C.region_subset_target i hx)))


private def chartCodiff (g : Metric n M) (a : smoothForms (M := M) (n := n) (k + 1))
    (c : M) (x : Model n) : Alt (Model n) k :=
  contractForm (metricCoefficients g c x)⁻¹
    (covDeriv (chartConnection (metricField g c x) (fderiv ℝ (metricField g c) x)) (chartForm a.val c) x)

private lemma chartCodiff_transfer (g : Metric n M) (a : smoothForms (M := M) (n := n) (k + 1))
    (c d : M) {x : Model n} (hx : x ∈ overlap (n := n) c d) :
    chartCodiff g a c x =
      (chartCodiff g a d (transition (n := n) c d x)).compContinuousLinearMap
        (fderiv ℝ (transition (n := n) c d) x) := by
  let φ := transition (n := n) c d
  have ho := (overlap_open c d).mem_nhds hx
  have ht := (transition_smooth c d).contDiffAt ho
  have hφ : DifferentiableAt ℝ φ x := ht.differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (ht.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have ha := ((chartForm_smooth a d).contDiffAt
    ((chartTarget_open d).mem_nhds (transition_maps c d hx))).differentiableAt (by simp)
  have he : chartForm a.val c =ᶠ[nhds x] fun y ↦
      (chartForm a.val d (φ y)).compContinuousLinearMap (fderiv ℝ φ y) :=
    Filter.eventually_of_mem ho (fun _ hx ↦ chartForm_transfer a.val c d hx)
  unfold chartCodiff
  conv_lhs =>
    arg 1
    rw [← metricField_matrix g c x, metricField_transfer g c d hx]
  rw [← metricField_matrix g d]
  exact contractForm_transport (metricField g d (φ x)) (transitionEquiv c d hx)
    (covDeriv_transport hφ hJ ha he (chartConnection_transfer g c d hx))

private lemma chartCodiff_basis (g : Metric n M) (a : smoothForms (M := M) (n := n) (k + 1))
    (c : M) {x : Model n} (hx : x ∈ (modelChart (n := n) c).target) (I : Fin k → Fin n) :
    chartCodiff g a c x (fun j ↦ Pi.single (I j) 1) =
      codifferential (metricCoefficients g c) (formCoefficients a.val c) x I := by
  have ho := (chartTarget_open c).mem_nhds hx
  have ha := ((chartForm_smooth a c).contDiffAt ho).differentiableAt (by simp)
  have hg := ((metricField_smooth g c).contDiffAt ho).differentiableAt (by simp)
  unfold chartCodiff codifferential
  rw [contractForm_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  let full : Fin (k + 1) → Fin n := Fin.cons b I
  let e : Fin (k + 1) → Model n := fun j ↦ Pi.single (full j) 1
  have he : (Fin.cons (Pi.single b 1) (fun j ↦ Pi.single (I j) (1 : ℝ)) :
      Fin (k + 1) → Model n) = e := by
    funext j
    refine Fin.cases ?_ (fun l ↦ ?_) j <;> rfl
  rw [he, covDeriv_apply]
  have hd : fderiv ℝ (chartForm a.val c) x (Pi.single i 1) e =
      coordinateDeriv (fun y ↦ formCoefficients a.val c y full) i x := by
    unfold coordinateDeriv
    exact (fderiv_continuousAlternatingMap_apply_const_apply ha e (Pi.single i 1)).symm
  rw [hd]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let w := chartConnection (metricField g c x) (fderiv ℝ (metricField g c) x)
    (Pi.single i 1) (e j)
  change chartForm a.val c x (Function.update e j w) = _
  conv_lhs => rw [← model_sum_single w]
  change (chartForm a.val c x).toAlternatingMap (Function.update e j _) = _
  rw [AlternatingMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [AlternatingMap.map_update_smul, smul_eq_mul]
  have hw : w l = christoffel (metricCoefficients g c) x l i (full j) := by
    simpa only [w, e, metricField_matrix] using
      chartConnection_basis hg (metricField_symm g c) l i (full j)
  rw [hw]
  congr 1
  have hu : Function.update e j (Pi.single l 1) =
      fun p ↦ Pi.single ((Function.update full j l) p) 1 := by
    funext p
    by_cases h : p = j
    · subst p
      simp
    · simp [e, Function.update_of_ne h]
  rw [hu]
  rfl

private lemma codifferentialForm [T2Space M] (g : Metric n M)
    (a : smoothForms (M := M) (n := n) (k + 1)) :
    ∃ b : smoothForms (M := M) (n := n) k, ∀ (c : M) (I : Fin k → Fin n),
      EqOn (fun x ↦ formCoefficients b.val c x I)
        (fun x ↦ codifferential (metricCoefficients g c) (formCoefficients a.val c) x I)
        (modelChart (n := n) c).target := by
  obtain ⟨b, hb⟩ := chartForm_glue (chartCodiff g a) (fun c d x hx ↦ chartCodiff_transfer g a c d hx)
  have hcoeff (c : M) (I : Fin k → Fin n) :
      EqOn (fun x ↦ formCoefficients b c x I)
        (fun x ↦ codifferential (metricCoefficients g c) (formCoefficients a.val c) x I)
        (modelChart (n := n) c).target := by
    intro x hx
    change formCoefficients b c x I = _
    rw [← chartForm_basis, hb c x hx, chartCodiff_basis g a c hx]
  have hs (c : M) (I : Fin k → Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ codifferential (metricCoefficients g c) (formCoefficients a.val c) x I)
        (modelChart (n := n) c).target := by
    let ho := chartTarget_open (n := n) c
    let hG := metric_smooth g c
    let hInv := inv_smooth hG fun _ hx ↦ metric_det_ne_zero g c hx
    let hΓ := christoffel_smooth ho hG hInv
    unfold codifferential
    apply ContDiffOn.neg
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hInv i j).mul ?_
    refine (JetExpr.coordinateDeriv_smooth ho (componentContDiff a c _) i).sub ?_
    exact ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun m _ ↦ (hΓ m i _).mul (componentContDiff a c _)
  exact ⟨⟨b, fun c I ↦ (hs c I).congr (hcoeff c I)⟩, hcoeff⟩

private lemma exterior_congr {l : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    {u v : Coefficients n l} (h : ∀ I, EqOn (fun x ↦ u x I) (fun x ↦ v x I) U)
    (I : Fin (l + 1) → Fin n) :
    EqOn (fun x ↦ exteriorDerivative u x I) (fun x ↦ exteriorDerivative v x I) U := by
  intro x hx
  unfold exteriorDerivative
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℝ) ^ j.val * ·)
    (JetExpr.coordinateDeriv_congr hU (h _) _ hx)

private lemma codifferential_congr {l : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    {u v : Coefficients n (l + 1)} (h : ∀ I, EqOn (fun x ↦ u x I) (fun x ↦ v x I) U)
    (I : Fin l → Fin n) :
    EqOn (fun x ↦ codifferential G u x I) (fun x ↦ codifferential G v x I) U := by
  intro x hx
  unfold codifferential
  have hh (I : Fin (l + 1) → Fin n) (a : Fin n) :=
    JetExpr.coordinateDeriv_congr hU (h I) a hx
  simp only [hh, fun I ↦ h I hx]

private lemma laplacianForm [T2Space M] (g : Metric n M)
    (a : smoothForms (M := M) (n := n) k) :
    ∃ b : smoothForms (M := M) (n := n) k, ∀ (c : M) (I : Fin k → Fin n),
      EqOn (fun x ↦ formCoefficients b.val c x I)
        (fun x ↦ laplaceCoefficients (metricCoefficients g c) (formCoefficients a.val c) x I)
        (modelChart (n := n) c).target := by
  obtain ⟨da, hda⟩ := exteriorForm a
  obtain ⟨cda, hcda⟩ := codifferentialForm g da
  have hcda' (c : M) (I : Fin k → Fin n) :=
    (hcda c I).trans (codifferential_congr (chartTarget_open c) (metricCoefficients g c) (hda c) I)
  cases k with
  | zero =>
    exact ⟨cda, fun c I ↦ by
      simpa [laplaceCoefficients, exteriorOfCodifferential] using hcda' c I⟩
  | succ k =>
    obtain ⟨ca, hca⟩ := codifferentialForm g a
    obtain ⟨dca, hdca⟩ := exteriorForm ca
    refine ⟨dca + cda, fun c I x hx ↦ ?_⟩
    change formCoefficients dca.val c x I + formCoefficients cda.val c x I = _
    exact congrArg₂ (· + ·)
      ((hdca c I).trans (exterior_congr (chartTarget_open c) (hca c) I) hx) (hcda' c I hx)

private lemma ambientLaplacian_maps [T2Space M] (C : CompactChartCover n M) (g : Metric n M) :
    MapsTo (ambientLaplacian (k := k) C g) (Sobolev C k 2) (Sobolev C k 0) := by
  rw [sobolev_eq_closure_range, sobolev_eq_closure_range]
  apply Set.MapsTo.closure _ (ambientLaplacian C g).continuous
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := laplacianForm g a
  refine ⟨b, represents_unique C 0 (jetsFun_rep C 0 b) ?_⟩
  exact represents_congr_on C (fun i I ↦ (hb (C.center i) I).symm) (ambientLaplacian_rep C g a)

private def sobolevLaplacian [T2Space M] (C : CompactChartCover n M) (g : Metric n M) :
    Sobolev C k 2 →L[ℝ] Sobolev C k 0 :=
  ((ambientLaplacian C g).comp (Sobolev C k 2).subtypeL).codRestrict _
    (fun v ↦ ambientLaplacian_maps C g v.property)

end

theorem OMA.solution : type_of% @OMA.S_mo_130881.main := by
  intro n k M _ _ _ _ _ _ g
  obtain ⟨C⟩ := compactChartCover (n := n) (M := M)
  refine ⟨C, sobolevEmbedding C 2, sobolevEmbedding C 0, sobolevLaplacian C g,
    sobolevEmbedding_inj C 2, sobolevEmbedding_inj C 0, ?_⟩
  exact fun a ↦ ⟨jetsFun_rep C 2 a, jetsFun_rep C 0 a, ambientLaplacian_rep C g a⟩
