import OMAStatements.S_mo_309897

open Filter Set Topology

namespace OMA.S_mo_309897

variable {X : Type*} [TopologicalSpace X]

/-- Every continuous map from a dense open subset of an extremally disconnected space
to a compact Hausdorff space extends continuously. -/
private theorem extend_dense_open [ExtremallyDisconnected X]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {D : Set X} (hD : IsOpen D) (hd : Dense D)
    {f : X → Y} (hf : ContinuousOn f D) :
    ∃ F : X → Y, Continuous F ∧ EqOn F f D := by
  let g : D → Y := fun x => f x
  have limits (x : X) : ∃ y, Tendsto f (𝓝[D] x) (𝓝 y) := by
    have : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map f (𝓝[D] x))
    refine ⟨y, tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
    -- Distinct cluster values give disjoint open sets whose closures both contain x.
    by_contra hzy
    obtain ⟨U, V, hU, hV, hzU, hyV, hUV⟩ := t2_separation hzy
    have inClosure {w : Y} (hw : MapClusterPt w (𝓝[D] x) f)
        {A : Set Y} (hA : A ∈ 𝓝 w) : x ∈ closure (D ∩ f ⁻¹' A) := by
      apply mem_closure_iff_frequently.mpr
      exact (frequently_nhdsWithin_iff.mp
        (hw.frequently (p := fun v => v ∈ A) hA)).mono fun _ hv => ⟨hv.2, hv.1⟩
    have disj : Disjoint (D ∩ f ⁻¹' U) (D ∩ f ⁻¹' V) :=
      Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hUV hu.2 hv.2
    exact Set.disjoint_left.mp
      (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen disj
        (hf.isOpen_inter_preimage hD hU) (hf.isOpen_inter_preimage hD hV))
      (inClosure hz (hU.mem_nhds hzU)) (inClosure hy (hV.mem_nhds hyV))
  refine ⟨hd.extend g, hd.continuous_extend (fun x => ?_), fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := limits x
    refine ⟨y, hy.comp (show Tendsto ((↑) : D → X) (comap (↑) (𝓝 x)) (𝓝[D] x) from ?_)⟩
    rw [Tendsto, subtype_coe_map_comap, nhdsWithin]
  · exact hd.extend_eq (continuousOn_iff_continuous_domRestrict.mp hf) (⟨x, hx⟩ : D)

private theorem tendsto_coe_infty_iff {ι : Type*} {l : Filter ι} {f : ι → ℝ} :
    Tendsto (fun x => (f x : OnePoint ℝ)) l (𝓝 OnePoint.infty) ↔
      Tendsto (fun x => |f x|) l atTop := by
  change Tendsto (((↑) : ℝ → OnePoint ℝ) ∘ f) l (𝓝 OnePoint.infty) ↔ _
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty,
    coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact (α := ℝ),
    ← tendsto_norm_atTop_iff_cobounded]
  simp only [Real.norm_eq_abs]

open scoped Classical in
private noncomputable def compactified (Z : Set X) (f : X → ℝ) (x : X) : OnePoint ℝ :=
  if x ∈ Z then OnePoint.infty else (f x : OnePoint ℝ)

private theorem continuous_compactified {Z : Set X} {f : X → ℝ}
    (hf : IsSelfAdjointFn Z f) : Continuous (compactified Z f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Z
  · rw [← continuousWithinAt_univ, ← union_compl_self Z, continuousWithinAt_union]
    refine ⟨(continuousWithinAt_const (b := OnePoint.infty)).congr_of_mem
      (fun y hy => ?_) hx, ?_⟩
    · simp [compactified, hy]
    · have hlim := tendsto_coe_infty_iff.mpr (hf.2.2.2 x hx)
      have heq : (fun y => (f y : OnePoint ℝ)) =ᶠ[𝓝[Zᶜ] x] compactified Z f :=
        eventually_nhdsWithin_iff.mpr (.of_forall fun y hy => by
          simp [compactified, show y ∉ Z from hy])
      simpa only [ContinuousWithinAt, compactified, if_pos hx] using hlim.congr' heq
  · exact ((OnePoint.continuous_coe.continuousOn.comp (hf.2.2.1)
      (mapsTo_univ f Zᶜ)).congr (fun y hy => by
        simp [compactified, show y ∉ Z from hy]) x hx).continuousAt
      (hf.1.isOpen_compl.mem_nhds hx)

/-- Taking the inverse image of infinity gives the exceptional set of the extension. -/
private theorem has_unique_extension [ExtremallyDisconnected X] {W : Set X} {φ : X → ℝ}
    (hW : IsClosed W) (hd : Dense Wᶜ) (hφ : ContinuousOn φ Wᶜ) :
    HasUniqueExtension W φ := by
  classical
  obtain ⟨F, hF, hFD⟩ := extend_dense_open hW.isOpen_compl hd
    (OnePoint.continuous_coe.continuousOn.comp hφ (mapsTo_univ φ Wᶜ))
  let Z := F ⁻¹' {OnePoint.infty}
  let h : X → ℝ := fun x => (F x).elim 0 id
  have finite {x : X} (hx : x ∉ Z) : (h x : OnePoint ℝ) = F x := by
    obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.mp (show F x ≠ OnePoint.infty from hx)
    simp [h, ← hr]
  have hZW : Z ⊆ W := by
    intro x hx
    by_contra hxW
    exact OnePoint.coe_ne_infty (φ x) ((hFD hxW).symm.trans hx)
  have hh : ExtendsOn W φ Z h := by
    refine ⟨⟨OnePoint.isClosed_infty.preimage hF,
      interior_eq_empty_iff_dense_compl.mpr (hd.mono (compl_subset_compl.mpr hZW)), ?_, ?_⟩,
      hZW, fun x hx => OnePoint.coe_injective ((finite (fun hz => hx (hZW hz))).trans (hFD hx))⟩
    · exact OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
        (hF.continuousOn.congr fun _ hx => finite hx)
    · intro x hx
      apply tendsto_coe_infty_iff.mp
      have hlim : Tendsto F (𝓝[Zᶜ] x) (𝓝 OnePoint.infty) :=
        (show F x = OnePoint.infty from hx) ▸ hF.continuousWithinAt
      exact hlim.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun _ hy => (finite hy).symm))
  refine ⟨Z, h, hh, fun Z' h' hh' => ?_⟩
  have eqF : compactified Z' h' = F := by
    apply (continuous_compactified hh'.1).ext_on hd hF
    intro x hx
    rw [compactified, if_neg (show x ∉ Z' from fun hz => hx (hh'.2.1 hz)),
      hh'.2.2 x hx]
    exact (hFD hx).symm
  have eqZ : Z' = Z := by
    ext x
    change x ∈ Z' ↔ F x = OnePoint.infty
    rw [← eqF]
    by_cases hx : x ∈ Z' <;> simp [compactified, hx, OnePoint.coe_ne_infty]
  refine ⟨eqZ, fun x hx => OnePoint.coe_injective ?_⟩
  have he := congrFun eqF x
  rw [compactified, if_neg (show x ∉ Z' from fun hz => hx (eqZ ▸ hz))] at he
  exact he.trans (finite hx).symm

end OMA.S_mo_309897

open OMA.S_mo_309897

theorem OMA.solution : type_of% @OMA.S_mo_309897.main := by
  intro X _ _ _ _ _ Zf Zg f g hf hg
  have hD : Dense (Zf ∪ Zg)ᶜ := by
    rw [compl_union]
    exact (interior_eq_empty_iff_dense_compl.mp hf.2.1).inter_of_isOpen_left
      (interior_eq_empty_iff_dense_compl.mp hg.2.1) hf.1.isOpen_compl
  have hfD : ContinuousOn f (Zf ∪ Zg)ᶜ :=
    hf.2.2.1.mono (compl_subset_compl.mpr subset_union_left)
  have hgD : ContinuousOn g (Zf ∪ Zg)ᶜ :=
    hg.2.2.1.mono (compl_subset_compl.mpr subset_union_right)
  exact ⟨has_unique_extension (hf.1.union hg.1) hD (hfD.add hgD),
    has_unique_extension (hf.1.union hg.1) hD (hfD.mul hgD)⟩
