import OMAStatements.S_mo_279930

open Set Function Topology MeasureTheory
open scoped Topology ENNReal

namespace OMA.S_mo_279930

variable {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

local instance : T2Space F := by
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro x hx
  let r := ValuativeRel.valuation F x
  refine ⟨{y | ValuativeRel.valuation F y < r}, ?_, ?_⟩
  · exact (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mpr
      ⟨r, by simpa [r] using hx, subset_rfl⟩
  · change ¬ r < r
    exact lt_irrefl r

local instance : NonarchimedeanRing F := by
  rw [(ValuativeRel.valuation F).toTopologicalSpace_eq]
  exact (ValuativeRel.valuation F).subgroups_basis.nonarchimedean

private abbrev UnitPair (F : Type*) [Field F] := Fˣ × Fˣ

local instance : MeasurableSpace (UnitPair F) := borel _

local instance : BorelSpace (UnitPair F) := ⟨rfl⟩

private def pairVal (p : UnitPair F) : F × F := (p.1.val, p.2.val)

private theorem pairVal_embedding : IsEmbedding (pairVal (F := F)) := by
  have h := (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).isEmbedding
  exact h.prodMap h

private def orbitGraph (t : F) : C(F × F, Space F) :=
  ⟨fun p => (p.1, p.2, t * (p.1 * p.2)), by fun_prop⟩

private def orbitDifference (f : PuncturedTests F) : LocallyConstant (F × F) ℂ :=
  LocallyConstant.comap (orbitGraph 1) f.val - LocallyConstant.comap (orbitGraph 2) f.val

private theorem orbitDifference_apply (f : PuncturedTests F) (p : F × F) :
    orbitDifference f p = f.val (orbitGraph 1 p) - f.val (orbitGraph 2 p) := rfl

private def integrand (f : PuncturedTests F) (u : UnitPair F) : ℂ :=
  orbitDifference f (pairVal u)

private theorem integrand_compact (f : PuncturedTests F) : HasCompactSupport (integrand f) := by
  let D := orbitDifference f
  let proj : Space F → F × F := fun p => (p.1, p.2.1)
  have hDclosed : IsClosed (support (D : F × F → ℂ)) :=
    (D.isLocallyConstant.isOpen_fiber 0).isClosed_compl
  have hproj : Continuous proj := by fun_prop
  have hsupp : support (D : F × F → ℂ) ⊆ proj '' tsupport (f.val : Space F → ℂ) := by
    intro p hp
    by_cases h₁ : f.val (orbitGraph 1 p) = 0
    · have h₂ : f.val (orbitGraph 2 p) ≠ 0 := by
        intro h₂
        exact hp (by simp [D, orbitDifference_apply, h₁, h₂])
      exact ⟨orbitGraph 2 p, subset_tsupport _ h₂, rfl⟩
    · exact ⟨orbitGraph 1 p, subset_tsupport _ h₁, rfl⟩
  have hf : HasCompactSupport (f.val : Space F → ℂ) := f.property.1
  have hcompact := (hf.image hproj).of_isClosed_subset hDclosed hsupp
  have hrange : support (D : F × F → ℂ) ⊆ range pairVal := by
    intro p hp
    have hp₁ : p.1 ≠ 0 := by
      intro h
      exact hp (by simp [D, orbitDifference_apply, orbitGraph, h])
    have hp₂ : p.2 ≠ 0 := by
      intro h
      exact hp (by simp [D, orbitDifference_apply, orbitGraph, h])
    exact ⟨(Units.mk0 p.1 hp₁, Units.mk0 p.2 hp₂), rfl⟩
  change IsCompact (closure (pairVal ⁻¹' support (D : F × F → ℂ)))
  rw [(hDclosed.preimage pairVal_embedding.continuous).closure_eq]
  exact (pairVal_embedding.isInducing.isCompact_preimage_iff hrange).2 hcompact

private theorem integrand_integrable (f : PuncturedTests F) :
    Integrable (integrand f) (Measure.haar : Measure (UnitPair F)) :=
  ((orbitDifference f).continuous.comp pairVal_embedding.continuous).integrable_of_hasCompactSupport
    (integrand_compact f)

private noncomputable def distribution : PuncturedTests F →ₗ[ℂ] ℂ where
  toFun f := ∫ u, integrand f u ∂(Measure.haar : Measure (UnitPair F))
  map_add' f g := by
    have h (u : UnitPair F) : integrand (f + g) u = integrand f u + integrand g u := by
      change (f.val (orbitGraph 1 (pairVal u)) + g.val (orbitGraph 1 (pairVal u))) -
        (f.val (orbitGraph 2 (pairVal u)) + g.val (orbitGraph 2 (pairVal u))) = _
      unfold integrand
      rw [orbitDifference_apply, orbitDifference_apply]
      abel
    simp_rw [h]
    exact integral_add (integrand_integrable f) (integrand_integrable g)
  map_smul' c f := by
    have h (u : UnitPair F) : integrand (c • f) u = c • integrand f u := by
      change c * f.val (orbitGraph 1 (pairVal u)) - c * f.val (orbitGraph 2 (pairVal u)) = _
      change _ = c * (f.val (orbitGraph 1 (pairVal u)) - f.val (orbitGraph 2 (pairVal u)))
      exact (mul_sub c _ _).symm
    simp_rw [h]
    exact integral_smul c (integrand f)

private theorem scale_graph (a b : Fˣ) (t : F) (u : UnitPair F) :
    scale a b (orbitGraph t (pairVal u)) = orbitGraph t (pairVal ((a, b) * u)) := by
  rcases u with ⟨x, y⟩
  change (a.val * x.val, b.val * y.val, (a.val * b.val) * (t * (x.val * y.val))) =
    (a.val * x.val, b.val * y.val, t * ((a.val * x.val) * (b.val * y.val)))
  congr 2
  ac_rfl

private theorem distribution_invariant (a b : Fˣ) (f g : PuncturedTests F)
    (hg : ∀ v, g.val v = f.val (scale a b v)) : distribution g = distribution f := by
  have h (u : UnitPair F) : integrand g u = integrand f ((a, b) * u) := by
    unfold integrand
    rw [orbitDifference_apply, orbitDifference_apply, hg, hg, scale_graph, scale_graph]
  change (∫ u, integrand g u ∂(Measure.haar : Measure (UnitPair F))) = _
  simp_rw [h]
  exact integral_mul_left_eq_self (integrand f) (a, b)

private theorem compactClopenInside {E : Type*} [AddGroup E] [TopologicalSpace E]
    [NonarchimedeanAddGroup E] [LocallyCompactSpace E] {V : Set E} (hV : IsOpen V)
    {x : E} (hx : x ∈ V) :
    ∃ W : Set E, IsClopen W ∧ IsCompact W ∧ x ∈ W ∧ W ⊆ V := by
  let e := Homeomorph.addLeft x
  have h₀ : (0 : E) ∈ e ⁻¹' V := by simpa [e] using hx
  obtain ⟨K, hK, hKV, hk⟩ := LocallyCompactSpace.local_compact_nhds (0 : E) (e ⁻¹' V)
    ((hV.preimage e.continuous).mem_nhds h₀)
  obtain ⟨U, hUK⟩ := NonarchimedeanAddGroup.is_nonarchimedean K hK
  refine ⟨e '' (U : Set E), ⟨e.isClosedMap _ U.isClosed, e.isOpenMap _ U.isOpen⟩,
    (hk.of_isClosed_subset U.isClosed hUK).image e.continuous, ?_, ?_⟩
  · exact ⟨0, U.zero_mem, by simp [e]⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hKV (hUK hz)

private theorem distribution_nonzero_on_open [CharZero F] :
    ∃ f : PuncturedTests F,
      support (f.val : Space F → ℂ) ⊆ {v | v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0} ∧
      distribution f ≠ 0 := by
  let V : Set (Space F) :=
    {v | v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0 ∧ v.2.2 ≠ 2 * (v.1 * v.2.1)}
  have hV : IsOpen V := by
    exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
      ((isOpen_ne_fun (by fun_prop) continuous_const).inter
        ((isOpen_ne_fun (by fun_prop) continuous_const).inter
          (isOpen_ne_fun (by fun_prop) (by fun_prop))))
  let u₀ : UnitPair F := (1, 1)
  have hv₀ : orbitGraph 1 (pairVal u₀) ∈ V := by
    norm_num [V, orbitGraph, pairVal, u₀]
  obtain ⟨W, hclopen, hcompact, hu₀, hWV⟩ := compactClopenInside hV hv₀
  let ind := LocallyConstant.charFn ℂ hclopen
  have hsupp : support (ind : Space F → ℂ) = W := by
    ext v
    change LocallyConstant.charFn ℂ hclopen v ≠ 0 ↔ v ∈ W
    simp only [ne_eq, LocallyConstant.charFn_eq_zero ℂ v hclopen, not_not]
  have hfcomp : HasCompactSupport (ind : Space F → ℂ) := by
    change IsCompact (closure (support (ind : Space F → ℂ)))
    rw [hsupp, hclopen.isClosed.closure_eq]
    exact hcompact
  let f : PuncturedTests F := ⟨ind, hfcomp, by
    intro v hv
    have hv' : v = 0 := hv
    subst v
    exact (LocallyConstant.charFn_eq_zero _ _ _).2 (fun h => (hWV h).1 rfl)⟩
  refine ⟨f, ?_, ?_⟩
  · change support (ind : Space F → ℂ) ⊆ _
    rw [hsupp]
    intro v hv
    exact ⟨(hWV hv).1, (hWV hv).2.1, (hWV hv).2.2.1⟩
  let S : Set (UnitPair F) := (orbitGraph 1 ∘ pairVal) ⁻¹' W
  have hSopen := hclopen.isOpen.preimage ((orbitGraph (1 : F)).continuous.comp pairVal_embedding.continuous)
  have hSnonempty : S.Nonempty := ⟨u₀, hu₀⟩
  have hi (u : UnitPair F) : integrand f u = S.indicator (fun _ => (1 : ℂ)) u := by
    change ind (orbitGraph 1 (pairVal u)) - ind (orbitGraph 2 (pairVal u)) = _
    have hu₂ : orbitGraph 2 (pairVal u) ∉ W := fun hw => (hWV hw).2.2.2 rfl
    rw [(LocallyConstant.charFn_eq_zero _ _ _).2 hu₂, sub_zero]
    rfl
  have hSfinite : (Measure.haar : Measure (UnitPair F)) S ≠ ∞ := by
    have hS : support (integrand f) = S := by
      ext u
      rw [mem_support, hi]
      by_cases hu : u ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
    have hc := integrand_compact f
    change IsCompact (closure (support (integrand f))) at hc
    rw [hS] at hc
    exact ((hc.of_isClosed_subset
      (hclopen.isClosed.preimage ((orbitGraph (1 : F)).continuous.comp pairVal_embedding.continuous))
      subset_closure).measure_lt_top).ne
  have hpositive : 0 < (Measure.haar : Measure (UnitPair F)) S := hSopen.measure_pos _ hSnonempty
  change (∫ u, integrand f u ∂(Measure.haar : Measure (UnitPair F))) ≠ 0
  simp_rw [hi]
  rw [integral_indicator_const 1 hSopen.measurableSet]
  exact smul_ne_zero (ENNReal.toReal_pos hpositive.ne' hSfinite).ne' one_ne_zero

end OMA.S_mo_279930

open OMA.S_mo_279930

theorem OMA.solution : type_of% @OMA.S_mo_279930.main := by
  intro F _ _ _ _ _
  exact ⟨distribution, distribution_invariant, distribution_nonzero_on_open⟩
