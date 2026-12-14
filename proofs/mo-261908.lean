import OMAStatements.S_mo_261908
/- References:
user24453, Does Top admit a simplicial structure, MathOverflow, 2017 (problem source).
https://mathoverflow.net/questions/261908
-/

open CategoryTheory CategoryTheory.Limits Simplicial Filter Set
open scoped Topology

namespace MO261908

abbrev vertexObj : SSet.{0} := SSet.stdSimplex.obj ⦋0⦌
abbrev edgeObj : SSet.{0} := SSet.stdSimplex.obj ⦋1⦌
abbrev endpoint : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 0

noncomputable def starDiagram : WidePushoutShape ℕ ⥤ SSet.{0} :=
  WidePushoutShape.wideSpan vertexObj (fun _ => edgeObj)
    (fun _ => SSet.stdSimplex.map endpoint)

noncomputable def star : SSet.{0} := colimit starDiagram

noncomputable def vertex : SSet.toTop.obj vertexObj :=
  (SimplexCategory.toTopHomeo ⦋0⦌).symm (stdSimplex.vertex 0)

noncomputable def edgeCoord (x : SSet.toTop.obj edgeObj) : ℝ :=
  (SimplexCategory.toTopHomeo ⦋1⦌ x).1 1

lemma continuous_edgeCoord : Continuous edgeCoord :=
  (continuous_apply 1).comp
    (continuous_subtype_val.comp (SimplexCategory.toTopHomeo ⦋1⦌).continuous)

abbrev barycentricVertex : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0

lemma vertex_unique (x : SSet.toTop.obj vertexObj) : x = vertex := by
  apply (SimplexCategory.toTopHomeo ⦋0⦌).injective
  unfold vertex
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext i
  have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst i
  have h := stdSimplex.sum_eq_one (SimplexCategory.toTopHomeo ⦋0⦌ x)
  change (∑ i : Fin 1, (SimplexCategory.toTopHomeo ⦋0⦌ x).1 i) = 1 at h
  rw [Fin.sum_univ_one] at h
  simpa using h

lemma endpoint_vertex :
    (SSet.toTop.map (SSet.stdSimplex.map endpoint)).hom vertex =
      (SimplexCategory.toTopHomeo ⦋1⦌).symm barycentricVertex := by
  have hv := SimplexCategory.toTopHomeo_symm_naturality_apply endpoint
    (stdSimplex.vertex (0 : Fin 1))
  rw [stdSimplex.map_vertex] at hv
  exact hv.symm

lemma endpoint_coord (x : SSet.toTop.obj vertexObj) :
    edgeCoord ((SSet.toTop.map (SSet.stdSimplex.map endpoint)).hom x) = 0 := by
  rw [vertex_unique x, endpoint_vertex]
  unfold edgeCoord
  rw [Homeomorph.apply_symm_apply]
  change (Pi.single (0 : Fin 2) (1 : ℝ)) 1 = 0
  norm_num

lemma exists_nonzero_coord {U : Set (stdSimplex ℝ (Fin 2))}
    (hU : U ∈ 𝓝 barycentricVertex) :
    ∃ x ∈ U, x.1 1 ≠ 0 := by
  classical
  by_contra! h
  have hsub : U ⊆ {barycentricVertex} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    have hsum := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_two] at hsum
    change x.1 0 + x.1 1 = 1 at hsum
    rw [h x hx, add_zero] at hsum
    apply Subtype.ext
    funext i
    fin_cases i
    · simpa [barycentricVertex] using hsum
    · simpa [barycentricVertex] using h x hx
  have hnhds : ({barycentricVertex} : Set (stdSimplex ℝ (Fin 2))) ∈
      𝓝 barycentricVertex := mem_of_superset hU hsub
  have hopen : IsOpen ({barycentricVertex} : Set (stdSimplex ℝ (Fin 2))) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ rfl
    exact hnhds
  let _ : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hall := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩
    (Set.singleton_nonempty barycentricVertex)
  have hmem : (stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)) ∈
      ({barycentricVertex} : Set (stdSimplex ℝ (Fin 2))) := by rw [hall]; trivial
  have heq := congrArg (fun x : stdSimplex ℝ (Fin 2) => x.1 1)
    (Set.mem_singleton_iff.mp hmem)
  norm_num [barycentricVertex] at heq

noncomputable def starCocone : Cocone (starDiagram ⋙ SSet.toTop) :=
  SSet.toTop.mapCocone (colimit.cocone starDiagram)

noncomputable def starColimit : IsColimit starCocone :=
  isColimitOfPreserves SSet.toTop (colimit.isColimit starDiagram)

noncomputable def center : SSet.toTop.obj star := (starCocone.ι.app none).hom vertex

noncomputable def branch (n : ℕ) : SSet.toTop.obj edgeObj ⟶ SSet.toTop.obj star :=
  starCocone.ι.app (some n)

lemma branch_endpoint (n : ℕ) :
    (branch n).hom ((SimplexCategory.toTopHomeo ⦋1⦌).symm barycentricVertex) = center := by
  rw [← endpoint_vertex]
  have h := starCocone.w (WidePushoutShape.Hom.init n)
  exact ConcreteCategory.congr_hom h vertex

noncomputable def scaledCocone (a : ℕ → ℝ) : Cocone (starDiagram ⋙ SSet.toTop) :=
  WidePushoutShape.mkCocone
    (TopCat.ofHom ⟨fun _ => 0, continuous_const⟩ : _ ⟶ TopCat.of ℝ)
    (fun n => TopCat.ofHom ⟨fun x => a n * edgeCoord x,
      continuous_const.mul continuous_edgeCoord⟩)
    (by
      intro n
      apply TopCat.hom_ext
      ext x
      change a n * edgeCoord ((SSet.toTop.map (SSet.stdSimplex.map endpoint)).hom x) = 0
      calc
        _ = a n * 0 := congrArg (fun r : ℝ => a n * r) (endpoint_coord x)
        _ = 0 := mul_zero _)

lemma not_weakly_locally_compact : ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj star) := by
  classical
  intro h
  let _ := h
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds center
  have hbranch (n : ℕ) : ∃ x : SSet.toTop.obj edgeObj,
      (branch n).hom x ∈ K ∧ edgeCoord x ≠ 0 := by
    let e := (SimplexCategory.toTopHomeo ⦋1⦌).symm
    have hc : Continuous (fun x => (branch n).hom (e x)) :=
      (branch n).hom.continuous.comp e.continuous
    have hpre : (fun x => (branch n).hom (e x)) ⁻¹' K ∈ 𝓝 barycentricVertex :=
      hc.continuousAt.preimage_mem_nhds (by rwa [branch_endpoint])
    obtain ⟨x, hx, hzero⟩ := exists_nonzero_coord hpre
    refine ⟨e x, hx, ?_⟩
    simpa [e, edgeCoord] using hzero
  choose p hp hne using hbranch
  let a (n : ℕ) : ℝ := (n : ℝ) / edgeCoord (p n)
  let f : SSet.toTop.obj star ⟶ TopCat.of ℝ := starColimit.desc (scaledCocone a)
  have hf (n : ℕ) : f.hom ((branch n).hom (p n)) = (n : ℝ) := by
    have he := ConcreteCategory.congr_hom (starColimit.fac (scaledCocone a) (some n)) (p n)
    change f.hom ((branch n).hom (p n)) = a n * edgeCoord (p n) at he
    exact he.trans (div_mul_cancel₀ _ (hne n))
  obtain ⟨b, hb⟩ := hK.bddAbove_image f.hom.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact (not_lt_of_ge (hb ⟨_, hp n, hf n⟩)) hn

end MO261908

theorem OMA.solution : type_of% @OMA.S_mo_261908.main := by
  refine ⟨MO261908.star, ?_, MO261908.not_weakly_locally_compact⟩
  intro h
  let _ := h
  exact MO261908.not_weakly_locally_compact inferInstance
