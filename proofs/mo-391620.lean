import OMAStatements.S_mo_391620

open OMA.S_mo_391620

namespace OMA.P_mo_391620

private def shiftHomeomorph {n : ℕ} {U : Type} [TopologicalSpace U]
    (s : U → Angles n) (hs : Continuous s) : (U × Angles n) ≃ₜ (U × Angles n) where
  toFun z := (z.1, z.2 - s z.1)
  invFun z := (z.1, z.2 + s z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hs.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hs.comp continuous_fst))

private theorem globalAngles_iff_coboundary {n : ℕ} {B : Set (Actions n)}
    {M ι : Type} [TopologicalSpace M] {π : M → B} (hπ : Continuous π)
    (A : ActionAngleAtlas π ι) : HasGlobalAngles A ↔ HasCoboundary A := by
  classical
  constructor
  · rintro ⟨e, _, h⟩
    choose s hs using h
    exact ⟨s, fun i => (hs i).1, fun i j x hi hj =>
      ((hs i).2 x hi).symm.trans ((hs j).2 x hj)⟩
  · rintro ⟨s, hs, hoverlap⟩
    let V (i : ι) : Set M := π ⁻¹' A.patch i
    have hV (i : ι) : IsOpen (V i) := (A.isOpen_patch i).preimage hπ
    let chart (i : ι) : V i ≃ₜ (A.patch i × Angles n) :=
      (A.chart i).trans (shiftHomeomorph (s i) (hs i).1)
    let includePatch (i : ι) (z : A.patch i × Angles n) : B × Angles n := (z.1.val, z.2)
    have hchart (i : ι) (x : M) (hi : π x ∈ A.patch i) :
        includePatch i (chart i ⟨x, hi⟩) = (π x, (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩) := by
      change ((A.chart i ⟨x, hi⟩).1.val, (A.chart i ⟨x, hi⟩).2 - s i (A.chart i ⟨x, hi⟩).1) = _
      have hbase : (A.chart i ⟨x, hi⟩).1 = ⟨π x, hi⟩ := Subtype.ext (A.chart_base i ⟨x, hi⟩)
      exact Prod.ext (A.chart_base i ⟨x, hi⟩) (by rw [hbase])
    let index (x : M) : ι := (A.cover (π x)).choose
    have hindex (x : M) : π x ∈ A.patch (index x) := (A.cover (π x)).choose_spec
    let F (x : M) : B × Angles n :=
      (π x, (A.chart (index x) ⟨x, hindex x⟩).2 - s (index x) ⟨π x, hindex x⟩)
    have hlocal (i : ι) (x : M) (hi : π x ∈ A.patch i) :
        F x = includePatch i (chart i ⟨x, hi⟩) := by
      rw [hchart]
      exact Prod.ext rfl (hoverlap (index x) i x (hindex x) hi)
    have hcont : Continuous F := by
      apply continuous_of_cover_nhds (s := V)
      · intro x
        exact ⟨index x, (hV _).mem_nhds (hindex x)⟩
      · intro i
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (V i).domRestrict F = includePatch i ∘ chart i := funext fun x => hlocal i x x.property
        rw [heq]
        exact ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
          (chart i).continuous
    have hopen : IsOpenMap F := by
      intro S hS
      have himage : F '' S = ⋃ i, (includePatch i ∘ chart i) '' (Subtype.val ⁻¹' S) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact Set.mem_iUnion.mpr ⟨index x, ⟨⟨x, hindex x⟩, hx, (hlocal _ _ _).symm⟩⟩
        · intro hy
          obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
          exact ⟨z.val, hz, hlocal i z z.property⟩
      rw [himage]
      apply isOpen_iUnion
      intro i
      have hmap : IsOpenMap (includePatch i) :=
        (A.isOpen_patch i).isOpenMap_subtype_val.prodMap IsOpenMap.id
      exact (hmap.comp (chart i).isOpenMap) _ (hS.preimage continuous_subtype_val)
    have hbij : Function.Bijective F := by
      constructor
      · intro x y hxy
        have hbase : π x = π y := congrArg Prod.fst hxy
        obtain ⟨i, hi⟩ := A.cover (π x)
        have hj : π y ∈ A.patch i := hbase ▸ hi
        suffices hz : (⟨x, hi⟩ : V i) = ⟨y, hj⟩ from congrArg Subtype.val hz
        apply (chart i).injective
        have hinj : Function.Injective (includePatch i) :=
          Subtype.val_injective.prodMap Function.injective_id
        apply hinj
        rw [← hlocal i x hi, ← hlocal i y hj, hxy]
      · rintro ⟨b, t⟩
        obtain ⟨i, hi⟩ := A.cover b
        let z : A.patch i × Angles n := (⟨b, hi⟩, t)
        let x := (chart i).symm z
        refine ⟨x.val, ?_⟩
        rw [hlocal i x.val x.property, (chart i).apply_symm_apply]
    let e := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen hcont hopen
    refine ⟨e, fun _ => rfl, fun i => ⟨s i, hs i, ?_⟩⟩
    intro x hi
    exact congrArg Prod.snd ((hlocal i x hi).trans (hchart i x hi))

private theorem not_compact_action_domain {n : ℕ} (hn : 0 < n) {B : Set (Actions n)}
    (hopen : IsOpen B) (hne : B.Nonempty) (hc : CompactSpace B) : False := by
  have hcB : IsCompact B := isCompact_iff_compactSpace.mpr hc
  have heq : B = Set.univ := (isClopen_iff.mp ⟨hcB.isClosed, hopen⟩).resolve_left hne.ne_empty
  let j : Fin n := ⟨0, hn⟩
  have himage : (fun a : Actions n => a j) '' B = Set.univ := by
    rw [heq, Set.image_univ, (show Function.Surjective (fun a : Actions n => a j) from
      fun r => ⟨fun _ => r, rfl⟩).range_eq]
  have hreal := hcB.image (continuous_apply j)
  rw [himage] at hreal
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp hreal)

end OMA.P_mo_391620

theorem OMA.solution : type_of% @OMA.S_mo_391620.main := by
  constructor
  · intro n B M ι inst π _ hπ A
    exact OMA.P_mo_391620.globalAngles_iff_coboundary hπ A
  · intro n hn B hB hne hc
    exact OMA.P_mo_391620.not_compact_action_domain hn hB hne hc
