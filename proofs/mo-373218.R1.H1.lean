import OMAReductions.R_mo_373218_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_373218
open Set Filter TopologicalSpace
open scoped Topology ContDiff OnePoint

private noncomputable def affineCompactification {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (e : OpenPartialHomeomorph X (Coord 1))
    (p : X) (hs : e.source = {p}ᶜ) (ht : e.target = univ) : OnePoint (Coord 1) ≃ₜ X := by
  have hr : range e.symm = {p}ᶜ := by
    rw [← hs, ← e.symm_image_target_eq_source, ht, image_univ]
  exact OnePoint.equivOfIsEmbeddingOfRangeEq p e.symm
    (e.symm.isOpenEmbedding ht).isEmbedding hr

private lemma affineCompactification_coe {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (e : OpenPartialHomeomorph X (Coord 1))
    (p : X) (hs : e.source = {p}ᶜ) (ht : e.target = univ) (z : Coord 1) :
    affineCompactification e p hs ht (z : OnePoint (Coord 1)) = e.symm z := by
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe p e.symm
    (e.symm.isOpenEmbedding ht).isEmbedding
    (by rw [← hs, ← e.symm_image_target_eq_source, ht, image_univ]) z

private lemma matches_affine {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (e d : OpenPartialHomeomorph X (Coord 1))
    (p q : X) (he : e.source = {p}ᶜ) (hd : d.source = {q}ᶜ)
    (het : e.target = univ) (hdt : d.target = univ) {x : X} (hx : x ∈ e.source) :
    ((affineCompactification e p he het).symm.trans (affineCompactification d q hd hdt)) x =
      d.symm (e x) := by
  have h : (affineCompactification e p he het) (↑(e x) : OnePoint (Coord 1)) = x :=
    (affineCompactification_coe e p he het (e x)).trans (e.left_inv hx)
  change (affineCompactification d q hd hdt) ((affineCompactification e p he het).symm x) = _
  have hinv : (affineCompactification e p he het).symm x = (↑(e x) : OnePoint (Coord 1)) :=
    (affineCompactification e p he het).symm_apply_eq.mpr h.symm
  rw [hinv]
  exact affineCompactification_coe d q hd hdt (e x)

private lemma analytic_coord {g : Coord 1 → Coord 1} {c : Coord 1}
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ g z) (hc : ContinuousAt g c) :
    AnalyticAt ℂ g c := by
  let L : Coord 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)
  have hL : ContinuousAt L.symm (L c) := L.symm.continuous.continuousAt
  have hmap : Tendsto L.symm (𝓝[≠] (L c)) (𝓝[≠] c) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [L.symm_apply_apply] using hL.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := {L c}ᶜ)] with z hz
      exact fun h => hz (Set.mem_singleton_iff.mpr (L.symm.injective (h.trans (L.symm_apply_apply c).symm)))
  have hg : AnalyticAt ℂ (g ∘ L.symm) (L c) := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hmap.eventually hd] with z hz
      exact hz.comp z L.symm.toContinuousLinearMap.differentiableAt
    · apply ContinuousAt.comp _ hL
      simpa only [L.symm_apply_apply] using hc
  simpa only [Function.comp_def, L.symm_apply_apply] using
    (hg.comp (L.toContinuousLinearMap.analyticAt c) : AnalyticAt ℂ ((g ∘ L.symm) ∘ L) c)

private lemma smooth_affine {X : Type} [TopologicalSpace X] [T2Space X]
    (A B : Atlas 1 X) (hA : ComplexAtlas A) (hB : ComplexAtlas B)
    (i j p : X) (hi : (A i).source = {p}ᶜ) (hj : (B j).target = univ)
    (f : X ≃ₜ X) (hf : ∀ x ∈ (A i).source, f x = (B j).symm (A i x)) :
    SmoothMap A B f := by
  intro a b x hxa hxb
  let u := (A a).symm
  let g : Coord 1 → Coord 1 := fun z => B b (f (u z))
  let c := A a x
  have hu : u c = x := (A a).left_inv hxa
  have huc : ContinuousAt u c := (A a).continuousAt_symm ((A a).map_source hxa)
  have hfu : ContinuousAt (fun z => f (u z)) c := f.continuous.continuousAt.comp huc
  have hgb : ContinuousAt (B b) (f (u c)) := (B b).continuousAt (by rw [hu]; exact hxb)
  have hgc : ContinuousAt g c := hgb.comp (f := fun z => f (u z)) hfu
  have hmem : f (u c) ∈ (B b).source := by rwa [hu]
  have hn : ∀ᶠ z in 𝓝 c, z ∈ (A a).target ∧ f (u z) ∈ (B b).source :=
    ((A a).open_target.eventually_mem ((A a).map_source hxa)).and
      (hfu.eventually ((B b).open_source.eventually_mem hmem))
  have hd : ∀ z, z ∈ (A a).target → f (u z) ∈ (B b).source → u z ≠ p →
      DifferentiableAt ℂ g z := by
    intro z hz hz' hzp
    have hzi : u z ∈ (A i).source := by simpa [hi] using hzp
    have hft : f (u z) ∈ (B j).source := by
      rw [hf _ hzi]
      exact (B j).map_target (by simp [hj])
    have hright := (A a).right_inv hz
    have hleft := (B j).right_inv (show A i (u z) ∈ (B j).target by simp [hj])
    have h₁ := hA.2 a i (u z) ((A a).map_target hz) hzi
    change DifferentiableAt ℂ (fun w => A i (u w)) (A a (u z)) at h₁
    rw [hright] at h₁
    have h₂ := hB.2 j b (f (u z)) hft hz'
    rw [hf _ hzi, hleft] at h₂
    have heq : g =ᶠ[𝓝 z] (fun w => B b ((B j).symm (A i (u w)))) := by
      have hU : ∀ᶠ w in 𝓝 z, u w ∈ (A i).source :=
        ((A a).continuousAt_symm hz).eventually ((A i).open_source.eventually_mem hzi)
      filter_upwards [hU] with w hw
      exact congrArg (B b) (hf _ hw)
    have hcomp : DifferentiableAt ℂ (fun w => B b ((B j).symm (A i (u w)))) z :=
      h₂.fun_comp' z (f := fun w => A i (u w))
        (g := fun w => B b ((B j).symm w)) h₁
    exact hcomp.congr_of_eventuallyEq heq
  have hpunct : ∀ᶠ z in 𝓝[≠] c, u z ≠ p := by
    by_cases hxp : x = p
    · filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := {c}ᶜ)] with z hz hne
      intro h
      apply hne
      exact Set.mem_singleton_iff.mpr (((A a).right_inv hz.1).symm.trans (congrArg (A a) (h.trans hxp.symm)))
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact huc.eventually (isOpen_ne.eventually_mem (show u c ≠ p by rwa [hu]))
  have ha := analytic_coord (g := g)
    ((hn.filter_mono nhdsWithin_le_nhds).mp (hpunct.mono fun z hp hz => hd z hz.1 hz.2 hp)) hgc
  exact (ha.restrictScalars : AnalyticAt ℝ g c).contDiffAt

theorem OMA.solution : OMA.R_mo_373218_R1.H1 := by
  intro X _ _ _ _ A B hA hB ⟨i, p, hi, hit⟩ ⟨j, q, hj, hjt⟩
  let e := affineCompactification (A i) p hi hit
  let d := affineCompactification (B j) q hj hjt
  refine ⟨e.symm.trans d, ?_, ?_⟩
  · exact smooth_affine A B hA.1 hB.1 i j p hi hjt _
      (fun _ hx => matches_affine (A i) (B j) p q hi hj hit hjt hx)
  · exact smooth_affine B A hB.1 hA.1 j i q hj hit _
      (fun _ hx => matches_affine (B j) (A i) q p hj hi hjt hit hx)
