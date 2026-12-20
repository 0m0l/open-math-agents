import OMAReductions.R_mo_403581_R1_H1_R1
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.Adjoint
/- Credit: @bigdegenenergy. -/
open Set Function Topology Filter
open scoped Manifold ContDiff
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable section
private def gram {m n : ℕ} (A : E m →L[ℝ] E n) : E m →L[ℝ] E m := A.adjoint ∘L A
private def back {m n : ℕ} (A : E m →L[ℝ] E n) := Ring.inverse (gram A)
private theorem unitG {m n : ℕ} (A : E m →L[ℝ] E n) (hA : Injective A) : IsUnit (gram A) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hh := (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
  exact ⟨hh, LinearMap.surjective_of_injective (f := (gram A).toLinearMap) hh⟩
private theorem back_left {m n : ℕ} {A : E m →L[ℝ] E n} (h : Injective A) (v : E m) :
    back A (gram A v) = v := by
  exact congrArg (fun l : E m →L[ℝ] E m => l v) (Ring.inverse_mul_cancel (gram A) (unitG A h))
private theorem adj_proj {m n : ℕ} (A : E m →L[ℝ] E n) (v : E n) :
    A.adjoint (A.range.starProjection v) = A.adjoint v := by
  have h := A.range.sub_starProjection_mem_orthogonal v
  change v - A.range.starProjection v ∈ A.toLinearMap.rangeᗮ at h
  rw [LinearMap.orthogonal_range] at h
  have hz := LinearMap.mem_ker.mp h
  have hzero : A.adjoint (v - A.range.starProjection v) = 0 := by
    simpa only [ContinuousLinearMap.adjoint_toLinearMap] using! hz
  exact (sub_eq_zero.mp (by simpa only [map_sub] using hzero)).symm
private theorem proj_formula {m n : ℕ} {A : E m →L[ℝ] E n} (h : Injective A) :
    A.range.starProjection = A ∘L (back A ∘L A.adjoint) := by
  ext v : 1
  obtain ⟨w, hw⟩ := A.range.starProjection_apply_mem v
  have h1 : gram A w = A.adjoint v := by
    change A.adjoint (A w) = _
    rw [show A w = A.range.starProjection v from hw, adj_proj]
  change A.range.starProjection v = A (back A (A.adjoint v))
  rw [← h1, back_left h]
  exact hw.symm
private theorem adj_smooth {m n : ℕ} :
    ContDiff ℝ 1 (fun A : E m →L[ℝ] E n => A.adjoint) :=
  (ContinuousLinearMap.adjoint : (E m →L[ℝ] E n) ≃ₗᵢ[ℝ] (E n →L[ℝ] E m)).toContinuousLinearEquiv.contDiff
private theorem back_cont {m n : ℕ} {A : E m →L[ℝ] E n} (h : Injective A) :
    ContinuousAt back A := by
  obtain ⟨u, hu⟩ := unitG A h
  have hG : Continuous (gram : (E m →L[ℝ] E n) → _) :=
    (adj_smooth.clm_comp contDiff_id).continuous
  have hI : ContinuousAt Ring.inverse (gram A) := by
    change (u : E m →L[ℝ] E m) = gram A at hu
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact hI.comp hG.continuousAt
set_option maxHeartbeats 1600000 in
private theorem chart_inverse_function {m n : ℕ} {s : Set (E m)} (hs : IsOpen s)
    {g : E m → E n} (hg : ContDiffOn ℝ 2 g s) {a : E m} (ha : a ∈ s)
    (hi : Injective (fderiv ℝ g a)) :
    ∃ e : OpenPartialHomeomorph (E m × E m) (E m × E m),
      (a,a) ∈ e.source ∧ ∀ p, e p = (p.1, (fderiv ℝ g p.1).adjoint (g p.2 - g p.1)) := by
  let A := fderiv ℝ g a
  let B : E m ≃L[ℝ] E m := (LinearEquiv.ofBijective (gram A).toLinearMap
        (ContinuousLinearMap.isUnit_iff_bijective.mp (unitG A hi))).toContinuousLinearEquiv
  let L : (E m × E m) ≃L[ℝ] (E m × E m) :=
    { toLinearEquiv :=
        { toFun := fun p => (p.1, B (p.2 - p.1))
          invFun := fun p => (p.1, B.symm p.2 + p.1)
          left_inv := by intro p; simp
          right_inv := by intro p; simp
          map_add' := by intro p q; simp [sub_add_sub_comm]
          map_smul' := by intro r p; simp [smul_sub] }
      continuous_toFun := continuous_fst.prodMk (B.continuous.comp (continuous_snd.sub continuous_fst))
      continuous_invFun := continuous_fst.prodMk ((B.symm.continuous.comp continuous_snd).add continuous_fst) }
  have hD : ContDiffAt ℝ 1 (fun t => fderiv ℝ g t) a := by
    have hW := (hg.fderivWithin hs.uniqueDiffOn (m := 1) (by norm_num)).contDiffAt (hs.mem_nhds ha)
    exact hW.congr_of_eventuallyEq (Filter.Eventually.mono (hs.mem_nhds ha) fun t ht =>
      (fderivWithin_of_isOpen hs ht).symm)
  have hG : ContDiffAt ℝ 1 g a := (hg.contDiffAt (hs.mem_nhds ha)).of_le (by norm_num)
  have h1 := (adj_smooth.contDiffAt.comp a hD).comp (a,a) contDiffAt_fst
  have h2 := (hG.comp (a,a) contDiffAt_snd).sub (hG.comp (a,a) contDiffAt_fst)
  let φ : E m × E m → E m × E m := fun p => (p.1, (fderiv ℝ g p.1).adjoint (g p.2 - g p.1))
  have hφ : ContDiffAt ℝ 1 φ (a,a) := contDiffAt_fst.prodMk (h1.clm_apply h2)
  have hdg : HasFDerivAt g A a := (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (E m) (E m)) (a,a) := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (E m) (E m)) (a,a) := hasFDerivAt_snd
  have hd2 := (hdg.comp (a,a) hsnd).sub (hdg.comp (a,a) hfst)
  have hdφ : HasFDerivAt φ (L : _ →L[ℝ] _) (a,a) := by
    refine (hfst.prodMk ((h1.differentiableAt (by norm_num)).hasFDerivAt.clm_apply hd2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change _ = (p.1, A.adjoint (A (p.2 - p.1)))
    simp [A, map_sub]
  exact ⟨hφ.toOpenPartialHomeomorph φ hdφ (by norm_num),
    hφ.mem_toOpenPartialHomeomorph_source hdφ (by norm_num), fun _ => rfl⟩

private theorem restrict_near_diag {X Y : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] (f : X × X → Y) (p : Y → X)
    (hp : ∀ q, p (f q) = q.1) (hf : Continuous f)
    (hl : ∀ x, ∃ e : OpenPartialHomeomorph (X × X) Y,
      (x,x) ∈ e.source ∧ EqOn f e e.source) :
    ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧ IsOpenEmbedding (U.domRestrict f) := by
  classical
  choose e he heq using hl
  have localSquare (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ×ˢ V ⊆ (e x).source := by
    obtain ⟨A, B, hA, hxA, hB, hxB, hAB⟩ := mem_nhds_prod_iff'.1 ((e x).open_source.mem_nhds (he x))
    exact ⟨A ∩ B, hA.inter hB, ⟨hxA,hxB⟩, prod_mono inter_subset_left inter_subset_right |>.trans hAB⟩
  choose V hVo hV hVV using localSquare
  have localShrink (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ V x := by
    obtain ⟨W, hWo, hx, hWV⟩ := normal_exists_closure_subset (isClosed_singleton (x := x)) (hVo x)
      (singleton_subset_iff.mpr (hV x))
    exact ⟨W, hWo, hx (mem_singleton x), hWV⟩
  choose W hWo hW hWV using localShrink
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hWo (fun x _ => mem_iUnion.2 ⟨x,hW x⟩)
  let U : Set (X × X) := ⋂ i ∈ T, (Prod.fst ⁻¹' (closure (W i))ᶜ) ∪ (V i ×ˢ V i)
  have hU : IsOpen U := isOpen_biInter_finset fun i _ =>
    (isClosed_closure.isOpen_compl.preimage continuous_fst).union ((hVo i).prod (hVo i))
  have hUd (x : X) : (x,x) ∈ U := by
    simp only [U, mem_iInter, mem_union, mem_preimage, mem_compl_iff, mem_prod]
    exact fun i _ => or_iff_not_imp_left.mpr fun h => ⟨hWV i (not_not.mp h),hWV i (not_not.mp h)⟩
  have cover (q : X × X) (hq : q ∈ U) : ∃ i, q.1 ∈ W i ∧ q ∈ (e i).source := by
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hT (mem_univ q.1))
    refine ⟨i,hqi,hVV i ?_⟩
    exact ((mem_iInter₂.1 hq i hi).resolve_left fun h => h (subset_closure hqi))
  refine ⟨U,hU,hUd,IsOpenEmbedding.of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val) ?_ ?_⟩
  · intro q r h
    have hqr : q.val.1 = r.val.1 := (hp q.val).symm.trans ((congrArg p h).trans (hp r.val))
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hT (mem_univ q.val.1))
    have inside (z : U) (hz : z.val.1 ∈ W i) : z.val ∈ (e i).source :=
      hVV i ((mem_iInter₂.1 z.property i hi).resolve_left fun h => h (subset_closure hz))
    have hq := inside q hqi
    have hr := inside r (hqr ▸ hqi)
    exact Subtype.ext ((e i).injOn hq hr ((heq i hq).symm.trans (h.trans (heq i hr))))
  · intro S hS
    let R := Subtype.val '' S
    have hR : IsOpen R := hU.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hImage : U.domRestrict f '' S = ⋃ i, e i '' (R ∩ (e i).source) := by
      ext y
      constructor
      · rintro ⟨q,hq,rfl⟩
        obtain ⟨i,_,hi⟩ := cover q.val q.property
        exact mem_iUnion.2 ⟨i, q.val, ⟨⟨q,hq,rfl⟩,hi⟩, (heq i hi).symm⟩
      · intro hy
        obtain ⟨i,q,⟨⟨z,hz,rfl⟩,hq⟩,rfl⟩ := mem_iUnion.1 hy
        exact ⟨z,hz,heq i hq⟩
    rw [hImage]
    exact isOpen_iUnion fun i => (e i).isOpen_image_of_subset_source (hR.inter (e i).open_source) inter_subset_right

set_option maxHeartbeats 1600000 in
private theorem local_frames {X : Type} [TopologicalSpace X] {m n : ℕ}
    [ChartedSpace (Fin m → ℝ) X] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ X]
    {e : X → E n} (he : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E n) ∞ e)
    (heinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E n) e x)) (x : X) :
    ∃ c : OpenPartialHomeomorph X (E m), x ∈ c.source ∧
      ContDiffOn ℝ 2 (e ∘ c.symm) c.target ∧ ∀ t ∈ c.target,
        Injective (fderiv ℝ (e ∘ c.symm) t) ∧
        (fderiv ℝ (e ∘ c.symm) t).range =
          (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E n) e (c.symm t)).range := by
  let I := 𝓘(ℝ, Fin m → ℝ)
  let J := 𝓘(ℝ, E m)
  let K := 𝓘(ℝ, E n)
  let c₀ := chartAt (Fin m → ℝ) x
  let l : E m ≃L[ℝ] (Fin m → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let c := c₀.trans l.symm.toHomeomorph.toOpenPartialHomeomorph
  have hct {t : E m} (ht : t ∈ c.target) : l t ∈ c₀.target := ht.2
  have hcs : x ∈ c.source := ⟨mem_chart_source _ _, trivial⟩
  have hl : ContMDiff J I ∞ l := l.contDiff.contMDiff
  have hc : ContMDiffOn I I ∞ c₀.symm c₀.target := contMDiffOn_chart_symm
  have hg : ContMDiffOn J K ∞ (e ∘ c.symm) c.target :=
    he.comp_contMDiffOn (hc.comp hl.contMDiffOn (fun _ ht => hct ht))
  refine ⟨c, hcs, hg.contDiffOn.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)), fun t ht => ?_⟩
  have hmc : c₀.symm.MDifferentiable I I := (mdifferentiable_chart (I := I) x).symm
  have hd : MDifferentiableAt J I l t := (hl.mdifferentiable (by simp)) t
  have hd' : MDifferentiableAt I I c₀.symm (l t) := hmc.mdifferentiableAt (hct ht)
  have he' : MDifferentiableAt I K e (c.symm t) := he.mdifferentiableAt (by simp)
  have hder : fderiv ℝ (e ∘ c.symm) t =
      (mfderiv I K e (c.symm t)) ∘L ((mfderiv I I c₀.symm (l t)) ∘L (l : E m →L[ℝ] (Fin m → ℝ))) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp t he' (hd'.comp t hd)]
    rw [show (⇑c.symm) = c₀.symm ∘ l from rfl, mfderiv_comp t hd' hd, l.mfderiv_eq]
    rfl
  have hb := hmc.mfderiv_bijective (hct ht)
  rw [hder]
  refine ⟨(heinj _).comp (hb.1.comp l.injective), ?_⟩
  ext v
  change (∃ z, mfderiv I K e (c.symm t) (mfderiv I I c₀.symm (l t) (l z)) = v) ↔
    ∃ z, mfderiv I K e (c.symm t) z = v
  exact ⟨fun ⟨z,hz⟩ => ⟨_,hz⟩, fun ⟨z,hz⟩ => by
    obtain ⟨w,hw⟩ := (hb.2.comp l.surjective) z
    exact ⟨w, by rw [← hz, ← hw]; rfl⟩⟩

private theorem fderiv_contOn {m n : ℕ} {s : Set (E m)} (hs : IsOpen s)
    {g : E m → E n} (hg : ContDiffOn ℝ 2 g s) : ContinuousOn (fderiv ℝ g) s := by
  refine ((hg.fderivWithin hs.uniqueDiffOn (m := 1) (by norm_num)).continuousOn).congr ?_
  exact fun t ht => (fderivWithin_of_isOpen hs ht).symm

set_option maxHeartbeats 2200000 in
private theorem projected_germ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {m n : ℕ} (e : X → E n) (he : Continuous e) (P : X → E n →L[ℝ] E n)
    (hP : ∀ x v, P x (P x v) = P x v)
    (hc : ∀ x, ∃ c : OpenPartialHomeomorph X (E m), x ∈ c.source ∧
      ContDiffOn ℝ 2 (e ∘ c.symm) c.target ∧ ∀ t ∈ c.target,
        Injective (fderiv ℝ (e ∘ c.symm) t) ∧
          P (c.symm t) = (fderiv ℝ (e ∘ c.symm) t).range.starProjection) :
    Continuous P ∧ ∃ (U : Set (X × X)), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      IsOpenEmbedding (U.domRestrict (fun q : X × X =>
        (⟨(q.1, P q.1 (e q.2 - e q.1)), hP _ _⟩ : {p : X × E n // P p.1 p.2 = p.2}))) := by
  classical
  choose c hcs hg hframe using hc
  let A (x : X) := fderiv ℝ (e ∘ (c x).symm)
  have hAc x : ContinuousOn (A x) (c x).target := fderiv_contOn (c x).open_target (hg x)
  have hBc x : ContinuousOn (fun t => back (A x t)) (c x).target := fun t ht =>
    (back_cont ((hframe x t ht).1)).comp_continuousWithinAt (hAc x t ht)
  have hAdj x : ContinuousOn (fun t => (A x t).adjoint) (c x).target :=
    adj_smooth.continuous.comp_continuousOn (hAc x)
  have hPc : Continuous P := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hh := ((hAc x).clm_comp ((hBc x).clm_comp (hAdj x))).comp
      (c x).continuousOn (fun _ hy => (c x).map_source hy)
    refine (hh.continuousAt ((c x).open_source.mem_nhds (hcs x))).congr ?_
    filter_upwards [(c x).open_source.mem_nhds (hcs x)] with y hy
    have ht := (c x).map_source hy
    change A x (c x y) ∘L (back (A x (c x y)) ∘L (A x (c x y)).adjoint) = P y
    have heq : P ((c x).symm (c x y)) = (A x (c x y)).range.starProjection := (hframe x _ ht).2
    rw [← proj_formula (hframe x _ ht).1, ← heq, (c x).left_inv hy]
  let G := {p : X × E n // P p.1 p.2 = p.2}
  let F : X × X → G := fun q => ⟨(q.1, P q.1 (e q.2 - e q.1)), hP _ _⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk ((hPc.comp continuous_fst).clm_apply ((he.comp continuous_snd).sub (he.comp continuous_fst)))
  refine ⟨hPc, restrict_near_diag F (fun q => q.val.1) (fun _ => rfl) hF fun x => ?_⟩
  let C := c x
  let D := A x
  let s : Set G := {p | p.val.1 ∈ C.source}
  let t : Set (E m × E m) := C.target ×ˢ univ
  have hs : IsOpen s := C.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  have ht : IsOpen t := C.open_target.prod isOpen_univ
  let u : G → E m × E m := fun p => (C p.val.1, (D (C p.val.1)).adjoint p.val.2)
  let v : E m × E m → G := fun p => ⟨(C.symm p.1, P (C.symm p.1) (D p.1 (back (D p.1) p.2))), hP _ _⟩
  have hpr (y : X) (hy : y ∈ C.source) : P y = (D (C y)).range.starProjection := by
    have h : P (C.symm (C y)) = (D (C y)).range.starProjection := (hframe x _ (C.map_source hy)).2
    rwa [C.left_inv hy] at h
  have vu : LeftInvOn v u s := by
    intro p hp
    apply Subtype.ext
    change (C.symm (C p.val.1), P (C.symm (C p.val.1)) (D (C p.val.1) (back (D (C p.val.1)) ((D (C p.val.1)).adjoint p.val.2)))) = p.val
    rw [C.left_inv hp]
    have hh : P p.val.1 = D (C p.val.1) ∘L (back (D (C p.val.1)) ∘L (D (C p.val.1)).adjoint) :=
      (hpr _ hp).trans (proj_formula (hframe x _ (C.map_source hp)).1)
    have heq := congrArg (fun l : E n →L[ℝ] E n => l p.val.2) hh
    change P p.val.1 p.val.2 = D (C p.val.1) (back (D (C p.val.1)) ((D (C p.val.1)).adjoint p.val.2)) at heq
    rw [← heq, hP, p.property]
  have uv : RightInvOn v u t := by
    intro p hp
    change (C (C.symm p.1), (D (C (C.symm p.1))).adjoint (P (C.symm p.1) (D p.1 (back (D p.1) p.2)))) = p
    have hh : P (C.symm p.1) = (D p.1).range.starProjection := (hframe x _ hp.1).2
    rw [C.right_inv hp.1, hh, adj_proj]
    have hback : gram (D p.1) (back (D p.1) p.2) = p.2 :=
      congrArg (fun l : E m →L[ℝ] E m => l p.2) (Ring.mul_inverse_cancel (gram (D p.1)) (unitG _ (hframe x _ hp.1).1))
    exact Prod.ext rfl hback
  have hu : ContinuousOn u s := by
    have h1 : ContinuousOn (fun p : G => C p.val.1) s := C.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ hp => hp)
    exact h1.prodMk (((hAdj x).comp h1 (fun _ hp => C.map_source hp)).clm_apply
      (continuous_snd.comp continuous_subtype_val).continuousOn)
  have hv : ContinuousOn v t := by
    have h1 : ContinuousOn (fun p : E m × E m => C.symm p.1) t :=
      C.continuousOn_symm.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    change Continuous (t.domRestrict (fun p => (v p).val))
    rw [← continuousOn_iff_continuous_domRestrict]
    exact h1.prodMk ((hPc.comp_continuousOn h1).clm_apply
      (((hAc x).comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      (((hBc x).comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply continuous_snd.continuousOn)))
  let R : OpenPartialHomeomorph G (E m × E m) :=
    { toFun := u, invFun := v, source := s, target := t
      map_source' := fun _ hp => ⟨C.map_source hp,trivial⟩
      map_target' := fun _ hp => C.map_target hp.1
      left_inv' := vu, right_inv' := uv
      open_source := hs, open_target := ht
      continuousOn_toFun := hu, continuousOn_invFun := hv }
  obtain ⟨b,hb,be⟩ := chart_inverse_function C.open_target (hg x) (C.map_source (hcs x))
    (hframe x _ (C.map_source (hcs x))).1
  refine ⟨((C.prod C).trans b).trans R.symm, ⟨⟨⟨hcs x,hcs x⟩,hb⟩,?_⟩,?_⟩
  · change b (C x,C x) ∈ t
    rw [be]
    exact ⟨C.map_source (hcs x),trivial⟩
  · intro q hq
    have hq1 : q.1 ∈ C.source := hq.1.1.1
    have hq2 : q.2 ∈ C.source := hq.1.1.2
    change F q = v (b (C q.1,C q.2))
    have eq : b (C q.1,C q.2) = u (F q) := by
      rw [be]
      change (C q.1, (D (C q.1)).adjoint (e (C.symm (C q.2)) - e (C.symm (C q.1)))) =
        (C q.1, (D (C q.1)).adjoint (P q.1 (e q.2 - e q.1)))
      rw [C.left_inv hq1,C.left_inv hq2,hpr _ hq1,adj_proj]
    rw [eq]
    exact (vu (show F q ∈ s from hq1)).symm

private def projection {n : ℕ} (S : Submodule ℝ (E n)) : E n →L[ℝ] E n := S.starProjection
private theorem projection_idem {n : ℕ} (S : Submodule ℝ (E n)) (v : E n) :
    projection S (projection S v) = projection S v :=
  Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_mo_403581_R1_H1_R1.H2 := by
  intro X _ _ _ h
  obtain ⟨m,atlas,sm⟩ := h
  let I := 𝓘(ℝ, Fin m → ℝ)
  obtain ⟨n,e,he,_,hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := X)
  let P : X → E n →L[ℝ] E n := fun x => projection (mfderiv I 𝓘(ℝ, E n) e x).range
  have hp (x : X) (v : E n) : P x (P x v) = P x v :=
    projection_idem (mfderiv I 𝓘(ℝ, E n) e x).range v
  obtain ⟨hc,U,hU,hd,hf⟩ := projected_germ (m := m) e he.continuous P hp (by
    intro x
    obtain ⟨c,hx,hg,ha⟩ := local_frames he hi x
    refine ⟨c,hx,hg,fun t ht => ⟨(ha t ht).1,?_⟩⟩
    exact congrArg projection (ha t ht).2.symm)
  let L : E n ≃L[ℝ] (Fin n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let Q : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun x =>
    L.toContinuousLinearMap ∘L (P x ∘L L.symm.toContinuousLinearMap)
  have qe (x : X) (v : Fin n → ℝ) : Q x v = L (P x (L.symm v)) := rfl
  refine ⟨n,Q,continuous_const.clm_comp (hc.clm_comp continuous_const),?_,U,hU,?_⟩
  · intro x v
    rw [qe,qe,L.symm_apply_apply,hp]
  let H : {p : X × E n // P p.1 p.2 = p.2} ≃ₜ {p : X × (Fin n → ℝ) // Q p.1 p.2 = p.2} :=
    { toFun := fun p => ⟨(p.val.1,L p.val.2),by change Q _ (L _) = _; rw [qe,L.symm_apply_apply,p.property]⟩
      invFun := fun p => ⟨(p.val.1,L.symm p.val.2),by
        apply L.injective
        rw [L.apply_symm_apply]
        exact p.property⟩
      left_inv := by intro p; apply Subtype.ext; simp
      right_inv := by intro p; apply Subtype.ext; simp
      continuous_toFun := by apply Continuous.subtype_mk; fun_prop
      continuous_invFun := by apply Continuous.subtype_mk; fun_prop }
  exact ⟨_,hd,H.isOpenEmbedding.comp hf,fun _ => rfl,fun x hx => by
    change L (P x (e x - e x)) = 0
    simp⟩
