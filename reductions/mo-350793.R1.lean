import OMAStatements.S_mo_350793
import Mathlib

namespace OMA.R_mo_350793_R1

open scoped Manifold
open Set Metric Filter
open scoped Topology

-- Credit: @bigdegenenergy

/-- The normalized Schwarz rigidity needed in a round holomorphic coordinate disk. -/
def H1 : Prop :=
  ∀ g k : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 1) → DifferentiableOn ℂ k (ball 0 1) →
    MapsTo g (ball 0 1) (ball 0 1) → MapsTo k (ball 0 1) (ball 0 1) →
    g 0 = 0 → k 0 = 0 → (∀ z ∈ ball (0 : ℂ) 1, k (g z) = z) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn g (fun z => z * c) (ball 0 1)

/-- Outside the normalized round-coordinate case, the two boundary cluster sets
have at most one point in each fiber. The atlas is supplied as a family of inverse
coordinate charts, and holomorphy is tested in those coordinates at the boundary.
In the application below we use the coordinate charts of the given manifold.
A countable separating family lets us work on a small copy of the surface. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (G : Set X) (_hG : IsOpen G) (_hJordan : Nonempty (Circle ≃ₜ ↥(frontier G)))
    (f : OpenPartialHomeomorph ℂ X) (_hs : f.source = ball 0 1) (_ht : f.target = G)
    (A : Set (OpenPartialHomeomorph ℂ X)),
    (∀ x : X, ∃ e ∈ A, x ∈ e.target ∧
      DifferentiableOn ℂ (e.symm ∘ f) (f.source ∩ f ⁻¹' e.target)) →
    (¬ ∃ e : OpenPartialHomeomorph ℂ X,
      closedBall 0 1 ⊆ e.source ∧ e '' ball 0 1 = G ∧ e 0 = f 0 ∧
      (∀ a ∈ A,
        DifferentiableOn ℂ (a.symm ∘ e) (e.source ∩ e ⁻¹' a.target) ∧
        DifferentiableOn ℂ (e.symm ∘ a) (a.source ∩ a ⁻¹' e.target))) →
    let R := closure ((fun z : ℂ => (z, f z)) '' ball 0 1)
    (∀ z ∈ sphere (0 : ℂ) 1, ∀ x y : X, (z, x) ∈ R → (z, y) ∈ R → x = y) ∧
    (∀ x ∈ frontier G, ∀ z w : ℂ, (z, x) ∈ R → (w, x) ∈ R → z = w)

theorem normalized_disk_rotation : H1 := by
  intro g k hg hk mg mk g0 k0 inv
  have hn : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖z‖ := by
    intro z hz
    have hg' := Complex.norm_le_norm_of_mapsTo_ball hg
      (fun x hx => ball_subset_closedBall (mg hx)) g0 (mem_ball_zero_iff.mp hz)
    have hk' := Complex.norm_le_norm_of_mapsTo_ball hk
      (fun x hx => ball_subset_closedBall (mk hx)) k0 (mem_ball_zero_iff.mp (mg hz))
    rw [inv z hz] at hk'
    exact le_antisymm hg' hk'
  have hb : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [g0]
    exact fun z hz => ball_subset_closedBall (mg hz)
  obtain ⟨c, hc, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg hm (by
    refine ⟨1 / 2, hb, ?_⟩
    have hnz : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rw [dslope_of_ne g hnz, slope_def_field, g0, sub_zero, sub_zero, norm_div, hn _ hb,
      div_self (norm_ne_zero_iff.mpr hnz), div_self one_ne_zero])
  refine ⟨c, by simpa using hc, ?_⟩
  simpa [g0, smul_eq_mul] using he

private theorem round_extension (hrig : H1) {X : Type*} [TopologicalSpace X] [T2Space X]
    {G : Set X} (f e : OpenPartialHomeomorph ℂ X)
    (hs : f.source = ball 0 1) (ht : f.target = G)
    (he : closedBall 0 1 ⊆ e.source) (hem : e '' ball 0 1 = G) (he0 : e 0 = f 0)
    (hgd : DifferentiableOn ℂ (e.symm ∘ f) (ball 0 1))
    (hkd : DifferentiableOn ℂ (f.symm ∘ e) (ball 0 1)) :
    ∃ F : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closure G),
      ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
        (F ⟨z, ball_subset_closedBall hz⟩ : X) = f z := by
  have hes : ball 0 1 ⊆ e.source := ball_subset_closedBall.trans he
  have hfs : MapsTo f (ball 0 1) e.target := by
    intro z hz
    have h : f z ∈ f.target := f.map_source (hs ▸ hz)
    rw [ht, ← hem] at h
    obtain ⟨w, hw, hwz⟩ := h
    rw [← hwz]
    exact e.map_source (hes hw)
  have het : MapsTo e (ball 0 1) f.target := by
    intro z hz
    rw [ht, ← hem]
    exact mem_image_of_mem e hz
  have hg : MapsTo (e.symm ∘ f) (ball 0 1) (ball 0 1) := by
    intro z hz
    have h : f z ∈ f.target := f.map_source (hs ▸ hz)
    rw [ht, ← hem] at h
    obtain ⟨w, hw, hwz⟩ := h
    simpa only [Function.comp_apply, ← hwz, e.left_inv (hes hw)] using hw
  have hk : MapsTo (f.symm ∘ e) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [← hs]
    exact f.map_target (het hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg0 : (e.symm ∘ f) 0 = 0 := by
    simpa only [Function.comp_apply, ← he0] using e.left_inv (hes h0)
  have hk0 : (f.symm ∘ e) 0 = 0 := by
    simpa only [Function.comp_apply, he0] using f.left_inv (hs ▸ h0)
  obtain ⟨c, hc, hrot⟩ := hrig _ _ hgd hkd hg hk hg0 hk0 (by
    intro z hz
    simp only [Function.comp_apply, e.right_inv (hfs hz), f.left_inv (hs ▸ hz)])
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hce : e '' closedBall 0 1 = closure G := by
    rw [← hcl, ← hem]
    exact image_closure_of_isCompact (hcl ▸ isCompact_closedBall _ _)
      (e.continuousOn.mono (hcl ▸ he))
  have hcn : c ≠ 0 := by
    intro h
    simp [h] at hc
  let r : ℂ ≃ₜ ℂ :=
    { toEquiv := Equiv.mulRight₀ c hcn
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  have hr : r '' closedBall 0 1 = closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_closedBall_zero_iff, show r w = w * c from rfl, norm_mul, hc, mul_one]
        using hw
    · intro hz
      refine ⟨r.symm z, ?_, r.apply_symm_apply z⟩
      simpa only [mem_closedBall_zero_iff, show r.symm z = z * c⁻¹ from rfl,
        norm_mul, norm_inv, hc, inv_one, mul_one] using hz
  let R := (r.toOpenPartialHomeomorphOfImageEq univ isOpen_univ univ (by simp)).homeomorphOfImageSubsetSource
    (s := closedBall 0 1) (by simp) hr
  refine ⟨R.trans (e.homeomorphOfImageSubsetSource he hce), ?_⟩
  intro z hz
  change e (z * c) = f z
  have hrz : e.symm (f z) = z * c := hrot hz
  exact (congrArg e hrz).symm.trans (e.right_inv (hfs hz))

private theorem eq_at_graph_limit {P A B : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] [T2Space B] {S : Set P} {U : Set A} {u : P → A} {v : P → B}
    {g : A → B} {p : P} (hp : p ∈ closure S) (hu : Continuous u) (hv : Continuous v)
    (hU : MapsTo u S U) (hg : ContinuousOn g U) (h : EqOn (g ∘ u) v S)
    (hpu : u p ∈ U) : g (u p) = v p := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hgu := (hg (u p) hpu).comp hu.continuousWithinAt hU
  have he : (g ∘ u) =ᶠ[𝓝[S] p] v := mem_of_superset self_mem_nhdsWithin h
  exact tendsto_nhds_unique hgu ((tendsto_congr' he).mpr (hv.continuousWithinAt))

private theorem extension_of_graph_uniqueness {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {G : Set X} (hG : IsOpen G) (f : OpenPartialHomeomorph ℂ X)
    (hs : f.source = ball 0 1) (ht : f.target = G)
    (h : let R := closure ((fun z : ℂ => (z, f z)) '' ball 0 1)
      (∀ z ∈ sphere (0 : ℂ) 1, ∀ x y : X, (z, x) ∈ R → (z, y) ∈ R → x = y) ∧
      (∀ x ∈ frontier G, ∀ z w : ℂ, (z, x) ∈ R → (w, x) ∈ R → z = w)) :
    ∃ F : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closure G),
      ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
        (F ⟨z, ball_subset_closedBall hz⟩ : X) = f z := by
  classical
  let S := (fun z : ℂ => (z, f z)) '' ball 0 1
  let R := closure S
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hfst : Prod.fst '' S = ball (0 : ℂ) 1 := by
    rw [image_image]
    exact image_id _
  have hsnd : Prod.snd '' S = G := by
    rw [image_image]
    change f '' ball 0 1 = G
    rw [← hs, f.image_source_eq_target, ht]
  have hc : IsCompact R := by
    apply ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_univ (X := X))).of_isClosed_subset
      isClosed_closure
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_univ)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨ball_subset_closedBall hz, mem_univ _⟩
  have hfst' : Prod.fst '' R = closedBall (0 : ℂ) 1 := by
    rw [image_closure_of_isCompact hc continuous_fst.continuousOn, hfst, hcl]
  have hsnd' : Prod.snd '' R = closure G := by
    rw [image_closure_of_isCompact hc continuous_snd.continuousOn, hsnd]
  let p : R → ↥(closedBall (0 : ℂ) 1) := fun r => ⟨r.1.1, hfst' ▸ mem_image_of_mem _ r.2⟩
  let q : R → ↥(closure G) := fun r => ⟨r.1.2, hsnd' ▸ mem_image_of_mem _ r.2⟩
  have hp : Function.Bijective p := by
    constructor
    · rintro ⟨⟨z, x⟩, hx⟩ ⟨⟨w, y⟩, hy⟩ e
      have ezw : z = w := congrArg Subtype.val e
      subst w
      apply Subtype.ext
      change (z, x) = (z, y)
      apply congrArg (Prod.mk z)
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · have aux : ∀ t : X, (z, t) ∈ R → f z = t := by
          intro t hzt
          apply eq_at_graph_limit hzt continuous_fst continuous_snd (U := f.source)
            (g := f) ?_ f.continuousOn ?_ (hs ▸ hz)
          · rintro _ ⟨w, hw, rfl⟩
            exact hs ▸ hw
          · rintro _ ⟨w, hw, rfl⟩
            rfl
        exact (aux x hx).symm.trans (aux y hy)
      · have hz' : z ∈ closedBall (0 : ℂ) 1 := hfst' ▸ mem_image_of_mem Prod.fst hx
        have hb : z ∈ frontier (ball (0 : ℂ) 1) := by
          rw [frontier, isOpen_ball.interior_eq, hcl]
          exact ⟨hz', hz⟩
        rw [frontier_ball 0 one_ne_zero] at hb
        exact h.1 z hb x y hx hy
    · intro z
      obtain ⟨r, hr, he⟩ : z.1 ∈ Prod.fst '' R := hfst'.symm ▸ z.2
      exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  have hq : Function.Bijective q := by
    constructor
    · rintro ⟨⟨z, x⟩, hx⟩ ⟨⟨w, y⟩, hy⟩ e
      have exy : x = y := congrArg Subtype.val e
      subst y
      apply Subtype.ext
      change (z, x) = (w, x)
      apply congrArg (fun a => (a, x))
      by_cases hxG : x ∈ G
      · have aux : ∀ t : ℂ, (t, x) ∈ R → f.symm x = t := by
          intro t htx
          apply eq_at_graph_limit htx continuous_snd continuous_fst (U := f.target)
            (g := f.symm) ?_ f.continuousOn_symm ?_ (ht ▸ hxG)
          · rintro _ ⟨w, hw, rfl⟩
            exact f.map_source (hs ▸ hw)
          · rintro _ ⟨w, hw, rfl⟩
            exact f.left_inv (hs ▸ hw)
        exact (aux z hx).symm.trans (aux w hy)
      · have hx' : x ∈ closure G := hsnd' ▸ mem_image_of_mem Prod.snd hx
        have hb : x ∈ frontier G := by
          rw [frontier, hG.interior_eq]
          exact ⟨hx', hxG⟩
        exact h.2 x hb z w hx hy
    · intro x
      obtain ⟨r, hr, he⟩ : x.1 ∈ Prod.snd '' R := hsnd'.symm ▸ x.2
      exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  letI : CompactSpace R := isCompact_iff_compactSpace.mp hc
  let P := (show Continuous (Equiv.ofBijective p hp) from
    (continuous_fst.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
  let Q := (show Continuous (Equiv.ofBijective q hq) from
    (continuous_snd.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
  refine ⟨P.symm.trans Q, ?_⟩
  intro z hz
  let r : R := ⟨(z, f z), subset_closure (mem_image_of_mem _ hz)⟩
  have hpr : P r = ⟨z, ball_subset_closedBall hz⟩ := Subtype.ext rfl
  change (Q (P.symm ⟨z, ball_subset_closedBall hz⟩) : X) = f z
  rw [← hpr, P.symm_apply_apply]
  rfl

private theorem mdifferentiable_of_transitions {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (e : OpenPartialHomeomorph ℂ X)
    (h : ∀ x : X, let c := chartAt ℂ x;
      DifferentiableOn ℂ (c ∘ e) (e.source ∩ e ⁻¹' c.source) ∧
      DifferentiableOn ℂ (e.symm ∘ c.symm) (c.target ∩ c.symm ⁻¹' e.target)) :
    e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := by
  constructor
  · intro z hz
    let c := chartAt ℂ (e z)
    have hc : e z ∈ c.source := mem_chart_source ℂ (e z)
    have ho : IsOpen (e.source ∩ e ⁻¹' c.source) :=
      e.isOpen_inter_preimage c.open_source
    have hd := mdifferentiableAt_iff_differentiableAt.mpr
      ((h (e z)).1.differentiableAt (ho.mem_nhds ⟨hz, hc⟩))
    have hcomp := (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (e z))
      (c.map_source hc)).comp z hd
    refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [ho.mem_nhds ⟨hz, hc⟩] with w hw
    exact (c.left_inv hw.2).symm
  · intro x hx
    let c := chartAt ℂ x
    have hc : x ∈ c.source := mem_chart_source ℂ x
    have ho : IsOpen (c.target ∩ c.symm ⁻¹' e.target) :=
      c.symm.isOpen_inter_preimage e.open_target
    have hd := mdifferentiableAt_iff_differentiableAt.mpr
      ((h x).2.differentiableAt (ho.mem_nhds
        ⟨c.map_source hc, by change c.symm (c x) ∈ e.target; rwa [c.left_inv hc]⟩))
    have hcomp := hd.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hc)
    refine (hcomp.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [c.open_source.mem_nhds hc] with w hw
    change e.symm w = e.symm (c.symm (c w))
    rw [c.left_inv hw]

theorem main : H1 → H2 → type_of% @OMA.S_mo_350793.main := by
  classical
  intro h₁ h₂ X _ _ _ _ _ _ _ G hG _hsc hJordan f hs ht hf hi
  by_cases hr : ∃ e : OpenPartialHomeomorph ℂ X,
    closedBall 0 1 ⊆ e.source ∧ e '' ball 0 1 = G ∧ e 0 = f 0 ∧
    e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
  · obtain ⟨e, he, hem, he0, heh, hei⟩ := hr
    have hes : ball 0 1 ⊆ e.source := ball_subset_closedBall.trans he
    have hf' : MapsTo f (ball 0 1) e.target := by
      intro z hz
      have hz' : f z ∈ G := ht ▸ f.map_source (hs ▸ hz)
      rw [← hem] at hz'
      obtain ⟨w, hw, hew⟩ := hz'
      rw [← hew]
      exact e.map_source (hes hw)
    have he' : MapsTo e (ball 0 1) f.target := by
      intro z hz
      rw [ht, ← hem]
      exact mem_image_of_mem e hz
    exact round_extension h₁ f e hs ht he hem he0
      (mdifferentiableOn_iff_differentiableOn.mp (hei.comp (hs ▸ hf) hf'))
      (mdifferentiableOn_iff_differentiableOn.mp (hi.comp (heh.mono hes) he'))
  -- Reindex the underlying type, keeping exactly its original topology.
  obtain ⟨B, _, hB⟩ := exists_seq_separating X (p := IsOpen) isOpen_empty (univ : Set X)
  let j (x : X) : ℕ → Prop := fun n => x ∈ B n
  have hj : Function.Injective j := fun x y hxy =>
    hB x (mem_univ _) y (mem_univ _) (fun n => Iff.of_eq (congrFun hxy n))
  let Y := range j
  let d : X ≃ Y := Equiv.ofInjective j hj
  letI : TopologicalSpace Y := TopologicalSpace.induced d.symm ‹TopologicalSpace X›
  let v : Y ≃ₜ X := d.symm.toHomeomorphOfIsInducing ⟨rfl⟩
  letI : T2Space Y := v.symm.t2Space
  letI : CompactSpace Y := v.symm.compactSpace
  let G' := v ⁻¹' G
  let f' := f.transHomeomorph v.symm
  have hs' : f'.source = ball 0 1 := hs
  have ht' : f'.target = G' := by
    rw [show f' = f.trans v.symm.toOpenPartialHomeomorph from
      OpenPartialHomeomorph.transHomeomorph_eq_trans _ _, OpenPartialHomeomorph.trans_target]
    simp [G', ht]
  have hj' : Nonempty (Circle ≃ₜ ↥(frontier G')) := by
    obtain ⟨J⟩ := hJordan
    exact ⟨J.trans (v.sets (v.preimage_frontier G).symm).symm⟩
  let C (x : X) := (chartAt ℂ x).symm.transHomeomorph v.symm
  let A := range C
  have hlocal : ∀ x : Y, ∃ a ∈ A, x ∈ a.target ∧
      DifferentiableOn ℂ (a.symm ∘ f') (f'.source ∩ f' ⁻¹' a.target) := by
    intro x
    let c := chartAt ℂ (v x)
    let c' := C (v x)
    refine ⟨c', mem_range_self (v x), mem_chart_source ℂ (v x), ?_⟩
    have hm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c ∘ f) (f.source ∩ f ⁻¹' c.source) :=
      (mdifferentiableOn_atlas (chart_mem_atlas ℂ (v x))).comp (hf.mono inter_subset_left)
        inter_subset_right
    have heq : (c'.symm ∘ f') = c ∘ f := by
      funext z
      change c (v (v.symm (f z))) = c (f z)
      rw [v.apply_symm_apply]
    have hsets : f'.source ∩ f' ⁻¹' c'.target = f.source ∩ f ⁻¹' c.source := by
      ext z
      change (z ∈ f.source ∧ v (v.symm (f z)) ∈ c.source) ↔ _
      rw [v.apply_symm_apply]
      rfl
    rw [heq, hsets]
    exact mdifferentiableOn_iff_differentiableOn.mp hm
  have hr' : ¬ ∃ e : OpenPartialHomeomorph ℂ Y,
      closedBall 0 1 ⊆ e.source ∧ e '' ball 0 1 = G' ∧ e 0 = f' 0 ∧
      (∀ a ∈ A,
        DifferentiableOn ℂ (a.symm ∘ e) (e.source ∩ e ⁻¹' a.target) ∧
        DifferentiableOn ℂ (e.symm ∘ a) (a.source ∩ a ⁻¹' e.target)) := by
    rintro ⟨e, he, hem, he0, hcomp⟩
    apply hr
    let E := e.transHomeomorph v
    refine ⟨E, he, ?_, (congrArg v he0).trans (v.apply_symm_apply (f 0)), ?_⟩
    · calc
        E '' ball 0 1 = v '' (e '' ball 0 1) := by simp only [image_image]; rfl
        _ = G := by rw [hem, v.image_preimage]
    · apply mdifferentiable_of_transitions
      intro x
      let c := chartAt ℂ x
      obtain ⟨h₁', h₂'⟩ := hcomp (C x) (mem_range_self x)
      refine ⟨h₁', ?_⟩
      have hset : c.target ∩ c.symm ⁻¹' E.target = (C x).source ∩ (C x) ⁻¹' e.target := by
        ext z
        change (z ∈ c.target ∧ v.symm (c.symm z) ∈ e.target) ↔ _
        rfl
      rw [hset]
      exact h₂'
  obtain ⟨F, hF⟩ := extension_of_graph_uniqueness (G := G') (hG.preimage v.continuous)
    f' hs' ht' (h₂ Y G' (hG.preimage v.continuous) hj' f' hs' ht' A hlocal hr')
  let V : ↥(closure G') ≃ₜ ↥(closure G) := v.sets (v.preimage_closure G).symm
  refine ⟨F.trans V, fun z hz => ?_⟩
  change v (F ⟨z, ball_subset_closedBall hz⟩ : Y) = f z
  rw [hF z hz]
  exact v.apply_symm_apply (f z)

end OMA.R_mo_350793_R1
