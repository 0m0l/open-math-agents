import OMAStatements.S_mo_90966
import Mathlib

namespace OMA.S_mo_90966

open Set Metric Topology Function
open scoped ContDiff Manifold InnerProductSpace

private noncomputable def radius (z : ℝ) : ℝ := 1 - z ^ 2

private noncomputable def scaleDisk (p : ℂ × ℝ) : ℂ × ℝ :=
  (radius p.2 • (1 + p.1), p.2)

private noncomputable def unscale (p : ℂ × ℝ) : ℂ :=
  (radius p.2)⁻¹ • p.1 - 1

private def slab : Set (ℂ × ℝ) := Prod.snd ⁻¹' Ioo (-1) 1

private lemma isOpen_slab : IsOpen slab := isOpen_Ioo.preimage continuous_snd

private lemma radius_pos {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < radius z := by
  have h := mul_pos (sub_pos.mpr hz.2) (by linarith [hz.1] : 0 < 1 + z)
  unfold radius
  linarith

private lemma contDiff_radius : ContDiff ℝ ω radius := by
  unfold radius
  fun_prop

private lemma contDiff_scaleDisk : ContDiff ℝ ω scaleDisk := by
  unfold scaleDisk
  exact ((contDiff_radius.comp contDiff_snd).smul
    (contDiff_const.add contDiff_fst)).prodMk contDiff_snd

private lemma contDiffAt_unscale {p : ℂ × ℝ} (hp : p ∈ slab) :
    ContDiffAt ℝ ω unscale p := by
  unfold unscale
  exact ((((contDiff_radius.comp contDiff_snd).contDiffAt).inv
    (radius_pos hp).ne').smul contDiff_fst.contDiffAt).sub contDiffAt_const

private lemma unscale_scaleDisk {p : ℂ × ℝ} (hp : p ∈ slab) :
    unscale (scaleDisk p) = p.1 := by
  simp [unscale, scaleDisk, (radius_pos hp).ne']

private lemma scaleDisk_unscale {p : ℂ × ℝ} (hp : p ∈ slab) :
    scaleDisk (unscale p, p.2) = p := by
  ext
  · simp [scaleDisk, unscale, (radius_pos hp).ne']
  · rfl

private noncomputable def slabHomeomorph : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) where
  toFun := scaleDisk
  invFun p := (unscale p, p.2)
  source := slab
  target := slab
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' _ hp := Prod.ext (unscale_scaleDisk hp) rfl
  right_inv' _ hp := scaleDisk_unscale hp
  open_source := isOpen_slab
  open_target := isOpen_slab
  continuousOn_toFun := contDiff_scaleDisk.continuous.continuousOn
  continuousOn_invFun :=
    ContinuousOn.prodMk (fun _ hp => (contDiffAt_unscale hp).continuousAt.continuousWithinAt)
      continuous_snd.continuousOn

private lemma surface_eq_scaleDisk (p : Circle × heights) :
    surface p = scaleDisk (p.1, p.2) := rfl

private lemma mem_surface_iff {p : ℂ × ℝ} :
    p ∈ range surface ↔ p ∈ slab ∧ ‖unscale p‖ = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq : ((q.1 : ℂ), (q.2 : ℝ)) ∈ slab := q.2.2
    exact ⟨hq, by rw [surface_eq_scaleDisk, unscale_scaleDisk hq, Circle.norm_coe]⟩
  · rintro ⟨hp, hnorm⟩
    exact ⟨(⟨unscale p, mem_sphere_zero_iff_norm.mpr hnorm⟩, ⟨p.2, hp⟩),
      scaleDisk_unscale hp⟩

private lemma surface_embedding : IsEmbedding surface := by
  let lift : Circle × heights → slab := fun p => ⟨(p.1, p.2), p.2.2⟩
  have hl : IsEmbedding lift := by
    apply (IsEmbedding.of_comp_iff (f := lift) IsEmbedding.subtypeVal).mp
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact slabHomeomorph.isEmbedding_restrict.comp hl

private lemma surface_connected : IsConnected (range surface) := by
  have hcircle : IsConnected (sphere (0 : ℂ) 1) := by
    refine isConnected_sphere ?_ _ zero_le_one
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hheights : IsConnected (Ioo (-1 : ℝ) 1) := isConnected_Ioo (by norm_num)
  have hrange : range surface = scaleDisk '' (sphere (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨z, hz⟩), rfl⟩
  rw [hrange]
  exact (hcircle.prod hheights).image _ contDiff_scaleDisk.continuous.continuousOn

private def openCylinder : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioo (-1) 1
private def closedCylinder : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc (-1) 1

private noncomputable def domain : Set (ℂ × ℝ) := scaleDisk '' openCylinder

private lemma domain_open : IsOpen domain :=
  slabHomeomorph.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) fun _ h => h.2

private lemma domain_connected : IsConnected domain :=
  ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩ |>.prod
    (isConnected_Ioo (show (-1 : ℝ) < 1 by norm_num))).image _
      contDiff_scaleDisk.continuous.continuousOn

private lemma closedCylinder_compact : IsCompact closedCylinder :=
  (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc

private lemma closure_domain : closure domain = scaleDisk '' closedCylinder := by
  have hclosure : closure openCylinder = closedCylinder := by
    rw [openCylinder, closedCylinder, closure_prod_eq, closure_ball _ one_ne_zero,
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  rw [domain, ← closure_image_closure contDiff_scaleDisk.continuous, hclosure,
    (closedCylinder_compact.image contDiff_scaleDisk.continuous).isClosed.closure_eq]

private lemma domain_bounded : Bornology.IsBounded domain := by
  have hb : Bornology.IsBounded (closure domain) := by
    rw [closure_domain]
    exact (closedCylinder_compact.image contDiff_scaleDisk.continuous).isBounded
  exact hb.subset subset_closure

private lemma mem_domain_iff {p : ℂ × ℝ} :
    p ∈ domain ↔ p ∈ slab ∧ ‖unscale p‖ < 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q ∈ slab := hq.2
    exact ⟨hq', by simpa [unscale_scaleDisk hq', mem_ball_zero_iff] using hq.1⟩
  · rintro ⟨hp, hnorm⟩
    exact ⟨(unscale p, p.2), ⟨mem_ball_zero_iff.mpr hnorm, hp⟩, scaleDisk_unscale hp⟩

private lemma surface_disjoint_poles :
    Disjoint (range surface) ({(0, -1), (0, 1)} : Set (ℂ × ℝ)) := by
  rw [Set.disjoint_left]
  intro p hp hpol
  have hs := (mem_surface_iff.mp hp).1
  rcases (show p = (0, -1) ∨ p = (0, 1) by simpa using hpol) with rfl | rfl
  · exact lt_irrefl _ hs.1
  · exact lt_irrefl _ hs.2

private lemma domain_frontier :
    frontier domain = range surface ∪ ({(0, -1), (0, 1)} : Set (ℂ × ℝ)) := by
  rw [frontier, domain_open.interior_eq, closure_domain]
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
    by_cases hz : q ∈ slab
    · left
      have hle : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.1
      have hge : 1 ≤ ‖q.1‖ := by
        apply le_of_not_gt
        intro hlt
        exact hnot ⟨q, ⟨mem_ball_zero_iff.mpr hlt, hz⟩, rfl⟩
      exact mem_surface_iff.mpr ⟨hz, by rw [unscale_scaleDisk hz, le_antisymm hle hge]⟩
    · right
      rcases q with ⟨u, z⟩
      have hclosed : z ∈ Icc (-1 : ℝ) 1 := hq.2
      have hends : z = -1 ∨ z = 1 := by
        by_contra! h
        exact hz ⟨lt_of_le_of_ne hclosed.1 h.1.symm, lt_of_le_of_ne hclosed.2 h.2⟩
      rcases hends with rfl | rfl <;> norm_num [scaleDisk, radius]
  · rintro (hs | hp)
    · obtain ⟨q, rfl⟩ := hs
      refine ⟨⟨(q.1, q.2), ⟨sphere_subset_closedBall q.1.2, Ioo_subset_Icc_self q.2.2⟩, rfl⟩, ?_⟩
      intro hd
      have hnorm := (mem_surface_iff.mp (mem_range_self q)).2
      exact (not_lt_of_ge hnorm.ge) (mem_domain_iff.mp hd).2
    · rcases (show p = (0, -1) ∨ p = (0, 1) by simpa using hp) with rfl | rfl
      · refine ⟨⟨(0, -1), ⟨by simp, by norm_num⟩, by norm_num [scaleDisk, radius]⟩, ?_⟩
        exact fun h => lt_irrefl _ (mem_domain_iff.mp h).1.1
      · refine ⟨⟨(0, 1), ⟨by simp, by norm_num⟩, by norm_num [scaleDisk, radius]⟩, ?_⟩
        exact fun h => lt_irrefl _ (mem_domain_iff.mp h).1.2

private lemma surface_segment :
    segment ℝ ((0, -(1 / 2)) : ℂ × ℝ) ((0, 1 / 2) : ℂ × ℝ) ⊆ range surface := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  let z : ℝ := a * (-(1 / 2)) + b * (1 / 2)
  have hz : z ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> dsimp [z] <;> linarith
  refine ⟨(-1, ⟨z, hz⟩), ?_⟩
  ext <;> simp [surface, z, smul_eq_mul]

-- Use Mathlib's circle stereographic coordinate and add a radial coordinate.
private abbrev CircleCoordinate := EuclideanSpace ℝ (Fin 1)
private abbrev SurfaceCoordinates := CircleCoordinate × ℝ
private abbrev AmbientCoordinates := SurfaceCoordinates × ℝ

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

private noncomputable def angularLinear (v : Circle) :
    (ℝ ∙ (v : ℂ))ᗮ ≃ₗᵢ[ℝ] CircleCoordinate :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1 (ne_zero_of_mem_unit_sphere v)).repr

private noncomputable def angularCoordinate (v : Circle) (u : ℂ) : CircleCoordinate :=
  angularLinear v (stereoToFun (v : ℂ) u)

private lemma angularCoordinate_apply (v u : Circle) :
    angularCoordinate v (u : ℂ) = stereographic' 1 v u := rfl

private lemma mem_angular_source (v u : Circle) :
    u ∈ (stereographic' 1 v).source ↔ innerSL ℝ (v : ℂ) (u : ℂ) ≠ 1 := by
  have hs : (stereographic' 1 v).source = ({v} : Set Circle)ᶜ :=
    stereographic'_source (n := 1) (E := ℂ) v
  have huv : u = v ↔ ⟪(u : ℂ), (v : ℂ)⟫_ℝ = 1 := sphere_ext_iff u v
  have hi : ⟪(u : ℂ), (v : ℂ)⟫_ℝ = innerSL ℝ (v : ℂ) (u : ℂ) :=
    (real_inner_comm _ _).trans (innerSL_apply_apply ℝ _ _).symm
  constructor
  · intro h hn
    have h' : u ∈ ({v} : Set Circle)ᶜ := hs ▸ h
    exact h' (mem_singleton_iff.mpr (huv.mpr (hi.trans hn)))
  · intro hn
    have h' : u ∈ ({v} : Set Circle)ᶜ := fun hu =>
      hn (hi.symm.trans (huv.mp (mem_singleton_iff.mp hu)))
    exact hs.symm ▸ h'

private lemma mem_angular_target (v : Circle) (x : CircleCoordinate) :
    x ∈ (stereographic' 1 v).target := by
  have ht : (stereographic' 1 v).target = (univ : Set CircleCoordinate) :=
    stereographic'_target (n := 1) (E := ℂ) v
  exact ht.symm ▸ mem_univ x

private lemma contDiffOn_angularCoordinate (v : Circle) :
    ContDiffOn ℝ ω (angularCoordinate v) {u | innerSL ℝ (v : ℂ) u ≠ 1} :=
  (angularLinear v).toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun

private lemma contDiff_angularInverse (v : Circle) :
    ContDiff ℝ ω (fun u : CircleCoordinate => ((stereographic' 1 v).symm u : ℂ)) := by
  change ContDiff ℝ ω (stereoInvFunAux (v : ℂ) ∘
    (ℝ ∙ (v : ℂ))ᗮ.subtypeL ∘ (angularLinear v).symm)
  exact contDiff_stereoInvFunAux.comp
    ((ℝ ∙ (v : ℂ))ᗮ.subtypeL.contDiff.comp
      (angularLinear v).symm.toContinuousLinearEquiv.contDiff)

private noncomputable def unitPart (w : ℂ) : ℂ := ‖w‖⁻¹ • w

private lemma norm_unitPart {w : ℂ} (hw : w ≠ 0) : ‖unitPart w‖ = 1 := by
  rw [unitPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

private lemma norm_smul_circle (u : Circle) {r : ℝ} (hr : 0 < r) : ‖r • (u : ℂ)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]

private lemma unitPart_smul_circle (u : Circle) {r : ℝ} (hr : 0 < r) :
    unitPart (r • (u : ℂ)) = (u : ℂ) := by
  rw [unitPart, norm_smul_circle u hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private lemma norm_smul_unitPart {w : ℂ} (hw : w ≠ 0) : ‖w‖ • unitPart w = w := by
  rw [unitPart, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

private lemma contDiffAt_unitPart {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ω unitPart w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

private def radialSource (v : Circle) : Set (ℂ × ℝ) :=
  {p | p ∈ slab ∧ unscale p ≠ 0 ∧ innerSL ℝ (v : ℂ) (unitPart (unscale p)) ≠ 1}

private def radialTarget : Set AmbientCoordinates :=
  {p | p.1.2 ∈ Ioo (-1) 1 ∧ -1 < p.2}

private lemma isOpen_radialSource (v : Circle) : IsOpen (radialSource v) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨hslab, hnz, hpole⟩ := hp
  have hc := (contDiffAt_unscale hslab).continuousAt
  have hu := (contDiffAt_unitPart hnz).continuousAt.comp hc
  have hi := ((innerSL ℝ (v : ℂ)).continuous.continuousAt).comp hu
  filter_upwards [isOpen_slab.mem_nhds hslab, hc.eventually_ne hnz, hi.eventually_ne hpole]
    with q hq hqn hqi
  exact ⟨hq, hqn, hqi⟩

private lemma isOpen_radialTarget : IsOpen radialTarget :=
  (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)).inter
    (isOpen_lt continuous_const continuous_snd)

private noncomputable def radialForward (v : Circle) (p : ℂ × ℝ) : AmbientCoordinates :=
  ((angularCoordinate v (unitPart (unscale p)), p.2), ‖unscale p‖ - 1)

private noncomputable def radialInverse (v : Circle) (p : AmbientCoordinates) : ℂ × ℝ :=
  scaleDisk ((1 + p.2) • ((stereographic' 1 v).symm p.1.1 : ℂ), p.1.2)

private lemma contDiffOn_radialForward (v : Circle) :
    ContDiffOn ℝ ω (radialForward v) (radialSource v) := by
  have h := fun p (hp : p ∈ radialSource v) => contDiffAt_unscale hp.1
  have hu : ContDiffOn ℝ ω (unitPart ∘ unscale) (radialSource v) := fun p hp =>
    ((contDiffAt_unitPart hp.2.1).comp p (h p hp)).contDiffWithinAt
  have hs := (contDiffOn_angularCoordinate v).comp hu (fun _ hp => hp.2.2)
  have hn : ContDiffOn ℝ ω (fun p => ‖unscale p‖) (radialSource v) := fun p hp =>
    ((contDiffAt_norm ℝ hp.2.1).comp p (h p hp)).contDiffWithinAt
  exact (hs.prodMk contDiff_snd.contDiffOn).prodMk (hn.sub contDiff_const.contDiffOn)

private lemma contDiff_radialInverse (v : Circle) : ContDiff ℝ ω (radialInverse v) := by
  exact contDiff_scaleDisk.comp (((contDiff_const.add contDiff_snd).smul
    ((contDiff_angularInverse v).comp (contDiff_fst.comp contDiff_fst))).prodMk
      (contDiff_snd.comp contDiff_fst))

private lemma unscale_radialInverse (v : Circle) {p : AmbientCoordinates} (hp : p ∈ radialTarget) :
    unscale (radialInverse v p) = (1 + p.2) • ((stereographic' 1 v).symm p.1.1 : ℂ) :=
  unscale_scaleDisk hp.1

private noncomputable def radialChart (v : Circle) : OpenPartialHomeomorph (ℂ × ℝ) AmbientCoordinates
    where
  toFun := radialForward v
  invFun := radialInverse v
  source := radialSource v
  target := radialTarget
  map_source' p hp := ⟨hp.1, by
    change -1 < ‖unscale p‖ - 1
    linarith [norm_pos_iff.mpr hp.2.1]⟩
  map_target' p hp := by
    let u : Circle := (stereographic' 1 v).symm p.1.1
    have hr : 0 < 1 + p.2 := by linarith [hp.2]
    refine ⟨hp.1, ?_, ?_⟩
    · rw [unscale_radialInverse v hp, ← norm_ne_zero_iff, norm_smul_circle u hr]
      exact hr.ne'
    · rw [unscale_radialInverse v hp, unitPart_smul_circle u hr]
      exact (mem_angular_source v u).mp ((stereographic' 1 v).map_target (mem_angular_target v p.1.1))
  left_inv' p hp := by
    let u : Circle := ⟨unitPart (unscale p), mem_sphere_zero_iff_norm.mpr (norm_unitPart hp.2.1)⟩
    have hu : u ∈ (stereographic' 1 v).source := (mem_angular_source v u).mpr hp.2.2
    change scaleDisk ((1 + (‖unscale p‖ - 1)) •
      ((stereographic' 1 v).symm (angularCoordinate v (u : ℂ)) : ℂ), p.2) = p
    rw [angularCoordinate_apply, (stereographic' 1 v).left_inv hu,
      show 1 + (‖unscale p‖ - 1) = ‖unscale p‖ by ring]
    change scaleDisk (‖unscale p‖ • unitPart (unscale p), p.2) = p
    rw [norm_smul_unitPart hp.2.1, scaleDisk_unscale hp.1]
  right_inv' p hp := by
    let u : Circle := (stereographic' 1 v).symm p.1.1
    have hr : 0 < 1 + p.2 := by linarith [hp.2]
    change ((angularCoordinate v (unitPart (unscale (radialInverse v p))), p.1.2),
      ‖unscale (radialInverse v p)‖ - 1) = p
    have hu : stereographic' 1 v u = p.1.1 :=
      (stereographic' 1 v).right_inv (mem_angular_target v p.1.1)
    rw [unscale_radialInverse v hp, unitPart_smul_circle u hr, norm_smul_circle u hr,
      angularCoordinate_apply, hu, add_sub_cancel_left]
  open_source := isOpen_radialSource v
  open_target := isOpen_radialTarget
  continuousOn_toFun := (contDiffOn_radialForward v).continuousOn
  continuousOn_invFun := (contDiff_radialInverse v).continuous.continuousOn

private noncomputable def coordinatesEquiv : AmbientCoordinates ≃L[ℝ] (ℂ × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    norm_num [AmbientCoordinates, SurfaceCoordinates, CircleCoordinate, Module.finrank_prod,
      finrank_euclideanSpace_fin, Complex.finrank_real_complex])

private noncomputable def ambientChart (v : Circle) : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
  (radialChart v).transHomeomorph coordinatesEquiv.toHomeomorph

private lemma ambientChart_mem_atlas (v : Circle) :
    ambientChart v ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℝ) ω (ℂ × ℝ) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    exact coordinatesEquiv.contDiff.comp_contDiffOn (contDiffOn_radialForward v)
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_radialInverse v).comp_contDiffOn coordinatesEquiv.symm.contDiff.contDiffOn

private lemma unscale_surface (q : Circle × heights) : unscale (surface q) = (q.1 : ℂ) := by
  rw [surface_eq_scaleDisk]
  exact unscale_scaleDisk (p := ((q.1 : ℂ), (q.2 : ℝ))) q.2.2

private lemma surface_mem_ambientChart (p q : Circle × heights)
    (hq : q ∈ (chartAt (ModelProd CircleCoordinate ℝ) p).source) :
    surface q ∈ (ambientChart (-p.1)).source := by
  have hu : q.1 ∈ (stereographic' 1 (-p.1)).source := hq.1
  change surface q ∈ radialSource (-p.1)
  refine ⟨q.2.2, ?_, ?_⟩
  · rw [unscale_surface]
    exact ne_zero_of_mem_unit_sphere q.1
  · rw [unscale_surface]
    simpa [unitPart, Circle.norm_coe] using (mem_angular_source (-p.1) q.1).mp hu

private lemma radialForward_surface (p q : Circle × heights) :
    radialForward (-p.1) (surface q) = (chartAt (ModelProd CircleCoordinate ℝ) p q, 0) := by
  change ((angularCoordinate (-p.1) (unitPart (unscale (surface q))), (q.2 : ℝ)),
    ‖unscale (surface q)‖ - 1) = ((stereographic' 1 (-p.1) q.1, (q.2 : ℝ)), 0)
  simp [unscale_surface, Circle.norm_coe, unitPart, angularCoordinate_apply]

private lemma surface_immersion :
    Manifold.IsImmersion ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ω surface := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ℝ)
  intro p
  let e := chartAt (ModelProd CircleCoordinate ℝ) p
  have hp : p ∈ e.source := mem_chart_source (ModelProd CircleCoordinate ℝ) p
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    (I := (𝓡 1).prod 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) coordinatesEquiv e
    (ambientChart (-p.1)) hp (surface_mem_ambientChart p p hp)
    (IsManifold.chart_mem_maximalAtlas p) (ambientChart_mem_atlas (-p.1))
    (fun q hq => surface_mem_ambientChart p q hq) ?_
  intro y hy
  let extChart := e.extend ((𝓡 1).prod 𝓘(ℝ, ℝ))
  have he : e (extChart.symm y) = y := extChart.right_inv hy
  change coordinatesEquiv (radialForward (-p.1) (surface (extChart.symm y))) =
    coordinatesEquiv (y, 0)
  rw [radialForward_surface, he]

end OMA.S_mo_90966

open OMA.S_mo_90966

theorem OMA.solution : type_of% @OMA.S_mo_90966.main := by
  refine ⟨domain, domain_open, domain_connected, domain_bounded,
    ⟨surface_immersion, surface_embedding⟩, surface_connected,
    surface_disjoint_poles, domain_frontier, ?_, surface_segment⟩
  intro h
  have hz := congrArg Prod.snd h
  norm_num at hz
