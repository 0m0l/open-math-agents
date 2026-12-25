import OMAStatements.S_mo_491797

open OMA.S_mo_491797
open Set Filter Topology
open scoped ContDiff

namespace OMA.P_mo_491797

abbrev C := AddCircle (1 : ℝ)
abbrev Cylinder := C × ℝ

abbrev q (a : ℝ) : C := a

noncomputable def angle (a : ℝ) : OpenPartialHomeomorph C ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

noncomputable def cylinderChart (a : ℝ) : OpenPartialHomeomorph Cylinder (Coord 1) :=
  ((angle a).transHomeomorph (Homeomorph.funUnique (Fin 1) ℝ).symm).prod
    (OpenPartialHomeomorph.refl ℝ)

lemma angle_source (a : ℝ) : (angle a).source = {q a}ᶜ := rfl

lemma angle_target (a : ℝ) : (angle a).target = Ioo a (a + 1) := rfl

lemma cylinderChart_source (a : ℝ) :
    (cylinderChart a).source = {q a}ᶜ ×ˢ (univ : Set ℝ) := rfl

lemma cylinderChart_apply (a : ℝ) (x : Cylinder) :
    cylinderChart a x = (fun _ => angle a x.1, x.2) := rfl

lemma cylinderChart_symm_apply (a : ℝ) (z : Coord 1) :
    (cylinderChart a).symm z = (q (z.1 default), z.2) := rfl

lemma quotient_injective_on_unit :
    InjOn q (Ico 0 1) := by
  intro x hx y hy h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    (a := 0) (by simpa using hx) (by simpa using hy)).mp h

lemma chart_covers (x : Cylinder) :
    ∃ a, x ∈ (cylinderChart a).source ∧
      (q (1 / 4), x.2) ∈ (cylinderChart a).source := by
  have h0 : (0 : ℝ) ∈ Ico 0 1 := by norm_num
  have h1 : (1 / 2 : ℝ) ∈ Ico 0 1 := by norm_num
  have h2 : (1 / 4 : ℝ) ∈ Ico 0 1 := by norm_num
  have h01 : q 0 ≠ q (1 / 2) :=
    fun h => by have := quotient_injective_on_unit h0 h1 h; norm_num at this
  have h20 : q (1 / 4) ≠ q 0 :=
    fun h => by have := quotient_injective_on_unit h2 h0 h; norm_num at this
  have h21 : q (1 / 4) ≠ q (1 / 2) :=
    fun h => by have := quotient_injective_on_unit h2 h1 h; norm_num at this
  by_cases hx : x.1 = q 0
  · exact ⟨1 / 2, ⟨hx.trans_ne h01, mem_univ _⟩, ⟨h21, mem_univ _⟩⟩
  · exact ⟨0, ⟨hx, mem_univ _⟩, ⟨h20, mem_univ _⟩⟩

lemma angle_eventually_translation (b : ℝ) {s : ℝ} (hs : q s ∈ (angle b).source) :
    (fun v : ℝ => angle b (q v)) =ᶠ[𝓝 s]
      (fun v => v + (angle b (q s) - s)) := by
  let d := angle b (q s) - s
  have hq : q (angle b (q s)) = q s := (angle b).left_inv hs
  have hd : q d = 0 := by
    change (↑(angle b (q s) - s) : C) = 0
    rw [AddCircle.coe_sub (1 : ℝ)]
    change q (angle b (q s)) - q s = 0
    rw [hq, sub_self]
  have hmem : s + d ∈ (angle b).target := by
    convert (angle b).map_source hs using 1
    dsimp [d]
    ring
  have hcont : Continuous (fun v : ℝ => v + d) := continuous_id.add continuous_const
  have hev := hcont.continuousAt ((angle b).open_target.mem_nhds hmem)
  filter_upwards [hev] with v hv
  change v + d ∈ (angle b).target at hv
  have hqv : q (v + d) = q v := by
    change (↑(v + d) : C) = q v
    rw [AddCircle.coe_add (1 : ℝ)]
    change q v + q d = q v
    rw [hd, add_zero]
  calc
    angle b (q v) = angle b (q (v + d)) := congrArg _ hqv.symm
    _ = v + d := (angle b).right_inv hv

lemma cylinderChart_smooth (a b : ℝ) :
    ContDiffOn ℝ ∞ ((cylinderChart a).symm.trans (cylinderChart b))
      ((cylinderChart a).symm.trans (cylinderChart b)).source := by
  intro z hz
  have hz' : (cylinderChart a).symm z ∈ (cylinderChart b).source := hz.2
  rw [cylinderChart_symm_apply] at hz'
  have hs : q (z.1 default) ∈ (angle b).source := hz'.1
  let d := angle b (q (z.1 default)) - z.1 default
  have hev : (fun w : Coord 1 => angle b (q (w.1 default))) =ᶠ[𝓝 z]
      (fun w => w.1 default + d) :=
    (angle_eventually_translation b hs).comp_tendsto
      (((continuous_apply default).comp continuous_fst).continuousAt)
  have he : ((cylinderChart a).symm.trans (cylinderChart b) : Coord 1 → Coord 1)
      =ᶠ[𝓝 z] (fun w => (fun _ => w.1 default + d, w.2)) := by
    filter_upwards [hev] with w hw
    change cylinderChart b ((cylinderChart a).symm w) = _
    rw [cylinderChart_symm_apply, cylinderChart_apply, hw]
  have hmodel : ContDiff ℝ ∞
      (fun w : Coord 1 => (fun _ : Fin 1 => w.1 default + d, w.2)) := by
    exact (contDiff_pi.mpr fun _ =>
      ((contDiff_apply ℝ ℝ default).comp contDiff_fst).add contDiff_const).prodMk contDiff_snd
  exact (hmodel.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

noncomputable def horizontal : OrientedFoliation 1 Cylinder where
  Index := ℝ
  chart := cylinderChart
  covers x := (chart_covers x).imp fun _ h => h.1
  box a := by
    let e := Homeomorph.funUnique (Fin 1) ℝ
    refine ⟨e ⁻¹' Ioo a (a + 1), univ, (convex_Ioo _ _).linear_preimage
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toLinearMap, rfl⟩
  smooth := cylinderChart_smooth
  transverse _ _ _ _ := ⟨univ, id, univ_mem, fun _ _ _ _ h => h, fun _ _ => rfl⟩

lemma mem_horizontal_leaf (x y : Cylinder) :
    y ∈ horizontal.leaf x ↔ y.2 = x.2 := by
  constructor
  · intro h
    change Relation.EqvGen horizontal.SamePlaque x y at h
    induction h with
    | rel x y h =>
      obtain ⟨a, _, _, ha⟩ := h
      exact ha.symm
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₂.trans h₁
  · intro h
    obtain ⟨a, hxa, hca⟩ := chart_covers x
    obtain ⟨b, hyb, hcb⟩ := chart_covers y
    refine Relation.EqvGen.trans _ _ _
      (.rel x (q (1 / 4), x.2) ⟨a, hxa, hca, rfl⟩)
      (.rel (q (1 / 4), x.2) y ⟨b, ?_, hyb, h.symm⟩)
    rwa [h] at hcb

lemma horizontal_compact (x : Cylinder) : horizontal.IsCompactLeaf x := by
  constructor
  · have he : horizontal.leaf x = range (fun u : C => (u, x.2)) := by
      ext y
      rw [mem_horizontal_leaf]
      exact ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩, fun ⟨u, hu⟩ => (congrArg Prod.snd hu).symm⟩
    rw [he]
    exact isCompact_range (continuous_id.prodMk continuous_const)
  · intro y hy
    obtain ⟨a, ha, _⟩ := chart_covers y
    refine ⟨a, (cylinderChart a).source, (cylinderChart a).open_source.mem_nhds ha,
      Subset.rfl, fun z _ => ?_⟩
    change z ∈ horizontal.leaf x ↔ z.2 = y.2
    rw [mem_horizontal_leaf, (mem_horizontal_leaf x y).mp hy]

lemma circle_group_infinite (u : C) : Infinite (FundamentalGroup C u) := by
  let G := AddSubgroup.zmultiples (1 : ℝ)
  let f : ℤ → (Multiplicative G)ᵐᵒᵖ := fun n =>
    MulOpposite.op (Multiplicative.ofAdd ⟨(n : ℝ), ⟨n, by simp⟩⟩)
  have hf : Function.Injective f := by
    intro n m h
    have hm := congrArg (fun v : (Multiplicative G)ᵐᵒᵖ =>
      ((Multiplicative.toAdd v.unop : G) : ℝ)) h
    change (n : ℝ) = (m : ℝ) at hm
    exact_mod_cast hm
  let : Infinite (Multiplicative G)ᵐᵒᵖ := Infinite.of_injective f hf
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective u
  let e : q ⁻¹' {u} := ⟨r, hr⟩
  let hq := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  exact Infinite.of_surjective
    (hq.fundamentalGroupToMulOpposite e)
    (hq.fundamentalGroupToMulOpposite_surjective e)

def leafInclusion (x : Cylinder) : C(C, horizontal.leaf x) :=
  ⟨fun u => ⟨(u, x.2), (mem_horizontal_leaf x (u, x.2)).mpr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

def leafProjection (x : Cylinder) : C(horizontal.leaf x, C) :=
  ⟨fun u => u.val.1, continuous_fst.comp continuous_subtype_val⟩

lemma leaf_group_infinite (x : Cylinder) :
    Infinite (FundamentalGroup (horizontal.leaf x)
      (⟨x, Relation.EqvGen.refl x⟩ : horizontal.leaf x)) := by
  let := circle_group_infinite x.1
  have h : Function.Injective (FundamentalGroup.map (leafInclusion x) x.1) := by
    intro p q hpq
    have hpq' := congrArg (FundamentalGroup.map (leafProjection x) (leafInclusion x x.1)) hpq
    change (p.toPath.map (leafInclusion x)).map (leafProjection x) =
      (q.toPath.map (leafInclusion x)).map (leafProjection x) at hpq'
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp] at hpq'
    have he : ∀ v : Path.Homotopic.Quotient x.1 x.1,
        v.map ((leafProjection x).comp (leafInclusion x)) = v := by
      intro v
      rcases v with ⟨v⟩
      change Path.Homotopic.Quotient.mk
        (v.map ((leafProjection x).comp (leafInclusion x)).continuous) = _
      congr 1
    rw [he, he] at hpq'
    exact hpq'
  exact Infinite.of_injective _ h

end OMA.P_mo_491797

open OMA.P_mo_491797

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491797.main) := by
  intro h
  obtain ⟨x, _, hfinite⟩ := h 1 Cylinder horizontal horizontal_compact
  exact (not_finite_iff_infinite.mpr (leaf_group_infinite x)) hfinite
