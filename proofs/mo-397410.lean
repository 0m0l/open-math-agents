import OMAStatements.S_mo_397410
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A spun-trefoil counterexample to Euclidean engulfing
Credit: @KirAnRumyantsev1
Question: https://mathoverflow.net/questions/397410/embedding-with-vanishing-images-of-homotopy-groups

In the complement of a trefoil, the twisted disk's boundary is an unknotted
circle whose two meridians have differing actions on the roots of a cubic.
Conversely, the trefoil contracts in the solid torus outside this circle:
the two oriented crossings cancel in its phase lift. After cutting the
trefoil inside a small ball and projecting a suitable contraction away
from a missed point, the complementary arc is homotopic, relative to its
endpoints, into the boundary. Spinning the arc gives a sphere with an open
normal tube in the complement of the same circle. The tube contracts
there; the circle is still nontrivial in the complement of the sphere,
by projection to the original arc complement. This obstructs engulfing
the open tube in a copy of four-dimensional Euclidean space.
-/

open Set
namespace M397

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Metric.sphere (0 : E (n+1)) 1

noncomputable def puncture (n : ℕ) (a : S n) :
    (({a} : Set (S n))ᶜ : Set (S n)) ≃ₜ E n := by
  letI : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩
  let e := stereographic' n a
  refine (Homeomorph.setCongr ?_).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ (E n))))
  · exact (stereographic'_source a).symm
  · exact stereographic'_target a

noncomputable def radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (x : V) : V := max 1 (r / ‖x‖) • x

theorem radial_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (x : V) (hx : x ≠ 0) (hr : r ≤ ‖x‖) :
    radial r x = x := by
  rw [radial, max_eq_left ((div_le_one (norm_pos_iff.mpr hx)).2 hr), one_smul]

theorem radial_norm_ge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (x : V) (hx : x ≠ 0) :
    r ≤ ‖radial r x‖ := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _))]
  exact (div_le_iff₀ h).mp (le_max_right _ _)

theorem continuousOn_radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) : ContinuousOn (radial r : V → V) ({0}ᶜ : Set V) := by
  intro x hx
  have hx' : x ≠ 0 := by simpa using hx
  have hr : ContinuousAt (fun z : V => r / ‖z‖) x :=
    continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx')
  have hg : ContinuousAt (radial r : V → V) x :=
    (continuousAt_const.max hr).smul continuousAt_id
  exact hg.continuousWithinAt

theorem missed_fiber (f : ContinuousMap (S 2 × E 2) (S 2 × E 2))
    (a : S 2) (hm : ∀ x, (f x).1 ≠ a) :
    ∃ U : Set (S 2 × E 2), IsOpen U ∧ Set.range f ⊆ U ∧ Nonempty (U ≃ₜ E 4) := by
  refine ⟨({a}ᶜ : Set (S 2)) ×ˢ (Set.univ : Set (E 2)), isClosed_singleton.isOpen_compl.prod isOpen_univ,
    ?_, ⟨?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨hm x, Set.mem_univ _⟩
  · exact (Homeomorph.Set.prod _ _).trans <|
      ((puncture 2 a).prodCongr (Homeomorph.Set.univ _)).trans <|
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).symm.toHomeomorph


noncomputable def push {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : OpenPartialHomeomorph X (E n)) (r : ℝ) (x : X) : X := by
  classical
  exact if x ∈ e.source then e.symm (radial r (e x)) else x

theorem push_fixed {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : OpenPartialHomeomorph X (E n)) (r : ℝ) (hr : 0 ≤ r) {x : X}
    (hx : x ∉ e.symm '' Metric.closedBall 0 r) : push e r x = x := by
  classical
  by_cases hs : x ∈ e.source
  · have hnorm : r < ‖e x‖ := by
      by_contra! hn
      apply hx
      exact ⟨e x, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, e.left_inv hs⟩
    unfold push
    rw [if_pos hs, radial_eq _ _ (norm_pos_iff.mp (hr.trans_lt hnorm)) hnorm.le, e.left_inv hs]
  · simp [push, hs]


theorem push_continuousOn {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (e : OpenPartialHomeomorph X (E n)) (ht : e.target = Set.univ)
    (r : ℝ) (hr : 0 ≤ r) :
    ContinuousOn (push e r) ({e.symm 0}ᶜ : Set X) := by
  classical
  let c := e.symm 0
  let B := e.symm '' Metric.closedBall 0 r
  have hcB : c ∈ B := ⟨0, by simpa using hr, rfl⟩
  have hB : B ⊆ e.source := by
    rintro _ ⟨y, -, rfl⟩
    exact e.map_target (by simp [ht])
  have hclosed : IsClosed B := by
    apply IsCompact.isClosed
    exact (isCompact_closedBall 0 r).image_of_continuousOn
      (e.continuousOn_symm.mono (by simp [ht]))
  have hsplit : ({c}ᶜ : Set X) = (e.source \ {c}) ∪ Bᶜ := by
    ext x
    constructor
    · intro hx
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨hB hxB, hx⟩
      · exact Or.inr hxB
    · rintro (hx | hx)
      · exact hx.2
      · intro hxc
        have hh : x = c := by simpa using hxc
        exact hx (hh ▸ hcB)
  have hco : IsOpen (e.source \ {c}) := e.open_source.sdiff isClosed_singleton
  change ContinuousOn (push e r) ({c}ᶜ : Set X)
  rw [hsplit, continuousOn_union_iff_of_isOpen hco hclosed.isOpen_compl]
  constructor
  · have h0 : MapsTo e (e.source \ {c}) ({0}ᶜ : Set (E n)) := by
      intro x hx hc
      apply hx.2
      have he0 : e x = 0 := by simpa using hc
      change x ∈ ({c} : Set X)
      simpa [c, he0] using (e.left_inv hx.1).symm
    have h1 : ContinuousOn (fun x => radial r (e x)) (e.source \ {c}) :=
      (continuousOn_radial r).comp (e.continuousOn.mono sdiff_subset) h0
    have h2 : ContinuousOn (fun x => e.symm (radial r (e x))) (e.source \ {c}) :=
      e.continuousOn_symm.comp h1 (by simp [ht, mapsTo_univ])
    exact h2.congr (fun x hx => by simp [push, hx.1])
  · exact continuousOn_id.congr (fun x hx => push_fixed e r hr hx)


theorem push_avoids {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : OpenPartialHomeomorph X (E n)) (ht : e.target = Set.univ)
    (r : ℝ) (K : Set X) (hK : K ⊆ e.source)
    (hsmall : ∀ x ∈ K, ‖e x‖ < r) {x : X} (hx : x ≠ e.symm 0) :
    push e r x ∉ K := by
  classical
  by_cases hs : x ∈ e.source
  · have hx0 : e x ≠ 0 := by
      intro hz
      exact hx ((e.left_inv hs).symm.trans (congrArg e.symm hz))
    have hrin : radial r (e x) ∈ e.target := by simp [ht]
    have hyp : e (push e r x) = radial r (e x) := by
      simpa [push, hs] using e.right_inv hrin
    intro hg
    have H := hsmall _ hg
    rw [hyp] at H
    exact (not_lt_of_ge (radial_norm_ge r _ hx0)) H
  · intro hb
    apply hs
    exact hK (by simpa [push, hs] using hb)

theorem engulfed_null {A : Type*} [TopologicalSpace A]
    (e : OpenPartialHomeomorph (S 4) (E 4)) (ht : e.target = Set.univ)
    (K : Set (S 4)) (hK : IsCompact K) (hK' : K ⊆ e.source)
    (f : ContinuousMap A (Kᶜ : Set (S 4))) (hf : ∀ x, (f x : S 4) ∉ e.source) :
    f.Nullhomotopic := by
  let c := e.symm 0
  have hc : c ∈ e.source := e.map_target (by simp [ht])
  have hb := (hK.image_of_continuousOn (e.continuousOn.mono hK')).isBounded
  rcases (Metric.isBounded_iff_subset_ball (0 : E 4)).mp hb with ⟨R, hR⟩
  let r : ℝ := max 1 R
  have hr : 0 ≤ r := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hs : ∀ x ∈ K, ‖e x‖ < r := by
    intro x hx
    have HH : e x ∈ Metric.ball 0 R := hR (mem_image_of_mem e hx)
    exact (by simpa [Metric.mem_ball, dist_zero_right] using HH : ‖e x‖ < R).trans_le (le_max_right _ _)
  let D : Set (S 4) := {c}ᶜ
  have hg (x : A) : (f x : S 4) ∈ D := by
    intro ha
    have hh : (f x : S 4) = c := Set.mem_singleton_iff.mp ha
    exact hf x (hh.symm ▸ hc)
  let g : ContinuousMap A D :=
    ⟨fun x => ⟨(f x : S 4), hg x⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk hg⟩
  have hq (x : D) : push e r x ∈ (Kᶜ : Set (S 4)) :=
    push_avoids e ht r K hK' hs (fun hh => x.prop (Set.mem_singleton_iff.mpr hh))
  let q : ContinuousMap D (Kᶜ : Set (S 4)) :=
    ⟨fun x => ⟨push e r x, hq x⟩,
      (continuousOn_iff_continuous_domRestrict.mp (push_continuousOn e ht r hr)).subtype_mk hq⟩
  have hEq : q.comp g = f := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change push e r (f x : S 4) = (f x : S 4)
    simp [push, hf x]
  let : ContractibleSpace D := (puncture 4 c).contractibleSpace
  have hgn : g.Nullhomotopic := by
    simpa using (id_nullhomotopic D).comp_left g
  exact hEq ▸ hgn.comp_right q



noncomputable def chartOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {U : Set X} (hU : IsOpen U) (i : U ≃ₜ Y) : OpenPartialHomeomorph X Y :=
  let UO : TopologicalSpace.Opens X := ⟨U, hU⟩
  ((UO.openPartialHomeomorphSubtypeCoe (by let ⟨y⟩ := ‹Nonempty Y›; exact ⟨i.symm y⟩)).symm).transHomeomorph i

theorem chartOfHomeomorph_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {U : Set X} (hU : IsOpen U) (i : U ≃ₜ Y) :
    (chartOfHomeomorph hU i).source = U := by
  simp [chartOfHomeomorph, OpenPartialHomeomorph.transHomeomorph_eq_trans]

theorem chartOfHomeomorph_target {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {U : Set X} (hU : IsOpen U) (i : U ≃ₜ Y) :
    (chartOfHomeomorph hU i).target = Set.univ := by
  simp [chartOfHomeomorph, OpenPartialHomeomorph.transHomeomorph_eq_trans]

theorem chartOfHomeomorph_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] {U : Set X} (hU : IsOpen U) (i : U ≃ₜ Y) {x : X} (hx : x ∈ U) :
    chartOfHomeomorph hU i x = i ⟨x, hx⟩ := by
  let UO : TopologicalSpace.Opens X := ⟨U, hU⟩
  let p := UO.openPartialHomeomorphSubtypeCoe (by let ⟨y⟩ := ‹Nonempty Y›; exact ⟨i.symm y⟩)
  have h := p.left_inv (x := ⟨x,hx⟩) (by simp [p])
  change p.symm x = ⟨x,hx⟩ at h
  change i (p.symm x) = i ⟨x,hx⟩
  rw [h]

abbrev X := S 2 × E 2

theorem disproof_of_link {A : Type*} [TopologicalSpace A] [Nonempty X]
    (K L : Set (S 4)) (hK : IsCompact K) (hL : IsClosed L)
    (link : ContinuousMap A (Kᶜ : Set (S 4))) (hin : ∀ z, (link z : S 4) ∈ L)
    (hne : ¬ link.Nullhomotopic)
    (T : (Lᶜ : Set (S 4)) ≃ₜ X)
    (f : ContinuousMap X X) (hf : Topology.IsOpenEmbedding f)
    (hn : ∃ c : X, f.Homotopic (ContinuousMap.const X c))
    (hcov : ∀ x ∈ K, ∃ hx : x ∉ L, T ⟨x,hx⟩ ∈ Set.range f) :
    ¬ (∀ g : ContinuousMap X X, Topology.IsOpenEmbedding g →
        (∃ p : X, g.Homotopic (ContinuousMap.const X p)) →
        ∃ U : Set X, IsOpen U ∧ Set.range g ⊆ U ∧ Nonempty (U ≃ₜ E 4)) := by
  intro hh
  obtain ⟨U, hU, hsub, ⟨Ue⟩⟩ := hh f hf hn
  let e₁ := chartOfHomeomorph hL.isOpen_compl T
  let e₂ := chartOfHomeomorph hU Ue
  let e := e₁.trans e₂
  have ht : e.target = Set.univ := by
    simp [e, e₁, e₂, chartOfHomeomorph_target]
  have hs₁ : e₁.source = Lᶜ := chartOfHomeomorph_source _ _
  have hs₂ : e₂.source = U := chartOfHomeomorph_source _ _
  apply hne
  apply engulfed_null e ht K hK ?_ link ?_
  · intro x hx
    rcases hcov x hx with ⟨hxL, hf⟩
    change x ∈ (e₁.trans e₂).source
    rw [OpenPartialHomeomorph.trans_source, hs₁, hs₂]
    exact ⟨hxL, by rw [mem_preimage, chartOfHomeomorph_apply hL.isOpen_compl T hxL]; exact hsub hf⟩
  · intro a ha
    change (link a : S 4) ∈ (e₁.trans e₂).source at ha
    rw [OpenPartialHomeomorph.trans_source, hs₁] at ha
    exact ha.1 (hin a)



section Spin

abbrev SpinBoundary := Metric.sphere (0 : E 3 × E 2) 1
abbrev ThreeBall := Metric.closedBall (0 : E 3) 1

theorem spinProj_mem (x : SpinBoundary) : x.val.1 ∈ ThreeBall := by
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖x.val.1‖ ≤ ‖x.val‖ := le_max_left _ _
    _ = 1 := mem_sphere_zero_iff_norm.mp x.prop

def spinProj : ContinuousMap SpinBoundary ThreeBall :=
  ⟨fun x => ⟨x.val.1, spinProj_mem x⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk spinProj_mem⟩

def spinSection (y : E 2) (hy : ‖y‖ = 1) : ContinuousMap ThreeBall SpinBoundary :=
  ⟨fun x => ⟨(x.val,y), by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, hy]
      have h := x.prop
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact max_eq_right h⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

theorem spin_section (y : E 2) (hy : ‖y‖ = 1) :
    spinProj.comp (spinSection y hy) = ContinuousMap.id ThreeBall := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext rfl

abbrev spun (K : Set ThreeBall) : Set SpinBoundary := spinProj ⁻¹' K

def spinProjCompl (K : Set ThreeBall) :
    ContinuousMap ((spun K)ᶜ : Set SpinBoundary) (Kᶜ : Set ThreeBall) :=
  ⟨fun x => ⟨spinProj x.val,x.prop⟩,
    (spinProj.continuous.comp continuous_subtype_val).subtype_mk _⟩

def spinSectionCompl (K : Set ThreeBall) (y : E 2) (hy : ‖y‖ = 1) :
    ContinuousMap (Kᶜ : Set ThreeBall) ((spun K)ᶜ : Set SpinBoundary) :=
  have h (x : (Kᶜ : Set ThreeBall)) : spinSection y hy x.val ∈ (spun K)ᶜ := by
    change spinProj (spinSection y hy x.val) ∉ K
    rw [show spinProj (spinSection y hy x.val) = x.val by
      exact congrArg (fun f : ContinuousMap ThreeBall ThreeBall => f x.val) (spin_section y hy)]
    exact x.prop
  ⟨fun x => ⟨spinSection y hy x.val,h x⟩,
    ((spinSection y hy).continuous.comp continuous_subtype_val).subtype_mk h⟩

theorem spin_compl_section (K : Set ThreeBall) (y : E 2) (hy : ‖y‖ = 1) :
    (spinProjCompl K).comp (spinSectionCompl K y hy) = ContinuousMap.id (Kᶜ : Set ThreeBall) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (congrArg (fun f : ContinuousMap ThreeBall ThreeBall => f x.val) (spin_section y hy))

theorem spin_preserves_nonnull {A : Type*} [TopologicalSpace A] (K : Set ThreeBall)
    (y : E 2) (hy : ‖y‖ = 1) (f : ContinuousMap A (Kᶜ : Set ThreeBall))
    (hf : ¬ f.Nullhomotopic) : ¬ ((spinSectionCompl K y hy).comp f).Nullhomotopic := by
  intro h
  apply hf
  have hh := h.comp_right (spinProjCompl K)
  simpa only [← ContinuousMap.comp_assoc, spin_compl_section, ContinuousMap.id_comp] using hh


end Spin


section ChangeNorm

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def sphereTo (e : V ≃L[ℝ] W) (x : Metric.sphere (0 : V) 1) : W :=
  ‖e x.val‖⁻¹ • e x.val

theorem sphereTo_ne (e : V ≃L[ℝ] W) (x : Metric.sphere (0 : V) 1) : e x.val ≠ 0 := by
  intro h
  have hz : x.val = 0 := e.injective (by simpa using h)
  have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  simp [hz] at hn

theorem sphereTo_mem (e : V ≃L[ℝ] W) (x : Metric.sphere (0 : V) 1) :
    sphereTo e x ∈ Metric.sphere (0 : W) 1 := by
  have hp := norm_pos_iff.mpr (sphereTo_ne e x)
  rw [mem_sphere_zero_iff_norm, sphereTo, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem sphereTo_cont (e : V ≃L[ℝ] W) :
    Continuous (sphereTo e : Metric.sphere (0 : V) 1 → W) := by
  have h := e.continuous.comp (continuous_subtype_val : Continuous ((↑) : Metric.sphere (0 : V) 1 → V))
  exact (h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (sphereTo_ne e x))).smul h

theorem sphereTo_inverse (e : V ≃L[ℝ] W) (x : Metric.sphere (0 : V) 1) :
    sphereTo e.symm ⟨sphereTo e x, sphereTo_mem e x⟩ = x.val := by
  have hv : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  have hh : 0 < ‖e x.val‖ := norm_pos_iff.mpr (sphereTo_ne e x)
  simp only [sphereTo, map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), hv, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hh.ne', one_smul]

noncomputable def sphereTransport (e : V ≃L[ℝ] W) :
    Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : W) 1 where
  toFun := fun x => ⟨sphereTo e x, sphereTo_mem e x⟩
  invFun := fun y => ⟨sphereTo e.symm y, sphereTo_mem e.symm y⟩
  left_inv := fun x => Subtype.ext (sphereTo_inverse e x)
  right_inv := fun y => Subtype.ext (sphereTo_inverse e.symm y)
  continuous_toFun := (sphereTo_cont e).subtype_mk (sphereTo_mem e)
  continuous_invFun := (sphereTo_cont e.symm).subtype_mk (sphereTo_mem e.symm)

noncomputable def spinBoundarySphere : S 4 ≃ₜ SpinBoundary :=
  sphereTransport (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2))

end ChangeNorm


section ArcSpin

abbrev ArcParameter := Set.Icc (-1 : ℝ) 1
abbrev SpinDomain := Metric.sphere (0 : ℝ × E 2) 1

theorem spinDomain_max (x : SpinDomain) : max |x.val.1| ‖x.val.2‖ = 1 := by
  have H := mem_sphere_zero_iff_norm.mp x.prop
  simpa only [Prod.norm_def, Real.norm_eq_abs] using H

theorem spine_mem (x : SpinDomain) : x.val.1 ∈ ArcParameter := by
  apply abs_le.mp
  rw [← spinDomain_max x]
  exact le_max_left _ _

def spine : ContinuousMap SpinDomain ArcParameter :=
  ⟨fun x => ⟨x.val.1, spine_mem x⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk spine_mem⟩

theorem spinArc_mem (a : ContinuousMap ArcParameter ThreeBall)
    (ha : ∀ t, |t.val| = 1 → ‖(a t).val‖ = 1) (x : SpinDomain) :
    ((a (spine x)).val,x.val.2) ∈ SpinBoundary := by
  have h : ‖(a (spine x)).val‖ ≤ 1 := by
    have := (a (spine x)).prop
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hmax := spinDomain_max x
  have hy : ‖x.val.2‖ ≤ 1 := (le_max_right _ _).trans_eq hmax
  rw [mem_sphere_zero_iff_norm, Prod.norm_def]
  apply le_antisymm (max_le h hy)
  rcases le_total |x.val.1| ‖x.val.2‖ with hxy | hyx
  · rw [max_eq_right hxy] at hmax
    exact hmax.symm.trans_le (le_max_right _ _)
  · rw [max_eq_left hyx] at hmax
    have h1 : ‖(a (spine x)).val‖ = 1 := ha _ hmax
    exact h1.symm.trans_le (le_max_left _ _)

def spinArc (a : ContinuousMap ArcParameter ThreeBall)
    (ha : ∀ t, |t.val| = 1 → ‖(a t).val‖ = 1) : ContinuousMap SpinDomain SpinBoundary :=
  ⟨fun x => ⟨((a (spine x)).val,x.val.2), spinArc_mem a ha x⟩,
    ((continuous_subtype_val.comp (a.continuous.comp spine.continuous)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk (spinArc_mem a ha)⟩

theorem spinArc_continuous_homotopy
    (F : ContinuousMap (unitInterval × ArcParameter) ThreeBall)
    (hF : ∀ t s, |s.val| = 1 → ‖(F (t,s)).val‖ = 1) :
    ∃ H : ContinuousMap (unitInterval × SpinDomain) SpinBoundary,
      ∀ t x, (H (t,x)).val = ((F (t,spine x)).val,x.val.2) := by
  let a (t : unitInterval) : ContinuousMap ArcParameter ThreeBall :=
    ⟨fun s => F (t,s), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hF' (x : unitInterval × SpinDomain) :
      ((F (x.1,spine x.2)).val,x.2.val.2) ∈ SpinBoundary :=
    spinArc_mem (a x.1) (hF x.1) x.2
  refine ⟨⟨fun x => ⟨_, hF' x⟩, ?_⟩, fun _ _ => rfl⟩
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp
    (F.continuous.comp (continuous_fst.prodMk (spine.continuous.comp continuous_snd)))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

end ArcSpin


section NoLift
variable {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]

theorem nullhomotopic_has_lift {p : Y → B} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (f : ContinuousMap A B) (hf : f.Nullhomotopic) :
    ∃ q : ContinuousMap A Y, p ∘ q = f := by
  obtain ⟨b, ⟨H⟩⟩ := hf
  obtain ⟨y, hy⟩ := hsurj b
  let H' := H.symm
  let G := ContinuousMap.const A y
  have h0 (a : A) : H' (0,a) = p (G a) := by simp [G, hy, H'.apply_zero a]
  let lift := hp.liftHomotopy H'.toContinuousMap G h0
  let J : ContinuousMap A (unitInterval × A) := (ContinuousMap.const A 1).prodMk (ContinuousMap.id A)
  refine ⟨lift.comp J, funext fun a => ?_⟩
  change p (lift (1,a)) = f a
  have hh := congrFun (hp.liftHomotopy_lifts H'.toContinuousMap G h0) (1,a)
  exact hh.trans (H'.apply_one a)

theorem nonnull_of_moving_all_lifts {p : Y → B} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (f : ContinuousMap A B)
    (g : ContinuousMap unitInterval A) (hclosed : g 0 = g 1)
    (hm : ∀ y (hy : (f.comp g) 0 = p y), hp.liftPath (f.comp g) y hy 1 ≠ y) :
    ¬ f.Nullhomotopic := by
  intro hf
  obtain ⟨q, hq⟩ := nullhomotopic_has_lift hp hsurj f hf
  have hqg : p ∘ q.comp g = f.comp g := by
    funext t
    exact congrFun hq (g t)
  let y := q (g 0)
  have hy : (f.comp g) 0 = p y := (congrFun hqg 0).symm
  have he : q.comp g = hp.liftPath (f.comp g) y hy :=
    (hp.eq_liftPath_iff' _).mpr ⟨hqg, rfl⟩
  apply hm y hy
  rw [← he, ContinuousMap.comp_apply, ← hclosed]

end NoLift


section SpinNull

theorem spin_null_of_boundary_homotopy (L : Set ThreeBall)
    (hLint : ∀ x ∈ L, ‖x.val‖ < 1)
    (F : ContinuousMap (unitInterval × ArcParameter) ThreeBall)
    (hend : ∀ t s, |s.val| = 1 → ‖(F (t,s)).val‖ = 1)
    (havoid : ∀ t s, F (t,s) ∉ L)
    (hlast : ∀ s, ‖(F (1,s)).val‖ = 1) :
    ∃ f : ContinuousMap SpinDomain ((spun L)ᶜ : Set SpinBoundary),
      f.Nullhomotopic ∧ ∀ x, ((f x).val).val = ((F (0,spine x)).val,x.val.2) := by
  obtain ⟨H, hH⟩ := spinArc_continuous_homotopy F hend
  have Hsafe (x : unitInterval × SpinDomain) : H x ∈ (spun L)ᶜ := by
    have he : spinProj (H x) = F (x.1, spine x.2) :=
      Subtype.ext (congrArg Prod.fst (hH x.1 x.2))
    intro hLx
    change spinProj (H x) ∈ L at hLx
    exact havoid _ _ (he ▸ hLx)
  let G : ContinuousMap (unitInterval × SpinDomain) ((spun L)ᶜ : Set SpinBoundary) :=
    ⟨fun x => ⟨H x,Hsafe x⟩, H.continuous.subtype_mk Hsafe⟩
  let J (t : unitInterval) : ContinuousMap SpinDomain (unitInterval × SpinDomain) :=
    (ContinuousMap.const _ t).prodMk (ContinuousMap.id _)
  let Q := Metric.closedBall (0 : E 2) 1
  have qmem (x : SpinDomain) : x.val.2 ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans_eq (spinDomain_max x)
  let ψ : ContinuousMap SpinDomain Q :=
    ⟨fun x => ⟨x.val.2,qmem x⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk qmem⟩
  let jQ := spine.prodMk ψ
  have termmem (x : ArcParameter × Q) : ((F (1,x.1)).val,x.2.val) ∈ SpinBoundary := by
    have h := x.2.prop
    rw [Metric.mem_closedBall, dist_zero_right] at h
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, hlast, max_eq_left h]
  let T : ContinuousMap (ArcParameter × Q) SpinBoundary :=
    ⟨fun x => ⟨_,termmem x⟩, by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp (F.continuous.comp
        (continuous_const.prodMk continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have Tsafe (x : ArcParameter × Q) : T x ∈ (spun L)ᶜ := by
    intro hx
    change spinProj (T x) ∈ L at hx
    have hc : spinProj (T x) = F (1,x.1) := Subtype.ext rfl
    exact not_lt_of_ge (hlast x.1).ge (hLint _ (hc ▸ hx))
  let T' : ContinuousMap (ArcParameter × Q) ((spun L)ᶜ : Set SpinBoundary) :=
    ⟨fun x => ⟨T x,Tsafe x⟩, T.continuous.subtype_mk Tsafe⟩
  let : ContractibleSpace ArcParameter :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num [ArcParameter]⟩
  let : ContractibleSpace Q := (convex_closedBall (0 : E 2) 1).contractibleSpace
    ⟨0, by norm_num [Q, Metric.mem_closedBall]⟩
  have hrest : (T'.comp jQ).Nullhomotopic := by
    have hin := (id_nullhomotopic (ArcParameter × Q)).comp_left jQ
    simpa using hin.comp_right T'
  have hT : G.comp (J 1) = T'.comp jQ := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (Subtype.ext (hH 1 x))
  have hF : (G.comp (J 0)).Homotopic (G.comp (J 1)) :=
    ⟨{toContinuousMap := G, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl}⟩
  obtain ⟨d,hd⟩ := hrest
  refine ⟨G.comp (J 0), ⟨d, hF.trans ?_⟩, hH 0⟩
  exact hT ▸ hd

end SpinNull

section Cubic

theorem repeated_root (a b : ℂ) :
    (∃ z : ℂ, z^3 + a*z + b = 0 ∧ 3*z^2 + a = 0) ↔ 4*a^3 + 27*b^2 = 0 := by
  constructor
  · rintro ⟨z,h,hd⟩
    have ha : a = -3*z^2 := by linear_combination hd
    rw [ha] at h
    have hb : b = 2*z^3 := by linear_combination h
    rw [ha,hb]
    ring
  · intro h
    by_cases ha : a = 0
    · subst a
      simp at h
      exact ⟨0, by simp [h], by norm_num⟩
    · let z := -(3*b)/(2*a)
      refine ⟨z, ?_, ?_⟩
      · dsimp [z]
        field_simp
        linear_combination -b * h
      · dsimp [z]
        field_simp
        linear_combination h

end Cubic


section CubicCover

open Polynomial
noncomputable def coeffMap (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.1, -v.2^3 - v.1 * v.2)

theorem coeffMap_continuous : Continuous coeffMap := by
  unfold coeffMap
  fun_prop

abbrev DiscCompl : Set (ℂ × ℂ) :=
  {q | 4*q.1^3 + 27*q.2^2 ≠ 0}

theorem coeffMap_locally : IsLocalHomeomorphOn coeffMap (coeffMap ⁻¹' DiscCompl) := by
  rintro v hv
  let d := 3*v.2^2+v.1
  have hd : d ≠ 0 := by
    intro hg
    apply hv
    exact (repeated_root v.1 (coeffMap v).2).mp
      ⟨v.2, by unfold coeffMap; ring, hg⟩
  let fst := ContinuousLinearMap.fst ℂ ℂ ℂ
  let snd := ContinuousLinearMap.snd ℂ ℂ ℂ
  let D := fst.prod ((-v.2) • fst - d • snd)
  have hD (w : ℂ × ℂ) : D w = (w.1, -v.2*w.1-d*w.2) := rfl
  have hinj : Function.Injective D := by
    intro x y hxy
    rw [hD, hD, Prod.mk.injEq] at hxy
    have dz : d * x.2 = d * y.2 := by
      rw [hxy.1] at hxy
      linear_combination -hxy.2
    exact Prod.ext hxy.1 (mul_left_cancel₀ hd dz)
  have hsurj : Function.Surjective D := by
    intro w
    refine ⟨(w.1,(-v.2*w.1-w.2)/d),?_⟩
    rw [hD]
    refine Prod.ext ?_ ?_
    · rfl
    change -v.2 * w.1 - d * ((-v.2 * w.1 - w.2) / d) = w.2
    field_simp
    ring
  let De := (LinearEquiv.ofBijective D.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  have hfD : HasStrictFDerivAt coeffMap D v := by
    have h1 : HasStrictFDerivAt (fun z : ℂ × ℂ => z.1) fst v := hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun z : ℂ × ℂ => z.2) snd v := hasStrictFDerivAt_snd
    have h3 := h1.prodMk ((h2.pow 3).neg.sub (h1.mul h2))
    change HasStrictFDerivAt (fun w => (w.1, -(w.2^3)-w.1*w.2)) D v
    have heq : D =
        fst.prod (-((3 • v.2 ^ (3-1)) • snd) - (v.1 • snd + v.2 • fst)) := by
      apply ContinuousLinearMap.ext
      intro w
      apply Prod.ext
      · rfl
      · simp [hD, d, fst, snd, smul_eq_mul, nsmul_eq_mul]
        ring
    rw [heq]
    exact h3
  have hf : HasStrictFDerivAt coeffMap (De : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) v := hfD
  exact ⟨hf.toOpenPartialHomeomorph coeffMap, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem coeffMap_bound (v : ℂ × ℂ) : ‖v.2‖ ≤ 1 + ‖(coeffMap v).1‖ + ‖(coeffMap v).2‖ := by
  have hh : v.2^3 = -(coeffMap v).2 - v.1*v.2 := by unfold coeffMap; ring
  have hh' := norm_sub_le (-(coeffMap v).2) (v.1*v.2)
  rw [← hh, norm_pow, norm_neg, norm_mul] at hh'
  by_cases h : 1 ≤ ‖v.2‖
  · have hB := mul_le_mul_of_nonneg_left h (norm_nonneg (coeffMap v).2)
    have hn : ‖v.2‖^3 ≤ (‖v.1‖ + ‖(coeffMap v).2‖)*‖v.2‖ := by nlinarith
    have hpos : 0 < ‖v.2‖ := by linarith
    have hh'' : ‖v.2‖^2 ≤ ‖v.1‖ + ‖(coeffMap v).2‖ := by
      apply le_of_mul_le_mul_right _ hpos
      simpa [pow_succ] using hn
    change ‖v.2‖ ≤ 1 + ‖v.1‖ + ‖(coeffMap v).2‖
    have hSq := mul_le_mul_of_nonneg_right h (norm_nonneg v.2)
    nlinarith
  · have hA := norm_nonneg (coeffMap v).1
    have hB := norm_nonneg (coeffMap v).2
    linarith

theorem coeffMap_proper : IsProperMap coeffMap := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨coeffMap_continuous,?_⟩
  intro K hK
  obtain ⟨R,hb⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ × ℂ)).mp hK.isBounded
  have hclosed := hK.isClosed.preimage coeffMap_continuous
  refine (isCompact_closedBall (0 : ℂ × ℂ) (1 + 2 * |R|)).of_isClosed_subset hclosed ?_
  intro v hv
  have hcoeff := hb hv
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hcoeff
  have h1 : ‖(coeffMap v).1‖ ≤ |R| :=
    (le_max_left _ _).trans (hcoeff.le.trans (le_abs_self _))
  have h2 : ‖(coeffMap v).2‖ ≤ |R| :=
    (le_max_right _ _).trans (hcoeff.le.trans (le_abs_self _))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  apply max_le
  · change ‖(coeffMap v).1‖ ≤ _
    linarith [abs_nonneg R]
  · linarith [coeffMap_bound v]

theorem coeffMap_finite (y : ℂ × ℂ) : (coeffMap ⁻¹' {y}).Finite := by
  let p : ℂ[X] := Polynomial.X^3 + C y.1 * Polynomial.X + C y.2
  have hp : p ≠ 0 := by
    intro hz
    have h := congrArg (fun (P : ℂ[X]) => P.coeff 3) hz
    norm_num [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X] at h
  have hf := (finite_setOfPred_isRoot hp).image (fun z => (y.1,z))
  apply hf.subset
  intro v hv
  have h : coeffMap v = y := by simpa only [mem_preimage, mem_singleton_iff] using hv
  have h1 := congrArg (fun z : ℂ × ℂ => z.1) h
  change v.1 = y.1 at h1
  refine ⟨v.2, ?_, Prod.ext h1.symm rfl⟩
  change Polynomial.eval v.2 p = 0
  simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have h2 : -v.2^3 - v.1*v.2 = y.2 := congrArg Prod.snd h
  rw [← h1, ← h2]
  ring

theorem cubic_covering : IsCoveringMapOn coeffMap DiscCompl :=
  coeffMap_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => coeffMap_finite y) coeffMap_locally


theorem coeffMap_surj : Function.Surjective coeffMap := by
  intro y
  let p : ℂ[X] := Polynomial.X^3 + C y.1 * Polynomial.X + C y.2
  have hc : p.coeff 3 = 1 := by
    norm_num [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
  have hp : p.degree ≠ 0 := ne_of_gt <| 
    (by decide : (0 : WithBot ℕ) < (3 : ℕ)).trans_le (le_degree_of_ne_zero (hc.trans_ne one_ne_zero))
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hp
  refine ⟨(y.1,z), Prod.ext rfl ?_⟩
  change -z^3-y.1*z = y.2
  simp [p] at hz
  linear_combination -hz

noncomputable abbrev cubicProjection := DiscCompl.restrictPreimage coeffMap

theorem cubicProjection_covering : IsCoveringMap cubicProjection :=
  cubic_covering.isCoveringMap_restrictPreimage

theorem cubicProjection_surj : Function.Surjective cubicProjection := by
  intro y
  obtain ⟨x,hx⟩ := coeffMap_surj y.val
  have hmem : x ∈ coeffMap ⁻¹' DiscCompl := by
    change coeffMap x ∈ DiscCompl
    rw [hx]
    exact y.prop
  exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩


end CubicCover


section CubicMeridians

noncomputable def rot (t : unitInterval) : ℂ :=
  Complex.exp (((Real.pi * t.val : ℝ) : ℂ) * Complex.I)

theorem rot_norm (t : unitInterval) : ‖rot t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem rot_cont : Continuous rot := by unfold rot; fun_prop

@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]
@[simp] theorem rot_one : rot 1 = -1 := by simp [rot, Complex.exp_pi_mul_I]

noncomputable def qMer (sign : ℂ) (u : ℂ) : ℂ × ℂ :=
  (-(3+u^2)/4, sign*(u^2-1)/4)

theorem qMer_disc (sign u : ℂ) (hu : ‖u‖ = 1) (hs : sign^2 = 1) :
    qMer sign u ∈ DiscCompl := by
  intro hz
  change 4*((qMer sign u).1)^3 + 27*((qMer sign u).2)^2 = 0 at hz
  have hmul : u^2*(u^2-9)^2 = 0 := by
    simp [qMer] at hz
    linear_combination -16*hz + 27*(u^2-1)^2*(hs)
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  rcases mul_eq_zero.mp hmul with h0 | h9
  · exact (pow_ne_zero _ hne) h0
  · have hz9 : u^2-9 = 0 := by
      by_contra hne
      exact (pow_ne_zero _ hne) h9
    have heq : u^2 = 9 := sub_eq_zero.mp hz9
    have hh := congrArg (fun z : ℂ => ‖z‖) heq
    norm_num [norm_pow, hu] at hh

noncomputable def cubicBase : DiscCompl :=
  ⟨(-1,0), by have h := qMer_disc (1 : ℂ) (1 : ℂ) (by simp) (by simp)
              change 4*((qMer 1 1).1)^3 + 27*((qMer 1 1).2)^2 ≠ 0 at h
              change 4*(-1 : ℂ)^3 + 27*0^2 ≠ 0
              norm_num⟩

noncomputable def coeffLoop (sign : ℂ) (hs : sign^2 = 1) : Path cubicBase cubicBase where
  toFun t := ⟨qMer sign (rot t), qMer_disc _ _ (rot_norm t) hs⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold qMer
    unfold rot; fun_prop
  source' := by apply Subtype.ext; norm_num [qMer, cubicBase]
  target' := by apply Subtype.ext; norm_num [qMer, cubicBase]

theorem leftLift_roots (u : ℂ) :
    coeffMap ((qMer 1 u).1,(-1-u)/2) = qMer 1 u ∧
    coeffMap ((qMer 1 u).1,(-1+u)/2) = qMer 1 u ∧
    coeffMap ((qMer 1 u).1,1) = qMer 1 u := by
  unfold coeffMap qMer
  constructor
  · apply Prod.ext <;> first | rfl | ring
  constructor
  · apply Prod.ext <;> first | rfl | ring
  · apply Prod.ext <;> first | rfl | ring

theorem rightLift_roots (u : ℂ) :
    coeffMap ((qMer (-1) u).1,-1) = qMer (-1) u ∧
    coeffMap ((qMer (-1) u).1,(1-u)/2) = qMer (-1) u ∧
    coeffMap ((qMer (-1) u).1,(1+u)/2) = qMer (-1) u := by
  unfold coeffMap qMer
  constructor
  · apply Prod.ext <;> first | rfl | ring
  constructor
  · apply Prod.ext <;> first | rfl | ring
  · apply Prod.ext <;> first | rfl | ring


abbrev CubicRootSpace := coeffMap ⁻¹' DiscCompl

theorem lift_explicit (g : ContinuousMap unitInterval DiscCompl)
    (z : ContinuousMap unitInterval ℂ)
    (hz : ∀ t, coeffMap ((g t).val.1, z t) = (g t).val)
    (e₀ : CubicRootSpace) (he₀ : e₀.val = ((g 0).val.1, z 0))
    (hlift : g 0 = cubicProjection e₀) :
    (cubicProjection_covering.liftPath g e₀ hlift 1).val = ((g 1).val.1, z 1) := by
  have hm (t : unitInterval) : ((g t).val.1,z t) ∈ CubicRootSpace := by
    change coeffMap ((g t).val.1,z t) ∈ DiscCompl
    rw [hz t]
    exact (g t).prop
  let Z : ContinuousMap unitInterval CubicRootSpace :=
    ⟨fun t => ⟨_,hm t⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp g.continuous)).prodMk
        z.continuous).subtype_mk hm⟩
  have hZ : cubicProjection ∘ Z = g := funext (fun t => Subtype.ext (hz t))
  have hZ0 : Z 0 = e₀ := Subtype.ext he₀.symm
  rw [← (cubicProjection_covering.eq_liftPath_iff' hlift).mpr ⟨hZ,hZ0⟩]
  rfl



noncomputable def sheetVal (k : Fin 3) : ℂ := (k.val : ℂ)-1

theorem sheet_coeff (k : Fin 3) : coeffMap (-1,sheetVal k) = cubicBase.val := by
  fin_cases k <;> norm_num [sheetVal, cubicBase, coeffMap]

noncomputable def sheet (k : Fin 3) : CubicRootSpace :=
  ⟨(-1,sheetVal k), by change coeffMap _ ∈ DiscCompl; rw [sheet_coeff]; exact cubicBase.prop⟩

@[simp] theorem sheet_projection (k : Fin 3) : cubicProjection (sheet k) = cubicBase :=
  Subtype.ext (sheet_coeff k)

noncomputable def zLeft (k : Fin 3) : ContinuousMap unitInterval ℂ :=
  ⟨fun t => if k = 0 then (-1-rot t)/2 else if k = 1 then (-1+rot t)/2 else 1,
    by
      split_ifs
      · exact (continuous_const.sub rot_cont).div_const _
      · exact (continuous_const.add rot_cont).div_const _
      · exact continuous_const⟩

noncomputable def zRight (k : Fin 3) : ContinuousMap unitInterval ℂ :=
  ⟨fun t => if k = 0 then -1 else if k = 1 then (1-rot t)/2 else (1+rot t)/2,
    by
      split_ifs
      · exact continuous_const
      · exact (continuous_const.sub rot_cont).div_const _
      · exact (continuous_const.add rot_cont).div_const _⟩

def swapLeft (k : Fin 3) : Fin 3 := if k = 0 then 1 else if k = 1 then 0 else 2
def swapRight (k : Fin 3) : Fin 3 := if k = 0 then 0 else if k = 1 then 2 else 1

noncomputable abbrev γL := coeffLoop 1 (by norm_num)
noncomputable abbrev γR := coeffLoop (-1) (by norm_num)

theorem lift_left_endpoint (k : Fin 3) (h : γL 0 = cubicProjection (sheet k)) :
    cubicProjection_covering.liftPath γL.toContinuousMap (sheet k) h 1 = sheet (swapLeft k) := by
  apply Subtype.ext
  rw [lift_explicit γL.toContinuousMap (zLeft k) ?_ _ ?_ h]
  · fin_cases k <;> norm_num [sheet, sheetVal, γL, coeffLoop, qMer, zLeft, swapLeft]
  · intro t
    have hh := leftLift_roots (rot t)
    fin_cases k
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  · fin_cases k <;> norm_num [sheet, sheetVal, γL, coeffLoop, qMer, zLeft]

theorem lift_right_endpoint (k : Fin 3) (h : γR 0 = cubicProjection (sheet k)) :
    cubicProjection_covering.liftPath γR.toContinuousMap (sheet k) h 1 = sheet (swapRight k) := by
  apply Subtype.ext
  rw [lift_explicit γR.toContinuousMap (zRight k) ?_ _ ?_ h]
  · fin_cases k <;> norm_num [sheet, sheetVal, γR, coeffLoop, qMer, zRight, swapRight]
  · intro t
    have hh := rightLift_roots (rot t)
    fin_cases k
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  · fin_cases k <;> norm_num [sheet, sheetVal, γR, coeffLoop, qMer, zRight]



abbrev CubicFiber := cubicProjection ⁻¹' ({cubicBase} : Set DiscCompl)

noncomputable def fiberSheet (k : Fin 3) : CubicFiber :=
  ⟨sheet k, sheet_projection k⟩

theorem cubic_fiber_enum (e : CubicFiber) : ∃ k, e = fiberSheet k := by
  have hh : cubicProjection e.val = cubicBase := e.prop
  have hp : coeffMap e.val.val = (-1,0) := congrArg Subtype.val hh
  have h₁ := congrArg (fun p : ℂ × ℂ => p.1) hp
  have h₂ := congrArg (fun p : ℂ × ℂ => p.2) hp
  change e.val.val.1 = -1 at h₁
  let z := e.val.val.2
  change -z^3 - e.val.val.1*z = 0 at h₂
  rw [h₁] at h₂
  have hz : z*(z-1)*(z+1)=0 := by linear_combination -h₂
  rcases mul_eq_zero.mp hz with hh | hh
  · rcases mul_eq_zero.mp hh with hz0 | hz1
    · refine ⟨1,Subtype.ext (Subtype.ext (Prod.ext h₁ ?_))⟩
      change z = sheetVal 1
      norm_num [sheetVal, hz0]
    · refine ⟨2,Subtype.ext (Subtype.ext (Prod.ext h₁ ?_))⟩
      change z = sheetVal 2
      rw [sub_eq_zero.mp hz1]; norm_num [sheetVal]
  · refine ⟨0,Subtype.ext (Subtype.ext (Prod.ext h₁ ?_))⟩
    change z = sheetVal 0
    rw [add_eq_zero_iff_eq_neg.mp hh]; norm_num [sheetVal]

theorem cubic_mono_left (k : Fin 3) :
    cubicProjection_covering.monodromy (.mk γL) (fiberSheet k) = fiberSheet (swapLeft k) := by
  apply Subtype.ext
  exact lift_left_endpoint k (γL.source.trans (sheet_projection k).symm)

theorem cubic_mono_right (k : Fin 3) :
    cubicProjection_covering.monodromy (.mk γR) (fiberSheet k) = fiberSheet (swapRight k) := by
  apply Subtype.ext
  exact lift_right_endpoint k (γR.source.trans (sheet_projection k).symm)

theorem cubic_mono_right_reverse (k : Fin 3) :
    cubicProjection_covering.monodromy (.mk γR.symm) (fiberSheet k) = fiberSheet (swapRight k) := by
  have hcancel (j : Fin 3) : swapRight (swapRight j) = j := by fin_cases j <;> decide
  have heq : (Path.Homotopic.Quotient.mk γR).trans (.mk γR.symm)
      = Path.Homotopic.Quotient.refl cubicBase :=
    (Path.Homotopic.Quotient.eq).2 ⟨(Path.Homotopy.reflTransSymm γR).symm⟩
  have h := congrArg (fun cl => cubicProjection_covering.monodromy cl (fiberSheet (swapRight k))) heq
  simpa only [IsCoveringMap.monodromy_trans_apply, cubic_mono_right, hcancel,
    IsCoveringMap.monodromy_refl, id_eq] using h

theorem cubic_mono_nofix (e : CubicFiber) :
    cubicProjection_covering.monodromy ((Path.Homotopic.Quotient.mk γL).trans
      (.mk γR.symm)) e ≠ e := by
  obtain ⟨k,rfl⟩ := cubic_fiber_enum e
  rw [IsCoveringMap.monodromy_trans_apply, cubic_mono_left, cubic_mono_right_reverse]
  intro h
  have eq := congrArg (fun e : CubicFiber => e.val.val.2) h
  change sheetVal (swapRight (swapLeft k)) = sheetVal k at eq
  have hh : swapRight (swapLeft k) ≠ k := by fin_cases k <;> decide
  apply hh
  apply Fin.ext
  unfold sheetVal at eq
  have hc : ((swapRight (swapLeft k)).val : ℂ) = (k.val : ℂ) := by linear_combination eq
  exact_mod_cast hc


end CubicMeridians


section TrefoilChart

noncomputable def weight (p : ℂ × ℂ) : ℝ := ‖p.1‖^3 + ‖p.2‖^2
noncomputable def trefoilPoint (z : ℂ) : ℂ × ℂ := (-3*z^2, 2*z^3)

theorem weight_trefoilPoint (z : ℂ) : weight (trefoilPoint z) = 31*‖z‖^6 := by
  simp [weight, trefoilPoint, norm_pow]
  ring

theorem trefoilPoint_description (p : ℂ × ℂ) :
    4*p.1^3+27*p.2^2 = 0 ↔ ∃ z, trefoilPoint z = p := by
  constructor
  · intro h
    obtain ⟨z,hp,hd⟩ := (repeated_root p.1 p.2).mpr h
    have ha : p.1 = -3*z^2 := by linear_combination hd
    rw [ha] at hp
    have hb : p.2 = 2*z^3 := by linear_combination hp
    exact ⟨z,Prod.ext ha.symm hb.symm⟩
  · rintro ⟨z,rfl⟩
    unfold trefoilPoint
    ring

theorem trefoilPoint_inj : Function.Injective trefoilPoint := by
  intro z w h
  have h₂ := congrArg Prod.fst h
  have h₃ := congrArg Prod.snd h
  change -3*z^2 = -3*w^2 at h₂
  change 2*z^3 = 2*w^3 at h₃
  by_cases hz : z = 0
  · subst z
    have hh : -3 * w^2 = 0 := by linear_combination -h₂
    rcases mul_eq_zero.mp hh with hconst | hw
    · norm_num at hconst
    · by_contra h
      exact pow_ne_zero 2 (Ne.symm h) hw
  · have hw : z^2 * (z - w) = 0 := by linear_combination (1/2 : ℂ)*h₃ + (w/3 : ℂ)*h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hz))

noncomputable def chartTuple (u b : ℂ) : ℂ × ℂ := (-3*u^2,u^3*b)

theorem chartTuple_disc (u b : ℂ) (hu : u ≠ 0) :
    4*(chartTuple u b).1^3+27*(chartTuple u b).2^2 = 0 ↔ b = 2 ∨ b = -2 := by
  have H : 4*(chartTuple u b).1^3+27*(chartTuple u b).2^2 =
      (27*u^6)*(b-2)*(b+2) := by unfold chartTuple; ring
  have h : 27*u^6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hu)
  rw [H, mul_eq_zero, mul_eq_zero, or_assoc, sub_eq_zero, add_eq_zero_iff_eq_neg]
  simp [h]

end TrefoilChart


section TwistedStrip

abbrev StripSpace := ℝ × ℝ × ℝ
noncomputable def stripAngle (s : ℝ) := Real.pi * (s+2) / 4

noncomputable def rotateLayer (φ : ℝ → ℝ) (p : StripSpace) : StripSpace :=
  (p.1, p.2.1 * Real.cos (φ p.1) - p.2.2 * Real.sin (φ p.1),
    p.2.1 * Real.sin (φ p.1) + p.2.2 * Real.cos (φ p.1))

theorem rotateLayer_inverse (φ : ℝ → ℝ) (p : StripSpace) :
    rotateLayer (fun x => -(φ x)) (rotateLayer φ p) = p := by
  have H := Real.sin_sq_add_cos_sq (φ p.1)
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [rotateLayer, Real.cos_neg, Real.sin_neg]
      linear_combination p.2.1 * H
    · simp only [rotateLayer, Real.cos_neg, Real.sin_neg]
      linear_combination p.2.2 * H

noncomputable def stripHomeo (φ : ℝ → ℝ) (hc : Continuous φ) : StripSpace ≃ₜ StripSpace where
  toFun := rotateLayer φ
  invFun := rotateLayer fun x => -(φ x)
  left_inv := rotateLayer_inverse φ
  right_inv := fun p => by simpa only [neg_neg] using rotateLayer_inverse (fun x => -(φ x)) p
  continuous_toFun := by unfold rotateLayer; fun_prop
  continuous_invFun := by unfold rotateLayer; fun_prop

noncomputable def twistedStrip (s t : ℝ) : StripSpace :=
  rotateLayer stripAngle (s,t,0)

theorem twistedStrip_first (s t : ℝ) : (twistedStrip s t).1 = s := rfl

theorem twistedStrip_intersections (s t : ℝ) :
    (((twistedStrip s t).1 = -2 ∨ (twistedStrip s t).1 = 2) ∧
      (twistedStrip s t).2.1 = 0) ↔
    ((s = -2 ∨ s = 2) ∧ t = 0) := by
  unfold twistedStrip rotateLayer
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    rcases hs with rfl | rfl
    · simpa [stripAngle] using h
    · have hp : stripAngle 2 = Real.pi := by unfold stripAngle; ring
      simpa [hp] using h
  · rintro ⟨hs,rfl⟩
    simp [hs]

end TwistedStrip


section FlattenMeridians

noncomputable def flattenQ (c : ℝ) (σ u : ℂ) : ℂ × ℂ :=
  (-(3+(c:ℂ)*u^2)/4, σ*(u^2-1)/4)

theorem flattenQ_disc (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (σ u : ℂ) (hσ : σ^2=1) (hu : ‖u‖=1) : flattenQ c σ u ∈ DiscCompl := by
  intro hz
  change 4*(flattenQ c σ u).1^3 + 27*(flattenQ c σ u).2^2 = 0 at hz
  have hfactor :
      u^2 * (-(c:ℂ)^3*u^4 + (27-9*(c:ℂ)^2)*u^2 -(54+27*(c:ℂ))) = 0 := by
    simp [flattenQ] at hz
    linear_combination 16*hz - 27*(u^2-1)^2*hσ
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have he := (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero _ hne)
  have hi : (-(c:ℂ)^3*u^4 + (27-9*(c:ℂ)^2)*u^2) = (54+27*(c:ℂ)) := sub_eq_zero.mp he
  have h1 : ‖-(c:ℂ)^3*u^4‖ ≤ 1 := by
    rw [norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc0,hu,one_pow,mul_one]
    exact pow_le_one₀ hc0 hc1
  have hcsq : c^2 ≤ 1 := pow_le_one₀ hc0 hc1
  have h2 : ‖(27-9*(c:ℂ)^2)*u^2‖ ≤ 27 := by
    rw [norm_mul, norm_pow, hu, one_pow, mul_one]
    have hbase : (27-9*(c:ℂ)^2) = (((27-9*c^2 : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg c]
  have h3 : 54 ≤ ‖(54+27*(c:ℂ))‖ := by
    have hbase : (54+27*(c:ℂ)) = (((54+27*c : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  have hh := norm_add_le (-(c:ℂ)^3*u^4) ((27-9*(c:ℂ)^2)*u^2)
  rw [hi] at hh
  linarith

noncomputable def flattenFamily (σ : ℂ) (hσ : σ^2=1) :
    ContinuousMap (unitInterval × unitInterval) DiscCompl where
  toFun := fun x =>
    ⟨flattenQ (1-x.1.val) σ (rot x.2),
      flattenQ_disc _ (sub_nonneg.mpr x.1.prop.2) (sub_le_self _ x.1.prop.1)
        _ _ hσ (rot_norm x.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold flattenQ
    unfold rot; fun_prop

theorem flatten_closed (σ : ℂ) (hσ : σ^2=1) (t : unitInterval) :
    flattenFamily σ hσ (t,0) = flattenFamily σ hσ (t,1) ∧
    flattenFamily σ hσ (t,0) = flattenFamily (-σ) (by simpa using hσ) (t,0) := by
  constructor <;> (apply Subtype.ext; simp [flattenFamily, flattenQ])

theorem flatten_start (σ : ℂ) (hσ : σ^2=1) (t : unitInterval) :
    flattenFamily σ hσ (0,t) = coeffLoop σ hσ t := by
  apply Subtype.ext
  simp [flattenFamily, flattenQ, coeffLoop, qMer]

noncomputable def dilate (r : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((r:ℂ)^2*p.1,(r:ℂ)^3*p.2)

theorem dilate_disc (r : ℝ) (hr : r ≠ 0) {p : ℂ × ℂ} (hp : p ∈ DiscCompl) :
    dilate r p ∈ DiscCompl := by
  have he : 4*(dilate r p).1^3 + 27*(dilate r p).2^2
      = (r:ℂ)^6*(4*p.1^3+27*p.2^2) := by unfold dilate; ring
  change 4*(dilate r p).1^3 + 27*(dilate r p).2^2 ≠ 0
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hr)) hp

theorem dilate_meridian (σ u : ℂ) : dilate 2 (flattenQ 0 σ u) = (-3,2*σ*(u^2-1)) := by
  apply Prod.ext <;> norm_num [dilate,flattenQ] <;> try ring

end FlattenMeridians


section CanonicalCircle
abbrev StdCircleComplement := {x : SpinBoundary // x.val.1 ≠ 0}

lemma max_scale_397 (a b r : ℝ) (hr : 0 ≤ r) : max (r*a) (r*b) = r*max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab,max_eq_right (mul_le_mul_of_nonneg_left hab hr)]
  · rw [max_eq_left hba,max_eq_left (mul_le_mul_of_nonneg_left hba hr)]

theorem canonA_pos (x : StdCircleComplement) : 0 < ‖x.val.val.1‖ :=
  norm_pos_iff.mpr x.prop

noncomputable def canonOut (x : StdCircleComplement) : X :=
  (⟨‖x.val.val.1‖⁻¹ • x.val.val.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (canonA_pos x)), inv_mul_cancel₀ (canonA_pos x).ne']⟩,
    ‖x.val.val.1‖⁻¹ • x.val.val.2)

noncomputable def canonScale (y : X) : ℝ := (max 1 ‖y.2‖)⁻¹
theorem canonScale_pos (y : X) : 0 < canonScale y :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))

theorem canonIn_mem (y : X) :
    (canonScale y • y.1.val, canonScale y • y.2) ∈ SpinBoundary := by
  have ha : ‖y.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.prop
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_smul, norm_smul, ha, Real.norm_eq_abs,
    abs_of_pos (canonScale_pos y)]
  rw [max_scale_397 _ _ _ (canonScale_pos y).le]
  exact inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left 1 ‖y.2‖)).ne'

noncomputable def canonIn (y : X) : StdCircleComplement :=
  ⟨⟨(canonScale y • y.1.val, canonScale y • y.2), canonIn_mem y⟩,
    smul_ne_zero (canonScale_pos y).ne' (by
      intro h
      have hh : y.1.val = 0 := h
      have hn : ‖y.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.prop
      simp [hh] at hn)⟩

theorem canonScale_canonOut (x : StdCircleComplement) :
    canonScale (canonOut x) = ‖x.val.val.1‖ := by
  let a : ℝ := ‖x.val.val.1‖
  have h : 0 < a := canonA_pos x
  have hx := mem_sphere_zero_iff_norm.mp x.val.prop
  change max a ‖x.val.val.2‖ = 1 at hx
  change (max 1 ‖a⁻¹ • x.val.val.2‖)⁻¹ = a
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  conv_lhs =>
    arg 1
    arg 1
    rw [← inv_mul_cancel₀ h.ne']
  rw [max_scale_397 _ _ _ (inv_pos.mpr h).le,hx,mul_one,inv_inv]

theorem canonLeft (x : StdCircleComplement) : canonIn (canonOut x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change (canonScale (canonOut x) • (‖x.val.val.1‖⁻¹ • x.val.val.1),
    canonScale (canonOut x) • (‖x.val.val.1‖⁻¹ • x.val.val.2)) = x.val.val
  rw [canonScale_canonOut]
  apply Prod.ext <;>
    simp [smul_smul, mul_inv_cancel₀ (canonA_pos x).ne']

theorem canonRight (y : X) : canonOut (canonIn y) = y := by
  have hdy : ‖y.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.prop
  have hy : ‖canonScale y • y.1.val‖ = canonScale y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (canonScale_pos y), hdy, mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ‖canonScale y • y.1.val‖⁻¹ • (canonScale y • y.1.val) = y.1.val
    rw [hy, smul_smul, inv_mul_cancel₀ (canonScale_pos y).ne', one_smul]
  · change ‖canonScale y • y.1.val‖⁻¹ • (canonScale y • y.2) = y.2
    rw [hy, smul_smul, inv_mul_cancel₀ (canonScale_pos y).ne', one_smul]

theorem canonOut_cont : Continuous canonOut := by
  have hv : Continuous (fun x : StdCircleComplement => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h₁ := continuous_fst.comp hv
  have h₂ := continuous_snd.comp hv
  have hn := h₁.norm.inv₀ (fun x => (canonA_pos x).ne')
  exact ((hn.smul h₁).subtype_mk _).prodMk (hn.smul h₂)

theorem canonIn_cont : Continuous canonIn := by
  have hc : Continuous canonScale := by
    exact (continuous_const.max (continuous_norm.comp continuous_snd)).inv₀ (fun y : X =>
      (zero_lt_one.trans_le (le_max_left 1 ‖y.2‖)).ne')
  have hp : Continuous (fun y : X => (canonScale y • y.1.val, canonScale y • y.2)) :=
    (hc.smul (continuous_subtype_val.comp continuous_fst)).prodMk (hc.smul continuous_snd)
  exact (hp.subtype_mk canonIn_mem).subtype_mk _

noncomputable def canonicalCircleComplement : StdCircleComplement ≃ₜ X where
  toFun := canonOut
  invFun := canonIn
  left_inv := canonLeft
  right_inv := canonRight
  continuous_toFun := canonOut_cont
  continuous_invFun := canonIn_cont

end CanonicalCircle


section WeightSphere

abbrev WeightedSphere := {v : ℂ × ℂ | weight v = 1}
abbrev MaxComplexSphere := Metric.sphere (0 : ℂ × ℂ) 1

theorem weight_cont : Continuous weight := by unfold weight; fun_prop

theorem weighted_compact : IsCompact (WeightedSphere : Set (ℂ × ℂ)) := by
  refine (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
    (isClosed_singleton.preimage weight_cont) ?_
  intro p hp
  change weight p = 1 at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  unfold weight at hp
  apply max_le
  · by_contra! h
    have hh := pow_lt_pow_left₀ h zero_le_one (by norm_num : 3 ≠ 0)
    nlinarith [sq_nonneg ‖p.2‖]
  · by_contra! h
    have hh := pow_lt_pow_left₀ h zero_le_one (by norm_num : 2 ≠ 0)
    nlinarith [pow_nonneg (norm_nonneg p.1) 3]

theorem weighted_ne_zero (x : WeightedSphere) : x.val ≠ 0 := by
  intro h
  have hh := x.prop
  change weight x.val = 1 at hh
  simp [h,weight] at hh

noncomputable def weightToMax (x : WeightedSphere) : MaxComplexSphere :=
  ⟨‖x.val‖⁻¹ • x.val, by
      have hp : 0 < ‖x.val‖ := norm_pos_iff.mpr (weighted_ne_zero x)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']⟩

theorem weightToMax_cont : Continuous weightToMax := by
  let f : WeightedSphere → ℂ × ℂ := Subtype.val
  have hf : Continuous f := continuous_subtype_val
  exact ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (weighted_ne_zero x))).smul hf).subtype_mk _

theorem weight_ray (p : ℂ × ℂ) (r : ℝ) (hr : 0 ≤ r) :
    weight (r • p) = ‖p.1‖^3*r^3 + ‖p.2‖^2*r^2 := by
  unfold weight
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_pow]
  ring

theorem weight_ray_strict (p : ℂ × ℂ) (h : ‖p‖=1) :
    StrictMonoOn (fun r : ℝ => weight (r • p)) (Set.Ici 0) := by
  intro a ha b _ hb
  change weight (a • p) < weight (b • p)
  rw [weight_ray p a ha, weight_ray p b (ha.trans hb.le)]
  have hp : max ‖p.1‖ ‖p.2‖ = 1 := h
  have hag := pow_lt_pow_left₀ hb ha (by norm_num : 3 ≠ 0)
  have hbg := pow_lt_pow_left₀ hb ha (by norm_num : 2 ≠ 0)
  rcases le_total ‖p.1‖ ‖p.2‖ with h12 | h21
  · have hp2 : ‖p.2‖ = 1 := (max_eq_right h12).symm.trans hp
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hag.le (pow_nonneg (norm_nonneg _) _))
      (mul_lt_mul_of_pos_left hbg (by rw [hp2]; positivity))
  · have hp1 : ‖p.1‖ = 1 := (max_eq_left h21).symm.trans hp
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hag (by rw [hp1]; positivity))
      (mul_le_mul_of_nonneg_left hbg.le (pow_nonneg (norm_nonneg _) _))

theorem weightToMax_inj : Function.Injective weightToMax := by
  intro x y he
  let v := (weightToMax x).val
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (weightToMax x).prop
  have hhx : ‖x.val‖ • v = x.val := by
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (weighted_ne_zero x)), one_smul]
  have hhy : ‖y.val‖ • v = y.val := by
    change ‖y.val‖ • (weightToMax x).val = y.val
    rw [he]
    change ‖y.val‖ • (‖y.val‖⁻¹ • y.val) = y.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (weighted_ne_zero y)), one_smul]
  have hyx : weight (‖x.val‖ • v) = weight (‖y.val‖ • v) := by rw [hhx,hhy,x.prop,y.prop]
  have hn : ‖x.val‖ = ‖y.val‖ :=
    (weight_ray_strict v hv).injOn (norm_nonneg _) (norm_nonneg _) hyx
  exact Subtype.ext (hhx.symm.trans (hn ▸ hhy))

theorem weightToMax_surj : Function.Surjective weightToMax := by
  intro y
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.prop
  have hyp : max ‖y.val.1‖ ‖y.val.2‖ = 1 := hy
  have hlarge : 1 ≤ weight y.val := by
    unfold weight
    rcases le_total ‖y.val.1‖ ‖y.val.2‖ with hab | hba
    · rw [(max_eq_right hab).symm.trans hyp, one_pow]
      linarith [pow_nonneg (norm_nonneg y.val.1) 3]
    · rw [(max_eq_left hba).symm.trans hyp, one_pow]
      linarith [sq_nonneg ‖y.val.2‖]
  have hc : Continuous (fun r : ℝ => weight (r • y.val)) := by
    exact weight_cont.comp (continuous_id.smul continuous_const)
  have hzero : weight ((0:ℝ) • y.val) = 0 := by simp [weight]
  have hone : 1 ≤ weight ((1:ℝ) • y.val) := by simpa using hlarge
  obtain ⟨r,hr,hwr⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (weight ((0:ℝ) • y.val)) (weight ((1:ℝ) • y.val)) by
      exact ⟨hzero.symm ▸ zero_le_one, hone⟩)
  change weight (r • y.val) = 1 at hwr
  have hrpos : 0 < r := by
    apply lt_of_le_of_ne hr.1
    intro hh
    rw [← hh,hzero] at hwr
    norm_num at hwr
  refine ⟨⟨r • y.val,hwr⟩,Subtype.ext ?_⟩
  change ‖r • y.val‖⁻¹ • (r • y.val) = y.val
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hy, mul_one, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]

noncomputable def weightSphereEquiv : WeightedSphere ≃ₜ MaxComplexSphere := by
  let : CompactSpace WeightedSphere := isCompact_iff_compactSpace.mp weighted_compact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective weightToMax
    ⟨weightToMax_inj,weightToMax_surj⟩) weightToMax_cont

noncomputable def weightedStdSphere : S 3 ≃ₜ WeightedSphere :=
  (sphereTransport ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).trans
    ((Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv).prodCongr
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)))).trans weightSphereEquiv.symm

end WeightSphere


section RelativeTube

abbrev TubeSource := (ArcParameter × E 2) × E 2
abbrev TubeTarget := ThreeBall × E 2
abbrev TubeBoundarySource := {p : TubeSource | max |p.1.1.val| ‖p.2‖ = 1}
abbrev TubeBoundaryTarget := {p : TubeTarget | max ‖p.1.val‖ ‖p.2‖ = 1}

noncomputable def tubeBoundarySourceHomeo : (SpinDomain × E 2) ≃ₜ TubeBoundarySource where
  toFun := fun p => ⟨((spine p.1,p.2),p.1.val.2), spinDomain_max p.1⟩
  invFun := fun p => (⟨(p.val.1.1.val,p.val.2), by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
      exact p.prop⟩,p.val.1.2)
  left_inv := by
    intro x
    exact Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl
  right_inv := by
    intro x
    exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext rfl) rfl) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((spine.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)
    · exact continuous_snd.comp (continuous_fst.comp continuous_subtype_val)

def tubeBoundaryTargetHomeo : TubeBoundaryTarget ≃ₜ SpinBoundary where
  toFun := fun p => ⟨(p.val.1.val,p.val.2),by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      exact p.prop⟩
  invFun := fun p => ⟨(spinProj p,p.val.2),mem_sphere_zero_iff_norm.mp p.prop⟩
  left_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  right_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact spinProj.continuous.prodMk (continuous_snd.comp continuous_subtype_val)

def unspunTube (g : ContinuousMap (ArcParameter × E 2) ThreeBall) :
    ContinuousMap TubeSource TubeTarget :=
  (g.comp ContinuousMap.fst).prodMk ContinuousMap.snd

theorem max_boundary_change (a a' b : ℝ) (ha : a ≤ 1) (ha' : a' ≤ 1)
    (he : a = 1 ↔ a' = 1) : max a b = 1 ↔ max a' b = 1 := by
  rcases lt_trichotomy b 1 with hb | hb | hb
  · have ll (v : ℝ) : max v b = 1 ↔ v = 1 := by
      rw [max_def]
      split_ifs with h
      · exact ⟨fun he' => False.elim (hb.ne he'), fun hh => False.elim ((hh ▸ h).not_gt hb)⟩
      · rfl
    simpa only [ll] using he
  · rw [hb,max_eq_right ha,max_eq_right ha']
  · rw [max_eq_right (ha.trans hb.le), max_eq_right (ha'.trans hb.le)]

theorem tubeBoundary_preimage (g : ContinuousMap (ArcParameter × E 2) ThreeBall)
    (hg : ∀ p, ‖(g p).val‖ = 1 ↔ |p.1.val| = 1) :
    unspunTube g ⁻¹' TubeBoundaryTarget = TubeBoundarySource := by
  ext p
  change max ‖(g p.1).val‖ ‖p.2‖ = 1 ↔ max |p.1.1.val| ‖p.2‖ = 1
  have hb := (g p.1).prop
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  exact max_boundary_change _ _ _ hb (abs_le.mpr p.1.1.prop) (hg p.1)

noncomputable def tubeSpin (g : ContinuousMap (ArcParameter × E 2) ThreeBall)
    (hg : ∀ p, ‖(g p).val‖ = 1 ↔ |p.1.val| = 1) :
    ContinuousMap (SpinDomain × E 2) SpinBoundary := by
  let d := tubeBoundarySourceHomeo.trans (Homeomorph.setCongr (tubeBoundary_preimage g hg).symm)
  let s : ContinuousMap (SpinDomain × E 2) (unspunTube g ⁻¹' TubeBoundaryTarget) := ⟨d,d.continuous⟩
  let t : ContinuousMap TubeBoundaryTarget SpinBoundary := ⟨tubeBoundaryTargetHomeo,tubeBoundaryTargetHomeo.continuous⟩
  exact t.comp (((unspunTube g).restrictPreimage TubeBoundaryTarget).comp s)

theorem tubeSpin_val (g : ContinuousMap (ArcParameter × E 2) ThreeBall)
    (hg : ∀ p, ‖(g p).val‖ = 1 ↔ |p.1.val| = 1) (x : SpinDomain × E 2) :
    (tubeSpin g hg x).val = ((g (spine x.1,x.2)).val,x.1.val.2) := rfl

theorem tubeSpin_open_embedding (g : ContinuousMap (ArcParameter × E 2) ThreeBall)
    (hg : ∀ p, ‖(g p).val‖ = 1 ↔ |p.1.val| = 1) (he : Topology.IsOpenEmbedding g) :
    Topology.IsOpenEmbedding (tubeSpin g hg) := by
  let d := tubeBoundarySourceHomeo.trans (Homeomorph.setCongr (tubeBoundary_preimage g hg).symm)
  have hu : Topology.IsOpenEmbedding (unspunTube g) := he.prodMap (Homeomorph.refl _).isOpenEmbedding
  exact tubeBoundaryTargetHomeo.isOpenEmbedding.comp
    ((hu.restrictPreimage TubeBoundaryTarget).comp d.isOpenEmbedding)


theorem tubeSpin_null_of_core (L : Set SpinBoundary)
    (g : ContinuousMap (ArcParameter × E 2) ThreeBall)
    (hg : ∀ p, ‖(g p).val‖ = 1 ↔ |p.1.val| = 1)
    (havoid : ∀ x, tubeSpin g hg x ∉ L)
    (core : ContinuousMap SpinDomain (Lᶜ : Set SpinBoundary))
    (hcore : ∀ x, (core x : SpinBoundary) = tubeSpin g hg (x,0))
    (hn : core.Nullhomotopic) :
    ∃ f : ContinuousMap (SpinDomain × E 2) (Lᶜ : Set SpinBoundary),
      (∀ x, (f x : SpinBoundary) = tubeSpin g hg x) ∧ f.Nullhomotopic := by
  let f : ContinuousMap (SpinDomain × E 2) (Lᶜ : Set SpinBoundary) :=
    ⟨fun x => ⟨tubeSpin g hg x,havoid x⟩,(tubeSpin g hg).continuous.subtype_mk havoid⟩
  let shr : ContinuousMap (unitInterval × (SpinDomain × E 2)) (SpinDomain × E 2) :=
    ⟨fun p => (p.2.1, (1-p.1.val) • p.2.2), by fun_prop⟩
  have H : f.Homotopic (core.comp ContinuousMap.fst) := by
    refine ⟨{toContinuousMap := f.comp shr, map_zero_left := ?_, map_one_left := ?_}⟩
    · intro x
      have hh : shr (0,x) = x := by simp [shr]
      change f (shr (0,x)) = f x
      rw [hh]
    · intro x
      change f (shr (1,x)) = core x.1
      have hh : shr (1,x) = (x.1,0) := by simp [shr]
      rw [hh]
      exact Subtype.ext (hcore x.1).symm
  obtain ⟨b,hb⟩ := hn.comp_left (ContinuousMap.fst : ContinuousMap (SpinDomain × E 2) SpinDomain)
  exact ⟨f,fun _ => rfl,⟨b,H.trans hb⟩⟩

end RelativeTube


section RemoveCenter

theorem smooth_surface_avoids_open (f : E 2 → E 3) {Q U : Set (E 2)} (hQ : Q ⊆ U)
    (hU : Convex ℝ U) (hf : ContDiffOn ℝ 1 f U) :
    Dense (f '' Q)ᶜ := by
  apply hf.dense_compl_image_of_dimH_lt_finrank hU hQ
  have hh := (dimH_mono (subset_univ Q)).trans_eq (Real.dimH_univ_eq_finrank (E 2))
  have h₂ : Module.finrank ℝ (E 2) = 2 := by simp [E]
  have h₃ : Module.finrank ℝ (E 3) = 3 := by simp [E]
  rw [h₂] at hh
  rw [h₃]
  exact hh.trans_lt (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def bumpShift (c x : V) : V := x + max 0 (1-‖x‖) • c

omit [NormedSpace ℝ V] in
lemma bump_le (x y : V) :
    |max 0 (1-‖x‖) - max 0 (1-‖y‖)| ≤ ‖x-y‖ := by
  have h := abs_le.mp (abs_norm_sub_norm_le x y)
  rw [max_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [norm_nonneg (x-y)]

lemma bumpShift_approx (c : V) :
    ApproximatesLinearOn (bumpShift c) (ContinuousLinearMap.id ℝ V) Set.univ ‖c‖₊ := by
  intro x _ y _
  change ‖bumpShift c x - bumpShift c y - (x-y)‖ ≤ ‖c‖ * ‖x-y‖
  rw [show bumpShift c x - bumpShift c y - (x-y) =
    (max 0 (1-‖x‖)-max 0 (1-‖y‖)) • c by simp only [bumpShift, sub_smul]; abel]
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (bump_le x y) (norm_nonneg c)

noncomputable def moveBallCenter [CompleteSpace V] [NontrivialTopology V]
    (c : V) (hc : ‖c‖ < 1) : V ≃ₜ V := by
  have H : ApproximatesLinearOn (bumpShift c) ((ContinuousLinearEquiv.refl ℝ V) : V →L[ℝ] V)
      Set.univ ‖c‖₊ := by simpa only [ContinuousLinearEquiv.coe_refl] using bumpShift_approx c
  refine ApproximatesLinearOn.toHomeomorph (bumpShift c) H (Or.inr ?_)
  change ‖c‖₊ < (‖ContinuousLinearMap.id ℝ V‖₊)⁻¹
  rw [ContinuousLinearMap.nnnorm_id, inv_one]
  exact_mod_cast hc

theorem moveBallCenter_apply [CompleteSpace V] [NontrivialTopology V]
    (c : V) (hc : ‖c‖<1) (x : V) :
    moveBallCenter c hc x = bumpShift c x := rfl

theorem moveBallCenter_zero [CompleteSpace V] [NontrivialTopology V]
    (c : V) (hc : ‖c‖<1) : moveBallCenter c hc 0 = c := by
  simp [moveBallCenter_apply, bumpShift]

theorem moveBallCenter_fixed [CompleteSpace V] [NontrivialTopology V]
    (c : V) (hc : ‖c‖<1) (x : V) (hx : 1 ≤ ‖x‖) : moveBallCenter c hc x = x := by
  simp [moveBallCenter_apply, bumpShift, max_eq_left (sub_nonpos.mpr hx)]

theorem moveBallCenter_mem [CompleteSpace V] [NontrivialTopology V]
    (c : V) (hc : ‖c‖<1) (x : V) :
    ‖moveBallCenter c hc x‖ < 1 ↔ ‖x‖ < 1 := by
  by_cases hx : ‖x‖ < 1
  · have h := norm_add_le x ((1-‖x‖) • c)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx)] at h
    rw [moveBallCenter_apply,bumpShift,max_eq_right (sub_nonneg.mpr hx.le)]
    have hlt := mul_lt_mul_of_pos_left hc (sub_pos.mpr hx)
    constructor
    · exact fun _ => hx
    · intro _
      linarith
  · rw [moveBallCenter_fixed c hc x (le_of_not_gt hx)]

end RemoveCenter


section TrefoilEmbedding

abbrev TrefoilSetOnSphere := {p : WeightedSphere | 4*p.val.1^3+27*p.val.2^2=0}

theorem exists_trefoilRadius : ∃ r : ℝ, 0 < r ∧ 31*r^6=1 := by
  let f : ℝ → ℝ := fun r => 31*r^6
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f 1) by norm_num [f])
  change 31*r^6=1 at he
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,he⟩
  intro hh
  rw [← hh] at he
  norm_num at he

noncomputable def trefoilRestriction (r : ℝ) (hr : 0 < r) (hq : 31*r^6=1)
    (z : Metric.sphere (0 : ℂ) r) : TrefoilSetOnSphere :=
  ⟨⟨trefoilPoint z.val, by
      change weight (trefoilPoint z.val) = 1
      rw [weight_trefoilPoint,mem_sphere_zero_iff_norm.mp z.prop,hq]⟩,
    (trefoilPoint_description _).mpr ⟨z.val,rfl⟩⟩

theorem trefoilRestriction_cont (r : ℝ) (hr : 0 < r) (hq : 31*r^6=1) :
    Continuous (trefoilRestriction r hr hq) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  unfold trefoilPoint
  fun_prop

theorem trefoilRestriction_bij (r : ℝ) (hr : 0 < r) (hq : 31*r^6=1) :
    Function.Bijective (trefoilRestriction r hr hq) := by
  constructor
  · intro x y hh
    apply Subtype.ext
    exact trefoilPoint_inj (congrArg (fun p : TrefoilSetOnSphere => p.val.val) hh)
  · intro p
    obtain ⟨z,hz⟩ := (trefoilPoint_description p.val.val).mp p.prop
    have hw : weight (trefoilPoint z) = 1 := hz ▸ p.val.prop
    have hnorm : ‖z‖ = r := by
      apply (pow_left_inj₀ (norm_nonneg z) hr.le (by norm_num : 6 ≠ 0)).mp
      rw [weight_trefoilPoint] at hw
      linarith
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr hnorm⟩,Subtype.ext (Subtype.ext hz)⟩

noncomputable def trefoilHomeo (r : ℝ) (hr : 0 < r) (hq : 31*r^6=1) :
    Metric.sphere (0 : ℂ) r ≃ₜ TrefoilSetOnSphere :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (trefoilRestriction_bij r hr hq)) (trefoilRestriction_cont r hr hq)

end TrefoilEmbedding


section TubeCoordinates

noncomputable def torusSwitch : Circle × Circle ≃ₜ Circle × Circle where
  toFun := fun p => (p.1^2 * p.2, p.1^3 * p.2)
  invFun := fun p => (p.2 / p.1, p.1^3 / p.2^2)
  left_inv := by
    intro p
    apply Prod.ext <;> apply Circle.ext <;>
      simp only [Circle.coe_mul,Circle.coe_div,Circle.coe_pow] <;>
      field_simp [Circle.coe_ne_zero] <;> ring
  right_inv := by
    intro p
    apply Prod.ext <;> apply Circle.ext <;>
      simp only [Circle.coe_mul,Circle.coe_div,Circle.coe_pow] <;>
      field_simp [Circle.coe_ne_zero] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev TubeHeight := Set.Ioo (0:ℝ) 1

noncomputable def ampA (r : TubeHeight) : ℝ := (1-r.val) ^ (1/3 : ℝ)
noncomputable def ampB (r : TubeHeight) : ℝ := Real.sqrt r.val

theorem ampA_pos (r : TubeHeight) : 0 < ampA r :=
  Real.rpow_pos_of_pos (sub_pos.mpr r.prop.2) _
theorem ampB_pos (r : TubeHeight) : 0 < ampB r := Real.sqrt_pos_of_pos r.prop.1

theorem ampA_cube (r : TubeHeight) : ampA r ^ 3 = 1-r.val := by
  rw [ampA, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr r.prop.2.le)]
  norm_num

theorem ampB_sq (r : TubeHeight) : ampB r ^ 2 = r.val :=
  Real.sq_sqrt r.prop.1.le

noncomputable def tubePoint (p : Circle × Circle × TubeHeight) : ℂ × ℂ :=
  (-(ampA p.2.2 : ℂ) * p.1, (ampB p.2.2 : ℂ) * p.2.1)

theorem tubePoint_mem (p : Circle × Circle × TubeHeight) : weight (tubePoint p) = 1 := by
  unfold weight tubePoint
  rw [norm_mul,norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, norm_neg,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (ampA_pos p.2.2), abs_of_pos (ampB_pos p.2.2),
    ampA_cube, ampB_sq]
  ring

noncomputable def knotTubePoint (p : Circle × Circle × TubeHeight) : ℂ × ℂ :=
  tubePoint ((torusSwitch (p.1,p.2.1)).1,(torusSwitch (p.1,p.2.1)).2,p.2.2)

theorem knotTubePoint_disc (w δ : Circle) (r : TubeHeight) :
    (4*(knotTubePoint (w,δ,r)).1^3 + 27*(knotTubePoint (w,δ,r)).2^2 = 0) ↔
    (δ = 1 ∧ r.val = 4/31) := by
  have ha : (ampA r : ℂ)^3 = (1:ℂ)-r.val := by exact_mod_cast ampA_cube r
  have hb : (ampB r : ℂ)^2 = r.val := by exact_mod_cast ampB_sq r
  have he : 4*(knotTubePoint (w,δ,r)).1^3 + 27*(knotTubePoint (w,δ,r)).2^2 =
      (w:ℂ)^6*(δ:ℂ)^2*(-4*(1-(r.val:ℂ))*δ + 27*r.val) := by
    simp [knotTubePoint,tubePoint,torusSwitch]
    linear_combination -4*(w:ℂ)^6*(δ:ℂ)^3*ha + 27*(w:ℂ)^6*(δ:ℂ)^2*hb
  rw [he, mul_eq_zero]
  simp only [mul_ne_zero (pow_ne_zero _ w.coe_ne_zero) (pow_ne_zero _ δ.coe_ne_zero), false_or]
  constructor
  · intro h
    have hd : (4*(1-(r.val:ℂ))*(δ:ℂ)) = 27*r.val := by linear_combination -h
    have hn := congrArg norm hd
    have hh : (1-(r.val:ℂ)) = ((1-r.val : ℝ):ℂ) := by push_cast; rfl
    rw [norm_mul,norm_mul,Circle.norm_coe,mul_one,norm_mul,
      show ‖(4:ℂ)‖=4 by norm_num, show ‖(27:ℂ)‖=27 by norm_num, hh,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr r.prop.2),abs_of_pos r.prop.1] at hn
    have hr : r.val = 4/31 := by linarith
    have hrc : (r.val:ℂ) = 4/31 := by simpa using congrArg Complex.ofReal hr
    rw [hrc] at hd
    refine ⟨Circle.ext ?_,hr⟩
    simp only [Circle.coe_one]
    linear_combination (31/108 : ℂ)*hd
  · rintro ⟨rfl,hr⟩
    have hh : (r.val : ℂ) = 4/31 := by simpa using congrArg Complex.ofReal hr
    rw [hh,Circle.coe_one]
    norm_num

end TubeCoordinates


section TubePolar

abbrev WeightedOpen := {p : WeightedSphere // p.val.1 ≠ 0 ∧ p.val.2 ≠ 0}

noncomputable def phaseOf (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

theorem phase_unscale (z : ℂ) (hz : z ≠ 0) : ‖z‖ • (phaseOf z hz).val = z := by
  simp only [phaseOf,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem phase_rescale (u : Circle) (a : ℝ) (ha : 0 < a) (hn : a • u.val ≠ 0) :
    phaseOf (a • u.val) hn = u := by
  apply Circle.ext
  change ‖a • u.val‖⁻¹ • (a • u.val) = u.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,Circle.norm_coe,mul_one,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

theorem phase_cont {A : Type*} [TopologicalSpace A] (z : A → ℂ) (hz : ∀ x,z x ≠ 0)
    (h : Continuous z) : Continuous (fun x => phaseOf (z x) (hz x)) := by
  exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hz x))).smul h).subtype_mk _

theorem weighted_height (x : WeightedOpen) : ‖x.val.val.2‖^2 ∈ TubeHeight := by
  have h₁ := norm_pos_iff.mpr x.prop.1
  have h₂ := norm_pos_iff.mpr x.prop.2
  have hw : weight x.val.val = 1 := x.val.prop
  unfold weight at hw
  refine ⟨pow_pos h₂ _,?_⟩
  linarith [pow_pos h₁ 3]

noncomputable def toTubePolar (x : WeightedOpen) : Circle × Circle × TubeHeight :=
  (phaseOf (-x.val.val.1) (neg_ne_zero.mpr x.prop.1),
    phaseOf x.val.val.2 x.prop.2, ⟨‖x.val.val.2‖^2,weighted_height x⟩)

theorem nonzeroTubePoint (q : Circle × Circle × TubeHeight) :
    (tubePoint q).1 ≠ 0 ∧ (tubePoint q).2 ≠ 0 := by
  unfold tubePoint
  exact ⟨mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ampA_pos q.2.2).ne'))
    q.1.coe_ne_zero, mul_ne_zero (Complex.ofReal_ne_zero.mpr (ampB_pos q.2.2).ne') q.2.1.coe_ne_zero⟩

noncomputable def fromTubePolar (p : Circle × Circle × TubeHeight) : WeightedOpen :=
  ⟨⟨tubePoint p,tubePoint_mem p⟩,nonzeroTubePoint p⟩

theorem tubePolar_left (x : WeightedOpen) : fromTubePolar (toTubePolar x) = x := by
  let h : TubeHeight := ⟨‖x.val.val.2‖^2,weighted_height x⟩
  have hp : weight x.val.val = 1 := x.val.prop
  unfold weight at hp
  have ha : ampA h = ‖x.val.val.1‖ := by
    apply (pow_left_inj₀ (ampA_pos h).le (norm_nonneg _) (by norm_num : 3≠0)).mp
    rw [ampA_cube]
    change 1-‖x.val.val.2‖^2 = ‖x.val.val.1‖^3
    linarith
  have hb : ampB h = ‖x.val.val.2‖ := by
    apply (pow_left_inj₀ (ampB_pos h).le (norm_nonneg _) (by norm_num : 2≠0)).mp
    exact ampB_sq h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change -(ampA h : ℂ)*(phaseOf (-x.val.val.1) (neg_ne_zero.mpr x.prop.1)).val = x.val.val.1
    rw [ha,neg_mul]
    have hpa := phase_unscale (-x.val.val.1) (neg_ne_zero.mpr x.prop.1)
    rw [norm_neg] at hpa
    change ‖x.val.val.1‖ • (phaseOf (-x.val.val.1) (neg_ne_zero.mpr x.prop.1)).val = -x.val.val.1 at hpa
    change -(‖x.val.val.1‖ • (phaseOf (-x.val.val.1) (neg_ne_zero.mpr x.prop.1)).val) = x.val.val.1
    simp [hpa]
  · change ampB h • (phaseOf x.val.val.2 x.prop.2).val = x.val.val.2
    exact hb ▸ phase_unscale _ _

theorem tubePolar_right (p : Circle × Circle × TubeHeight) : toTubePolar (fromTubePolar p) = p := by
  apply Prod.ext
  · change phaseOf (-( -(ampA p.2.2:ℂ)*p.1.val)) (neg_ne_zero.mpr (nonzeroTubePoint p).1) = p.1
    convert phase_rescale p.1 (ampA p.2.2) (ampA_pos p.2.2) (by
      exact smul_ne_zero (ampA_pos p.2.2).ne' p.1.coe_ne_zero) using 1
    simp
  · apply Prod.ext
    · change phaseOf (ampB p.2.2 • p.2.1.val) (nonzeroTubePoint p).2 = p.2.1
      exact phase_rescale _ _ (ampB_pos _) _
    · apply Subtype.ext
      change ‖(ampB p.2.2 : ℂ)*p.2.1.val‖^2 = p.2.2.val
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (ampB_pos _),ampB_sq]

theorem ampA_cont : Continuous ampA := by
  unfold ampA
  exact (continuous_const.sub continuous_subtype_val).rpow_const (fun _ => Or.inr (by norm_num))
theorem ampB_cont : Continuous ampB := Real.continuous_sqrt.comp continuous_subtype_val

theorem toTubePolar_cont : Continuous toTubePolar := by
  have hv : Continuous (fun p : WeightedOpen => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (phase_cont _ (fun p => neg_ne_zero.mpr p.prop.1) (continuous_fst.comp hv).neg).prodMk
    ((phase_cont _ (fun p => p.prop.2) (continuous_snd.comp hv)).prodMk
      (((continuous_snd.comp hv).norm.pow 2).subtype_mk weighted_height))

theorem tubePoint_cont : Continuous tubePoint := by
  have hR : Continuous (fun p : Circle × Circle × TubeHeight => p.2.2) :=
    continuous_snd.comp continuous_snd
  have ha := Complex.continuous_ofReal.comp (ampA_cont.comp hR)
  have hb := Complex.continuous_ofReal.comp (ampB_cont.comp hR)
  have hu : Continuous (fun p : Circle × Circle × TubeHeight => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : Circle × Circle × TubeHeight => p.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  exact (ha.neg.mul hu).prodMk (hb.mul hv)

noncomputable def polarTubeHomeo : WeightedOpen ≃ₜ (Circle × Circle × TubeHeight) where
  toFun := toTubePolar
  invFun := fromTubePolar
  left_inv := tubePolar_left
  right_inv := tubePolar_right
  continuous_toFun := toTubePolar_cont
  continuous_invFun := (tubePoint_cont.subtype_mk tubePoint_mem).subtype_mk nonzeroTubePoint

end TubePolar

section StripHomotopy

noncomputable def stripFactor (σ : ℝ) (c : unitInterval) (s : ℝ) :=
  (1-c.val)*Real.cos (stripAngle s) + c.val*σ

theorem stripFactor_left (c : unitInterval) : stripFactor 1 c (-2) = 1 := by
  simp [stripFactor,stripAngle]

theorem stripFactor_right (c : unitInterval) : stripFactor (-1) c 2 = -1 := by
  have hp : stripAngle 2 = Real.pi := by unfold stripAngle; ring
  simp [stripFactor,hp]
  ring

noncomputable def stripBeta (σ : ℝ) (c : unitInterval) (s t : ℝ) : ℂ :=
  ⟨s,t*stripFactor σ c s⟩

theorem stripBeta_ne (σ : ℝ) (c : unitInterval) (s t : ℝ)
    (hs : (σ=1 ∧ s≤0) ∨ (σ= -1 ∧ 0≤s))
    (ht : (s= -2 ∨ s=2) → t ≠ 0) :
    stripBeta σ c s t ≠ 2 ∧ stripBeta σ c s t ≠ -2 := by
  constructor
  · intro h
    have hr : s=2 := by simpa [stripBeta] using congrArg Complex.re h
    have hi : t*stripFactor σ c s=0 := by simpa [stripBeta] using congrArg Complex.im h
    rcases hs with ⟨_,hz⟩ | ⟨rfl,_⟩
    · linarith
    · rw [hr,stripFactor_right] at hi
      exact ht (Or.inr hr) (by linarith)
  · intro h
    have hr : s= -2 := by simpa [stripBeta] using congrArg Complex.re h
    have hi : t*stripFactor σ c s=0 := by simpa [stripBeta] using congrArg Complex.im h
    rcases hs with ⟨rfl,_⟩ | ⟨_,hz⟩
    · rw [hr,stripFactor_left,mul_one] at hi
      exact ht (Or.inl hr) hi
    · linarith

noncomputable def stripU (c : unitInterval) (s t : ℝ) : ℂ :=
  Complex.exp (((((1-c.val)*t*Real.sin (stripAngle s)/100):ℝ):ℂ)*Complex.I)

noncomputable def stripCoeff (σ : ℝ) (c : unitInterval) (s t : ℝ) : ℂ × ℂ :=
  chartTuple (stripU c s t) (stripBeta σ c s t)

theorem stripCoeff_avoid (σ : ℝ) (c : unitInterval) (s t : ℝ)
    (hs : (σ=1 ∧ s≤0) ∨ (σ= -1 ∧ 0≤s))
    (ht : (s= -2 ∨ s=2) → t ≠ 0) :
    stripCoeff σ c s t ∈ DiscCompl := by
  change ¬(4*(chartTuple (stripU c s t) (stripBeta σ c s t)).1^3+
      27*(chartTuple (stripU c s t) (stripBeta σ c s t)).2^2 = 0)
  have hu : stripU c s t ≠ 0 := Complex.exp_ne_zero _
  rw [chartTuple_disc _ _ hu]
  exact not_or.mpr (stripBeta_ne σ c s t hs ht)

theorem stripCoeff_cont (σ : ℝ) :
    Continuous (fun p : unitInterval × ℝ × ℝ => stripCoeff σ p.1 p.2.1 p.2.2) := by
  have hh : ∀ s v : ℝ, (⟨s,v⟩ : ℂ) = (s:ℂ)+(v:ℂ)*Complex.I := by
    intro s v
    apply Complex.ext <;> simp
  unfold stripCoeff chartTuple stripU stripBeta stripFactor stripAngle
  simp only [hh]
  fun_prop

theorem stripCoeff_planar (σ s t : ℝ) : stripCoeff σ 1 s t = (-3,⟨s,t*σ⟩) := by
  simp [stripCoeff,stripBeta,stripFactor,stripU,chartTuple]

end StripHomotopy


section StripNormalization
noncomputable def normDiscScale (p : DiscCompl) : ℝ :=
  (weight p.val) ^ (-1/6 : ℝ)

theorem disc_weight_pos (p : DiscCompl) : 0 < weight p.val := by
  have hp : 0 ≤ weight p.val := by unfold weight; positivity
  refine lt_of_le_of_ne hp (Ne.symm ?_)
  intro hh
  have h1 : 0 ≤ ‖p.val.1‖^3 := by positivity
  have h2 : 0 ≤ ‖p.val.2‖^2 := by positivity
  change ‖p.val.1‖^3 + ‖p.val.2‖^2 = 0 at hh
  have h1z : p.val.1=0 := norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (by linarith))
  have h2z : p.val.2=0 := norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by linarith))
  exact p.prop (by change 4*p.val.1^3+27*p.val.2^2=0; simp [h1z,h2z])

theorem normDiscScale_pos (p : DiscCompl) : 0 < normDiscScale p :=
  Real.rpow_pos_of_pos (disc_weight_pos p) _

theorem weight_dilate (p : ℂ × ℂ) (r : ℝ) (hr : 0 ≤ r) :
    weight (dilate r p)=r^6*weight p := by
  simp only [weight,dilate,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  ring

theorem normDiscScale_pow (p : DiscCompl) : normDiscScale p ^ 6 = (weight p.val)⁻¹ := by
  rw [normDiscScale, ← Real.rpow_mul_natCast (disc_weight_pos p).le]
  norm_num [Real.rpow_neg_one]

abbrev WeightDiscCompl := {p : WeightedSphere // p.val ∈ DiscCompl}

noncomputable def normDisc (p : DiscCompl) : WeightDiscCompl :=
  ⟨⟨dilate (normDiscScale p) p.val, by
    change weight (dilate (normDiscScale p) p.val) = 1
    rw [weight_dilate _ _ (normDiscScale_pos p).le, normDiscScale_pow]
    exact inv_mul_cancel₀ (disc_weight_pos p).ne'⟩,
    dilate_disc _ (normDiscScale_pos p).ne' p.prop⟩

theorem normDisc_cont : Continuous normDisc := by
  have hh : Continuous normDiscScale :=
    (weight_cont.comp continuous_subtype_val).rpow_const (fun p => Or.inl (disc_weight_pos p).ne')
  have hh' : Continuous (fun p : DiscCompl => dilate (normDiscScale p) p.val) := by
    unfold dilate
    fun_prop
  exact (hh'.subtype_mk _).subtype_mk _

end StripNormalization


section ArcCap
noncomputable def capHeight (θ : ℝ) : ℝ :=
  (27/31)*Real.cos (2*θ)+(4/31)*Real.cos (3*θ)

theorem capHeight_even (θ : ℝ) : capHeight (-θ) = capHeight θ := by
  unfold capHeight
  simp [mul_neg,Real.cos_neg]

theorem capHeight_local_strict : StrictAntiOn capHeight (Set.Icc 0 (Real.pi/3)) := by
  intro x hx y hy hxy
  have a : Real.cos (2*y) < Real.cos (2*x) :=
    Real.strictAntiOn_cos ⟨by linarith [hx.1],by linarith [hx.2,Real.pi_pos]⟩
      ⟨by linarith [hy.1],by linarith [hy.2,Real.pi_pos]⟩ (by linarith)
  have b : Real.cos (3*y) < Real.cos (3*x) :=
    Real.strictAntiOn_cos ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)
  unfold capHeight
  linarith

theorem capHeight_at_zero : capHeight 0 = 1 := by
  norm_num [capHeight]

theorem capHeight_max_unique (θ : ℝ) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    capHeight θ=1 ↔ θ=0 := by
  refine ⟨fun h => ?_, fun h => h ▸ capHeight_at_zero⟩
  unfold capHeight at h
  have a := Real.cos_le_one (2*θ)
  have b := Real.cos_le_one (3*θ)
  have a' : Real.cos (2*θ)=1 := by linarith
  have b' : Real.cos (3*θ)=1 := by linarith
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff (2*θ)).mp a'
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff (3*θ)).mp b'
  have hz : θ = ((n-m : ℤ):ℝ)*(2*Real.pi) := by push_cast; linarith
  have hnz : (n-m : ℤ) = 0 := by
    by_contra he
    rcases lt_or_gt_of_ne he with hl|hg
    · have hl' : (n-m : ℤ) ≤ -1 := by omega
      have hs : ((n-m : ℤ):ℝ) ≤ -1 := by exact_mod_cast hl'
      nlinarith [hθ.1, Real.pi_pos]
    · have hg' : (1:ℤ) ≤ n-m := by omega
      have hs : (1:ℝ) ≤ ((n-m : ℤ):ℝ) := by exact_mod_cast hg'
      nlinarith [hθ.2, Real.pi_pos]
  rw [hnz,Int.cast_zero,zero_mul] at hz
  exact hz

end ArcCap


section RoundMeridian
noncomputable def squareGauge (z : Circle) := max |z.val.re| |z.val.im|

theorem squareGauge_pos (z : Circle) : 0 < squareGauge z := by
  have hn := Circle.norm_coe z
  by_contra! hh
  unfold squareGauge at hh
  have hr : z.val.re = 0 := abs_eq_zero.mp (le_antisymm ((max_le_iff.mp hh).1) (abs_nonneg _))
  have hi : z.val.im = 0 := abs_eq_zero.mp (le_antisymm ((max_le_iff.mp hh).2) (abs_nonneg _))
  have hz : z.val=(0:ℂ) := by exact Complex.ext (by simpa using hr) (by simpa using hi)
  simp [hz] at hn

noncomputable def rectMeridian (σ ε : ℝ) (c : unitInterval) (z : Circle) : ℂ :=
  ⟨2*σ+2*(((1-c.val)/(squareGauge z))+c.val)*z.val.re,
    (((1-c.val)*ε/(squareGauge z))+c.val*2)*z.val.im⟩

theorem rect_moved_pos (z : Circle) (c : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    0 < ((1-c.val)*ε/squareGauge z)+c.val*2 := by
  have h0 : 0 ≤ 1-c.val := sub_nonneg.mpr c.prop.2
  rcases eq_or_lt_of_le c.prop.1 with hh | hh
  · have hh' : c.val = 0 := hh.symm
    rw [hh']; simp
    exact div_pos hε (squareGauge_pos _)
  · exact add_pos_of_nonneg_of_pos (by positivity [squareGauge_pos z]) (by positivity)

theorem rectMeridian_re_bounds (σ ε : ℝ) (c : unitInterval) (z : Circle) :
    |(rectMeridian σ ε c z).re-2*σ| ≤ 2 := by
  have hρ := squareGauge_pos z
  have hn : |z.val.re| ≤ 1 := by rw [← Circle.norm_coe z]; exact Complex.abs_re_le_norm z.val
  have hr : |z.val.re| ≤ squareGauge z := le_max_left _ _
  have hc0 := c.prop.1
  have hc1 : 0 ≤ 1-c.val := sub_nonneg.mpr c.prop.2
  have h : |z.val.re| / squareGauge z ≤ 1 := (div_le_iff₀ hρ).2 (by simpa using hr)
  have hh : ((1-c.val)/squareGauge z+c.val)*|z.val.re| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left h hc1
    have h2 := mul_le_mul_of_nonneg_left hn hc0
    rw [mul_one] at h1 h2
    calc
      _ = (1-c.val)*(|z.val.re|/squareGauge z)+c.val*|z.val.re| := by ring
      _ ≤ 1 := by linarith
  have hpos : 0 ≤ (1-c.val)/squareGauge z+c.val := by positivity
  change |2*σ+2*(((1-c.val)/squareGauge z)+c.val)*z.val.re-2*σ| ≤ 2
  have hrewrite : 2*σ+2*(((1-c.val)/squareGauge z)+c.val)*z.val.re-2*σ
      = 2*(((1-c.val)/squareGauge z)+c.val)*z.val.re := by ring
  rw [hrewrite,abs_mul,abs_mul,abs_of_nonneg hpos,show |(2:ℝ)|=2 by norm_num]
  nlinarith

theorem rectMeridian_ne_center (σ : ℝ) {ε : ℝ} (hε : 0 < ε) (c : unitInterval) (z : Circle) :
    rectMeridian σ ε c z ≠ ((2*σ:ℝ):ℂ) := by
  intro he
  have hre : 2*(((1-c.val)/squareGauge z)+c.val)*z.val.re = 0 := by
    have he' := congrArg Complex.re he
    simp only [rectMeridian,Complex.ofReal_re] at he'
    linarith
  have him : (((1-c.val)*ε/squareGauge z)+c.val*2)*z.val.im = 0 := by
    simpa only [rectMeridian,Complex.ofReal_im] using congrArg Complex.im he
  have ha : 0 < ((1-c.val)/squareGauge z+c.val) := by
    have hρ := squareGauge_pos z
    have hc0 := c.prop.1
    have hc1 : 0 ≤ 1-c.val := sub_nonneg.mpr c.prop.2
    rcases eq_or_lt_of_le hc0 with hh|hh
    · have hh' : c.val=0 := hh.symm
      simpa [hh'] using inv_pos.mpr hρ
    · exact add_pos_of_nonneg_of_pos (div_nonneg hc1 hρ.le) hh
  have hrz := (mul_eq_zero.mp hre).resolve_left (mul_ne_zero (by norm_num) ha.ne')
  have hiz := (mul_eq_zero.mp him).resolve_left (rect_moved_pos _ _ hε).ne'
  have hz : z.val=(0:ℂ) := Complex.ext (by simpa using hrz) (by simpa using hiz)
  exact z.coe_ne_zero hz

theorem rectMeridian_ne_punctures (σ ε : ℝ) (hσ : σ=1 ∨ σ=(-1)) (hε : 0<ε)
    (c : unitInterval) (z : Circle) :
    rectMeridian σ ε c z ≠ 2 ∧ rectMeridian σ ε c z ≠ -2 := by
  have hc := rectMeridian_ne_center σ hε c z
  have hb := rectMeridian_re_bounds σ ε c z
  rcases hσ with rfl | rfl
  · refine ⟨by simpa using hc, fun h => ?_⟩
    simp [h] at hb
    norm_num at hb
  · refine ⟨fun h => ?_, by simpa using hc⟩
    simp [h] at hb
    norm_num at hb

end RoundMeridian


section GluingMeridians
abbrev PClass {Y : Type*} [TopologicalSpace Y] (x y : Y) := Path.Homotopic.Quotient x y

theorem disk_split_pathclass {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (j : PClass a b) (k : PClass a c) (ℓ : PClass c b) (r : PClass b c) :
    ((k.trans ℓ).trans j.symm).trans ((j.trans r).trans k.symm) =
      (k.trans (ℓ.trans r)).trans k.symm := by
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc j.symm j,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem conjugate_nontrivial {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (k : PClass a b) (p : PClass b b) (hp : p ≠ Path.Homotopic.Quotient.refl b) :
    (k.trans p).trans k.symm ≠ Path.Homotopic.Quotient.refl a := by
  intro he
  apply hp
  have he' := congrArg (fun z => (k.symm.trans z).trans k) he
  simpa only [← Path.Homotopic.Quotient.trans_assoc k.symm k p,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] using he'

theorem disk_outer_nontrivial {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (j : PClass a b) (k : PClass a c) (ℓ : PClass c b) (r : PClass b c)
    (h : ((k.trans ℓ).trans j.symm).trans ((j.trans r).trans k.symm) ≠
      Path.Homotopic.Quotient.refl a) :
    ℓ.trans r ≠ Path.Homotopic.Quotient.refl c := by
  intro hh
  apply h
  rw [disk_split_pathclass,hh,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

theorem cubic_meridians_nontrivial :
    (Path.Homotopic.Quotient.mk γL).trans (.mk γR.symm) ≠
      Path.Homotopic.Quotient.refl cubicBase := by
  intro he
  apply cubic_mono_nofix (fiberSheet 0)
  rw [he,IsCoveringMap.monodromy_refl,id_eq]

end GluingMeridians


section NormalizeLoop

noncomputable def normInclude : ContinuousMap WeightDiscCompl DiscCompl :=
  ⟨fun p => ⟨p.val.val,p.prop⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def normCM : ContinuousMap DiscCompl WeightDiscCompl :=
  ⟨normDisc,normDisc_cont⟩

theorem normD_base_weight : weight cubicBase.val = 1 := by
  unfold weight cubicBase
  simp

theorem normD_base_scale : normDiscScale cubicBase = 1 := by
  unfold normDiscScale
  rw [normD_base_weight,Real.one_rpow]

theorem dilate_one (p : ℂ × ℂ) : dilate 1 p = p := by
  simp [dilate]

theorem norm_include_base : normInclude (normDisc cubicBase) = cubicBase := by
  apply Subtype.ext
  change dilate (normDiscScale cubicBase) cubicBase.val = cubicBase.val
  rw [normD_base_scale,dilate_one]

noncomputable def interpolatedScale (c : unitInterval) (p : DiscCompl) : ℝ :=
  (1-c.val)+c.val*normDiscScale p

theorem interpolatedScale_pos (c : unitInterval) (p : DiscCompl) :
    0 < interpolatedScale c p := by
  have hp := normDiscScale_pos p
  have h0 : 0 ≤ 1-c.val := sub_nonneg.mpr c.prop.2
  rcases eq_or_lt_of_le c.prop.1 with hh|hh
  · have hz : c.val=0 := hh.symm
    simp [interpolatedScale,hz]
  · exact add_pos_of_nonneg_of_pos h0 (mul_pos hh hp)

noncomputable def normInterpolation : ContinuousMap (unitInterval × DiscCompl) DiscCompl :=
  ⟨fun p => ⟨dilate (interpolatedScale p.1 p.2) p.2.val,
    dilate_disc _ (interpolatedScale_pos p.1 p.2).ne' p.2.prop⟩, by
    have hh : Continuous normDiscScale :=
      (weight_cont.comp continuous_subtype_val).rpow_const (fun p => Or.inl (disc_weight_pos p).ne')
    apply Continuous.subtype_mk
    unfold dilate interpolatedScale
    fun_prop⟩

@[simp] theorem normInterpolation_zero (p : DiscCompl) : normInterpolation (0,p)=p := by
  apply Subtype.ext
  change dilate (interpolatedScale 0 p) p.val = p.val
  simp [interpolatedScale,dilate_one]

@[simp] theorem normInterpolation_one (p : DiscCompl) :
    normInterpolation (1,p)=normInclude (normDisc p) := by
  apply Subtype.ext
  change dilate (interpolatedScale 1 p) p.val = dilate (normDiscScale p) p.val
  simp [interpolatedScale]

@[simp] theorem normInterpolation_base (c : unitInterval) :
    normInterpolation (c,cubicBase)=cubicBase := by
  apply Subtype.ext
  change dilate (interpolatedScale c cubicBase) cubicBase.val = cubicBase.val
  rw [show interpolatedScale c cubicBase=1 by simp [interpolatedScale,normD_base_scale],dilate_one]

noncomputable def normalizeLoopBack (p : Path cubicBase cubicBase) : Path cubicBase cubicBase :=
  ((p.map normDisc_cont).map normInclude.continuous).cast norm_include_base.symm norm_include_base.symm

noncomputable def normalizeLoopHom (p : Path cubicBase cubicBase) :
    Path.Homotopy p (normalizeLoopBack p) where
  toFun x := normInterpolation (x.1,p x.2)
  continuous_toFun := normInterpolation.continuous.comp (continuous_fst.prodMk
    (p.continuous.comp continuous_snd))
  map_zero_left x := normInterpolation_zero (p x)
  map_one_left x := normInterpolation_one (p x)
  prop' c t h := by
    change normInterpolation (c,p t) = p t
    rcases h with h | h
    · rw [h,p.source,normInterpolation_base]
    · rw [Set.mem_singleton_iff] at h
      rw [h,p.target,normInterpolation_base]

theorem normalizeLoop_detects (p : Path cubicBase cubicBase)
    (h : ¬p.Homotopic (Path.refl _)) :
    ¬ (p.map normDisc_cont).Homotopic (Path.refl _) := by
  intro hh
  have hs := (hh.map normInclude).pathCast norm_include_base.symm norm_include_base.symm
  have hconst : (((Path.refl (normDisc cubicBase)).map normInclude.continuous).cast
      norm_include_base.symm norm_include_base.symm) = Path.refl cubicBase := by
    apply Path.ext
    funext t
    exact norm_include_base
  rw [hconst] at hs
  exact h (Path.Homotopic.trans ⟨normalizeLoopHom p⟩ hs)

end NormalizeLoop


section RealizeRoundSphere
abbrev RoundComplexSphere := {p : ℂ × ℂ | ‖p.1‖^2 + ‖p.2‖^2 = 1}

noncomputable def bend (z : ℂ) : ℂ := Real.sqrt ‖z‖ • z

theorem bend_norm_sq (z : ℂ) : ‖bend z‖^2 = ‖z‖^3 := by
  rw [bend,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (norm_nonneg _)]
  ring

theorem bend_inj : Function.Injective bend := by
  intro z w he
  have hn : ‖z‖=‖w‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 3≠0)).mp
    ((bend_norm_sq z).symm.trans (he ▸ bend_norm_sq w))
  by_cases hz : z=0
  · have hw : w=0 := norm_eq_zero.mp (hn.symm.trans (by simp [hz]))
    rw [hz,hw]
  · unfold bend at he
    rw [← hn] at he
    have hnz := (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hz)).ne'
    have hh := congrArg (fun w : ℂ => (Real.sqrt ‖z‖)⁻¹ • w) he
    simpa only [smul_smul,inv_mul_cancel₀ hnz,one_smul] using hh

theorem bend_surj : Function.Surjective bend := by
  intro w
  by_cases hw : w=0
  · exact ⟨0,by simp [bend,hw]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let a := ‖w‖ ^ (-1/3:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have ha3 : a^3 = ‖w‖⁻¹ := by
    unfold a
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num [Real.rpow_neg_one]
  have hsq : (a*Real.sqrt (a*‖w‖))^2=1 := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg ha.le hn.le)]
    calc
      a^2*(a*‖w‖) = a^3*‖w‖ := by ring
      _ = 1 := by rw [ha3,inv_mul_cancel₀ hn.ne']
  have ha' : a*Real.sqrt (a*‖w‖)=1 :=
    (pow_left_inj₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) zero_le_one (by norm_num : 2≠0)).mp
      (by simpa using hsq)
  refine ⟨a • w,?_⟩
  rw [bend,norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul,mul_comm,ha',one_smul]

noncomputable def bendSphere (p : WeightedSphere) : RoundComplexSphere :=
  ⟨(bend p.val.1,p.val.2),by
    change ‖bend p.val.1‖^2 + ‖p.val.2‖^2=1
    rw [bend_norm_sq]
    exact p.prop⟩

noncomputable def roundSphere : WeightedSphere ≃ₜ RoundComplexSphere := by
  let : CompactSpace WeightedSphere := isCompact_iff_compactSpace.mp weighted_compact
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective bendSphere ?_)
  · have hb : Continuous bend := (Real.continuous_sqrt.comp continuous_norm).smul continuous_id
    exact ((hb.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · constructor
    · intro p q h
      have h' : ((bend p.val.1,p.val.2):ℂ × ℂ) = (bend q.val.1,q.val.2) :=
        congrArg Subtype.val h
      apply Subtype.ext
      have ha := congrArg (Prod.fst : ℂ × ℂ → ℂ) h'
      have hb := congrArg (Prod.snd : ℂ × ℂ → ℂ) h'
      exact Prod.ext (bend_inj ha) hb
    · intro p
      obtain ⟨a,ha⟩ := bend_surj p.val.1
      refine ⟨⟨(a,p.val.2),?_⟩,Subtype.ext (Prod.ext ha rfl)⟩
      change ‖a‖^3+‖p.val.2‖^2=1
      rw [← bend_norm_sq,ha]
      exact p.prop

end RealizeRoundSphere


section NormDilate
theorem dilate_comp (a b : ℝ) (p : ℂ × ℂ) :
    dilate a (dilate b p) = dilate (a*b) p := by
  apply Prod.ext <;> simp [dilate] <;> ring

noncomputable def positiveDilate (r : ℝ) (hr : 0 < r) (p : DiscCompl) : DiscCompl :=
  ⟨dilate r p.val, dilate_disc r hr.ne' p.prop⟩

theorem normDisc_posDilate (r : ℝ) (hr : 0 < r) (p : DiscCompl) :
    normDisc (positiveDilate r hr p) = normDisc p := by
  let q := positiveDilate r hr p
  have hw : weight q.val = r^6 * weight p.val := weight_dilate _ _ hr.le
  have hprod : normDiscScale q * r = normDiscScale p := by
    apply (pow_left_inj₀ (mul_nonneg (normDiscScale_pos q).le hr.le)
      (normDiscScale_pos p).le (by norm_num : 6≠0)).mp
    rw [mul_pow,normDiscScale_pow,normDiscScale_pow,hw,mul_inv]
    rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
  apply Subtype.ext
  apply Subtype.ext
  change dilate (normDiscScale q) (dilate r p.val) = dilate (normDiscScale p) p.val
  rw [dilate_comp,hprod]

noncomputable def flattenNormalized (σ : ℂ) (hs : σ^2=1) :
    ContinuousMap (unitInterval × unitInterval) WeightDiscCompl := normCM.comp (flattenFamily σ hs)

theorem norm_base_real (r : ℝ) (hr : 0<r) (p : DiscCompl) (hp : p.val = (-(r:ℂ),0)) :
    normDisc p = normDisc cubicBase := by
  have he : positiveDilate (Real.sqrt r) (Real.sqrt_pos_of_pos hr) cubicBase = p := by
    apply Subtype.ext
    change dilate (Real.sqrt r) cubicBase.val = p.val
    rw [hp]
    apply Prod.ext
    · change ((Real.sqrt r:ℝ):ℂ)^2*(-1)=-(r:ℂ)
      rw [← Complex.ofReal_pow,Real.sq_sqrt hr.le]
      ring
    · simp [dilate,cubicBase]
  rw [← he,normDisc_posDilate]

theorem flatten_norm_closed (σ : ℂ) (hs : σ^2=1) (t : unitInterval) :
    flattenNormalized σ hs (t,0) = normDisc cubicBase ∧
      flattenNormalized σ hs (t,1) = normDisc cubicBase := by
  constructor <;> (change normDisc (flattenFamily σ hs _) = normDisc cubicBase)
  · apply norm_base_real ((4-t.val)/4) (by linarith [t.prop.2])
    apply Prod.ext
    · simp [flattenFamily,flattenQ]
      push_cast
      ring
    · simp [flattenFamily,flattenQ]
  · apply norm_base_real ((4-t.val)/4) (by linarith [t.prop.2])
    apply Prod.ext
    · simp [flattenFamily,flattenQ]
      push_cast
      ring
    · simp [flattenFamily,flattenQ]

theorem flatten_norm_start (σ : ℂ) (hs : σ^2=1) (t : unitInterval) :
    flattenNormalized σ hs (0,t) = normDisc (coeffLoop σ hs t) :=
  congrArg normDisc (flatten_start σ hs t)

end NormDilate


section Threshold
theorem continuous_threshold {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {a b t : ℝ} (hab : a ≤ b) (F : ContinuousMap (P × Set.Icc a b) ℝ)
    (ha : ∀ p, t ≤ F (p,⟨a,left_mem_Icc.mpr hab⟩))
    (hb : ∀ p, F (p,⟨b,right_mem_Icc.mpr hab⟩) ≤ t)
    (hs : ∀ p, StrictAnti (fun x : Set.Icc a b => F (p,x))) :
    ∃ G : ContinuousMap P (Set.Icc a b), ∀ p, F (p,G p)=t := by
  let J := Set.Icc a b
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let L := {x : P × J | F x = t}
  let : CompactSpace L :=
    isCompact_iff_compactSpace.mp (isClosed_eq F.continuous continuous_const).isCompact
  let pr : L → P := fun x => x.val.1
  have hpr : Continuous pr := continuous_fst.comp continuous_subtype_val
  let jₐ : J := ⟨a,left_mem_Icc.mpr hab⟩
  let jᵦ : J := ⟨b,right_mem_Icc.mpr hab⟩
  have hinj : Function.Injective pr := by
    intro x y h
    have h' : x.val.1 = y.val.1 := h
    apply Subtype.ext
    apply Prod.ext h'
    apply (hs x.val.1).injective
    change F (x.val.1,x.val.2) = F (x.val.1,y.val.2)
    have hx : F (x.val.1,x.val.2)=t := x.prop
    have hy : F (y.val.1,y.val.2)=t := y.prop
    rw [hx,h',hy]
  have hsurj : Function.Surjective pr := by
    intro p
    have hcont : Continuous (fun x : J => F (p,x)) :=
      F.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨q,hq⟩ := intermediate_value_univ jᵦ jₐ hcont
      (show t ∈ Set.Icc (F (p,jᵦ)) (F (p,jₐ)) from ⟨hb p,ha p⟩)
    exact ⟨⟨(p,q),hq⟩,rfl⟩
  let e : L ≃ₜ P := Continuous.homeoOfEquivCompactToT2
     (f := Equiv.ofBijective pr ⟨hinj,hsurj⟩) hpr
  refine ⟨⟨fun p => (e.symm p).val.2,
      (continuous_snd.comp continuous_subtype_val).comp e.symm.continuous⟩,?_⟩
  intro p
  have h := (e.symm p).prop
  have hp : (e.symm p).val.1 = p := e.apply_symm_apply p
  change F ((e.symm p).val.1,(e.symm p).val.2)=t at h
  rw [hp] at h
  exact h

end Threshold


section OppositeCrossings
open Filter
open scoped Topology
noncomputable def shiftedArg {A : Type*} (g : A → ℂ) (p : Set A) (x : A) : ℝ := by
  classical
  exact Complex.arg (g x) + if x ∈ p then 2*Real.pi else 0

theorem shifted_arg_glue {A : Type*} {g : A → ℂ} (p : Set A) (x : A)
    (hre : (g x).re < 0)
    (hneg : x ∈ p → (g x).im < 0)
    (hnonneg : x ∉ p → 0 ≤ (g x).im) :
    shiftedArg g p x = Complex.arg (-g x) + Real.pi := by
  classical
  unfold shiftedArg
  by_cases hx : x ∈ p
  · rw [if_pos hx,Complex.arg_neg_eq_arg_add_pi_of_im_neg (hneg hx)]
    ring
  · rw [if_neg hx,add_zero]
    rcases eq_or_lt_of_le (hnonneg hx) with hz|hz
    · have hp : 0 ≤ (-g x).re := by rw [Complex.neg_re]; linarith
      rw [Complex.arg_of_re_nonneg hp, Complex.arg_of_re_neg_of_im_nonneg hre (hnonneg hx)]
      simp [Complex.neg_im,← hz]
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
      ring

theorem shiftedArg_cont {A : Type*} [TopologicalSpace A] {g : A → ℂ}
    (hg : Continuous g) (p cuts : Set A)
    (hs : ∀ x ∉ cuts, g x ∈ Complex.slitPlane)
    (hp : ∀ x ∉ cuts, ∀ᶠ y in 𝓝 x, y ∈ p ↔ x ∈ p)
    (hcross : ∀ x ∈ cuts, (g x).re < 0 ∧
      ∀ᶠ y in 𝓝 x, (y ∈ p → (g y).im < 0) ∧ (y ∉ p → 0 ≤ (g y).im)) :
    Continuous (shiftedArg g p) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ cuts
  · obtain ⟨hre,hcross'⟩ := hcross x hx
    have hneg : -g x ∈ Complex.slitPlane := Or.inl (by rw [Complex.neg_re]; linarith)
    have ht : ContinuousAt (fun y : A => -g y) x := hg.continuousAt.neg
    have harg : ContinuousAt Complex.arg ((fun y : A => -g y) x) :=
      Complex.continuousAt_arg hneg
    have hcn : ContinuousAt (fun y => Complex.arg (-g y) + Real.pi) x :=
      (ContinuousAt.comp' (f:=fun y : A => -g y) harg ht).add continuousAt_const
    apply hcn.congr
    have hre' := ((Complex.continuous_re.comp hg).tendsto x).eventually (gt_mem_nhds hre)
    filter_upwards [hre',hcross'] with y hy hs'
    exact (shifted_arg_glue p y hy hs'.1 hs'.2).symm
  · have hc : ContinuousAt (fun y => Complex.arg (g y) +
          (if x ∈ p then 2*Real.pi else 0)) x :=
      ((Complex.continuousAt_arg (hs x hx)).comp' (hg.continuousAt (x:=x))).add continuousAt_const
    apply hc.congr
    filter_upwards [hp x hx] with y hy
    by_cases h : x ∈ p
    · simp [shiftedArg,h,hy.mpr h]
    · have hy' : y ∉ p := fun hh => h (hy.mp hh)
      simp only [shiftedArg,if_neg h,if_neg hy']

theorem phaseOf_arg (z : ℂ) (hz : z ≠ 0) : Circle.exp (Complex.arg z) = phaseOf z hz := by
  apply Circle.ext
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hh := Complex.norm_mul_exp_arg_mul_I z
  rw [Circle.coe_exp]
  change Complex.exp (↑z.arg*Complex.I) = ‖z‖⁻¹ • z
  calc
    _ = (↑‖z‖ : ℂ)⁻¹ *((↑‖z‖ : ℂ)*Complex.exp (↑z.arg*Complex.I)) := by
      rw [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_mul]
    _ = _ := by rw [hh,Complex.real_smul,Complex.ofReal_inv]

theorem shiftedArg_lifts {A : Type*} {g : A → ℂ} (p : Set A) (x : A) (hz : g x ≠ 0) :
    Circle.exp (shiftedArg g p x) = phaseOf (g x) hz := by
  classical
  unfold shiftedArg
  split_ifs
  · have hp : Circle.exp (2*Real.pi)=1 := by
      apply Circle.ext
      rw [Circle.coe_exp,Circle.coe_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
      exact Complex.exp_two_pi_mul_I
    rw [Circle.exp_add,hp,mul_one,phaseOf_arg]
  · rw [add_zero,phaseOf_arg]

end OppositeCrossings


section SupportedHomeomorph
noncomputable def extendHomeoFun {X : Type*} [TopologicalSpace X] {U : Set X}
    (f : U ≃ₜ U) (x : X) : X := by
  classical
  exact if h : x ∈ U then (f ⟨x,h⟩).val else x

theorem extendHomeoFun_on {X : Type*} [TopologicalSpace X] {U : Set X}
    (f : U ≃ₜ U) (x : U) : extendHomeoFun f x.val = (f x).val := by
  simp [extendHomeoFun,x.prop]

theorem extendHomeoFun_off {X : Type*} [TopologicalSpace X] {U : Set X}
    (f : U ≃ₜ U) {x : X} (hx : x ∉ U) : extendHomeoFun f x=x := by
  simp [extendHomeoFun,hx]

theorem extendHomeoFun_fixed {X : Type*} [TopologicalSpace X] {U K : Set X}
    (f : U ≃ₜ U) (hs : ∀ x : U, x.val ∉ K → f x=x) {x : X} (hx : x∉K) :
    extendHomeoFun f x=x := by
  by_cases hu : x∈U
  · rw [extendHomeoFun_on f (⟨x,hu⟩ : U),hs ⟨x,hu⟩ hx]
  · exact extendHomeoFun_off f hu

theorem extendHomeoFun_cont {X : Type*} [TopologicalSpace X] {U K : Set X}
    (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U)
    (f : U ≃ₜ U) (hs : ∀ x : U, x.val ∉ K → f x=x) :
    Continuous (extendHomeoFun f) := by
  have hcover : U ∪ Kᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x∈K
    · exact Or.inl (hku h)
    · exact Or.inr h
  rw [← continuousOn_univ,← hcover,continuousOn_union_iff_of_isOpen hu hk.isOpen_compl]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp f.continuous using 1
    funext x
    exact extendHomeoFun_on f x
  · exact continuousOn_id.congr (fun _ hx => extendHomeoFun_fixed f hs hx)

theorem extendHomeoFun_inv {X : Type*} [TopologicalSpace X] {U : Set X}
    (f : U ≃ₜ U) (x : X) :
    extendHomeoFun f.symm (extendHomeoFun f x)=x := by
  by_cases hx : x∈U
  · rw [extendHomeoFun_on f (⟨x,hx⟩ : U),extendHomeoFun_on f.symm (f ⟨x,hx⟩),
      f.symm_apply_apply]
  · rw [extendHomeoFun_off f hx,extendHomeoFun_off f.symm hx]

noncomputable def extendHomeo {X : Type*} [TopologicalSpace X] {U K : Set X}
    (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U) (f : U ≃ₜ U)
    (hs : ∀ x : U, x.val ∉ K → f x=x) : X ≃ₜ X where
  toFun := extendHomeoFun f
  invFun := extendHomeoFun f.symm
  left_inv := extendHomeoFun_inv f
  right_inv := extendHomeoFun_inv f.symm
  continuous_toFun := extendHomeoFun_cont hu hk hku f hs
  continuous_invFun := extendHomeoFun_cont hu hk hku f.symm (fun x hx => by
    apply f.injective
    rw [f.apply_symm_apply,hs x hx])

end SupportedHomeomorph


section PreciseCap
theorem sqrtAmpMul_eq (r : TubeHeight) :
    Real.sqrt (ampA r) * ampA r = Real.sqrt (1-r.val) := by
  apply (pow_left_inj₀ (mul_nonneg (Real.sqrt_nonneg _) (ampA_pos r).le)
    (Real.sqrt_nonneg _) (by norm_num : 2≠0)).mp
  rw [mul_pow,Real.sq_sqrt (ampA_pos r).le,Real.sq_sqrt (sub_nonneg.mpr r.prop.2.le)]
  convert ampA_cube r using 1 <;> ring

theorem bend_polarA (u : Circle) (r : TubeHeight) :
    bend (-(ampA r:ℂ)*u.val) = -(Real.sqrt (1-r.val):ℂ)*u.val := by
  have hn : ‖-(ampA r:ℂ)*u.val‖=ampA r := by
    rw [norm_mul,norm_neg,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (ampA_pos r)]
  rw [bend,hn,Complex.real_smul]
  have he : (↑(Real.sqrt (ampA r)):ℂ) * ↑(ampA r) = ↑(Real.sqrt (1-r.val)) := by
    exact_mod_cast sqrtAmpMul_eq r
  rw [← he]
  ring

noncomputable def capCoord (η : ℝ) (r : TubeHeight) (θ : ℝ) : ℝ :=
  Real.sqrt (27/31) * Real.sqrt (1-r.val) * Real.cos (2*θ+η) +
  Real.sqrt (4/31) * Real.sqrt r.val * Real.cos (3*θ+η)

theorem capCoord_monotone (η : ℝ) (r : TubeHeight) {a b : ℝ}
    (h2a : 0 ≤ 2*a+η) (h3a : 0 ≤ 3*a+η)
    (h2b : 2*b+η ≤ Real.pi) (h3b : 3*b+η ≤ Real.pi) :
    StrictAntiOn (capCoord η r) (Set.Icc a b) := by
  intro x hx y hy hxy
  have c2 : Real.cos (2*y+η) < Real.cos (2*x+η) :=
    Real.strictAntiOn_cos ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)
  have c3 : Real.cos (3*y+η) < Real.cos (3*x+η) :=
    Real.strictAntiOn_cos ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)
  have h1 : 0 < Real.sqrt (27/31)*Real.sqrt (1-r.val) :=
    mul_pos (Real.sqrt_pos_of_pos (by norm_num)) (Real.sqrt_pos_of_pos (sub_pos.mpr r.prop.2))
  have h2 : 0 < Real.sqrt (4/31)*Real.sqrt r.val :=
    mul_pos (Real.sqrt_pos_of_pos (by norm_num)) (Real.sqrt_pos_of_pos r.prop.1)
  exact add_lt_add (mul_lt_mul_of_pos_left c2 h1) (mul_lt_mul_of_pos_left c3 h2)

theorem capCoord_reflect (η : ℝ) (r : TubeHeight) (θ : ℝ) :
    capCoord η r (-θ) = capCoord (-η) r θ := by
  unfold capCoord
  rw [show 2*(-θ)+η = -(2*θ-η) by ring,show 3*(-θ)+η = -(3*θ-η) by ring,
    Real.cos_neg,Real.cos_neg]
  rfl

theorem capCoord_exact (θ : ℝ) : capCoord 0 ⟨4/31,by norm_num,by norm_num⟩ θ = capHeight θ := by
  unfold capCoord capHeight
  change Real.sqrt (27/31)*Real.sqrt (1-4/31)*Real.cos (2*θ+0) +
    Real.sqrt (4/31)*Real.sqrt (4/31)*Real.cos (3*θ+0) = _
  rw [show (1-4/31:ℝ)=27/31 by norm_num,Real.mul_self_sqrt (by norm_num),Real.mul_self_sqrt (by norm_num)]
  simp

end PreciseCap


section CoeffLinear
noncomputable def coeffLinear : E 4 ≃L[ℝ] ℂ × ℂ :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).trans
    ((Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv).prodCongr
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv))

theorem coeffLinear_sq (x : E 4) : ‖x‖^2 = ‖(coeffLinear x).1‖^2 + ‖(coeffLinear x).2‖^2 := by
  let y := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2) x
  change ‖x‖^2 = ‖Complex.orthonormalBasisOneI.repr.symm y.1‖^2 +
    ‖Complex.orthonormalBasisOneI.repr.symm y.2‖^2
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin (2+2), (x i)^2) =
    (∑ i : Fin 2, (x (Fin.castAdd 2 i))^2) + (∑ i : Fin 2,(x (Fin.natAdd 2 i))^2)
  exact Fin.sum_univ_add _

noncomputable def coeffStdRound : S 3 ≃ₜ RoundComplexSphere :=
  coeffLinear.toHomeomorph.subtype fun x => by
    change x ∈ Metric.sphere (0 : E 4) 1 ↔ ‖(coeffLinear x).1‖^2+‖(coeffLinear x).2‖^2=1
    rw [mem_sphere_zero_iff_norm,← coeffLinear_sq]
    constructor
    · intro xh; simp [xh]
    · intro hh
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : 2≠0)).mp
      simpa using hh

end CoeffLinear


section StandardCap
open scoped InnerProductSpace
abbrev RoundCap (p : S 3) (h : ℝ) :=
    {x : S 3 | ⟪p.val,x.val⟫_ℝ ≤ h}

theorem cap_pole_excluded (p : S 3) (h : ℝ) (hh : h<1) (x : RoundCap p h) :
    x.val ≠ p := by
  intro he
  have hp := x.prop
  change ⟪p.val,x.val.val⟫_ℝ ≤ h at hp
  rw [he,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p] at hp
  norm_num at hp
  linarith

theorem puncture_symm_inner (p : S 3) (x : E 3) :
    ⟪p.val,((puncture 3 p).symm x).val.val⟫_ℝ = (‖x‖^2-4)/(‖x‖^2+4) := by
  letI : Fact (Module.finrank ℝ (E 4) = 3+1) := ⟨by simp [E]⟩
  change ⟪p.val,((stereographic' 3 p).symm x).val⟫_ℝ = _
  rw [stereographic'_symm_apply]
  dsimp only
  let U : (ℝ ∙ p.val)ᗮ ≃ₗᵢ[ℝ] E 3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere p)).repr
  change ⟪p.val, (‖(U.symm x : E 4)‖^2+4)⁻¹ • (4:ℝ) • (U.symm x : E 4)+
      (‖(U.symm x : E 4)‖^2+4)⁻¹ • (‖(U.symm x : E 4)‖^2-4) • p.val⟫_ℝ = _
  have horth : ⟪p.val,(U.symm x : E 4)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm x).prop
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,horth,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p]
  have hn : ‖(U.symm x : E 4)‖ = ‖x‖ := U.symm.norm_map x
  rw [hn]
  simp [div_eq_mul_inv,mul_comm]

noncomputable def capRadius (h : ℝ) : ℝ := Real.sqrt (4*(1+h)/(1-h))

theorem capRadius_pos (h : ℝ) (hlo : -1<h) (hhi : h<1) : 0<capRadius h :=
  Real.sqrt_pos_of_pos (div_pos (by linarith) (sub_pos.mpr hhi))

theorem puncture_cap_iff (p : S 3) (h : ℝ) (hlo : -1<h) (hhi : h<1) (x : E 3) :
    ⟪p.val,((puncture 3 p).symm x).val.val⟫_ℝ ≤ h ↔ ‖x‖ ≤ capRadius h := by
  rw [puncture_symm_inner,div_le_iff₀ (by positivity)]
  have hR : (capRadius h)^2=4*(1+h)/(1-h) := by
    exact Real.sq_sqrt (div_nonneg (by linarith) (sub_nonneg.mpr hhi.le))
  rw [← (pow_le_pow_iff_left₀ (norm_nonneg _) (capRadius_pos h hlo hhi).le (by norm_num : 2≠0)),
    hR,le_div_iff₀ (sub_pos.mpr hhi)]
  constructor <;> intro hh <;> nlinarith

noncomputable def capToBall (p : S 3) (h : ℝ) (hlo : -1<h) (hhi : h<1) :
    RoundCap p h ≃ₜ ThreeBall := by
  let C := {q : (({p} : Set (S 3))ᶜ : Set (S 3)) // ⟪p.val,q.val.val⟫_ℝ≤h}
  let j : RoundCap p h ≃ₜ C :=
    { toFun := fun x => ⟨⟨x.val,cap_pole_excluded p h hhi x⟩,x.prop⟩
      invFun := fun x => ⟨x.val.val,x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e : C ≃ₜ Metric.closedBall (0:E 3) (capRadius h) :=
    (puncture 3 p).subtype fun q => by
      have H := puncture_cap_iff p h hlo hhi ((puncture 3 p) q)
      rw [(puncture 3 p).symm_apply_apply] at H
      simpa [Metric.mem_closedBall, dist_zero_right] using H
  let g : Metric.closedBall (0:E 3) (capRadius h) ≃ₜ ThreeBall :=
    (Homeomorph.smulOfNeZero (capRadius h)⁻¹ (inv_ne_zero (capRadius_pos h hlo hhi).ne')).subtype
      fun x => by
        change x ∈ Metric.closedBall (0:E 3) (capRadius h) ↔
          (capRadius h)⁻¹ • x ∈ Metric.closedBall (0:E 3) 1
        rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,
          Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (capRadius_pos h hlo hhi)),inv_mul_le_iff₀
          (capRadius_pos h hlo hhi),mul_one]
  exact j.trans (e.trans g)

end StandardCap


section SolidTorus
abbrev DiskComplex := Metric.ball (0 : ℂ) 1
abbrev RoundTorus := {p : RoundComplexSphere // p.val.1 ≠ 0}

theorem torus_disk (p : RoundTorus) : p.val.val.2 ∈ DiskComplex := by
  have hp : ‖p.val.val.1‖^2+‖p.val.val.2‖^2=1 := p.val.prop
  have hb := norm_pos_iff.mpr p.prop
  rw [Metric.mem_ball,dist_zero_right]
  by_contra! h
  nlinarith [sq_nonneg (‖p.val.val.2‖-1),mul_nonneg (sub_nonneg.mpr h) (norm_nonneg p.val.val.2)]

theorem disk_amp_pos (b : DiskComplex) : 0 < 1-‖b.val‖^2 := by
  have hb : ‖b.val‖<1 := by
    have hb' := b.prop
    change dist b.val 0 < 1 at hb'
    rwa [dist_zero_right] at hb' 
  exact sub_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hb) (by positivity : 0<1+‖b.val‖)])

noncomputable def torusOut (p : RoundTorus) : Circle × DiskComplex :=
  (phaseOf p.val.val.1 p.prop, ⟨p.val.val.2,torus_disk p⟩)

noncomputable def torusPair (q : Circle × DiskComplex) : ℂ × ℂ :=
  (Real.sqrt (1-‖q.2.val‖^2) • q.1.val,q.2.val)

noncomputable def torusIn (q : Circle × DiskComplex) : RoundTorus :=
  ⟨⟨torusPair q,by
    change ‖Real.sqrt (1-‖q.2.val‖^2) • q.1.val‖^2+‖q.2.val‖^2=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos_of_pos (disk_amp_pos q.2)),Circle.norm_coe,mul_one,
      Real.sq_sqrt (disk_amp_pos q.2).le]
    ring⟩, smul_ne_zero (Real.sqrt_pos_of_pos (disk_amp_pos q.2)).ne' q.1.coe_ne_zero⟩

theorem solid_left (p : RoundTorus) : torusIn (torusOut p)=p := by
  have hp : ‖p.val.val.1‖^2+‖p.val.val.2‖^2=1 := p.val.prop
  have hn : 1-‖p.val.val.2‖^2 = ‖p.val.val.1‖^2 := by linarith
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change Real.sqrt (1-‖p.val.val.2‖^2) • (phaseOf p.val.val.1 p.prop).val=p.val.val.1
    rw [hn,Real.sqrt_sq (norm_nonneg _),phase_unscale]
  · rfl

theorem solid_right (q : Circle × DiskComplex) : torusOut (torusIn q)=q := by
  apply Prod.ext
  · exact phase_rescale q.1 (Real.sqrt (1-‖q.2.val‖^2))
      (Real.sqrt_pos_of_pos (disk_amp_pos q.2)) (torusIn q).prop
  · rfl

noncomputable def solidTorus : RoundTorus ≃ₜ Circle × DiskComplex where
  toFun := torusOut
  invFun := torusIn
  left_inv := solid_left
  right_inv := solid_right
  continuous_toFun := by
    have hp : Continuous (fun p : RoundTorus => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (phase_cont _ (fun p => p.prop) (continuous_fst.comp hp)).prodMk
      ((continuous_snd.comp hp).subtype_mk _)
  continuous_invFun := by
    have hp : Continuous torusPair := by
      unfold torusPair
      fun_prop
    exact (hp.subtype_mk _).subtype_mk _

end SolidTorus


section DiskScaling
noncomputable def betaDenom (b : ℂ) : ℝ := Real.sqrt (27+‖b‖^2)

theorem betaDenom_pos (b : ℂ) : 0 < betaDenom b := Real.sqrt_pos_of_pos (by positivity)

theorem betaDenom_sq (b : ℂ) : betaDenom b ^ 2 = 27+‖b‖^2 :=
  Real.sq_sqrt (by positivity)

noncomputable def betaIn (b : ℂ) : DiskComplex :=
  ⟨(betaDenom b)⁻¹ • b,by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (betaDenom_pos b))]
    have hlt : ‖b‖ < betaDenom b :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (betaDenom_pos b).le (by norm_num : 2≠0)).mp
        (by rw [betaDenom_sq]; linarith)
    simpa [div_eq_inv_mul] using (div_lt_one (betaDenom_pos b)).mpr hlt⟩

noncomputable def betaScale (b : DiskComplex) : ℝ := Real.sqrt (27/(1-‖b.val‖^2))

theorem betaScale_pos (b : DiskComplex) : 0 < betaScale b :=
  Real.sqrt_pos_of_pos (div_pos (by norm_num) (disk_amp_pos b))

theorem betaScale_sq (b : DiskComplex) : betaScale b ^ 2 = 27/(1-‖b.val‖^2) :=
  Real.sq_sqrt (div_nonneg (by norm_num) (disk_amp_pos b).le)

noncomputable def betaOut (b : DiskComplex) : ℂ := betaScale b • b.val

theorem betaScale_betaIn (b : ℂ) : betaScale (betaIn b) = betaDenom b := by
  apply (pow_left_inj₀ (betaScale_pos _).le (betaDenom_pos _).le (by norm_num : 2≠0)).mp
  rw [betaScale_sq]
  change 27 / (1-‖(betaDenom b)⁻¹ • b‖^2) = betaDenom b ^ 2
  have hn : 1-‖(betaDenom b)⁻¹ • b‖^2 ≠ 0 := (disk_amp_pos (betaIn b)).ne'
  apply (div_eq_iff hn).2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (betaDenom_pos b)),mul_pow,inv_pow]
  have hP : betaDenom b ^ 2 * ((betaDenom b ^ 2)⁻¹ * ‖b‖^2) = ‖b‖^2 := by
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (betaDenom_pos b).ne'),one_mul]
  rw [mul_sub,mul_one,hP,betaDenom_sq]
  ring

theorem betaDenom_betaOut (b : DiskComplex) : betaDenom (betaOut b)=betaScale b := by
  apply (pow_left_inj₀ (betaDenom_pos _).le (betaScale_pos _).le (by norm_num : 2≠0)).mp
  rw [betaDenom_sq,betaOut,norm_smul,Real.norm_eq_abs,abs_of_pos (betaScale_pos b),mul_pow]
  have he := (eq_div_iff (disk_amp_pos b).ne').mp (betaScale_sq b)
  nlinarith

noncomputable def betaDisk : ℂ ≃ₜ DiskComplex where
  toFun := betaIn
  invFun := betaOut
  left_inv b := by
    change betaScale (betaIn b) • ((betaDenom b)⁻¹ • b)=b
    rw [betaScale_betaIn,smul_smul,mul_inv_cancel₀ (betaDenom_pos b).ne',one_smul]
  right_inv b := by
    apply Subtype.ext
    change (betaDenom (betaOut b))⁻¹ • (betaScale b • b.val)=b.val
    rw [betaDenom_betaOut,smul_smul,inv_mul_cancel₀ (betaScale_pos b).ne',one_smul]
  continuous_toFun := by
    have h : Continuous betaDenom := by unfold betaDenom; fun_prop
    exact ((h.inv₀ (fun b => (betaDenom_pos b).ne')).smul continuous_id).subtype_mk _
  continuous_invFun := by
    have hh : Continuous (fun b : DiskComplex => (1-‖b.val‖^2)) := by fun_prop
    have hc : Continuous betaScale :=
      Real.continuous_sqrt.comp (continuous_const.div hh (fun b => (disk_amp_pos b).ne'))
    exact hc.smul continuous_subtype_val

end DiskScaling


section AngleSlit
abbrev CircleSlit := {u : Circle // u.val ∈ Complex.slitPlane}
abbrev AngleSlit := Set.Ioo (-Real.pi) Real.pi

noncomputable def circleArgSlit : CircleSlit ≃ₜ AngleSlit where
  toFun u := ⟨Complex.arg u.val.val, Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.mp u.prop).1⟩
  invFun t := ⟨Circle.exp t.val,by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,(Circle.exp t.val).coe_ne_zero⟩
    change Complex.arg (Circle.exp t.val).val ≠ Real.pi
    rw [show (Complex.arg (Circle.exp t.val).val) = t.val from Circle.arg_exp t.prop.1 t.prop.2.le]
    exact t.prop.2.ne⟩
  left_inv u := Subtype.ext (Circle.exp_arg u.val)
  right_inv t := Subtype.ext (Circle.arg_exp t.prop.1 t.prop.2.le)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro u
    have hc : Continuous (fun q : CircleSlit => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ContinuousAt.comp' (f:=fun q : CircleSlit => q.val.val)
      (Complex.continuousAt_arg u.prop) (hc.continuousAt (x:=u))
  continuous_invFun := by
    apply (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk

theorem circle_neg_mul (u : Circle) : (-1:Circle)*u = -u := by
  apply Circle.ext
  rw [Circle.coe_mul,Circle.coe_neg,Circle.coe_one,neg_mul,one_mul,Circle.coe_neg]

end AngleSlit


section MeridianFamilies
theorem abs_sign {σ : ℝ} (hs : σ=1 ∨ σ=(-1)) : |σ|=1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem sign_sq_complex {σ : ℝ} (hs : σ=1 ∨ σ=(-1)) : ((σ:ℂ)^2)=1 := by
  rcases hs with rfl | rfl <;> norm_num

noncomputable def rectDir (σ : ℝ) (hs : σ=1 ∨ σ=(-1)) (t : unitInterval) : Circle :=
  ⟨-(σ:ℂ)*rot t^2,by
    change -(σ:ℂ)*rot t^2 ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_sign hs,norm_pow,rot_norm,one_pow,mul_one]⟩

theorem rectDir_cont (σ : ℝ) (hs : σ=1 ∨ σ=(-1)) :
    Continuous (rectDir σ hs) := by
  apply Continuous.subtype_mk
  unfold rot; fun_prop

theorem rectDir_zero (σ : ℝ) (hs : σ=1 ∨ σ=(-1)) :
    (rectDir σ hs 0).val = -(σ:ℂ) := by simp [rectDir]

theorem rectDir_one (σ : ℝ) (hs : σ=1 ∨ σ=(-1)) :
    (rectDir σ hs 1).val = -(σ:ℂ) := by simp [rectDir]

theorem rectDir_base (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (c : unitInterval) :
    rectMeridian σ ε c (rectDir σ hs 0)=0 ∧
      rectMeridian σ ε c (rectDir σ hs 1)=0 := by
  have hb (z : Circle) (hz : z.val=-(σ:ℂ)) :
      rectMeridian σ ε c z = 0 := by
    have hr : z.val.re = -σ := by rw [hz,Complex.neg_re,Complex.ofReal_re]
    have hi : z.val.im = 0 := by rw [hz,Complex.neg_im,Complex.ofReal_im,neg_zero]
    have hg : squareGauge z = 1 := by
      simp [squareGauge,hr,hi,abs_sign hs]
    apply Complex.ext <;> simp [rectMeridian,hr,hi,hg]
  exact ⟨hb _ (rectDir_zero σ hs),hb _ (rectDir_one σ hs)⟩

theorem squareGauge_cont : Continuous squareGauge := by
  unfold squareGauge
  fun_prop

theorem rectMeridian_cont (σ ε : ℝ) :
    Continuous (fun p : unitInterval × Circle => rectMeridian σ ε p.1 p.2) := by
  have hcomplex (x y : ℝ) : (⟨x,y⟩ : ℂ) = (x:ℂ)+(y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  have hdenom : Continuous (fun p : unitInterval × Circle => (squareGauge p.2)⁻¹) :=
    (squareGauge_cont.comp continuous_snd).inv₀ (fun _ => (squareGauge_pos _).ne')
  unfold rectMeridian
  simp only [hcomplex,div_eq_mul_inv]
  fun_prop

noncomputable def rectPathFamily (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) :
    ContinuousMap (unitInterval × unitInterval) ℂ where
  toFun p := rectMeridian σ ε p.1 (rectDir σ hs p.2)
  continuous_toFun := (rectMeridian_cont σ ε).comp
    (continuous_fst.prodMk ((rectDir_cont σ hs).comp continuous_snd))

noncomputable def planarDisc (b : ℂ) (hb : b ≠ 2 ∧ b ≠ -2) : DiscCompl :=
  ⟨chartTuple 1 b,by
    change ¬(4*(chartTuple 1 b).1^3+27*(chartTuple 1 b).2^2=0)
    rw [chartTuple_disc 1 b one_ne_zero]
    exact not_or.mpr hb⟩

noncomputable def normalizedRect (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    ContinuousMap (unitInterval × unitInterval) WeightDiscCompl := by
  let f := rectPathFamily σ ε hs
  refine normCM.comp ⟨fun p => planarDisc (f p) (rectMeridian_ne_punctures σ ε hs hε _ _),?_⟩
  apply Continuous.subtype_mk
  change Continuous (fun p => chartTuple 1 (f p))
  unfold chartTuple
  exact continuous_const.prodMk (continuous_const.mul f.continuous)

theorem normalizedRect_base (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) (c : unitInterval) :
    normalizedRect σ ε hs hε (c,0)=normDisc cubicBase ∧
      normalizedRect σ ε hs hε (c,1)=normDisc cubicBase := by
  constructor <;> apply norm_base_real 3 (by norm_num)
  · have h := (rectDir_base σ ε hs c).1
    change chartTuple 1 (rectMeridian σ ε c (rectDir σ hs 0)) = _
    rw [h]
    norm_num [chartTuple]
  · have h := (rectDir_base σ ε hs c).2
    change chartTuple 1 (rectMeridian σ ε c (rectDir σ hs 1)) = _
    rw [h]
    norm_num [chartTuple]

theorem normalizedRect_finish (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) (t : unitInterval) :
    normalizedRect σ ε hs hε (1,t) =
      flattenNormalized (-(σ:ℂ)) (by rw [neg_sq]; exact sign_sq_complex hs) (1,t) := by
  have hb : rectMeridian σ ε 1 (rectDir σ hs t) = (2:ℂ)*(σ:ℂ)+(2:ℂ)*(-(σ:ℂ)*rot t^2) := by
    have hval : (rectDir σ hs t).val = -(σ:ℂ)*rot t^2 := rfl
    have he (z : Circle) : rectMeridian σ ε 1 z=(2:ℂ)*(σ:ℂ)+(2:ℂ)*z.val := by
      apply Complex.ext <;> simp [rectMeridian,Complex.mul_re,Complex.mul_im]
    rw [he,hval]
  have h1 := normDisc_posDilate 2 (by norm_num) (flattenFamily (-(σ:ℂ))
    (by rw [neg_sq]; exact sign_sq_complex hs) (1,t))
  change normDisc (planarDisc (rectMeridian σ ε 1 (rectDir σ hs t))
    (rectMeridian_ne_punctures σ ε hs hε 1 (rectDir σ hs t))) =
    normDisc (flattenFamily (-(σ:ℂ)) (by rw [neg_sq]; exact sign_sq_complex hs) (1,t))
  rw [← h1]
  apply congrArg normDisc
  apply Subtype.ext
  change chartTuple 1 (rectMeridian σ ε 1 (rectDir σ hs t)) =
    dilate 2 (flattenQ (1-(1:unitInterval).val) (-(σ:ℂ)) (rot t))
  rw [hb,show (1-(1:unitInterval).val : ℝ)=0 by norm_num]
  rw [dilate_meridian]
  apply Prod.ext <;> norm_num [chartTuple] <;> ring

end MeridianFamilies


section PlanarChart
noncomputable def diskMultiply (u : Circle) (b : DiskComplex) : DiskComplex :=
  ⟨u.val*b.val,by
    change dist (u.val*b.val) 0 < 1
    rw [dist_zero_right,norm_mul,Circle.norm_coe,one_mul]
    have hb := b.prop
    change dist b.val 0 < 1 at hb
    rwa [dist_zero_right] at hb⟩

theorem diskMultiply_inv (u : Circle) (b : DiskComplex) :
    diskMultiply u⁻¹ (diskMultiply u b) = b := by
  apply Subtype.ext
  change ((u⁻¹:Circle):ℂ)*(u.val*b.val)=b.val
  rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]

theorem diskMultiply_cont :
    Continuous (fun q : Circle × DiskComplex => diskMultiply q.1 q.2) := by
  exact (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

noncomputable def diskAngleTwist : (AngleSlit × DiskComplex) ≃ₜ (AngleSlit × DiskComplex) where
  toFun q := (q.1,diskMultiply (Circle.exp (3/2*q.1.val)) q.2)
  invFun q := (q.1,diskMultiply (Circle.exp (3/2*q.1.val))⁻¹ q.2)
  left_inv q := Prod.ext rfl (diskMultiply_inv _ _)
  right_inv q := by
    apply Prod.ext
    · rfl
    · have h' := diskMultiply_inv ((Circle.exp (3/2*q.1.val))⁻¹) q.2
      simpa only [inv_inv] using h' 
  continuous_toFun := by
    have hc : Continuous (fun q : AngleSlit × DiskComplex => Circle.exp (3/2*q.1.val)) :=
      Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    exact continuous_fst.prodMk (diskMultiply_cont.comp (hc.prodMk continuous_snd))
  continuous_invFun := by
    have hc : Continuous (fun q : AngleSlit × DiskComplex => Circle.exp (3/2*q.1.val)) :=
      Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    exact continuous_fst.prodMk (diskMultiply_cont.comp (hc.inv.prodMk continuous_snd))

noncomputable def phaseFlipTorus : RoundTorus ≃ₜ Circle × DiskComplex :=
  solidTorus.trans ((Homeomorph.mulLeft (-1:Circle)).prodCongr (Homeomorph.refl _))

noncomputable def slitRound : Set RoundTorus :=
  {p | (phaseFlipTorus p).1.val ∈ Complex.slitPlane}

theorem slitRound_open : IsOpen slitRound :=
  Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_fst.comp phaseFlipTorus.continuous))

noncomputable def roundSlitChart : slitRound ≃ₜ (AngleSlit × ℂ) := by
  let I : Set Circle := {u | u.val ∈ Complex.slitPlane}
  let D : Set DiskComplex := Set.univ
  let h : slitRound ≃ₜ I ×ˢ D := phaseFlipTorus.subtype (fun _ => by simp [slitRound,I,D])
  exact h.trans ((Homeomorph.Set.prod I D).trans
    ((circleArgSlit.prodCongr (Homeomorph.Set.univ DiskComplex)).trans
    (diskAngleTwist.symm.trans ((Homeomorph.refl AngleSlit).prodCongr betaDisk.symm))))

end PlanarChart


section HomotopyFamilies
noncomputable def familyLoop {Y : Type*} [TopologicalSpace Y] (f : ContinuousMap (unitInterval × unitInterval) Y)
    (base : Y) (hf : ∀ s, f (s,0)=base ∧ f (s,1)=base) (s : unitInterval) : Path base base where
  toFun t := f (s,t)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)
  source' := (hf s).1
  target' := (hf s).2

noncomputable def familyHomotopy {Y : Type*} [TopologicalSpace Y] (f : ContinuousMap (unitInterval × unitInterval) Y)
    (base : Y) (hf : ∀ s, f (s,0)=base ∧ f (s,1)=base) :
    Path.Homotopy (familyLoop f base hf 0) (familyLoop f base hf 1) where
  toContinuousMap := f
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl
  prop' s t h := by
    change f (s,t)=f (0,t)
    rcases h with h | h
    · exact h ▸ ((hf s).1.trans (hf 0).1.symm)
    · rw [Set.mem_singleton_iff] at h
      exact h ▸ ((hf s).2.trans (hf 0).2.symm)

noncomputable def rectZeroLoop (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    Path (normDisc cubicBase) (normDisc cubicBase) :=
  familyLoop (normalizedRect σ ε hs hε) (normDisc cubicBase)
    (normalizedRect_base σ ε hs hε) 0

theorem rectLoop_homotopy (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    (rectZeroLoop σ ε hs hε).Homotopic
      ((coeffLoop (-(σ:ℂ)) (by rw [neg_sq]; exact sign_sq_complex hs)).map normDisc_cont) := by
  let hσ : (-(σ:ℂ))^2=1 := by rw [neg_sq]; exact sign_sq_complex hs
  let M := normalizedRect σ ε hs hε
  let N := flattenNormalized (-(σ:ℂ)) hσ
  let b := normDisc cubicBase
  let hm := normalizedRect_base σ ε hs hε
  let hn := flatten_norm_closed (-(σ:ℂ)) hσ
  let hm' : Path.Homotopic (familyLoop M b hm 0) (familyLoop M b hm 1) := ⟨familyHomotopy _ _ _⟩
  let hn' : Path.Homotopic (familyLoop N b hn 0) (familyLoop N b hn 1) := ⟨familyHomotopy _ _ _⟩
  have hs1 : familyLoop M b hm 1 = familyLoop N b hn 1 := by
    apply Path.ext
    funext t
    exact normalizedRect_finish σ ε hs hε t
  have hs0 : familyLoop N b hn 0 = ((coeffLoop (-(σ:ℂ)) hσ).map normDisc_cont) := by
    apply Path.ext
    funext t
    exact flatten_norm_start _ _ t
  change (familyLoop M b hm 0).Homotopic ((coeffLoop (-(σ:ℂ)) hσ).map normDisc_cont)
  rw [← hs0]
  rw [hs1] at hm'
  exact hm'.trans hn'.symm

end HomotopyFamilies


section TrimmingChart
open Filter
open scoped Topology
theorem compact_parametric_lt {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    (p₀ : P) {K : Set T} (hK : IsCompact K) (f : ContinuousMap (P × T) ℝ) (a : ℝ)
    (hf : ∀ t∈K, f (p₀,t)<a) :
    ∀ᶠ p in 𝓝 p₀, ∀ t∈K, f (p,t)<a := by
  apply hK.eventually_forall_of_forall_eventually
  intro t h
  exact (f.continuous.tendsto (p₀,t)).eventually (gt_mem_nhds (hf t h))

theorem compact_parametric_gt {P T : Type*} [TopologicalSpace P] [TopologicalSpace T]
    (p₀ : P) {K : Set T} (hK : IsCompact K) (f : ContinuousMap (P × T) ℝ) (a : ℝ)
    (hf : ∀ t∈K, a<f (p₀,t)) :
    ∀ᶠ p in 𝓝 p₀, ∀ t∈K, a<f (p,t) := by
  apply hK.eventually_forall_of_forall_eventually
  intro t h
  exact (f.continuous.tendsto (p₀,t)).eventually (lt_mem_nhds (hf t h))

abbrev Between {P : Type*} (l u : P → ℝ) := {x : P × ℝ | l x.1 ≤ x.2 ∧ x.2 ≤ u x.1}

noncomputable def affineFiber {P : Type*} [TopologicalSpace P] (l u : P → ℝ)
    (hl : Continuous l) (hu : Continuous u) (hlu : ∀ p, l p < u p) :
    (P × unitInterval) ≃ₜ Between l u where
  toFun w := ⟨(w.1,l w.1 + w.2.val*(u w.1-l w.1)),by
    constructor
    · linarith [mul_nonneg w.2.prop.1 (sub_nonneg.mpr (hlu w.1).le)]
    · linarith [mul_le_mul_of_nonneg_right w.2.prop.2 (sub_nonneg.mpr (hlu w.1).le)]⟩
  invFun w := (w.val.1,⟨(w.val.2-l w.val.1)/(u w.val.1-l w.val.1),by
    exact ⟨div_nonneg (sub_nonneg.mpr w.prop.1) (sub_pos.mpr (hlu _)).le,
      (div_le_one (sub_pos.mpr (hlu _))).mpr (by linarith [w.prop.2])⟩⟩)
  left_inv w := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change (l w.1+w.2.val*(u w.1-l w.1)-l w.1)/(u w.1-l w.1) = w.2.val
    field_simp [(sub_pos.mpr (hlu w.1)).ne']
    ring
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change l w.val.1 + ((w.val.2-l w.val.1)/(u w.val.1-l w.val.1))*(u w.val.1-l w.val.1) = w.val.2
    field_simp [(sub_pos.mpr (hlu w.val.1)).ne']
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    have hp : Continuous (fun w : Between l u => w.val.1) := continuous_fst.comp continuous_subtype_val
    have hs : Continuous (fun w : Between l u => w.val.2) := continuous_snd.comp continuous_subtype_val
    exact hp.prodMk (((hs.sub (hl.comp hp)).div ((hu.comp hp).sub (hl.comp hp))
      (fun w => (sub_pos.mpr (hlu w.val.1)).ne')).subtype_mk _)

end TrimmingChart


section PhysHalfStrip
noncomputable def halfRectParam (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (t : unitInterval) : ℝ × ℝ :=
  let b := rectMeridian σ ε 0 (rectDir σ hs t)
  (b.re,-σ*b.im)

theorem halfRectParam_cont (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) :
    Continuous (halfRectParam σ ε hs) := by
  have he : Continuous (fun t : unitInterval => ((0:unitInterval),t)) :=
    continuous_const.prodMk continuous_id
  have hh := (rectPathFamily σ ε hs).continuous.comp he
  exact (Complex.continuous_re.comp hh).prodMk
    (continuous_const.mul (Complex.continuous_im.comp hh))

theorem halfRect_sides (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (t : unitInterval) :
    (-σ=1 ∧ (halfRectParam σ ε hs t).1≤0) ∨
      (-σ= -1 ∧ 0≤(halfRectParam σ ε hs t).1) := by
  have hb := rectMeridian_re_bounds σ ε 0 (rectDir σ hs t)
  have hp := abs_le.mp hb
  have hsv := hs
  rcases hsv with h1 | h1
  · right
    refine ⟨by rw [h1],?_⟩
    change 0 ≤ (rectMeridian σ ε 0 (rectDir σ hs t)).re
    linarith [hp.1]
  · left
    refine ⟨by rw [h1]; norm_num,?_⟩
    change (rectMeridian σ ε 0 (rectDir σ hs t)).re ≤ 0
    linarith [hp.2]

theorem halfRect_nonzero (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε:0<ε) (t : unitInterval) :
    ((halfRectParam σ ε hs t).1 = -2 ∨ (halfRectParam σ ε hs t).1 = 2) →
      (halfRectParam σ ε hs t).2 ≠ 0 := by
  intro hr hi
  let b := rectMeridian σ ε 0 (rectDir σ hs t)
  have hs' : σ ≠ 0 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have hi' : b.im=0 := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr hs')
  have hpun := rectMeridian_ne_punctures σ ε hs hε 0 (rectDir σ hs t)
  rcases hr with h|h
  · apply hpun.2
    apply Complex.ext
    · simpa [halfRectParam] using h
    · simpa using hi'
  · apply hpun.1
    apply Complex.ext
    · simpa [halfRectParam] using h
    · simpa using hi'

noncomputable def normalizedHalfStrip (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    ContinuousMap (unitInterval × unitInterval) WeightDiscCompl := by
  let R := halfRectParam σ ε hs
  refine normCM.comp ⟨fun p => ⟨stripCoeff (-σ) p.1 (R p.2).1 (R p.2).2,
      stripCoeff_avoid (-σ) p.1 (R p.2).1 (R p.2).2
        (halfRect_sides σ ε hs p.2) (halfRect_nonzero σ ε hs hε p.2)⟩,?_⟩
  exact ((stripCoeff_cont (-σ)).comp (continuous_fst.prodMk
    ((halfRectParam_cont σ ε hs).comp continuous_snd))).subtype_mk _

theorem halfRect_base (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) (c : unitInterval) :
    normalizedHalfStrip σ ε hs hε (c,0)=normDisc cubicBase ∧
      normalizedHalfStrip σ ε hs hε (c,1)=normDisc cubicBase := by
  have hh : ∀ t, rectMeridian σ ε 0 (rectDir σ hs t)=0 →
      normalizedHalfStrip σ ε hs hε (c,t)=normDisc cubicBase := by
    intro t ht
    apply norm_base_real 3 (by norm_num)
    change stripCoeff (-σ) c
      (rectMeridian σ ε 0 (rectDir σ hs t)).re (-σ*(rectMeridian σ ε 0 (rectDir σ hs t)).im) = _
    rw [ht]
    simp [stripCoeff,stripU,stripBeta,chartTuple]
    rfl
  exact ⟨hh _ (rectDir_base σ ε hs 0).1,hh _ (rectDir_base σ ε hs 0).2⟩

theorem halfRect_end (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) (t : unitInterval) :
    normalizedHalfStrip σ ε hs hε (1,t)=normalizedRect σ ε hs hε (0,t) := by
  apply congrArg normDisc
  apply Subtype.ext
  let b := rectMeridian σ ε 0 (rectDir σ hs t)
  change stripCoeff (-σ) 1 b.re (-σ*b.im)=chartTuple 1 b
  rw [stripCoeff_planar]
  have hσ : (-σ)^2=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have hp : (-σ*b.im)*(-σ)=b.im := by nlinarith [congrArg (fun z : ℝ => z*b.im) hσ]
  rw [hp]
  simp [chartTuple,Complex.eta]

end PhysHalfStrip


section SupportedStrip
abbrev TrimAngles := {p : StripSpace | |p.2.2| < 50*Real.pi}

noncomputable def angleCoord (p : TrimAngles) : AngleSlit :=
  ⟨p.val.2.2/50,by
    have hp : |p.val.2.2| < 50*Real.pi := p.prop
    have h := abs_lt.mp hp
    exact ⟨by linarith [h.1],by linarith [h.2]⟩⟩

noncomputable def complexCoords (p : StripSpace) : ℂ := ⟨p.1,p.2.1⟩

theorem complexCoords_cont : Continuous complexCoords := by
  have hh (p : StripSpace) : complexCoords p = (p.1:ℂ)+(p.2.1:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [complexCoords]
  simp only [funext hh]
  fun_prop

noncomputable def angularCoordinates : TrimAngles ≃ₜ (AngleSlit × ℂ) where
  toFun p := (angleCoord p,complexCoords p.val)
  invFun q := ⟨(q.2.re,q.2.im,50*q.1.val),by
    change |50*q.1.val| < 50*Real.pi
    apply abs_lt.mpr
    exact ⟨by linarith [q.1.prop.1],by linarith [q.1.prop.2]⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change 50*(p.val.2.2/50) = p.val.2.2
        ring
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change (50*q.1.val)/50=q.1.val
      ring
    · apply Complex.ext <;> rfl
  continuous_toFun := by
    have ha : Continuous angleCoord := by
      apply Continuous.subtype_mk
      fun_prop
    exact ha.prodMk (complexCoords_cont.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

noncomputable def sqRad (p : StripSpace) : ℝ := p.2.1^2 + p.2.2^2

noncomputable def smallRotate (a : ℝ) (p : StripSpace) : StripSpace := rotateLayer (fun _ => a) p

theorem smallRotate_first (a : ℝ) (p : StripSpace) : (smallRotate a p).1=p.1 := rfl

theorem smallRotate_sqRad (a : ℝ) (p : StripSpace) : sqRad (smallRotate a p)=sqRad p := by
  simp only [sqRad,smallRotate,rotateLayer]
  have hh := Real.sin_sq_add_cos_sq a
  linear_combination (p.2.1^2+p.2.2^2)*hh

theorem smallRotate_inverse (a : ℝ) (p : StripSpace) :
    smallRotate (-a) (smallRotate a p)=p :=
  rotateLayer_inverse (fun _ => a) p

theorem smallRotate_zero (p : StripSpace) : smallRotate 0 p=p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [smallRotate,rotateLayer]

noncomputable def supportTwistAmount (p : StripSpace) : ℝ :=
  stripAngle p.1 *
    min 1 (max 0 (5-|p.1|)) *
    min 1 (max 0 (((5:ℝ)^2-sqRad p)/((5:ℝ)^2-(4:ℝ)^2)))

theorem supportTwist_cont : Continuous supportTwistAmount := by
  unfold supportTwistAmount stripAngle sqRad
  fun_prop

theorem twist_invariance (a : ℝ) (p : StripSpace) :
    supportTwistAmount (smallRotate a p)=supportTwistAmount p := by
  unfold supportTwistAmount
  rw [smallRotate_first,smallRotate_sqRad]

theorem supportTwist_fixed (p : StripSpace)
    (hh : 5 ≤ |p.1| ∨ (5:ℝ)^2 ≤ sqRad p) : supportTwistAmount p=0 := by
  unfold supportTwistAmount
  rcases hh with h | h
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one,mul_zero,zero_mul]
  · have hz : ((5:ℝ)^2-sqRad p)/((5:ℝ)^2-(4:ℝ)^2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num)
    rw [max_eq_left hz,min_eq_right zero_le_one,mul_zero]

theorem supportTwist_plateau (p : StripSpace)
    (hs : |p.1|≤4) (hr : sqRad p≤(4:ℝ)^2) : supportTwistAmount p = stripAngle p.1 := by
  unfold supportTwistAmount
  have hs' : 1 ≤ max 0 (5-|p.1|) := (by linarith : (1:ℝ)≤5-|p.1|).trans (le_max_right _ _)
  have hden : 0 < (5:ℝ)^2-(4:ℝ)^2 := by norm_num
  have hr' : 1 ≤ ((5:ℝ)^2-sqRad p)/((5:ℝ)^2-(4:ℝ)^2) :=
    (le_div_iff₀ hden).2 (by linarith)
  rw [min_eq_left hs',min_eq_left (hr'.trans (le_max_right _ _)),mul_one,mul_one]

noncomputable def signedTwist (b : ℝ) (p : StripSpace) : StripSpace :=
  smallRotate (b*supportTwistAmount p) p

theorem signedTwist_cont (b : ℝ) : Continuous (signedTwist b) := by
  have hh := supportTwist_cont
  unfold signedTwist smallRotate rotateLayer
  fun_prop

theorem signedTwist_mem (b : ℝ) (p : TrimAngles) :
    |(signedTwist b p.val).2.2|<50*Real.pi := by
  by_cases h : (5:ℝ)^2 ≤ sqRad p.val
  · have hp : |p.val.2.2|<50*Real.pi := p.prop
    simpa only [signedTwist,supportTwist_fixed p.val (Or.inr h),mul_zero,smallRotate_zero]
      using hp
  · have h' : sqRad (signedTwist b p.val)<(5:ℝ)^2 := by
      unfold signedTwist
      rw [smallRotate_sqRad]
      exact lt_of_not_ge h
    unfold sqRad at h'
    have hq : |(signedTwist b p.val).2.2| < (5:ℝ) := by
      apply (pow_lt_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]
      linarith [sq_nonneg (signedTwist b p.val).2.1]
    exact hq.trans (by linarith [Real.one_le_pi_div_two])

theorem signedTwist_inv (b : ℝ) (p : StripSpace) :
    signedTwist (-b) (signedTwist b p) = p := by
  unfold signedTwist
  rw [twist_invariance,neg_mul,smallRotate_inverse]

noncomputable def supportedTwist : TrimAngles ≃ₜ TrimAngles where
  toFun p := ⟨signedTwist 1 p.val,signedTwist_mem 1 p⟩
  invFun p := ⟨signedTwist (-1) p.val,signedTwist_mem (-1) p⟩
  left_inv p := Subtype.ext (signedTwist_inv 1 p.val)
  right_inv p := Subtype.ext (by simpa only [neg_neg] using signedTwist_inv (-1) p.val)
  continuous_toFun := ((signedTwist_cont 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((signedTwist_cont (-1)).comp continuous_subtype_val).subtype_mk _

end SupportedStrip


section HalfBoundary
noncomputable def physicalSideLoop (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    Path (normDisc cubicBase) (normDisc cubicBase) :=
  familyLoop (normalizedHalfStrip σ ε hs hε) (normDisc cubicBase)
    (halfRect_base σ ε hs hε) 0

theorem physicalSideLoop_homotopic (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε) :
    (physicalSideLoop σ ε hs hε).Homotopic
      ((coeffLoop (-(σ:ℂ)) (by rw [neg_sq]; exact sign_sq_complex hs)).map normDisc_cont) := by
  let M := normalizedHalfStrip σ ε hs hε
  let b := normDisc cubicBase
  let hm := halfRect_base σ ε hs hε
  have hp : Path.Homotopic (physicalSideLoop σ ε hs hε) (familyLoop M b hm 1) :=
    ⟨familyHomotopy _ _ _⟩
  have eqp : familyLoop M b hm 1 = rectZeroLoop σ ε hs hε := by
    apply Path.ext
    funext t
    exact halfRect_end σ ε hs hε t
  rw [eqp] at hp
  exact hp.trans (rectLoop_homotopy σ ε hs hε)

theorem physicalSideLoop_nontrivial (ε : ℝ) (hε : 0<ε) :
    ¬ ((physicalSideLoop (-1) ε (Or.inr rfl) hε).trans
       (physicalSideLoop 1 ε (Or.inl rfl) hε).symm).Homotopic (Path.refl _) := by
  have eqL : (coeffLoop (-(((-1:ℝ)):ℂ)) (by norm_num)) = γL := by
    apply Path.ext
    funext t
    apply Subtype.ext
    norm_num [coeffLoop,qMer]
  have eqR : (coeffLoop (-(((1:ℝ)):ℂ)) (by norm_num)) = γR := by
    apply Path.ext
    funext t
    apply Subtype.ext
    norm_num [coeffLoop,qMer]
  have L := physicalSideLoop_homotopic (-1) ε (Or.inr rfl) hε
  have R := physicalSideLoop_homotopic 1 ε (Or.inl rfl) hε
  rw [eqL] at L
  rw [eqR] at R
  have H := L.hcomp R.symm₂
  have hn : ¬(γL.trans γR.symm).Homotopic (Path.refl cubicBase) := by
    intro h
    apply cubic_meridians_nontrivial
    exact Path.Homotopic.Quotient.eq.mpr h
  apply fun h => normalizeLoop_detects (γL.trans γR.symm) hn ?_
  rw [Path.map_trans, ← Path.map_symm]
  exact H.symm.trans h

theorem rot_sq_real (t : unitInterval) : rot t^2 = (Circle.exp (2*Real.pi*t.val)).val := by
  rw [rot,← Complex.exp_nat_mul,Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem rectParam_explicit (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (t : unitInterval) :
    let x := 2*Real.pi*t.val
    let g := max |Real.cos x| |Real.sin x|
    halfRectParam σ ε hs t = (2*σ*(1-Real.cos x/g),ε*Real.sin x/g) := by
  dsimp only
  have ha : (rectDir σ hs t).val = -(σ:ℂ)*rot t^2 := rfl
  rw [rot_sq_real,Circle.coe_exp] at ha
  have hr : (rectDir σ hs t).val.re = -σ*Real.cos (2*Real.pi*t.val) := by
    simp only [ha,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  have hi : (rectDir σ hs t).val.im = -σ*Real.sin (2*Real.pi*t.val) := by
    simp only [ha,neg_mul,Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hg : squareGauge (rectDir σ hs t) =
      max |Real.cos (2*Real.pi*t.val)| |Real.sin (2*Real.pi*t.val)| := by
    rw [squareGauge,hr,hi,abs_mul,abs_mul,abs_neg,abs_sign hs,one_mul,one_mul]
  have hσ : (-σ)^2=1 := by rcases hs with hh|hh <;> rw [hh] <;> norm_num
  apply Prod.ext
  · simp [halfRectParam,rectMeridian,hr,hg]
    ring
  · simp [halfRectParam,rectMeridian,hi,hg]
    calc
      _ = (-σ)^2*(ε*Real.sin (2*Real.pi*t.val) /
        max |Real.cos (2*Real.pi*t.val)| |Real.sin (2*Real.pi*t.val)|) := by ring
      _ = _ := by rw [hσ,one_mul]

end HalfBoundary


section NullLoop
theorem nullhomotopic_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) (hf : f.Nullhomotopic) {a : X} (p : Path a a) :
    (p.map f.continuous).Homotopic (Path.refl (f a)) := by
  obtain ⟨b,⟨H⟩⟩ := hf
  let G := H.evalAt a
  let q : PClass (f a) b := Path.Homotopic.Quotient.mk G
  let r : PClass (f a) (f a) := Path.Homotopic.Quotient.mk (p.map f.continuous)
  have h := Path.Homotopic.map_trans_evalAt H p
  have hconst : p.map (ContinuousMap.const X b).continuous = Path.refl b := by
    apply Path.ext
    rfl
  rw [hconst] at h
  have he : r.trans q = q := by
    exact Path.Homotopic.Quotient.eq.mpr (h.trans (Path.Homotopic.trans_refl G))
  have hf' := congrArg (fun w => w.trans q.symm) he
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at hf'
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_refl] using hf'

noncomputable def setLoop {X : Type*} [TopologicalSpace X] {A : Set X} {a : X}
    (p : Path a a) (h : ∀ t, p t∈A) :
    Path (⟨a, p.source ▸ h 0⟩:A) (⟨a, p.source ▸ h 0⟩:A) where
  toFun t := ⟨p t,h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem loop_subset_nonnull {X : Type*} [TopologicalSpace X] {A : Set X} {a : X}
    (p : Path a a) (h : ∀ t, p t∈A)
    (hn : ¬p.Homotopic (Path.refl a)) :
    ¬ (ContinuousMap.mk (Subtype.val : A → X) continuous_subtype_val).Nullhomotopic := by
  intro hh
  apply hn
  have H := nullhomotopic_loop _ hh (setLoop p h)
  exact H

end NullLoop


section StripSegments
theorem sin_abs_le_cos_short (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/4) :
    |Real.sin θ| ≤ Real.cos θ := by
  have hθ : θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hp : Real.pi/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
  calc
    _ ≤ Real.sin (Real.pi/4) := Real.monotoneOn_sin hθ hp h1
    _ = Real.cos (Real.pi/4) := by rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
    _ ≤ _ := Real.antitoneOn_cos ⟨h0,by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ h1

theorem cos_le_abs_sin_middle (θ : ℝ) (h0 : Real.pi/4 ≤ θ) (h1 : θ ≤ 7*Real.pi/4) :
    Real.cos θ ≤ |Real.sin θ| := by
  have H (x : ℝ) (ha : Real.pi/4 ≤ x) (hb : x ≤ Real.pi) :
      Real.cos x ≤ |Real.sin x| := by
    by_cases hx : x ≤ Real.pi/2
    · have hxa : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
        ⟨by linarith [Real.pi_pos],hx⟩
      have hπ : Real.pi/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
      calc
        Real.cos x ≤ Real.cos (Real.pi/4) := Real.antitoneOn_cos
          ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos],hb⟩ ha
        _ = Real.sin (Real.pi/4) := by rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
        _ ≤ Real.sin x := Real.monotoneOn_sin hπ hxa ha
        _ ≤ |Real.sin x| := le_abs_self _
    · have hc := Real.antitoneOn_cos ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos],hb⟩ (le_of_not_ge hx)
      rw [Real.cos_pi_div_two] at hc
      exact hc.trans (abs_nonneg _)
  by_cases hθ : θ ≤ Real.pi
  · exact H _ h0 hθ
  · have hh := H (2*Real.pi-θ) (by linarith) (by linarith)
    rw [show 2*Real.pi-θ = -θ+2*Real.pi by ring,
      Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_neg,Real.sin_neg,abs_neg] at hh
    exact hh

noncomputable def stripSeamA : unitInterval := ⟨1/8,by norm_num,by norm_num⟩
noncomputable def stripSeamB : unitInterval := ⟨7/8,by norm_num,by norm_num⟩

theorem stripSeam_cos (t : unitInterval) (ht : t≤stripSeamA ∨ stripSeamB≤t) :
    |Real.sin (2*Real.pi*t.val)| ≤ Real.cos (2*Real.pi*t.val) := by
  have hpi : 0 ≤ 2*Real.pi := by positivity
  rcases ht with h|h
  · apply sin_abs_le_cos_short _ (mul_nonneg hpi t.prop.1)
    have ht : t.val≤1/8 := h
    have hh := mul_le_mul_of_nonneg_left ht hpi
    linarith
  · have ht : (7/8:ℝ)≤t.val := h
    have hL := mul_le_mul_of_nonneg_left ht hpi
    have hU := mul_le_mul_of_nonneg_left t.prop.2 hpi
    have hh := sin_abs_le_cos_short (2*Real.pi-2*Real.pi*t.val) (by linarith) (by linarith)
    rw [show 2*Real.pi-2*Real.pi*t.val = -(2*Real.pi*t.val)+2*Real.pi by ring,
      Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_neg,Real.sin_neg,abs_neg] at hh
    exact hh

theorem seamParam_equal (ε : ℝ) (t : unitInterval) (ht : t≤stripSeamA ∨ stripSeamB≤t) :
    halfRectParam (-1) ε (Or.inr rfl) t = halfRectParam 1 ε (Or.inl rfl) t := by
  generalize hx : 2*Real.pi*t.val = x
  have hh := stripSeam_cos t ht
  rw [hx] at hh
  have hc := (abs_nonneg _).trans hh
  have hg : max |Real.cos x| |Real.sin x| = Real.cos x := by
    rw [abs_of_nonneg hc,max_eq_left hh]
  have hn : Real.cos x ≠ 0 := by
    intro h0
    have habs : |Real.sin x|=0 := le_antisymm (h0 ▸ hh) (abs_nonneg _)
    have hz := abs_eq_zero.mp habs
    have hS := Real.sin_sq_add_cos_sq x
    simp [h0,hz] at hS
  rw [rectParam_explicit,rectParam_explicit]
  simp [hx,hg,div_self hn]

abbrev OuterStrip (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1|≤4 ∧ |p.2|≤ε ∧ (|p.1|=4 ∨ |p.2|=ε)}

theorem middleParam_outer (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε)
    (t : unitInterval) (ht : t ∈ Set.Icc stripSeamA stripSeamB) :
    halfRectParam σ ε hs t ∈ OuterStrip ε := by
  let x := 2*Real.pi*t.val
  let g := max |Real.cos x| |Real.sin x|
  have hg0 : 0<g := by
    by_contra! hn
    have hc := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hn) (abs_nonneg _))
    have hi := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hn) (abs_nonneg _))
    have hh := Real.sin_sq_add_cos_sq x
    simp [hc,hi] at hh
  have hyp : Real.cos x ≤ |Real.sin x| := by
    apply cos_le_abs_sin_middle
    · have ha : (1/8:ℝ)≤t.val := ht.1
      have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0≤2*Real.pi)
      dsimp [x]; linarith
    · have ha : t.val≤(7/8:ℝ) := ht.2
      have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0≤2*Real.pi)
      dsimp [x]; linarith
  have hr : |Real.cos x/g|≤1 := by
    rw [abs_div,abs_of_pos hg0,div_le_one hg0]
    exact le_max_left _ _
  have hi : |Real.sin x/g|≤1 := by
    rw [abs_div,abs_of_pos hg0,div_le_one hg0]
    exact le_max_right _ _
  rw [rectParam_explicit]
  change |2*σ*(1-Real.cos x/g)|≤4 ∧ |ε*Real.sin x/g|≤ε ∧
    (|2*σ*(1-Real.cos x/g)|=4 ∨ |ε*Real.sin x/g|=ε)
  rw [show ε*Real.sin x/g=ε*(Real.sin x/g) by ring,abs_mul,abs_mul,abs_mul,abs_sign hs,
    abs_of_pos hε,show |(2:ℝ)|=2 by norm_num,mul_one]
  have hnonneg : 0≤1-Real.cos x/g := by linarith [(abs_le.mp hr).2]
  rw [abs_of_nonneg hnonneg]
  refine ⟨by linarith [(abs_le.mp hr).1],by simpa using mul_le_mul_of_nonneg_left hi hε.le,?_⟩
  by_cases hh : |Real.cos x|≤|Real.sin x|
  · right
    have he : |Real.sin x/g|=1 := by
      rw [abs_div,abs_of_pos hg0,show |Real.sin x|=g from (max_eq_right hh).symm,div_self hg0.ne']
    rw [he,mul_one]
  · left
    have hn : Real.cos x<0 := by
      by_contra! hQ
      exact hh ((abs_of_nonneg hQ).trans_le hyp)
    have he' : g=(-Real.cos x) := (max_eq_left (le_of_not_ge hh)).trans (abs_of_neg hn)
    rw [he',div_neg,div_self hn.ne]
    norm_num

end StripSegments


section RadialExtension
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def normalizeVector (x : V) (hx : x≠0) : Metric.sphere (0:V) 1 :=
  ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

noncomputable def radialExtendFun (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1) (x : V) : V := by
  classical
  exact if hx : x=0 then 0 else ‖x‖ • (h (normalizeVector x hx)).val

theorem radialExtendFun_norm (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1) (x : V) :
    ‖radialExtendFun h x‖=‖x‖ := by
  classical
  by_cases hx : x=0
  · simp [radialExtendFun,hx]
  · rw [radialExtendFun,dif_neg hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      mem_sphere_zero_iff_norm.mp (h (normalizeVector x hx)).prop,mul_one]

theorem normalize_pos_smul (r : ℝ) (hr : 0<r) (u : Metric.sphere (0:V) 1) :
    normalizeVector (r • u.val) (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)) = u := by
  apply Subtype.ext
  change ‖r • u.val‖⁻¹ • (r • u.val) = u.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp u.prop,mul_one,
    smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem radialExtendFun_inv (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1) (x : V) :
    radialExtendFun h.symm (radialExtendFun h x)=x := by
  classical
  by_cases hx : x=0
  · simp [hx,radialExtendFun]
  · have xn := norm_pos_iff.mpr hx
    have hh : radialExtendFun h x = ‖x‖ • (h (normalizeVector x hx)).val := by
      simp [radialExtendFun,hx]
    rw [hh]
    let u := h (normalizeVector x hx)
    change radialExtendFun h.symm (‖x‖ • u.val)=x
    have hu := smul_ne_zero xn.ne' (ne_zero_of_mem_unit_sphere u)
    rw [radialExtendFun,dif_neg hu,normalize_pos_smul _ xn u]
    change ‖‖x‖ • u.val‖ • (h.symm (h (normalizeVector x hx))).val = x
    rw [h.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos xn,
      mem_sphere_zero_iff_norm.mp u.prop,mul_one]
    change ‖x‖ • (‖x‖⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ xn.ne',one_smul]

theorem radialExtendFun_cont (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1) :
    Continuous (radialExtendFun h) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x=0
  · subst x
    refine Metric.continuousAt_iff.mpr (fun ε hε => ⟨ε,hε,fun y hy => ?_⟩)
    have hz : radialExtendFun h (0:V)=0 := by simp [radialExtendFun]
    rwa [hz,dist_zero_right,radialExtendFun_norm,← dist_zero_right]
  · let U : Set V := ({0}:Set V)ᶜ
    have hU : IsOpen U := isClosed_singleton.isOpen_compl
    have hU' : x∈U := hx
    apply ContinuousOn.continuousAt _ (hU.mem_nhds hU')
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun y : U => normalizeVector y.val y.prop) := by
      have h0 : Continuous (fun y : U => ‖y.val‖⁻¹) :=
        (continuous_norm.comp continuous_subtype_val).inv₀ (fun y => norm_ne_zero_iff.mpr y.prop)
      exact (h0.smul continuous_subtype_val).subtype_mk _
    convert (continuous_norm.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp (h.continuous.comp hc)) using 1
    funext y
    have hy : y.val ≠ 0 := y.prop
    simp [radialExtendFun,hy]

noncomputable def radialExtend (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1) : V ≃ₜ V where
  toFun := radialExtendFun h
  invFun := radialExtendFun h.symm
  left_inv := radialExtendFun_inv h
  right_inv := radialExtendFun_inv h.symm
  continuous_toFun := radialExtendFun_cont h
  continuous_invFun := radialExtendFun_cont h.symm

theorem radialExtend_on_sphere (h : Metric.sphere (0:V) 1 ≃ₜ Metric.sphere (0:V) 1)
    (v : Metric.sphere (0:V) 1) : radialExtend h v.val = (h v).val := by
  classical
  have hzero : v.val ≠ 0 := ne_zero_of_mem_unit_sphere v
  have hn := mem_sphere_zero_iff_norm.mp v.prop
  change radialExtendFun h v.val = _
  rw [radialExtendFun,dif_neg hzero]
  have hv : normalizeVector v.val hzero=v := by
    apply Subtype.ext
    change ‖v.val‖⁻¹ • v.val=v.val
    rw [hn,inv_one,one_smul]
  rw [hv,hn,one_smul]

end RadialExtension


section ThreeSubpaths
variable {Y : Type*} [TopologicalSpace Y] {a b c : Y}

noncomputable def preSubpath (p : Path a a) (u : unitInterval) (h : b=p u) : Path a b :=
  (p.subpath 0 u).cast p.source.symm h

noncomputable def midSubpath (p : Path a a) (u v : unitInterval) (h : b=p u) (h' : c=p v) :
    Path b c := (p.subpath u v).cast h h'

noncomputable def postSubpath (p : Path a a) (v : unitInterval) (h' : c=p v) : Path c a :=
  (p.subpath v 1).cast h' p.target.symm

theorem threeSubpath_homotopic (p : Path a a) (u v : unitInterval) (h : b=p u) (h' : c=p v) :
    ((preSubpath p u h).trans (midSubpath p u v h h')).trans (postSubpath p v h') |>.Homotopic p := by
  have H1 : ((p.subpath 0 u).trans (p.subpath u v)).Homotopic (p.subpath 0 v) :=
    ⟨Path.Homotopy.subpathTransSubpath p 0 u v⟩
  have H2 : ((p.subpath 0 v).trans (p.subpath v 1)).Homotopic (p.subpath 0 1) :=
    ⟨Path.Homotopy.subpathTransSubpath p 0 v 1⟩
  have H := ((H1.hcomp (Path.Homotopic.refl (p.subpath v 1))).trans H2).pathCast
    p.source.symm p.target.symm
  rw [Path.subpath_zero_one] at H
  exact H

theorem preSubpath_ext (p q : Path a a) (u : unitInterval) (hp : b=p u) (hq : b=q u)
    (h : ∀ t≤u, p t=q t) : preSubpath p u hp=preSubpath q u hq := by
  apply Path.ext
  funext t
  change p (Set.Icc.convexComb 0 u t)=q (Set.Icc.convexComb 0 u t)
  apply h
  change (1-t.val)*(0:ℝ)+t.val*u.val≤u.val
  linarith [mul_le_mul_of_nonneg_right t.prop.2 u.prop.1]

theorem postSubpath_ext (p q : Path a a) (u : unitInterval) (hp : b=p u) (hq : b=q u)
    (h : ∀ t, u≤t → p t=q t) : postSubpath p u hp=postSubpath q u hq := by
  apply Path.ext
  funext t
  change p (Set.Icc.convexComb u 1 t)=q (Set.Icc.convexComb u 1 t)
  apply h
  change u.val≤(1-t.val)*u.val+t.val*(1:ℝ)
  linarith [mul_le_mul_of_nonneg_left u.prop.2 t.prop.1]

theorem unit_mid_range (p : Path a a) (u v : unitInterval) (huv : u≤v)
    (h : b=p u) (h' : c=p v) :
    Set.range (midSubpath p u v h h') = p '' Set.Icc u v :=
  Path.range_subpath_of_le p u v huv

theorem loop_product_nontrivial_of_ne {p q : Path a b} (h : ¬p.Homotopic q) :
    ¬(p.trans q.symm).Homotopic (Path.refl a) := by
  intro h0
  apply h
  apply Path.Homotopic.Quotient.eq.mp
  have he := Path.Homotopic.Quotient.eq.mpr h0
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at he
  have hr := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk q)) he
  simpa only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans] using hr

theorem loop_ne_of_product_nontrivial {p q : Path a a}
    (h : ¬(p.trans q.symm).Homotopic (Path.refl a)) : ¬p.Homotopic q := by
  intro he
  exact h ((he.hcomp (Path.Homotopic.refl q.symm)).trans (Path.Homotopic.trans_symm q))

theorem midSubpath_nontrivial (p q : Path a a) (u v : unitInterval)
    (hb : b=p u) (hc : c=p v) (hb' : b=q u) (hc' : c=q v)
    (hpre : ∀ t≤u,p t=q t) (hpost : ∀ t,v≤t → p t=q t)
    (hn : ¬(p.trans q.symm).Homotopic (Path.refl a)) :
    ¬((midSubpath p u v hb hc).trans (midSubpath q u v hb' hc').symm).Homotopic (Path.refl b) := by
  apply loop_product_nontrivial_of_ne
  intro he
  have hP := threeSubpath_homotopic p u v hb hc
  have hQ := threeSubpath_homotopic q u v hb' hc'
  have e1 := preSubpath_ext p q u hb hb' hpre
  have e2 := postSubpath_ext p q v hc hc' hpost
  rw [← e1,← e2] at hQ
  have hh := ((Path.Homotopic.refl (preSubpath p u hb)).hcomp he).hcomp
    (Path.Homotopic.refl (postSubpath p v hc))
  exact (loop_ne_of_product_nontrivial hn) (hP.symm.trans (hh.trans hQ))

end ThreeSubpaths


section OuterStripLink
theorem stripCoeff_zero_sign (σ τ s t : ℝ) :
    stripCoeff σ 0 s t=stripCoeff τ 0 s t := by
  simp [stripCoeff,stripBeta,stripFactor]

theorem physicalSeam_eq (ε : ℝ) (hε : 0<ε) (t : unitInterval) (ht : t≤stripSeamA ∨ stripSeamB≤t) :
    physicalSideLoop (-1) ε (Or.inr rfl) hε t = physicalSideLoop 1 ε (Or.inl rfl) hε t := by
  apply congrArg normDisc
  apply Subtype.ext
  let p := halfRectParam (-1) ε (Or.inr rfl) t
  let q := halfRectParam 1 ε (Or.inl rfl) t
  change stripCoeff (-(-1)) 0 p.1 p.2 = stripCoeff (-(1)) 0 q.1 q.2
  have h : p=q := seamParam_equal ε t ht
  rw [h,stripCoeff_zero_sign (-(-1)) (-(1))]

theorem outerStrip_avoids (ε : ℝ) (hε : 0<ε) (x : OuterStrip ε) :
    stripCoeff 1 0 x.val.1 x.val.2 ∈ DiscCompl := by
  have ht (h : x.val.1= -2 ∨ x.val.1=2) : x.val.2 ≠ 0 := by
    intro hz
    have he : |x.val.2|=ε := x.prop.2.2.resolve_left (by
      intro h'; rcases h with h | h <;> rw [h] at h' <;> norm_num at h')
    rw [hz,abs_zero] at he
    linarith
  by_cases hs : x.val.1≤0
  · exact stripCoeff_avoid 1 0 _ _ (Or.inl ⟨rfl,hs⟩) ht
  · rw [stripCoeff_zero_sign 1 (-1)]
    exact stripCoeff_avoid (-1) 0 _ _ (Or.inr ⟨rfl,le_of_lt (lt_of_not_ge hs)⟩) ht

noncomputable def outerStripPoint (ε : ℝ) (hε : 0<ε) :
    ContinuousMap (OuterStrip ε) WeightDiscCompl := by
  refine normCM.comp ⟨fun x => ⟨stripCoeff 1 0 x.val.1 x.val.2,
      outerStrip_avoids ε hε x⟩,?_⟩
  have h : Continuous (fun x : OuterStrip ε => ((0:unitInterval),x.val)) :=
    continuous_const.prodMk continuous_subtype_val
  exact ((stripCoeff_cont 1).comp h).subtype_mk _

theorem physicalMid_in_outer (σ ε : ℝ) (hs : σ=1 ∨ σ=(-1)) (hε : 0<ε)
    (t : unitInterval) (ht : t ∈ Set.Icc stripSeamA stripSeamB) :
    physicalSideLoop σ ε hs hε t ∈ Set.range (outerStripPoint ε hε) := by
  let x : OuterStrip ε := ⟨halfRectParam σ ε hs t,middleParam_outer σ ε hs hε t ht⟩
  refine ⟨x,?_⟩
  apply congrArg normDisc
  apply Subtype.ext
  change stripCoeff 1 0 x.val.1 x.val.2 = stripCoeff (-σ) 0 x.val.1 x.val.2
  exact stripCoeff_zero_sign 1 (-σ) _ _

theorem outerStrip_nonnull (ε : ℝ) (hε : 0<ε) :
    ¬ (ContinuousMap.mk (Subtype.val : Set.range (outerStripPoint ε hε) → WeightDiscCompl)
      continuous_subtype_val).Nullhomotopic := by
  let p := physicalSideLoop (-1) ε (Or.inr rfl) hε
  let q := physicalSideLoop 1 ε (Or.inl rfl) hε
  let u := stripSeamA
  let v := stripSeamB
  have huv : u≤v := by change (1/8:ℝ)≤7/8; norm_num
  have hu : p u=q u := physicalSeam_eq ε hε u (Or.inl le_rfl)
  have hv : p v=q v := physicalSeam_eq ε hε v (Or.inr le_rfl)
  let L := midSubpath p u v rfl rfl
  let R := midSubpath q u v hu hv
  have hn : ¬(L.trans R.symm).Homotopic (Path.refl _) :=
    midSubpath_nontrivial p q u v rfl rfl hu hv
      (fun t ht => physicalSeam_eq ε hε t (Or.inl ht))
      (fun t ht => physicalSeam_eq ε hε t (Or.inr ht))
      (physicalSideLoop_nontrivial ε hε)
  apply loop_subset_nonnull (L.trans R.symm) _ hn
  intro t
  have hx : (L.trans R.symm) t ∈ Set.range (L.trans R.symm) := Set.mem_range_self t
  rw [Path.trans_range,Path.symm_range,unit_mid_range p u v huv rfl rfl,
    unit_mid_range q u v huv hu hv] at hx
  rcases hx with ⟨s,hs,he⟩|⟨s,hs,he⟩
  · rw [← he]
    exact physicalMid_in_outer (-1) ε (Or.inr rfl) hε s hs
  · rw [← he]
    exact physicalMid_in_outer 1 ε (Or.inl rfl) hε s hs

end OuterStripLink


section MatchActualChart
theorem weight_chart_unit (u : Circle) (b : ℂ) :
    weight (chartTuple u.val b)=27+‖b‖^2 := by
  unfold weight chartTuple
  simp only [norm_mul,norm_neg,norm_pow,Circle.norm_coe,one_pow,mul_one,one_mul]
  norm_num

noncomputable def rawScale (p : ℂ × ℂ) : ℝ := (weight p)^(-1/6:ℝ)

theorem rawScale_pos (p : ℂ × ℂ) (hp : 0<weight p) : 0<rawScale p :=
  Real.rpow_pos_of_pos hp _

theorem rawScale_pow (p : ℂ × ℂ) (hp : 0<weight p) :
    rawScale p^6=(weight p)⁻¹ := by
  rw [rawScale,← Real.rpow_mul_natCast hp.le]
  norm_num [Real.rpow_neg_one]

noncomputable def rawWeighted (p : ℂ × ℂ) (hp : 0<weight p) : WeightedSphere :=
  ⟨dilate (rawScale p) p,by
    change weight (dilate (rawScale p) p)=1
    rw [weight_dilate _ _ (rawScale_pos p hp).le,rawScale_pow p hp,inv_mul_cancel₀ hp.ne']⟩

theorem rawWeighted_normDisc (p : DiscCompl) :
    rawWeighted p.val (disc_weight_pos p) = (normDisc p).val := rfl

theorem chart_unit_weight_pos (u : Circle) (b : ℂ) :
    0<weight (chartTuple u.val b) := by rw [weight_chart_unit]; positivity

theorem rawChart_scale_cube (u : Circle) (b : ℂ) :
    rawScale (chartTuple u.val b) ^ 3 = (betaDenom b)⁻¹ := by
  have hr := rawScale_pos _ (chart_unit_weight_pos u b)
  apply (pow_left_inj₀ (pow_nonneg hr.le 3) (inv_nonneg.mpr (betaDenom_pos b).le) (by norm_num : 2≠0)).mp
  rw [← pow_mul,show 3*2=6 by norm_num,rawScale_pow _ (chart_unit_weight_pos u b),inv_pow,
    betaDenom_sq,weight_chart_unit]

theorem chart_amp_sqrt (b : ℂ) :
    Real.sqrt (1-‖(betaIn b).val‖^2)=Real.sqrt 27*(betaDenom b)⁻¹ := by
  have hd := betaDenom_pos b
  apply (pow_left_inj₀ (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hd.le)) (by norm_num : 2≠0)).mp
  rw [Real.sq_sqrt (disk_amp_pos (betaIn b)).le,mul_pow,Real.sq_sqrt (by norm_num:0≤(27:ℝ)),inv_pow]
  change 1-‖(betaDenom b)⁻¹ • b‖^2=27*(betaDenom b ^ 2)⁻¹
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),mul_pow,inv_pow]
  field_simp [hd.ne']
  nlinarith [betaDenom_sq b]

theorem bend_scaled_chart (u : Circle) (r : ℝ) (hr : 0<r) :
    bend ((r:ℂ)^2*(-3*u.val^2)) = -(↑(Real.sqrt 27*r^3):ℂ)*u.val^2 := by
  have ha : (r:ℂ)^2*(-3*u.val^2) = -(((3*r^2:ℝ):ℂ))*u.val^2 := by push_cast; ring
  rw [ha,bend]
  have hrt : 0<3*r^2 := by positivity
  have hn : ‖-(((3*r^2:ℝ):ℂ))*u.val^2‖ = 3*r^2 := by
    rw [norm_mul,norm_neg,norm_pow,Circle.norm_coe,one_pow,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hrt]
  rw [hn,Complex.real_smul]
  have hP : Real.sqrt (3*r^2)*(3*r^2)=Real.sqrt 27*r^3 := by
    apply (pow_left_inj₀ (mul_nonneg (Real.sqrt_nonneg _) hrt.le)
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr.le _)) (by norm_num : 2≠0)).mp
    rw [mul_pow,Real.sq_sqrt hrt.le,mul_pow (Real.sqrt 27) (r^3) 2,
      Real.sq_sqrt (by norm_num : 0≤(27:ℝ))]
    ring
  have h2 := congrArg Complex.ofReal hP
  rw [Complex.ofReal_mul] at h2
  rw [← h2]
  ring

theorem chart_circle_pow (θ : ℝ) (n : ℕ) :
    (Circle.exp (θ/2)).val^n = (Circle.exp (n*θ/2)).val := by
  rw [Circle.coe_exp,Circle.coe_exp,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem roundSlit_inverse_coordinates (θ : AngleSlit) (b : ℂ) :
    ((roundSlitChart.symm (θ,b)).val.val.val) =
      torusPair ((-1:Circle) * Circle.exp θ.val,diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)) := by
  change torusPair (((-1:Circle)⁻¹)*Circle.exp θ.val,diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)) = _
  rw [inv_neg,inv_one]

noncomputable def actualChart (θ : AngleSlit) (b : ℂ) : RoundComplexSphere :=
  (roundSlitChart.symm (θ,b)).val.val

theorem actualChart_normalized (θ : AngleSlit) (b : ℂ) :
    actualChart θ b = roundSphere
      (rawWeighted (chartTuple (Circle.exp (θ.val/2)).val b)
        (chart_unit_weight_pos _ _)) := by
  let u := Circle.exp (θ.val/2)
  let r := rawScale (chartTuple u.val b)
  have hr : 0<r := rawScale_pos _ (chart_unit_weight_pos _ _)
  have hr3 : r^3=(betaDenom b)⁻¹ := rawChart_scale_cube u b
  have h2 : u.val^2=(Circle.exp θ.val).val := by
    change (Circle.exp (θ.val/2)).val^2=(Circle.exp θ.val).val
    rw [chart_circle_pow,show ((2:ℕ):ℝ)*θ.val/2=θ.val by norm_num <;> ring]
  have h3 : u.val^3=(Circle.exp (3/2*θ.val)).val := by
    change (Circle.exp (θ.val/2)).val^3=(Circle.exp (3/2*θ.val)).val
    rw [chart_circle_pow,show ((3:ℕ):ℝ)*θ.val/2=3/2*θ.val by norm_num <;> ring]
  apply Subtype.ext
  rw [show (actualChart θ b).val = _ from roundSlit_inverse_coordinates θ b]
  apply Prod.ext
  · change Real.sqrt (1-‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖^2) •
      (((-1:Circle)*Circle.exp θ.val).val) =
      bend ((r:ℂ)^2*(-3*u.val^2))
    rw [bend_scaled_chart u r hr,h2,hr3,circle_neg_mul,Circle.coe_neg]
    have hd : ‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖=‖(betaIn b).val‖ := by
      change ‖(Circle.exp (3/2*θ.val)).val*(betaIn b).val‖=_
      rw [norm_mul,Circle.norm_coe,one_mul]
    rw [hd,chart_amp_sqrt,Complex.real_smul]
    ring
  · change (Circle.exp (3/2*θ.val)).val*((betaDenom b)⁻¹ • b) =
      (r:ℂ)^3*(u.val^3*b)
    rw [h3,Complex.real_smul,← Complex.ofReal_pow,hr3]
    ring

end MatchActualChart


section ExtendThrough
noncomputable def extendThrough {X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    {U : Set X} (hu : IsOpen U) (e : Z ≃ₜ U) (f : Z ≃ₜ Z)
    {K : Set Z} (hK : IsCompact K) (hf : ∀ z∉K,f z=z) : X ≃ₜ X := by
  let J : Set X := (fun z => (e z).val) '' K
  have hj : IsCompact J := hK.image (continuous_subtype_val.comp e.continuous)
  have hJU : J ⊆ U := by rintro _ ⟨z,_,rfl⟩; exact (e z).prop
  refine extendHomeo hu hj.isClosed hJU (e.symm.trans (f.trans e)) (fun x hx => ?_)
  have hh : e.symm x∉K := by
    intro hg
    exact hx ⟨e.symm x,hg,congrArg Subtype.val (e.apply_symm_apply x)⟩
  change e (f (e.symm x)) = x
  rw [hf _ hh,e.apply_symm_apply]

theorem extendThrough_apply {X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    {U : Set X} (hu : IsOpen U) (e : Z ≃ₜ U) (f : Z ≃ₜ Z)
    {K : Set Z} (hK : IsCompact K) (hf : ∀ z∉K,f z=z) (z : Z) :
    extendThrough hu e f hK hf (e z).val = (e (f z)).val := by
  change extendHomeoFun (e.symm.trans (f.trans e)) (e z).val = _
  rw [extendHomeoFun_on]
  change (e (f (e.symm (e z)))).val = _
  rw [e.symm_apply_apply]

theorem extendThrough_fixed {X Z : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    {U : Set X} (hu : IsOpen U) (e : Z ≃ₜ U) (f : Z ≃ₜ Z)
    {K : Set Z} (hK : IsCompact K) (hf : ∀ z∉K,f z=z) {x : X}
    (hx : x ∉ (fun z => (e z).val) '' K) :
    extendThrough hu e f hK hf x=x := by
  by_cases hU : x∈U
  · let z := e.symm ⟨x,hU⟩
    have hz : (e z).val=x := by simp [z]
    have hv : z∉K := fun hh => hx ⟨z,hh,hz⟩
    rw [← hz,extendThrough_apply,hf _ hv]
  · exact extendHomeoFun_off _ hU

def supportBox : Set StripSpace := {p | |p.1|≤5 ∧ sqRad p≤25}

theorem supportBox_closed : IsClosed supportBox := by
  have hq : Continuous sqRad := by unfold sqRad; fun_prop
  have hp : Continuous (fun p : StripSpace => |p.1|) := continuous_fst.abs
  exact (isClosed_le hp continuous_const).inter (isClosed_le hq continuous_const)

theorem supportBox_compact : IsCompact supportBox := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (Set.Icc (-5:ℝ) 5 ×ˢ (Set.Icc (-5:ℝ) 5 ×ˢ Set.Icc (-5:ℝ) 5))).of_isClosed_subset
    supportBox_closed
  intro p hp
  have hp' : |p.1|≤5 ∧ sqRad p≤25 := hp
  have k₁ : |p.2.1|≤5 := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
    rw [sq_abs]
    unfold sqRad at hp'
    linarith [hp'.2,sq_nonneg p.2.2]
  have k₂ : |p.2.2|≤5 := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
    rw [sq_abs]
    unfold sqRad at hp'
    linarith [hp'.2,sq_nonneg p.2.1]
  exact ⟨abs_le.mp hp'.1,abs_le.mp k₁,abs_le.mp k₂⟩

def localSupport : Set TrimAngles := Subtype.val ⁻¹' supportBox

theorem localSupport_compact : IsCompact localSupport := by
  rw [Subtype.isCompact_iff]
  have he : (Subtype.val : TrimAngles → StripSpace) '' localSupport = supportBox := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩; exact hw
    · intro hz
      have hz' : sqRad z≤25 := hz.2
      have h₂ : |z.2.2|≤5 := by
        apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
        rw [sq_abs]
        unfold sqRad at hz'
        linarith [sq_nonneg z.2.1]
      exact ⟨⟨z,h₂.trans_lt (by linarith [Real.one_le_pi_div_two])⟩,hz,rfl⟩
  rw [he]
  exact supportBox_compact

theorem supportedTwist_fixed (p : TrimAngles) (hp : p∉localSupport) :
    supportedTwist p=p := by
  apply Subtype.ext
  have h : 5≤|p.val.1| ∨ (5:ℝ)^2≤sqRad p.val := by
    by_contra! hh
    exact hp ⟨hh.1.le,by linarith [hh.2]⟩
  change signedTwist 1 p.val=p.val
  rw [signedTwist,supportTwist_fixed p.val h,mul_zero,smallRotate_zero]

noncomputable def trimChart : TrimAngles ≃ₜ slitRound :=
  angularCoordinates.trans roundSlitChart.symm

noncomputable def torusTwist : RoundTorus ≃ₜ RoundTorus :=
  extendThrough slitRound_open trimChart supportedTwist localSupport_compact supportedTwist_fixed

noncomputable def torusSupport : Set RoundTorus :=
  (fun z => (trimChart z).val) '' localSupport

theorem torusSupport_compact : IsCompact torusSupport :=
  localSupport_compact.image (continuous_subtype_val.comp trimChart.continuous)

theorem roundTorus_open : IsOpen {q : RoundComplexSphere | q.val.1≠0} :=
  isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)

theorem torusTwist_fixed (p : RoundTorus) (hp : p∉torusSupport) : torusTwist p=p :=
  extendThrough_fixed slitRound_open trimChart supportedTwist localSupport_compact supportedTwist_fixed hp

noncomputable def roundTwist : RoundComplexSphere ≃ₜ RoundComplexSphere :=
  extendThrough roundTorus_open (Homeomorph.refl RoundTorus) torusTwist torusSupport_compact torusTwist_fixed

noncomputable abbrev trimIntoRound (p : TrimAngles) : RoundComplexSphere := (trimChart p).val.val

theorem roundTwist_apply (p : TrimAngles) :
    roundTwist (trimIntoRound p)=trimIntoRound (supportedTwist p) := by
  have hp := extendThrough_apply roundTorus_open (Homeomorph.refl RoundTorus) torusTwist
    torusSupport_compact torusTwist_fixed (trimChart p).val
  change roundTwist (trimIntoRound p) = (torusTwist (trimChart p).val).val at hp
  rw [hp]
  exact congrArg Subtype.val
    (extendThrough_apply slitRound_open trimChart supportedTwist localSupport_compact supportedTwist_fixed p)

end ExtendThrough


section StripIdentity
noncomputable def planeCoord (p : ℝ × ℝ) : TrimAngles :=
  ⟨(p.1,p.2,0),by
    change |(0:ℝ)|<50*Real.pi
    have h := Real.pi_pos
    simp [h]⟩

theorem planeCoord_inj : Function.Injective planeCoord := by
  intro p q hp
  have hh := congrArg Subtype.val hp
  exact Prod.ext (congrArg (fun x : StripSpace => x.1) hh)
    (congrArg (fun x : StripSpace => x.2.1) hh)

theorem trimIntoRound_inj : Function.Injective trimIntoRound :=
  Subtype.val_injective.comp (Subtype.val_injective.comp trimChart.injective)

theorem roundTwisted_plane (p : ℝ × ℝ) (hx : |p.1|≤4) (hy : |p.2|≤4) :
    (supportedTwist (planeCoord p)).val = twistedStrip p.1 p.2 := by
  have hh : sqRad (planeCoord p).val ≤ (4:ℝ)^2 := by
    change p.2^2+(0:ℝ)^2≤4^2
    rw [zero_pow (by norm_num),add_zero,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  change signedTwist 1 (planeCoord p).val = _
  unfold signedTwist
  rw [supportTwist_plateau _ hx hh,one_mul]
  rfl

theorem twisted_identity_chart (p : ℝ × ℝ) (hp : |p.1|≤4) (hq : |p.2|≤4)
    (σ : ℝ) (hd : stripCoeff σ 0 p.1 p.2 ∈ DiscCompl) :
    roundTwist (trimIntoRound (planeCoord p)) =
      roundSphere (normDisc ⟨stripCoeff σ 0 p.1 p.2,hd⟩).val := by
  rw [roundTwist_apply]
  let r := supportedTwist (planeCoord p)
  let a := (angularCoordinates r).1
  let b := (angularCoordinates r).2
  change actualChart a b = _
  rw [actualChart_normalized]
  apply congrArg roundSphere
  let f : DiscCompl := ⟨stripCoeff σ 0 p.1 p.2,hd⟩
  rw [← rawWeighted_normDisc f]
  have hr : r.val=twistedStrip p.1 p.2 := roundTwisted_plane p hp hq
  have ha : a.val = (p.2*Real.sin (stripAngle p.1))/50 := by
    change r.val.2.2/50=_
    rw [hr]
    simp [twistedStrip,rotateLayer]
  have hb : b = ⟨p.1,p.2*Real.cos (stripAngle p.1)⟩ := by
    change complexCoords r.val=_
    rw [hr]
    simp [complexCoords,twistedStrip,rotateLayer]
  have hu : (Circle.exp (a.val/2)).val = stripU 0 p.1 p.2 := by
    rw [Circle.coe_exp,ha,stripU]
    simp
    congr 1
    push_cast
    ring
  have hB : b = stripBeta σ 0 p.1 p.2 := by
    rw [hb]
    simp [stripBeta,stripFactor]
  have he : chartTuple (Circle.exp (a.val/2)).val b = f.val := by
    rw [hu,hB]
    rfl
  apply Subtype.ext
  change dilate (rawScale _) (chartTuple (Circle.exp (a.val/2)).val b) =
    dilate (rawScale _) f.val
  rw [he]

theorem outerStripPoint_inj (ε : ℝ) (hε : 0<ε) (hε' : ε≤4) :
    Function.Injective (outerStripPoint ε hε) := by
  intro p q hpq
  have hp := twisted_identity_chart p.val p.prop.1 (p.prop.2.1.trans hε') 1
    (outerStrip_avoids ε hε p)
  have hq := twisted_identity_chart q.val q.prop.1 (q.prop.2.1.trans hε') 1
    (outerStrip_avoids ε hε q)
  have hh := congrArg (fun p : WeightDiscCompl => roundSphere p.val) hpq
  have he : roundTwist (trimIntoRound (planeCoord p.val))=
      roundTwist (trimIntoRound (planeCoord q.val)) := hp.trans (hh.trans hq.symm)
  apply Subtype.ext
  exact planeCoord_inj (trimIntoRound_inj (roundTwist.injective he))

end StripIdentity


section CircleTransfer
noncomputable def planarNorm (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1^2+p.2^2)

theorem planarNorm_sq (p : ℝ × ℝ) : planarNorm p^2=p.1^2+p.2^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem squareNorm_ge (p : OuterStrip 4) : 4≤planarNorm p.val := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (Real.sqrt_nonneg _) (by norm_num:2≠0)).mp
  change (4:ℝ)^2 ≤ planarNorm p.val^2
  rw [planarNorm_sq]
  rcases p.prop.2.2 with hl|hr
  · have hh := congrArg (fun z : ℝ => z^2) hl
    rw [sq_abs] at hh
    linarith [sq_nonneg p.val.2]
  · have hh := congrArg (fun z : ℝ => z^2) hr
    rw [sq_abs] at hh
    linarith [sq_nonneg p.val.1]

noncomputable def circleFactor (c : unitInterval) (p : OuterStrip 4) : ℝ :=
  (1-c.val)+c.val*(4/planarNorm p.val)

theorem circleFactor_pos (c : unitInterval) (p : OuterStrip 4) : 0<circleFactor c p := by
  have hp : 0<4/planarNorm p.val := div_pos (by norm_num) ((by norm_num : 0<(4:ℝ)).trans_le (squareNorm_ge p))
  have hh : 0≤1-c.val := sub_nonneg.mpr c.prop.2
  rcases eq_or_lt_of_le c.prop.1 with h|h
  · have hz : c.val=0 := h.symm
    norm_num [circleFactor,hz]
  · exact add_pos_of_nonneg_of_pos hh (mul_pos h hp)

theorem circleFactor_le (c : unitInterval) (p : OuterStrip 4) : circleFactor c p≤1 := by
  have hh : 4/planarNorm p.val≤1 :=
    (div_le_one ((by norm_num : 0<(4:ℝ)).trans_le (squareNorm_ge p))).mpr (squareNorm_ge p)
  have hc := mul_le_mul_of_nonneg_left hh c.prop.1
  unfold circleFactor
  linarith

theorem circleFactor_flat (c : unitInterval) (p : OuterStrip 4) (h : p.val.2=0) :
    circleFactor c p=1 := by
  have hh : |p.val.1|=4 := p.prop.2.2.resolve_right (by simp [h])
  have ht : planarNorm p.val=4 := by
    unfold planarNorm
    rw [h,zero_pow (by norm_num),add_zero,Real.sqrt_sq_eq_abs,hh]
  simp [circleFactor,ht]

noncomputable def circleBlend (c : unitInterval) (p : OuterStrip 4) : ℝ × ℝ :=
    (circleFactor c p*p.val.1,circleFactor c p*p.val.2)

theorem circleBlend_bounds (c : unitInterval) (p : OuterStrip 4) :
    |(circleBlend c p).1|≤4 ∧ |(circleBlend c p).2|≤4 := by
  change |circleFactor c p*p.val.1|≤4 ∧ |circleFactor c p*p.val.2|≤4
  rw [abs_mul,abs_mul,abs_of_pos (circleFactor_pos c p)]
  exact ⟨(mul_le_mul_of_nonneg_right (circleFactor_le c p) (abs_nonneg _)).trans (by simpa using p.prop.1),
    (mul_le_mul_of_nonneg_right (circleFactor_le c p) (abs_nonneg _)).trans (by simpa using p.prop.2.1)⟩

theorem circleBlend_avoids (c : unitInterval) (p : OuterStrip 4) :
    ((circleBlend c p).1= -2 ∨ (circleBlend c p).1=2) → (circleBlend c p).2≠0 := by
  intro hx hy
  have yy : p.val.2=0 := (mul_eq_zero.mp hy).resolve_left (circleFactor_pos _ _).ne'
  have xx : |p.val.1|=4 := p.prop.2.2.resolve_right (by simp [yy])
  have hf := circleFactor_flat c p yy
  change circleFactor c p*p.val.1 = -2 ∨ circleFactor c p*p.val.1=2 at hx
  rw [hf,one_mul] at hx
  rcases hx with h|h <;> simp [h] at xx <;> norm_num at xx

theorem strip_avoid_point (p : ℝ × ℝ) (h : (p.1= -2 ∨ p.1=2) → p.2≠0) :
    stripCoeff 1 0 p.1 p.2 ∈ DiscCompl := by
  by_cases hs : p.1≤0
  · exact stripCoeff_avoid 1 0 _ _ (Or.inl ⟨rfl,hs⟩) h
  · rw [stripCoeff_zero_sign 1 (-1)]
    exact stripCoeff_avoid (-1) 0 _ _ (Or.inr ⟨rfl,le_of_lt (lt_of_not_ge hs)⟩) h

theorem circleBlend_cont : Continuous (fun q : unitInterval × OuterStrip 4 => circleBlend q.1 q.2) := by
  have hh : Continuous (fun p : OuterStrip 4 => planarNorm p.val) := by unfold planarNorm; fun_prop
  have hi : Continuous (fun p : OuterStrip 4 => (4:ℝ)/planarNorm p.val) :=
    continuous_const.div hh (fun p => ne_of_gt ((by norm_num : 0<(4:ℝ)).trans_le (squareNorm_ge p)))
  have hU : Continuous (fun q : unitInterval × OuterStrip 4 => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hF : Continuous (fun q : unitInterval × OuterStrip 4 => circleFactor q.1 q.2) :=
    (continuous_const.sub hU).add (hU.mul (hi.comp continuous_snd))
  have hQ : Continuous (fun q : unitInterval × OuterStrip 4 => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hF.mul (continuous_fst.comp hQ)).prodMk (hF.mul (continuous_snd.comp hQ))

noncomputable def circleTransfer : ContinuousMap (unitInterval × OuterStrip 4) WeightDiscCompl :=
  normCM.comp ⟨fun q => ⟨stripCoeff 1 0 (circleBlend q.1 q.2).1 (circleBlend q.1 q.2).2,
    strip_avoid_point _ (circleBlend_avoids q.1 q.2)⟩,
    ((stripCoeff_cont 1).comp (continuous_const.prodMk circleBlend_cont)).subtype_mk _⟩

theorem circleTransfer_zero (p : OuterStrip 4) :
    circleTransfer (0,p)=outerStripPoint 4 (by norm_num) p := by
  apply congrArg normDisc
  apply Subtype.ext
  change stripCoeff 1 0 (circleBlend 0 p).1 (circleBlend 0 p).2 = stripCoeff 1 0 p.val.1 p.val.2
  simp [circleBlend,circleFactor]

abbrev CircleStrip := {p : ℝ × ℝ | p.1^2+p.2^2=16}

theorem circleStrip_avoids (p : CircleStrip) :
    stripCoeff 1 0 p.val.1 p.val.2 ∈ DiscCompl := by
  apply strip_avoid_point
  intro h hz
  have hh : p.val.1^2+p.val.2^2=16 := p.prop
  rcases h with h|h <;> rw [h,hz] at hh <;> norm_num at hh

noncomputable def circleStripPoint : ContinuousMap CircleStrip WeightDiscCompl :=
  normCM.comp ⟨fun p => ⟨stripCoeff 1 0 p.val.1 p.val.2,circleStrip_avoids p⟩,
    ((stripCoeff_cont 1).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

theorem circleBlend_on_circle (p : OuterStrip 4) : circleBlend 1 p∈CircleStrip := by
  let r := planarNorm p.val
  have hr : 0<r := (by norm_num : 0<(4:ℝ)).trans_le (squareNorm_ge p)
  have hs : r^2=p.val.1^2+p.val.2^2 := planarNorm_sq _
  have hh : circleFactor 1 p=4/r := by simp [circleFactor,r]
  change (circleFactor 1 p*p.val.1)^2+(circleFactor 1 p*p.val.2)^2=16
  rw [hh]
  field_simp [hr.ne']
  nlinarith [hs]

noncomputable def blendToCircle : ContinuousMap (OuterStrip 4) CircleStrip :=
  ⟨fun p => ⟨circleBlend 1 p,circleBlend_on_circle p⟩,
    (circleBlend_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem circleStripPoint_nonnull : ¬circleStripPoint.Nullhomotopic := by
  intro hN
  have hO : (outerStripPoint 4 (by norm_num)).Nullhomotopic := by
    let G := circleStripPoint.comp blendToCircle
    have H : ContinuousMap.Homotopy (outerStripPoint 4 (by norm_num)) G :=
      { toContinuousMap := circleTransfer
        map_zero_left := circleTransfer_zero
        map_one_left := fun _ => rfl }
    obtain ⟨a,ha⟩ := hN.comp_left blendToCircle
    exact ⟨a, (show (outerStripPoint 4 (by norm_num)).Homotopic G from ⟨H⟩).trans ha⟩
  let p := outerStripPoint 4 (by norm_num)
  have hC : IsCompact (OuterStrip 4) := by
    apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-4:ℝ) 4 ×ˢ Set.Icc (-4:ℝ) 4)).of_isClosed_subset
    · have h1 : Continuous (fun q : ℝ×ℝ => |q.1|) := continuous_fst.abs
      have h2 : Continuous (fun q : ℝ×ℝ => |q.2|) := continuous_snd.abs
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        ((isClosed_eq h1 continuous_const).union (isClosed_eq h2 continuous_const)))
    · intro q hq
      exact ⟨abs_le.mp hq.1,abs_le.mp hq.2.1⟩
  letI : CompactSpace (OuterStrip 4) := isCompact_iff_compactSpace.mp hC
  let h := outerStripPoint_inj 4 (by norm_num) le_rfl
  let e : OuterStrip 4 ≃ₜ Set.range p :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (Set.rangeFactorization p)
        ⟨fun _ _ he => h (congrArg Subtype.val he),Set.rangeFactorization_surjective⟩)
      (p.continuous.subtype_mk _)
  apply outerStrip_nonnull 4 (by norm_num)
  have he : p.comp (⟨e.symm,e.symm.continuous⟩ : ContinuousMap (Set.range p) (OuterStrip 4)) =
      ContinuousMap.mk (Subtype.val : Set.range p → WeightDiscCompl) continuous_subtype_val := by
    apply ContinuousMap.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  rw [← he]
  exact hO.comp_left (⟨e.symm,e.symm.continuous⟩ : ContinuousMap (Set.range p) (OuterStrip 4))

end CircleTransfer


section DiskFiberMove
noncomputable def localMoveRadius (c : ℂ) : ℝ := (1+‖c‖)/2

theorem localMoveR_pos (c : ℂ) : 0<localMoveRadius c := by
  unfold localMoveRadius
  positivity

theorem localMoveR_bounds (c : ℂ) (hc : ‖c‖<1) :
    ‖c‖<localMoveRadius c ∧ localMoveRadius c<1 := by
  unfold localMoveRadius
  constructor <;> linarith

theorem localMove_pre_norm (c : ℂ) (hc : ‖c‖<1) :
    ‖(localMoveRadius c)⁻¹ • c‖<1 := by
  have hR := localMoveR_pos c
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  exact (inv_mul_lt_iff₀ hR).mpr (by simpa using (localMoveR_bounds c hc).1)

noncomputable def localFiberMove (c : ℂ) (hc : ‖c‖<1) : ℂ ≃ₜ ℂ :=
  let S := Homeomorph.smulOfNeZero (localMoveRadius c) (localMoveR_pos c).ne'
  S.symm.trans ((moveBallCenter ((localMoveRadius c)⁻¹ • c) (localMove_pre_norm c hc)).trans S)

theorem localFiberMove_formula (c : ℂ) (hc : ‖c‖<1) (x : ℂ) :
    localFiberMove c hc x = x + max 0 (1-(localMoveRadius c)⁻¹ * ‖x‖) • c := by
  let R := localMoveRadius c
  have hr : 0<R := localMoveR_pos c
  change R • (moveBallCenter (R⁻¹ • c) (localMove_pre_norm c hc) (R⁻¹ • x)) = _
  rw [moveBallCenter_apply,bumpShift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    smul_add,smul_smul,smul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hM (t : ℝ) : R*t*R⁻¹=t := by field_simp [hr.ne']
  rw [hM]

theorem localFiberMove_zero (c : ℂ) (hc : ‖c‖<1) : localFiberMove c hc 0=c := by
  simp [localFiberMove_formula]

theorem localFiberMove_fixed (c : ℂ) (hc : ‖c‖<1) (x : ℂ) (hx : localMoveRadius c≤‖x‖) :
    localFiberMove c hc x=x := by
  have hh : 1 ≤ (localMoveRadius c)⁻¹*‖x‖ := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (localMoveR_pos c)).2 (by simpa using hx)
  rw [localFiberMove_formula,max_eq_left (sub_nonpos.mpr hh),zero_smul,add_zero]

theorem localFiberMove_disk (c : ℂ) (hc : ‖c‖<1) (x : ℂ) :
    ‖localFiberMove c hc x‖<1 ↔ ‖x‖<1 := by
  by_cases hx : ‖x‖<localMoveRadius c
  · constructor
    · exact fun _ => hx.trans (localMoveR_bounds c hc).2
    · intro _
      have hR := localMoveR_pos c
      let y := (localMoveRadius c)⁻¹ • x
      have hy : ‖y‖<1 := by
        change ‖(localMoveRadius c)⁻¹ • x‖<1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
        exact (inv_mul_lt_iff₀ hR).2 (by simpa using hx)
      have hh := (moveBallCenter_mem _ (localMove_pre_norm c hc) y).2 hy
      change ‖(localMoveRadius c) • (moveBallCenter ((localMoveRadius c)⁻¹ • c)
        (localMove_pre_norm c hc) y)‖<1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
      exact (mul_lt_mul_of_pos_left hh hR).trans_le (by simpa using (localMoveR_bounds c hc).2.le)
  · rw [localFiberMove_fixed _ _ _ (le_of_not_gt hx)]

noncomputable def diskFiberMove (c : ℂ) (hc : ‖c‖<1) : DiskComplex ≃ₜ DiskComplex :=
  (localFiberMove c hc).subtype fun x => by
    simp only [Metric.mem_ball,dist_zero_right]
    exact (localFiberMove_disk c hc x).symm

noncomputable def diskFiberSupport (c : ℂ) : Set DiskComplex :=
  (Subtype.val : DiskComplex→ℂ) ⁻¹' (Metric.closedBall 0 (localMoveRadius c))

theorem diskFiberSupport_compact (c : ℂ) (hc : ‖c‖<1) : IsCompact (diskFiberSupport c) := by
  rw [Subtype.isCompact_iff]
  have hs : Metric.closedBall (0:ℂ) (localMoveRadius c) ⊆ DiskComplex := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_lt (localMoveR_bounds c hc).2
  have hRs : Metric.closedBall (0:ℂ) (localMoveRadius c) ⊆
      Set.range (Subtype.val : DiskComplex→ℂ) := by
    intro z hz
    exact ⟨⟨z,hs hz⟩,rfl⟩
  rw [diskFiberSupport,image_preimage_eq_of_subset hRs]
  exact isCompact_closedBall 0 _

theorem diskFiberMove_outside (c : ℂ) (hc : ‖c‖<1) (b : DiskComplex)
    (hb : b∉diskFiberSupport c) : diskFiberMove c hc b=b := by
  apply Subtype.ext
  apply localFiberMove_fixed
  have h : b.val ∉ Metric.closedBall (0:ℂ) (localMoveRadius c) := hb
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact (lt_of_not_ge h).le

noncomputable def roundSwap : RoundComplexSphere ≃ₜ RoundComplexSphere :=
  (Homeomorph.prodComm ℂ ℂ).subtype (fun p => by simp [add_comm])

abbrev OppTorus := {p : RoundComplexSphere // p.val.2≠0}

noncomputable def oppTorusChart : OppTorus ≃ₜ Circle × DiskComplex :=
  (roundSwap.subtype (fun _ => Iff.rfl)).trans solidTorus

theorem oppTorus_open : IsOpen {q : RoundComplexSphere | q.val.2≠0} :=
  isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val)

noncomputable def roundFiberMove (c : ℂ) (hc : ‖c‖<1) : RoundComplexSphere ≃ₜ RoundComplexSphere :=
  extendThrough oppTorus_open oppTorusChart.symm
    ((Homeomorph.refl Circle).prodCongr (diskFiberMove c hc))
    (isCompact_univ.prod (diskFiberSupport_compact c hc))
    (fun z hz => Prod.ext rfl (diskFiberMove_outside c hc _ (fun h => hz ⟨Set.mem_univ _,h⟩)))

theorem roundFiberMove_at (c : ℂ) (hc : ‖c‖<1) (q : OppTorus) :
    (roundFiberMove c hc q.val).val.1=localFiberMove c hc q.val.val.1 := by
  have he := extendThrough_apply oppTorus_open oppTorusChart.symm
    ((Homeomorph.refl Circle).prodCongr (diskFiberMove c hc))
    (isCompact_univ.prod (diskFiberSupport_compact c hc))
    (fun z hz => Prod.ext rfl (diskFiberMove_outside c hc _ (fun h => hz ⟨Set.mem_univ _,h⟩)))
    (oppTorusChart q)
  rw [oppTorusChart.symm_apply_apply] at he
  exact congrArg (fun q : RoundComplexSphere => q.val.1) he

theorem roundFiberMove_zero_iff (c : ℂ) (hc : ‖c‖<1) (q : RoundComplexSphere) :
    (roundFiberMove c hc q).val.1=c ↔ q.val.1=0 := by
  by_cases h : q.val.2≠0
  · have hh := roundFiberMove_at c hc ⟨q,h⟩
    change (roundFiberMove c hc q).val.1=localFiberMove c hc q.val.1 at hh
    rw [hh]
    constructor
    · intro he
      exact (localFiberMove c hc).injective (he.trans (localFiberMove_zero c hc).symm)
    · intro he
      rw [he,localFiberMove_zero]
  · have h0 : q.val.2=0 := not_not.mp h
    have hh : ‖q.val.1‖=1 := by
      have hp := q.prop
      change ‖q.val.1‖^2+‖q.val.2‖^2=1 at hp
      rw [h0,norm_zero,zero_pow (by norm_num),add_zero] at hp
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : 2≠0)).mp (by simpa using hp)
    have ht : q ∉ ({q : RoundComplexSphere | q.val.2≠0} : Set RoundComplexSphere) := by
      exact h
    have ht' : roundFiberMove c hc q=q := extendHomeoFun_off _ ht
    rw [ht']
    constructor
    · intro e
      have hoc : ‖c‖=1 := (congrArg norm e).symm.trans hh
      exact False.elim (hoc.not_lt hc)
    · intro e
      simp [e] at hh

end DiskFiberMove


section RoundCircleIdentification
noncomputable def circleLatitude : ℂ := -(↑(Real.sqrt 27/(Real.sqrt 43)):ℂ)

theorem circleLatitude_sq : ‖circleLatitude‖^2 = 27/43 := by
  have ht : 0 < Real.sqrt 27/Real.sqrt 43 := by positivity
  rw [circleLatitude,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_pow,
    Real.sq_sqrt (by norm_num : 0≤(27:ℝ)),Real.sq_sqrt (by norm_num : 0≤(43:ℝ))]

theorem circleLatitude_in_disk : ‖circleLatitude‖<1 := by
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (by norm_num : 2≠0)).mp
  rw [circleLatitude_sq]
  norm_num

noncomputable def complexFromPlane (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩

theorem complexFromPlane_sq (p : ℝ × ℝ) :
    ‖complexFromPlane p‖^2=p.1^2+p.2^2 := by
  rw [Complex.sq_norm]
  change p.1*p.1+p.2*p.2=p.1^2+p.2^2
  ring

theorem planeCoord_first_zero (p : ℝ × ℝ) : (angularCoordinates (planeCoord p)).1.val=0 := by
  change (0:ℝ)/50=0
  norm_num

theorem trimIntoPlane_pair (p : ℝ × ℝ) :
    (trimIntoRound (planeCoord p)).val =
      (-(↑(Real.sqrt 27 * (betaDenom (complexFromPlane p))⁻¹):ℂ),
        (betaIn (complexFromPlane p)).val) := by
  let q := (angularCoordinates (planeCoord p))
  have h1 : q.1.val=0 := planeCoord_first_zero p
  have h2 : q.2=complexFromPlane p := rfl
  change (actualChart q.1 q.2).val=_
  rw [show (actualChart q.1 q.2).val = _ from roundSlit_inverse_coordinates q.1 q.2,h2]
  have ht : Circle.exp q.1.val=1 := by rw [h1,Circle.exp_zero]
  have ht' : Circle.exp (3/2*q.1.val)=1 := by rw [h1,mul_zero,Circle.exp_zero]
  rw [ht,ht']
  have hd : diskMultiply (1:Circle) (betaIn (complexFromPlane p))=betaIn (complexFromPlane p) := by
    apply Subtype.ext
    simp [diskMultiply]
  rw [hd]
  apply Prod.ext
  · change Real.sqrt (1-‖(betaIn (complexFromPlane p)).val‖^2) • (((-1:Circle)*1).val) = _
    rw [chart_amp_sqrt,mul_one,Circle.coe_neg,Circle.coe_one,Complex.real_smul,mul_neg,mul_one]
  · rfl

theorem circlePlane_latitude (p : CircleStrip) :
    (trimIntoRound (planeCoord p.val)).val.1=circleLatitude := by
  rw [trimIntoPlane_pair,circleLatitude]
  have ht : betaDenom (complexFromPlane p.val)=Real.sqrt 43 := by
    rw [betaDenom,complexFromPlane_sq]
    have hp : p.val.1^2+p.val.2^2=16 := p.prop
    rw [hp]
    norm_num
  rw [ht,div_eq_mul_inv]

theorem circlePlane_latitude_range (q : RoundComplexSphere) (hq : q.val.1=circleLatitude) :
    ∃ p : CircleStrip, trimIntoRound (planeCoord p.val)=q := by
  let b : ℂ := Real.sqrt 43 • q.val.2
  have hn : ‖q.val.2‖^2=16/43 := by
    have h := q.prop
    change ‖q.val.1‖^2+‖q.val.2‖^2=1 at h
    rw [hq,circleLatitude_sq] at h
    linarith
  have hb : ‖b‖^2=16 := by
    rw [show b = Real.sqrt 43 • q.val.2 from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<Real.sqrt 43),mul_pow,Real.sq_sqrt (by norm_num : 0≤(43:ℝ)),hn]
    norm_num
  let p : CircleStrip := ⟨(b.re,b.im),by
    have h' : complexFromPlane (b.re,b.im)=b := Complex.eta b
    change b.re^2+b.im^2=16
    exact (complexFromPlane_sq (b.re,b.im)).symm.trans ((congrArg (fun w : ℂ => ‖w‖ ^ 2) h').trans hb)⟩
  refine ⟨p,Subtype.ext (Prod.ext ((circlePlane_latitude p).trans hq.symm) ?_)⟩
  have ht : betaDenom b=Real.sqrt 43 := by rw [betaDenom,hb]; norm_num
  rw [trimIntoPlane_pair]
  change ((betaDenom b)⁻¹ • b)=q.val.2
  rw [ht,show b=Real.sqrt 43 • q.val.2 from rfl,smul_smul,
    inv_mul_cancel₀ (by positivity : Real.sqrt 43≠0),one_smul]

noncomputable def roundLink : Set RoundComplexSphere :=
  Set.range (fun p : CircleStrip => roundSphere (circleStripPoint p).val)

noncomputable def linkStraightener : RoundComplexSphere ≃ₜ RoundComplexSphere :=
  (roundFiberMove circleLatitude circleLatitude_in_disk).trans roundTwist

theorem linkStraightener_mem (p : RoundComplexSphere) :
    linkStraightener p∈roundLink ↔ p.val.1=0 := by
  constructor
  · intro hh
    obtain ⟨s,hs⟩ := hh
    have hsq : s.val.1^2+s.val.2^2=16 := s.prop
    have hp := twisted_identity_chart s.val (by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]
      linarith [hsq,sq_nonneg s.val.2]) (by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]
      linarith [hsq,sq_nonneg s.val.1]) 1 (circleStrip_avoids s)
    have he : trimIntoRound (planeCoord s.val) = roundFiberMove circleLatitude circleLatitude_in_disk p :=
      roundTwist.injective (hp.trans hs)
    apply (roundFiberMove_zero_iff _ _ p).mp
    rw [← he,circlePlane_latitude]
  · intro hh
    have hp := (roundFiberMove_zero_iff circleLatitude circleLatitude_in_disk p).mpr hh
    obtain ⟨s,hs⟩ := circlePlane_latitude_range _ hp
    have hsq : s.val.1^2+s.val.2^2=16 := s.prop
    refine ⟨s,?_⟩
    have hx : |s.val.1|≤4 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]; linarith [hsq,sq_nonneg s.val.2]
    have hy : |s.val.2|≤4 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]; linarith [hsq,sq_nonneg s.val.1]
    exact (twisted_identity_chart s.val hx hy 1 (circleStrip_avoids s)).symm.trans
      (congrArg roundTwist hs)

end RoundCircleIdentification


section MatchCapCoordinate
open scoped InnerProductSpace
theorem coeffLinear_inner (x y : E 4) :
    ⟪x,y⟫_ℝ = (star (coeffLinear x).1*(coeffLinear y).1).re +
      (star (coeffLinear x).2*(coeffLinear y).2).re := by
  have h := coeffLinear_sq (x+y)
  simp only [map_add,Prod.fst_add,Prod.snd_add] at h
  rw [norm_add_sq_real,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),coeffLinear_sq x,coeffLinear_sq y] at h
  simp only [RCLike.inner_apply',← RCLike.star_def] at h
  change ‖(coeffLinear x).1‖^2+‖(coeffLinear x).2‖^2+2*⟪x,y⟫_ℝ+
    (‖(coeffLinear y).1‖^2+‖(coeffLinear y).2‖^2) =
    ‖(coeffLinear x).1‖^2+2*(star (coeffLinear x).1*(coeffLinear y).1).re+‖(coeffLinear y).1‖^2+
    (‖(coeffLinear x).2‖^2+2*(star (coeffLinear x).2*(coeffLinear y).2).re+‖(coeffLinear y).2‖^2) at h
  linarith

noncomputable def tubeAsRound (w δ : Circle) (r : TubeHeight) : RoundComplexSphere :=
  roundSphere (fromTubePolar ((torusSwitch (w,δ)).1,(torusSwitch (w,δ)).2,r)).val

theorem tubeAsRound_val (w δ : Circle) (r : TubeHeight) :
    (tubeAsRound w δ r).val =
      (-(Real.sqrt (1-r.val):ℂ)*(w.val^2*δ.val),
        (Real.sqrt r.val:ℂ)*(w.val^3*δ.val)) := by
  apply Prod.ext
  · change bend (-(ampA r:ℂ)*(torusSwitch (w,δ)).1.val) = _
    rw [bend_polarA]
    rfl
  · rfl

noncomputable def baseHeight : TubeHeight := ⟨4/31,by norm_num,by norm_num⟩
noncomputable def capPoleCircle : Circle :=
  ⟨Complex.I,by change Complex.I ∈ Metric.sphere (0:ℂ) 1; rw [mem_sphere_zero_iff_norm,Complex.norm_I]⟩

noncomputable def capPole : S 3 :=
  coeffStdRound.symm (tubeAsRound capPoleCircle 1 baseHeight)

theorem capPole_pair :
    (tubeAsRound capPoleCircle 1 baseHeight).val =
      ((Real.sqrt (27/31):ℂ), -(Real.sqrt (4/31):ℂ)*Complex.I) := by
  rw [tubeAsRound_val]
  apply Prod.ext
  · change -(Real.sqrt (1-4/31):ℂ)*(Complex.I^2*1)=_
    rw [show (1-4/31:ℝ)=27/31 by norm_num,Complex.I_sq,mul_one,mul_neg,mul_one,neg_neg]
  · change (Real.sqrt (4/31):ℂ)*(Complex.I^3*1)=_
    rw [show Complex.I^3 = -Complex.I by calc
      Complex.I^3 = Complex.I^2*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq,neg_one_mul],mul_one,mul_neg,neg_mul]

theorem trimmed_cap_formula (η : ℝ) (r : TubeHeight) (θ : ℝ) :
    ⟪capPole.val,(coeffStdRound.symm
      (tubeAsRound (capPoleCircle*Circle.exp θ) (Circle.exp η) r)).val⟫_ℝ = capCoord η r θ := by
  have he (q : RoundComplexSphere) :
      coeffLinear (coeffStdRound.symm q).val=q.val := congrArg Subtype.val
        (coeffStdRound.apply_symm_apply q)
  rw [coeffLinear_inner,show coeffLinear capPole.val=_ from he _,he,capPole_pair,tubeAsRound_val]
  have h2 : ((Circle.exp θ).val)^2=(Circle.exp (2*θ)).val := by
    have h := chart_circle_pow (2*θ) 2
    rw [show (2*θ)/2=θ by ring] at h
    convert h using 1
    push_cast
    ring
  have h3 : ((Circle.exp θ).val)^3=(Circle.exp (3*θ)).val := by
    have h := chart_circle_pow (2*θ) 3
    rw [show (2*θ)/2=θ by ring] at h
    convert h using 1
    push_cast
    ring
  simp only [Circle.coe_mul,show capPoleCircle.val=Complex.I from rfl,mul_pow,Complex.I_sq,
    show Complex.I^3 = -Complex.I by calc
      Complex.I^3 = Complex.I^2*Complex.I := by ring
      _ = _ := by rw [Complex.I_sq,neg_one_mul],h2,h3]
  rw [show (star (-(Real.sqrt (4/31):ℂ)*Complex.I)) = (Real.sqrt (4/31):ℂ)*Complex.I by
    simp [Complex.star_def]]
  have hA : (star (Real.sqrt (27/31):ℂ)) * (-(Real.sqrt (1-r.val):ℂ) *
      ((-1)*((Circle.exp (2*θ)).val)*(Circle.exp η).val)) =
        ((Real.sqrt (27/31)*Real.sqrt (1-r.val):ℝ):ℂ) * ((Circle.exp (2*θ+η)).val) := by
    simp only [Circle.exp_add,Circle.coe_mul,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  have hB : (Real.sqrt (4/31):ℂ)*Complex.I*((Real.sqrt r.val:ℂ) *
      ((-Complex.I)*((Circle.exp (3*θ)).val)*(Circle.exp η).val)) =
        ((Real.sqrt (4/31)*Real.sqrt r.val:ℝ):ℂ) * ((Circle.exp (3*θ+η)).val) := by
    simp only [Circle.exp_add,Circle.coe_mul,Complex.ofReal_mul]
    calc
      _ = (-(Complex.I^2))*((Real.sqrt (4/31):ℂ)*(Real.sqrt r.val:ℂ)*
          ((Circle.exp (3*θ)).val*(Circle.exp η).val)) := by ring
      _ = _ := by rw [Complex.I_sq,neg_neg,one_mul]
  rw [hA,hB]
  unfold capCoord
  simp only [Circle.coe_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]

end MatchCapCoordinate


section TwoComplements
noncomputable def roundTrefoil : Set RoundComplexSphere :=
  {q | 4*(roundSphere.symm q).val.1^3+27*(roundSphere.symm q).val.2^2=0}

noncomputable def roundTrefoilCompl : Set RoundComplexSphere := roundTrefoilᶜ

noncomputable def discToRound : WeightDiscCompl ≃ₜ roundTrefoilCompl :=
  roundSphere.subtype fun p => by
    change (4*p.val.1^3+27*p.val.2^2≠0) ↔
      (4*(roundSphere.symm (roundSphere p)).val.1^3+27*(roundSphere.symm (roundSphere p)).val.2^2≠0)
    rw [roundSphere.symm_apply_apply]

noncomputable def discToRoundCM : ContinuousMap WeightDiscCompl roundTrefoilCompl :=
  ⟨discToRound,discToRound.continuous⟩
noncomputable def discToRoundBackCM : ContinuousMap roundTrefoilCompl WeightDiscCompl :=
  ⟨discToRound.symm,discToRound.symm.continuous⟩

theorem roundLink_nonnull : ¬ (discToRoundCM.comp circleStripPoint).Nullhomotopic := by
  intro h
  apply circleStripPoint_nonnull
  have H := h.comp_right discToRoundBackCM
  have he : discToRoundBackCM.comp (discToRoundCM.comp circleStripPoint) = circleStripPoint := by
    apply ContinuousMap.ext
    intro x
    exact discToRound.symm_apply_apply (circleStripPoint x)
  rw [← he]
  exact H

noncomputable def linkToSolid : (roundLinkᶜ : Set RoundComplexSphere) ≃ₜ Circle × DiskComplex :=
  (linkStraightener.symm.subtype fun p => by
    change p∉roundLink ↔ (linkStraightener.symm p).val.1≠0
    have h := linkStraightener_mem (linkStraightener.symm p)
    rw [linkStraightener.apply_symm_apply] at h
    exact not_congr h).trans solidTorus

end TwoComplements


section IsolateCap
open Filter
open scoped Topology
theorem capHeight_cont : Continuous capHeight := by unfold capHeight; fun_prop

theorem capHeight_le_one (θ : ℝ) : capHeight θ≤1 := by
  unfold capHeight
  linarith [Real.cos_le_one (2*θ),Real.cos_le_one (3*θ)]

theorem capMargin_uniform (b : ℝ) (hb : 0<b) (hb' : b<Real.pi)
    (w : ℝ) (hw : w<1) :
    ∃ τ : ℝ, w<τ ∧ τ<1 ∧ (-1:ℝ)<τ ∧
      ∀ θ∈Set.Icc (-Real.pi) Real.pi, (b≤|θ|) → capHeight θ<τ := by
  let K := Set.Icc (-Real.pi) Real.pi ∩ {x | b≤|x|}
  have hC : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hK : K.Nonempty := by
    refine ⟨Real.pi,⟨by linarith [Real.pi_pos],le_rfl⟩,?_⟩
    change b≤|Real.pi|
    exact hb'.le.trans (le_abs_self _)
  obtain ⟨q,hq,hmax⟩ := hC.exists_isMaxOn hK capHeight_cont.continuousOn
  have hlt : capHeight q<1 := by
    apply lt_of_le_of_ne (capHeight_le_one q)
    intro h
    have hq0 := (capHeight_max_unique q hq.1).mp h
    have hh : b≤|q| := hq.2
    rw [hq0,abs_zero] at hh
    linarith
  let z := max (-1:ℝ) (max w (capHeight q))
  have hz : z<1 := max_lt (by norm_num) (max_lt hw hlt)
  refine ⟨(1+z)/2,?_⟩
  have hwz : w≤z := (le_max_left _ _).trans (le_max_right _ _)
  have hmz : capHeight q≤z := (le_max_right _ _).trans (le_max_right _ _)
  have h1z : (-1:ℝ)≤z := le_max_left _ _
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro θ hθ hbθ
  have hθ' : θ∈K := ⟨hθ,hbθ⟩
  have hm : capHeight θ≤capHeight q := hmax hθ'
  exact hm.trans_lt (by linarith)

noncomputable def capCM : ContinuousMap ((ℝ × TubeHeight) × ℝ) ℝ :=
  ⟨fun q => capCoord q.1.1 q.1.2 q.2, by unfold capCoord; fun_prop⟩

theorem capCoord_uniform_far (b τ : ℝ)
    (h : ∀ θ∈Set.Icc (-Real.pi) Real.pi,b≤|θ| → capHeight θ<τ) :
    ∀ᶠ p in 𝓝 ((0:ℝ),baseHeight), ∀ θ∈Set.Icc (-Real.pi) Real.pi,
      b≤|θ| → capCoord p.1 p.2 θ<τ := by
  have hcompact : IsCompact (Set.Icc (-Real.pi) Real.pi ∩ {x | b≤|x|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hf := compact_parametric_lt ((0:ℝ),baseHeight) hcompact capCM τ
    (fun y hy => by change capCoord 0 baseHeight y<τ; rw [baseHeight,capCoord_exact]; exact h y hy.1 hy.2)
  filter_upwards [hf] with p hp θ hθ hθ'
  exact hp θ ⟨hθ,hθ'⟩

theorem capCoord_uniform_near (a τ : ℝ) (h : ∀ θ∈Set.Icc (-a) a, τ<capHeight θ) :
    ∀ᶠ p in 𝓝 ((0:ℝ),baseHeight), ∀ θ∈Set.Icc (-a) a,τ<capCoord p.1 p.2 θ := by
  exact compact_parametric_gt ((0:ℝ),baseHeight) isCompact_Icc capCM τ
    (fun y hy => by change τ<capCoord 0 baseHeight y; rw [baseHeight,capCoord_exact]; exact h y hy)

end IsolateCap


section OrderAcrossCircle
theorem roundFiberMove_outsideU (c : ℂ) (hc : ‖c‖<1) (q : RoundComplexSphere)
    (hq : q.val.2=0) : roundFiberMove c hc q=q :=
  extendHomeoFun_off _ (by intro H; exact H hq)

theorem localFiberMove_im (c : ℂ) (hc : ‖c‖<1) (hci : c.im=0) (x : ℂ) :
    (localFiberMove c hc x).im=x.im := by
  rw [localFiberMove_formula,Complex.add_im,Complex.real_smul,Complex.mul_im,hci,Complex.ofReal_im]
  ring

theorem roundFiberMove_im (c : ℂ) (hc : ‖c‖<1) (hci : c.im=0) (q : RoundComplexSphere) :
    (roundFiberMove c hc q).val.1.im=q.val.1.im := by
  by_cases hq : q.val.2 ≠ 0
  · have h := roundFiberMove_at c hc ⟨q,hq⟩
    change (roundFiberMove c hc q).val.1=localFiberMove c hc q.val.1 at h
    rw [h,localFiberMove_im _ _ hci]
  · rw [roundFiberMove_outsideU _ _ _ (not_not.mp hq)]

theorem norm_of_real_im_zero (z : ℂ) (h : z.im=0) : ‖z‖=|z.re| := by
  have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using h)
  exact (congrArg norm he).trans (by rw [Complex.norm_real,Real.norm_eq_abs])

theorem localFiberMove_negative (c : ℂ) (hc : ‖c‖<1) (hci : c.im=0) (x : ℂ) (hxi : x.im=0) :
    (localFiberMove c hc x).re<c.re ↔ x.re<0 := by
  let R := localMoveRadius c
  have hr : 0<R := localMoveR_pos c
  have hR : |c.re|<R := by rw [← norm_of_real_im_zero c hci]; exact (localMoveR_bounds c hc).1
  have hrr := abs_lt.mp hR
  rw [localFiberMove_formula,Complex.add_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_of_real_im_zero x hxi]
  change x.re + max 0 (1-R⁻¹*|x.re|)*c.re < c.re ↔ x.re<0
  by_cases hx : |x.re|<R
  · have hq : R⁻¹*|x.re|<1 := (inv_mul_lt_iff₀ hr).2 (by simpa using hx)
    rw [max_eq_right (sub_nonneg.mpr hq.le)]
    have hpos : 0 < 1-R⁻¹*c.re := by
      have h := (inv_mul_lt_iff₀ hr).2 (show c.re < R*1 by simpa using hrr.2)
      linarith
    have hneg : 0 < 1+R⁻¹*c.re := by
      have h := (inv_mul_lt_iff₀ hr).2 (show -c.re < R*1 by linarith [hrr.1])
      rw [mul_neg] at h
      linarith
    constructor
    · intro h
      by_contra! hn
      rw [abs_of_nonneg hn] at h
      have he : x.re+(1-R⁻¹*x.re)*c.re-c.re = x.re*(1-R⁻¹*c.re) := by ring
      exact (not_lt_of_ge (mul_nonneg hn hpos.le)) (he ▸ sub_neg.mpr h)
    · intro h
      rw [abs_of_neg h]
      have he : x.re+(1-R⁻¹*(-x.re))*c.re-c.re = x.re*(1+R⁻¹*c.re) := by ring
      exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos h hneg)
  · have hx' : R≤|x.re| := le_of_not_gt hx
    have hq : 1≤R⁻¹*|x.re| := by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hr).2 (by simpa using hx')
    rw [max_eq_left (sub_nonpos.mpr hq),zero_mul,add_zero]
    constructor
    · intro h
      by_contra! hh
      rw [abs_of_nonneg hh] at hx'
      linarith [hrr.2]
    · intro h
      rw [abs_of_neg h] at hx'
      linarith [hrr.1]

theorem roundFiberMove_negative (c : ℂ) (hc : ‖c‖<1) (hci : c.im=0)
    (q : RoundComplexSphere) (hqi : q.val.1.im=0) :
    (roundFiberMove c hc q).val.1.re<c.re ↔ q.val.1.re<0 := by
  by_cases hq : q.val.2 ≠ 0
  · have h := roundFiberMove_at c hc ⟨q,hq⟩
    change (roundFiberMove c hc q).val.1=localFiberMove c hc q.val.1 at h
    rw [h]
    exact localFiberMove_negative c hc hci q.val.1 hqi
  · have hq' : q.val.2=0 := not_not.mp hq
    rw [roundFiberMove_outsideU _ _ _ hq']
    have ht : ‖q.val.1‖=1 := by
      have h := q.prop
      change ‖q.val.1‖^2+‖q.val.2‖^2=1 at h
      rw [hq',norm_zero,zero_pow (by norm_num),add_zero] at h
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by norm_num : 2≠0)).mp (by simpa using h)
    rw [norm_of_real_im_zero q.val.1 hqi] at ht
    have hc' : |c.re|<1 := by rw [← norm_of_real_im_zero c hci]; exact hc
    have hce := abs_lt.mp hc'
    by_cases h : 0≤q.val.1.re
    · rw [abs_of_nonneg h] at ht
      rw [ht]
      constructor <;> intro h <;> linarith [hce.2]
    · rw [abs_of_neg (lt_of_not_ge h)] at ht
      have hh : q.val.1.re= -1 := by linarith
      rw [hh]
      constructor <;> intro h <;> linarith [hce.1]

theorem circleLatitude_im : circleLatitude.im=0 := by simp [circleLatitude]
theorem circleLatitude_re_neg : circleLatitude.re<0 := by
  simp [circleLatitude] <;> positivity

noncomputable def untwistedFirst (q : RoundComplexSphere) : ℂ :=
  (linkStraightener.symm q).val.1

theorem untwistedFirst_cont : Continuous untwistedFirst :=
  continuous_fst.comp (continuous_subtype_val.comp linkStraightener.symm.continuous)

theorem untwistedFirst_phase (q : RoundComplexSphere) (hq : q ∉ roundLink) :
    (linkToSolid ⟨q,hq⟩).1 =
      phaseOf (untwistedFirst q) (fun h => hq (by
        have hh := (linkStraightener_mem (linkStraightener.symm q)).mpr h
        rwa [linkStraightener.apply_symm_apply] at hh)) := rfl

theorem untwistedFirst_negative_cut (q : RoundComplexSphere) :
    ((untwistedFirst q).im=0 ∧ (untwistedFirst q).re<0) ↔
      ((roundTwist.symm q).val.1.im=0 ∧ (roundTwist.symm q).val.1.re<circleLatitude.re) := by
  let z := linkStraightener.symm q
  have hz : roundFiberMove circleLatitude circleLatitude_in_disk z=roundTwist.symm q := by
    change roundFiberMove circleLatitude circleLatitude_in_disk
      ((roundFiberMove circleLatitude circleLatitude_in_disk).symm (roundTwist.symm q)) = _
    rw [Homeomorph.apply_symm_apply]
  have hi := roundFiberMove_im circleLatitude circleLatitude_in_disk circleLatitude_im z
  rw [hz] at hi
  change z.val.1.im=0 ∧ z.val.1.re<0 ↔ _
  constructor
  · rintro ⟨hi',hr'⟩
    refine ⟨hi.trans hi',?_⟩
    rw [← hz]
    exact (roundFiberMove_negative circleLatitude circleLatitude_in_disk circleLatitude_im z hi').mpr hr'
  · rintro ⟨hi',hr'⟩
    have hzi := hi.symm.trans hi'
    refine ⟨hzi,(roundFiberMove_negative circleLatitude circleLatitude_in_disk
      circleLatitude_im z hzi).mp ?_⟩
    rwa [hz]

end OrderAcrossCircle


section TrimLevel
open scoped Topology
theorem levelSlice {f : ℝ→ℝ} {a b c d l u τ : ℝ}
    (hla : a≤l) (hlb : l≤b) (hbc : b<c) (huc : c≤u) (hud : u≤d)
    (hl : f l=τ) (hu : f u=τ)
    (hleft : StrictAntiOn f (Set.Icc a b)) (hright : StrictMonoOn f (Set.Icc c d))
    (hmid : ∀ x, b<x → x<c → f x<τ)
    (hout : ∀ x, x<a ∨ d<x → τ<f x) :
    ∀ x, (f x≤τ ↔ l≤x ∧ x≤u) ∧ (f x=τ ↔ x=l ∨ x=u) := by
  intro x
  have H (hh : l<x ∧ x<u) : f x<τ := by
    by_cases hx : x≤b
    · have hf := hleft ⟨hla,hlb⟩ ⟨hla.trans hh.1.le,hx⟩ hh.1
      simpa [hl] using hf
    · by_cases hy : x<c
      · exact hmid x (lt_of_not_ge hx) hy
      · have hf := hright ⟨le_of_not_gt hy,hh.2.le.trans hud⟩ ⟨huc,hud⟩ hh.2
        simpa [hu] using hf
  have Hout (hh : x<l ∨ u<x) : τ<f x := by
    rcases hh with xx|xx
    · by_cases hx : x<a
      · exact hout x (Or.inl hx)
      · have hf := hleft ⟨le_of_not_gt hx,xx.le.trans hlb⟩ ⟨hla,hlb⟩ xx
        simpa [hl] using hf
    · by_cases hx : d<x
      · exact hout x (Or.inr hx)
      · have hf := hright ⟨huc,hud⟩ ⟨huc.trans xx.le,le_of_not_gt hx⟩ xx
        simpa [hu] using hf
  rcases lt_trichotomy x l with hlx|hxl|hlx
  · have Hq := Hout (Or.inl hlx)
    constructor
    · exact ⟨fun h => False.elim (not_le_of_gt Hq h),fun h => False.elim (not_le_of_gt hlx h.1)⟩
    · constructor
      · intro h; linarith
      · rintro (h|h) <;> linarith [hbc,hlb,huc]
  · subst x
    have hh : l≤u := hlb.trans (hbc.le.trans huc)
    simp [hl,hh]
  · rcases lt_trichotomy x u with hux|hxu|hux
    · have Hq := H ⟨hlx,hux⟩
      simp [Hq.le,hlx.le,hux.le,hlx.ne',hux.ne,Hq.ne]
    · subst x
      have hh : l≤u := hlb.trans (hbc.le.trans huc)
      simp [hu,hh]
    · have Hq := Hout (Or.inr hux)
      constructor
      · exact ⟨fun h => False.elim (not_le_of_gt Hq h),fun h => False.elim (not_le_of_gt hux h.2)⟩
      · constructor
        · intro h; linarith
        · rintro (h|h) <;> linarith [hbc,hlb,huc]

theorem capHeight_near_bound (τ b : ℝ) (hτ : τ<1) (hb : 0<b) :
    ∃ a : ℝ, 0<a ∧ a<b ∧ ∀ θ∈Set.Icc (-a) a, τ<capHeight θ := by
  have hF : ∀ᶠ t in 𝓝 (0:ℝ), τ<capHeight t := by
    have hz : τ<capHeight 0 := by rw [capHeight_at_zero]; exact hτ
    exact (capHeight_cont.tendsto 0).eventually (lt_mem_nhds hz)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hF
  let a := min (r/2) (b/2)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have ha' : a≤r/2 := min_le_left _ _
  have hb' : a≤b/2 := min_le_right _ _
  refine ⟨a,ha,by linarith,?_⟩
  intro θ hθ
  apply hh
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (abs_le.mpr hθ).trans_lt (by linarith)

end TrimLevel


section ContractibleLift
noncomputable def mixDisk (t : unitInterval) (x y : DiskComplex) : DiskComplex :=
  ⟨(1-t.val) • x.val+t.val • y.val, by
    apply (convex_ball (0:ℂ) 1) x.prop y.prop (sub_nonneg.mpr t.prop.2) t.prop.1
    ring⟩

theorem mixDisk_cont :
    Continuous (fun q : unitInterval × DiskComplex × DiskComplex => mixDisk q.1 q.2.1 q.2.2) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] theorem mixDisk_zero (x y : DiskComplex) : mixDisk 0 x y=x := by
  apply Subtype.ext
  simp [mixDisk]

@[simp] theorem mixDisk_one (x y : DiskComplex) : mixDisk 1 x y=y := by
  apply Subtype.ext
  simp [mixDisk]

@[simp] theorem mixDisk_self (t : unitInterval) (x : DiskComplex) : mixDisk t x x=x := by
  apply Subtype.ext
  change (1-t.val) • x.val+t.val • x.val=x.val
  rw [← add_smul]
  simp

theorem path_contractible_by_phase_lift {b : Circle × DiskComplex}
    (p : Path b b) (α : ContinuousMap unitInterval ℝ) (hα : α 0=α 1)
    (hp : ∀ t, Circle.exp (α t)=(p t).1) :
    p.Homotopic (Path.refl b) := by
  refine ⟨{ toFun := fun q =>
              (Circle.exp ((1-q.1.val)*α q.2+q.1.val*α 0),mixDisk q.1 (p q.2).2 b.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · have ht : Continuous (fun q : unitInterval × unitInterval => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun q : unitInterval × unitInterval => α q.2) :=
      α.continuous.comp continuous_snd
    have hm : Continuous (fun q : unitInterval×unitInterval =>
        (1-q.1.val)*α q.2+q.1.val*α 0) :=
      ((continuous_const.sub ht).mul ha).add (ht.mul continuous_const)
    have hd : Continuous (fun t => (p t).2) := continuous_snd.comp p.continuous
    exact (Circle.exp.continuous.comp hm).prodMk (mixDisk_cont.comp
      (continuous_fst.prodMk ((hd.comp continuous_snd).prodMk continuous_const)))
  · intro t
    apply Prod.ext
    · change Circle.exp ((1-(0:unitInterval).val)*α t+(0:unitInterval).val*α 0)=(p t).1
      simpa using hp t
    · apply mixDisk_zero
  · intro t
    apply Prod.ext
    · change Circle.exp ((1-(1:unitInterval).val)*α t+(1:unitInterval).val*α 0)=b.1
      have hh : Circle.exp (α 0)=b.1 := (hp 0).trans (congrArg Prod.fst p.source)
      simpa using hh
    · apply mixDisk_one
  · intro c t ht
    change (Circle.exp ((1-c.val)*α t+c.val*α 0),mixDisk c (p t).2 b.2)=p t
    have hh : (1-c.val)*α 0+c.val*α 0=α 0 := by ring
    rcases ht with h|h
    · rw [h,p.source,hh,mixDisk_self]
      exact Prod.ext ((hp 0).trans (congrArg Prod.fst p.source)) rfl
    · rw [Set.mem_singleton_iff] at h
      rw [h,p.target,← hα,hh,mixDisk_self]
      exact Prod.ext ((hp 0).trans (congrArg Prod.fst p.source)) rfl

theorem path_mid_replace_of_trivial {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (d : Path a b) (s t : Path b c) (e : Path c a)
    (hs : ((d.trans s).trans e).Homotopic (Path.refl _))
    (ht : ((d.trans t).trans e).Homotopic (Path.refl _)) :
    s.Homotopic t := by
  let D := (Path.Homotopic.Quotient.mk d)
  let E := (Path.Homotopic.Quotient.mk e)
  let S' := (Path.Homotopic.Quotient.mk s)
  let T := (Path.Homotopic.Quotient.mk t)
  have he : (D.trans S').trans E=(D.trans T).trans E :=
    Path.Homotopic.Quotient.eq.mpr (hs.trans ht.symm)
  have hh := congrArg (fun q => (D.symm.trans q).trans E.symm) he
  have hA (P : PClass b c) : (D.symm.trans ((D.trans P).trans E)).trans E.symm=P := by
    simp only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
    rw [Path.Homotopic.Quotient.trans_assoc P E E.symm,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [hA S',hA T] at hh
  exact Path.Homotopic.Quotient.eq.mp hh

end ContractibleLift


section ApproximateRelative
open scoped Polynomial
theorem smooth_approx_path_fixed (f : ContinuousMap unitInterval ℝ) (ε : ℝ) (he : 0<ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ g 0=f 0 ∧ g 1=f 1 ∧
      ∀ t : unitInterval, |g t.val-f t|<ε := by
  let ρ := ε/3
  have hr : 0<ρ := by positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap 0 1 f ρ hr
  have hclose (t : unitInterval) : |P.eval t.val-f t|<ρ := by
    have hh := (ContinuousMap.norm_lt_iff _ hr).mp hP t
    exact hh
  let g := fun x : ℝ => P.eval x + (1-x)*(f 0-P.eval 0)+x*(f 1-P.eval 1)
  have hp : ContDiff ℝ ⊤ (fun x : ℝ => P.eval x) := by
    simpa [Polynomial.aeval_def] using P.contDiff_aeval (𝕜:=ℝ) (⊤)
  have hg : ContDiff ℝ ⊤ g :=
    (hp.add ((contDiff_const.sub contDiff_id).mul contDiff_const)).add (contDiff_id.mul contDiff_const)
  refine ⟨g,hg,by simp [g],by simp [g],?_⟩
  intro t
  have h0 : |f 0-P.eval 0|≤ρ := by rw [abs_sub_comm]; exact (hclose 0).le
  have h1 : |f 1-P.eval 1|≤ρ := by rw [abs_sub_comm]; exact (hclose 1).le
  have hx : 0≤1-t.val := sub_nonneg.mpr t.prop.2
  have hs0 := mul_le_mul_of_nonneg_left h0 hx
  have hs1 := mul_le_mul_of_nonneg_left h1 t.prop.1
  have hh : g t.val-f t =
      (P.eval t.val-f t)+((1-t.val)*(f 0-P.eval 0)+t.val*(f 1-P.eval 1)) := by
    unfold g
    ring
  rw [hh]
  calc
    _ ≤ |P.eval t.val-f t|+
        |(1-t.val)*(f 0-P.eval 0)+t.val*(f 1-P.eval 1)| := abs_add_le _ _
    _ ≤ |P.eval t.val-f t|+ (|(1-t.val)*(f 0-P.eval 0)|+|t.val*(f 1-P.eval 1)|) :=
      add_le_add (by rfl : |P.eval t.val-f t|≤|P.eval t.val-f t|) (abs_add_le _ _)
    _ < ε := by
      rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg t.prop.1]
      unfold ρ at *
      nlinarith [hclose t]

theorem smooth_approx_complex_fixed (f : ContinuousMap unitInterval ℂ) (ε : ℝ) (he : 0<ε) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ⊤ g ∧ g 0=f 0 ∧ g 1=f 1 ∧
      ∀ t : unitInterval, ‖g t.val-f t‖<ε := by
  let r := ContinuousMap.mk (Complex.re ∘ f) (Complex.continuous_re.comp f.continuous)
  let i := ContinuousMap.mk (Complex.im ∘ f) (Complex.continuous_im.comp f.continuous)
  obtain ⟨gr,hr,h0r,h1r,har⟩ := smooth_approx_path_fixed r (ε/2) (by positivity)
  obtain ⟨gi,hi,h0i,h1i,hai⟩ := smooth_approx_path_fixed i (ε/2) (by positivity)
  let g : ℝ→ℂ := fun t => (gr t:ℂ)+(gi t:ℂ)*Complex.I
  have hc : ContDiff ℝ ⊤ (Complex.ofReal : ℝ→ℂ) := Complex.ofRealCLM.contDiff
  have hg : ContDiff ℝ ⊤ g := (hc.comp hr).add ((hc.comp hi).mul contDiff_const)
  refine ⟨g,hg,?_,?_,?_⟩
  · apply Complex.ext <;> simp [g,h0r,h0i,r,i]
  · apply Complex.ext <;> simp [g,h1r,h1i,r,i]
  · intro t
    have hz : g t.val-f t = ((gr t.val-r t:ℝ):ℂ)+((gi t.val-i t:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [g,r,i,Complex.sub_re,Complex.sub_im]
    rw [hz]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [har t,hai t]

end ApproximateRelative


section ExactDiskIntersections
theorem stripCoeff_unit_weight (σ s t : ℝ) (c : unitInterval) : 0<weight (stripCoeff σ c s t) := by
  have hu : ‖stripU c s t‖=1 := Complex.norm_exp_ofReal_mul_I _
  let u : Circle := ⟨stripU c s t,mem_sphere_zero_iff_norm.mpr hu⟩
  exact chart_unit_weight_pos u _

theorem twisted_identity_raw (p : ℝ × ℝ) (hp : |p.1|≤4) (hq : |p.2|≤4) (σ : ℝ) :
    roundTwist (trimIntoRound (planeCoord p)) =
      roundSphere (rawWeighted (stripCoeff σ 0 p.1 p.2) (stripCoeff_unit_weight σ p.1 p.2 0)) := by
  rw [roundTwist_apply]
  let r := supportedTwist (planeCoord p)
  let a := (angularCoordinates r).1
  let b := (angularCoordinates r).2
  change actualChart a b = _
  rw [actualChart_normalized]
  apply congrArg roundSphere
  have hr : r.val=twistedStrip p.1 p.2 := roundTwisted_plane p hp hq
  have ha : a.val = (p.2*Real.sin (stripAngle p.1))/50 := by
    change r.val.2.2/50=_
    rw [hr]
    simp [twistedStrip,rotateLayer]
  have hb : b = ⟨p.1,p.2*Real.cos (stripAngle p.1)⟩ := by
    change complexCoords r.val=_
    rw [hr]
    simp [complexCoords,twistedStrip,rotateLayer]
  have hu : (Circle.exp (a.val/2)).val = stripU 0 p.1 p.2 := by
    rw [Circle.coe_exp,ha,stripU]
    simp
    congr 1
    push_cast
    ring
  have hB : b = stripBeta σ 0 p.1 p.2 := by
    rw [hb]
    simp [stripBeta,stripFactor]
  have he : chartTuple (Circle.exp (a.val/2)).val b = stripCoeff σ 0 p.1 p.2 := by
    rw [hu,hB]
    rfl
  apply Subtype.ext
  change dilate (rawScale _) (chartTuple (Circle.exp (a.val/2)).val b) =
    dilate (rawScale _) (stripCoeff σ 0 p.1 p.2)
  rw [he]

theorem dilate_discriminant (r : ℝ) (hr : r≠0) (q : ℂ × ℂ) :
    4*(dilate r q).1^3+27*(dilate r q).2^2=0 ↔
    4*q.1^3+27*q.2^2=0 := by
  have he : 4*(dilate r q).1^3+27*(dilate r q).2^2 =
    (r:ℂ)^6 * (4*q.1^3+27*q.2^2) := by unfold dilate; ring
  rw [he,mul_eq_zero,or_iff_right_iff_imp]
  exact fun h => False.elim ((pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)) h)

theorem twisted_disk_intersection (p : ℝ × ℝ) (hp : |p.1|≤4) (hq : |p.2|≤4) :
    roundTwist (trimIntoRound (planeCoord p)) ∈ roundTrefoil ↔
      (p.1= -2 ∨ p.1=2) ∧ p.2=0 := by
  rw [twisted_identity_raw p hp hq 1]
  change (4*(roundSphere.symm (roundSphere _)).val.1^3+
    27*(roundSphere.symm (roundSphere _)).val.2^2=0) ↔ _
  rw [roundSphere.symm_apply_apply]
  change (4*(dilate _ (stripCoeff 1 0 p.1 p.2)).1^3+
    27*(dilate _ (stripCoeff 1 0 p.1 p.2)).2^2=0) ↔ _
  rw [dilate_discriminant _ (rawScale_pos _ (stripCoeff_unit_weight 1 p.1 p.2 0)).ne']
  change (4*(chartTuple (stripU 0 p.1 p.2) (stripBeta 1 0 p.1 p.2)).1^3+
    27*(chartTuple (stripU 0 p.1 p.2) (stripBeta 1 0 p.1 p.2)).2^2=0) ↔ _
  have hu : stripU 0 p.1 p.2 ≠ 0 := Complex.exp_ne_zero _
  rw [chartTuple_disc _ _ hu]
  have hstrip := twistedStrip_intersections p.1 p.2
  change (((twistedStrip p.1 p.2).1 = -2 ∨ (twistedStrip p.1 p.2).1 = 2) ∧
      (twistedStrip p.1 p.2).2.1 = 0) ↔ _ at hstrip
  constructor
  · intro h
    apply hstrip.mp
    rcases h with h|h
    · have hx := congrArg Complex.re h
      have hy := congrArg Complex.im h
      simp [stripBeta,stripFactor] at hx hy
      exact ⟨Or.inr hx,by simpa [twistedStrip,rotateLayer] using hy⟩
    · have hx := congrArg Complex.re h
      have hy := congrArg Complex.im h
      simp [stripBeta,stripFactor] at hx hy
      exact ⟨Or.inl hx,by simpa [twistedStrip,rotateLayer] using hy⟩
  · intro h
    have ⟨hx,hy⟩ := hstrip.mpr h
    rcases h.1 with h0|h0
    · right
      apply Complex.ext <;> simp [stripBeta,stripFactor,h0,h.2]
    · left
      apply Complex.ext <;> simp [stripBeta,stripFactor,h0,h.2]

theorem plane_a_order (p : ℝ × ℝ) :
    (trimIntoRound (planeCoord p)).val.1.re<circleLatitude.re ↔ planarNorm p<4 := by
  rw [trimIntoPlane_pair]
  change (-(↑(Real.sqrt 27*(betaDenom (complexFromPlane p))⁻¹):ℂ)).re <
    (-(↑(Real.sqrt 27/Real.sqrt 43):ℂ)).re ↔ _
  rw [Complex.neg_re,Complex.ofReal_re,Complex.neg_re,Complex.ofReal_re,neg_lt_neg_iff,
    div_eq_mul_inv]
  rw [mul_lt_mul_iff_of_pos_left (by positivity : 0<Real.sqrt 27),inv_lt_inv₀ (by positivity) (betaDenom_pos _)]
  rw [betaDenom,Real.sqrt_lt_sqrt_iff (by positivity : 0≤27+‖complexFromPlane p‖^2),complexFromPlane_sq]
  have hp := Real.sq_sqrt (show 0≤p.1^2+p.2^2 by positivity)
  constructor
  · intro h
    exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp (by linarith)
  · intro h
    have ht := (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) (by norm_num : 2≠0)).mpr h
    linarith

theorem plane_from_real_negative (q : RoundComplexSphere) (hi : q.val.1.im=0)
    (hn : q.val.1.re<0) : ∃ p : ℝ × ℝ, trimIntoRound (planeCoord p)=q := by
  have hq : q.val.1≠0 := by intro h; simpa [h] using hn
  let Q : RoundTorus := ⟨q,hq⟩
  have hφ : (phaseFlipTorus Q).1=1 := by
    apply Circle.ext
    have hP : q.val.1=(q.val.1.re:ℂ) := Complex.ext rfl (by simpa using hi)
    have hh : ‖q.val.1‖=(-q.val.1.re) := by rw [norm_of_real_im_zero _ hi,abs_of_neg hn]
    change ((-1:Circle)*phaseOf q.val.1 hq).val=_
    rw [Circle.coe_mul,Circle.coe_neg,Circle.coe_one]
    change -(1:ℂ)*(‖q.val.1‖⁻¹ • q.val.1)=1
    rw [hh,Complex.real_smul]
    have hc : (-q.val.1.re:ℝ) ≠ 0 := (neg_pos.mpr hn).ne'
    have hh' : (-1:ℝ)*(-q.val.1.re)⁻¹*q.val.1.re=1 := by field_simp [hn.ne]
    calc
      _ = -(1:ℂ)*(((↑(-q.val.1.re)⁻¹):ℂ)*(q.val.1.re:ℂ)) :=
        congrArg (fun z : ℂ => -(1:ℂ)*(((↑(-q.val.1.re)⁻¹):ℂ)*z)) hP
      _ = (((-1:ℝ)*(-q.val.1.re)⁻¹*q.val.1.re:ℝ):ℂ) := by push_cast; ring
      _ = _ := by rw [hh',Complex.ofReal_one]
  have hslit : Q∈slitRound := by
    change (phaseFlipTorus Q).1.val∈Complex.slitPlane
    rw [hφ,Circle.coe_one]
    exact Or.inl (by norm_num)
  let Q' : slitRound := ⟨Q,hslit⟩
  let y := roundSlitChart Q'
  have hy : y.1.val=0 := by
    change Complex.arg (phaseFlipTorus Q).1.val=0
    rw [hφ,Circle.coe_one,Complex.arg_one]
  let p : ℝ×ℝ := (y.2.re,y.2.im)
  have hcoords : angularCoordinates (planeCoord p) = y := by
    apply Prod.ext
    · apply Subtype.ext
      exact (planeCoord_first_zero p).trans hy.symm
    · exact Complex.eta y.2
  refine ⟨p,?_⟩
  change (roundSlitChart.symm (angularCoordinates (planeCoord p))).val.val = q
  rw [hcoords,roundSlitChart.symm_apply_apply]

end ExactDiskIntersections


section TrefoilTrace
theorem tubeAsRound_disc (w δ : Circle) (r : TubeHeight) :
    tubeAsRound w δ r∈roundTrefoil ↔ δ=1 ∧ r.val=4/31 := by
  change (4*(roundSphere.symm (roundSphere _)).val.1^3+
    27*(roundSphere.symm (roundSphere _)).val.2^2=0) ↔ _
  rw [roundSphere.symm_apply_apply]
  exact knotTubePoint_disc w δ r

theorem tubeAsRound_fixed_inj (r : TubeHeight) (δ : Circle) :
    Function.Injective (fun w => tubeAsRound w δ r) := by
  intro w wd he
  have he' := roundSphere.injective he
  have hS := Subtype.ext he'
  have hp := polarTubeHomeo.symm.injective hS
  have h1 := congrArg (fun q : Circle × Circle × TubeHeight => q.1) hp
  have h2 := congrArg (fun q : Circle × Circle × TubeHeight => q.2.1) hp
  have hP : torusSwitch (w,δ)=torusSwitch (wd,δ) := Prod.ext h1 h2
  exact congrArg Prod.fst (torusSwitch.injective hP)

theorem roundTrefoil_disjoint (q : RoundComplexSphere) (hq : q∈roundTrefoil) :
    q∉roundLink := by
  rintro ⟨t,he⟩
  rw [← he] at hq
  change 4*(roundSphere.symm (roundSphere _)).val.1^3+
    27*(roundSphere.symm (roundSphere _)).val.2^2=0 at hq
  rw [roundSphere.symm_apply_apply] at hq
  exact (circleStripPoint t).prop hq

theorem chart_trace_plus (θ : AngleSlit) :
    actualChart θ 2 = tubeAsRound (Circle.exp (θ.val/2)) 1 baseHeight := by
  apply Subtype.ext
  rw [show (actualChart θ 2).val = _ from roundSlit_inverse_coordinates θ 2,tubeAsRound_val]
  have hN : ‖(2:ℂ)‖=2 := by norm_num
  have hD : betaDenom (2:ℂ)=Real.sqrt 31 := by rw [betaDenom,hN]; norm_num
  have hR : (2:ℝ)/(Real.sqrt 31)=Real.sqrt (4/31) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by convert Real.sqrt_sq (show 0≤(2:ℝ) by norm_num) using 1 <;> norm_num]
  have ha : (Circle.exp (θ.val/2)).val^2=(Circle.exp θ.val).val := by
    rw [chart_circle_pow,show ((2:ℕ):ℝ)*θ.val/2=θ.val by norm_num <;> ring]
  have hb : (Circle.exp (θ.val/2)).val^3=(Circle.exp (3/2*θ.val)).val := by
    rw [chart_circle_pow,show ((3:ℕ):ℝ)*θ.val/2=3/2*θ.val by norm_num <;> ring]
  have hd :
      ‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (2:ℂ))).val‖ = ‖(betaIn (2:ℂ)).val‖ := by
    change ‖(Circle.exp (3/2*θ.val)).val*(betaIn (2:ℂ)).val‖=_
    rw [norm_mul,Circle.norm_coe,one_mul]
  apply Prod.ext
  · change Real.sqrt (1-‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (2:ℂ))).val‖^2) •
      (((-1:Circle)*Circle.exp θ.val).val) =
      -(Real.sqrt (1-4/31):ℂ)*((Circle.exp (θ.val/2)).val^2*1)
    rw [hd,chart_amp_sqrt,hD,ha,circle_neg_mul,Circle.coe_neg,Complex.real_smul,
      show (1-4/31:ℝ)=27/31 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ)≤27),
      div_eq_mul_inv,mul_one]
    ring
  · change (Circle.exp (3/2*θ.val)).val*((betaDenom (2:ℂ))⁻¹ • (2:ℂ)) =
      (Real.sqrt (4/31):ℂ)*((Circle.exp (θ.val/2)).val^3*1)
    rw [hD,Complex.real_smul, hb,mul_one]
    have hRR : (↑(Real.sqrt 31)⁻¹ : ℂ) * 2 = (Real.sqrt (4/31):ℂ) := by
      rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,mul_comm,← div_eq_mul_inv,hR]
    rw [hRR,mul_comm]

theorem chart_trace_minus (θ : AngleSlit) :
    actualChart θ (-2) = tubeAsRound (-Circle.exp (θ.val/2)) 1 baseHeight := by
  apply Subtype.ext
  rw [show (actualChart θ (-2)).val = _ from roundSlit_inverse_coordinates θ (-2),tubeAsRound_val]
  have hplus := congrArg Subtype.val (chart_trace_plus θ)
  rw [show (actualChart θ 2).val = _ from roundSlit_inverse_coordinates θ 2,tubeAsRound_val] at hplus
  have hd : betaDenom (-2:ℂ)=betaDenom (2:ℂ) := by unfold betaDenom; rw [norm_neg]
  have hi : (betaIn (-2:ℂ)).val= -(betaIn (2:ℂ)).val := by
    change (betaDenom (-2:ℂ))⁻¹ • (-2:ℂ)=_
    rw [hd,smul_neg]
    rfl
  have hB : (diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (-2:ℂ))).val =
     -(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (2:ℂ))).val := by
    change (Circle.exp (3/2*θ.val)).val*(betaIn (-2:ℂ)).val =
      -((Circle.exp (3/2*θ.val)).val*(betaIn (2:ℂ)).val)
    rw [hi,mul_neg]
  apply Prod.ext
  · have hA := congrArg (Prod.fst : ℂ × ℂ → ℂ) hplus
    change Real.sqrt (1-‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (-2:ℂ))).val‖^2) •
      (((-1:Circle)*Circle.exp θ.val).val) =
        -(Real.sqrt (1-baseHeight.val):ℂ)*((-Circle.exp (θ.val/2):Circle).val^2*(1:Circle).val)
    rw [hB,norm_neg,Circle.coe_neg,neg_sq]
    exact hA
  · have hA : (diskMultiply (Circle.exp (3/2*θ.val)) (betaIn (2:ℂ))).val =
      (Real.sqrt baseHeight.val:ℂ)*((Circle.exp (θ.val/2)).val^3*(1:Circle).val) :=
      congrArg (Prod.snd : ℂ × ℂ → ℂ) hplus
    change (diskMultiply _ (betaIn (-2:ℂ))).val =
        (Real.sqrt baseHeight.val:ℂ)*((-Circle.exp (θ.val/2):Circle).val^3*(1:Circle).val)
    rw [hB,hA,Circle.coe_neg,neg_pow]
    norm_num <;> ring

noncomputable def traceCircle (t : unitInterval) : Circle :=
  capPoleCircle*Circle.exp (2*Real.pi*t.val)

noncomputable def trefTrace (t : unitInterval) : RoundComplexSphere :=
  tubeAsRound (traceCircle t) 1 baseHeight

theorem trefTrace_trefoil (t : unitInterval) : trefTrace t∈roundTrefoil :=
  (tubeAsRound_disc _ _ _).mpr ⟨rfl,rfl⟩

theorem trefTrace_avoids_L (t : unitInterval) : trefTrace t∉roundLink :=
  roundTrefoil_disjoint _ (trefTrace_trefoil t)

end TrefoilTrace


section TraceCutTimes
noncomputable def firstCut : unitInterval := ⟨1/4,by norm_num,by norm_num⟩
noncomputable def secondCut : unitInterval := ⟨3/4,by norm_num,by norm_num⟩

theorem capPoleCircle_exp : capPoleCircle=Circle.exp (Real.pi/2) := by
  apply Circle.ext
  apply Complex.ext
  · change Complex.I.re=(Circle.exp (Real.pi/2)).val.re
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two,Complex.I_re]
  · change Complex.I.im=(Circle.exp (Real.pi/2)).val.im
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two,Complex.I_im]

theorem traceCircle_phase (t : unitInterval) :
    traceCircle t = Circle.exp (Real.pi/2+2*Real.pi*t.val) := by
  rw [traceCircle,capPoleCircle_exp,Circle.exp_add]

theorem trace_first : traceCircle firstCut=(-1:Circle) := by
  rw [traceCircle_phase]
  have he : Real.pi/2+2*Real.pi*firstCut.val=Real.pi := by
    change Real.pi/2+2*Real.pi*(1/4)=Real.pi
    ring
  rw [he]
  apply Circle.ext
  rw [Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_neg,Circle.coe_one]

theorem trace_second : traceCircle secondCut=(1:Circle) := by
  rw [traceCircle_phase]
  have he : Real.pi/2+2*Real.pi*secondCut.val=2*Real.pi := by
    change Real.pi/2+2*Real.pi*(3/4)=2*Real.pi
    ring
  rw [he,Circle.exp_two_pi]

theorem trace_phase_at (s t : unitInterval) :
    traceCircle t = traceCircle s * Circle.exp (2*Real.pi*(t.val-s.val)) := by
  rw [traceCircle_phase,traceCircle_phase,← Circle.exp_add]
  congr 1
  ring

theorem traceCircle_eq_internal (s t : unitInterval) (hs0 : 0<s.val) (hs1 : s.val<1)
    (h : traceCircle t = traceCircle s) : t=s := by
  rw [traceCircle_phase,traceCircle_phase] at h
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  have he : t.val-s.val = (n:ℝ) := by
    have hg : (t.val-s.val-(n:ℝ))*(2*Real.pi)=0 := by linear_combination hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right (by positivity))
  have hA : (-1:ℝ)<(n:ℝ) := by linarith [t.prop.1]
  have hB : (n:ℝ)<1 := by linarith [t.prop.2]
  have hA' : (-1:ℤ)<n := by exact_mod_cast hA
  have hB' : n<(1:ℤ) := by exact_mod_cast hB
  have hn0 : n=0 := by omega
  apply Subtype.ext
  rw [hn0,Int.cast_zero] at he
  exact sub_eq_zero.mp he

noncomputable def angleZero : AngleSlit := ⟨0,by linarith [Real.pi_pos],Real.pi_pos⟩

theorem plane_axis_trace_first :
    trimIntoRound (planeCoord (-2,0))=trefTrace firstCut := by
  have hd : angularCoordinates (planeCoord (-2,0))=(angleZero,(-2:ℂ)) := by
    apply Prod.ext
    · apply Subtype.ext
      exact planeCoord_first_zero _
    · apply Complex.ext
      · change (-2:ℝ)=(-2:ℂ).re
        norm_num
      · change (0:ℝ)=(-2:ℂ).im
        norm_num
  change actualChart (angularCoordinates (planeCoord (-2,0))).1
      (angularCoordinates (planeCoord (-2,0))).2 = _
  rw [hd,chart_trace_minus]
  change tubeAsRound (-Circle.exp (angleZero.val/2)) 1 baseHeight =
    tubeAsRound (traceCircle firstCut) 1 baseHeight
  rw [trace_first]
  congr 1
  norm_num [angleZero]

theorem plane_axis_trace_second :
    trimIntoRound (planeCoord (2,0))=trefTrace secondCut := by
  have hd : angularCoordinates (planeCoord (2,0))=(angleZero,(2:ℂ)) := by
    apply Prod.ext
    · apply Subtype.ext
      exact planeCoord_first_zero _
    · apply Complex.ext <;> rfl
  change actualChart (angularCoordinates (planeCoord (2,0))).1
      (angularCoordinates (planeCoord (2,0))).2 = _
  rw [hd,chart_trace_plus]
  change tubeAsRound (Circle.exp (angleZero.val/2)) 1 baseHeight =
    tubeAsRound (traceCircle secondCut) 1 baseHeight
  rw [trace_second]
  congr 1
  norm_num [angleZero]

theorem plane_axis_fixed (s : ℝ) (hs : |s|≤4) :
    roundTwist (trimIntoRound (planeCoord (s,0)))=trimIntoRound (planeCoord (s,0)) := by
  rw [roundTwist_apply]
  apply congrArg trimIntoRound
  apply Subtype.ext
  rw [roundTwisted_plane (s,0) hs (by norm_num)]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [planeCoord,twistedStrip,rotateLayer]

noncomputable def traceArgumentInput (t : unitInterval) :=
  untwistedFirst (trefTrace t)

theorem traceArgument_negative_iff (t : unitInterval) :
    ((traceArgumentInput t).im=0 ∧ (traceArgumentInput t).re<0) ↔ t=firstCut ∨ t=secondCut := by
  rw [traceArgumentInput,untwistedFirst_negative_cut]
  constructor
  · rintro ⟨hi,hr⟩
    obtain ⟨p,hp⟩ := plane_from_real_negative _ hi (hr.trans circleLatitude_re_neg)
    rw [← hp,plane_a_order] at hr
    have hpr : p.1^2+p.2^2<16 := by
      have h := (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) (by norm_num) (by norm_num : 2≠0)).mpr hr
      change (Real.sqrt (p.1^2+p.2^2))^2<4^2 at h
      rw [Real.sq_sqrt (by positivity)] at h
      norm_num at h ⊢
      exact h
    have h1 : |p.1|≤4 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]; linarith [sq_nonneg p.2]
    have h2 : |p.2|≤4 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
      rw [sq_abs]; linarith [sq_nonneg p.1]
    have ht := trefTrace_trefoil t
    have ht' : roundTwist (trimIntoRound (planeCoord p))∈roundTrefoil := by
      rw [hp,roundTwist.apply_symm_apply]
      exact ht
    obtain ⟨hV,hzero⟩ := (twisted_disk_intersection p h1 h2).mp ht'
    rcases hV with hneg|hpos
    · left
      have hp' : p=(-2,0) := Prod.ext hneg hzero
      rw [hp'] at hp
      have H := congrArg roundTwist hp
      rw [roundTwist.apply_symm_apply,plane_axis_fixed (-2) (by norm_num),plane_axis_trace_first] at H
      exact traceCircle_eq_internal _ _ (by norm_num [firstCut]) (by norm_num [firstCut])
        (tubeAsRound_fixed_inj baseHeight 1 H.symm)
    · right
      have hp' : p=(2,0) := Prod.ext hpos hzero
      rw [hp'] at hp
      have H := congrArg roundTwist hp
      rw [roundTwist.apply_symm_apply,plane_axis_fixed 2 (by norm_num),plane_axis_trace_second] at H
      exact traceCircle_eq_internal _ _ (by norm_num [secondCut]) (by norm_num [secondCut])
        (tubeAsRound_fixed_inj baseHeight 1 H.symm)
  · rintro (rfl|rfl)
    · rw [← plane_axis_trace_first,← plane_axis_fixed (-2) (by norm_num),roundTwist.symm_apply_apply]
      refine ⟨by rw [trimIntoPlane_pair]; simp, (plane_a_order _).mpr ?_⟩
      unfold planarNorm
      norm_num
    · rw [← plane_axis_trace_second,← plane_axis_fixed 2 (by norm_num),roundTwist.symm_apply_apply]
      refine ⟨by rw [trimIntoPlane_pair]; simp, (plane_a_order _).mpr ?_⟩
      unfold planarNorm
      norm_num

end TraceCutTimes


section FillPunctures
open Filter
open scoped Topology
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

noncomputable def fillPunctureFun (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y)) (x : X) : Y := by
  classical
  exact if h : x≠x₀ then (e ⟨x,h⟩).val else y₀

theorem fillPuncture_center (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y)) :
    fillPunctureFun x₀ y₀ e x₀=y₀ := by simp [fillPunctureFun]

theorem fillPuncture_off (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y))
    (x : (({x₀}:Set X)ᶜ : Set X)) :
    fillPunctureFun x₀ y₀ e x.val=(e x).val := by
  have hx : x.val≠x₀ := x.prop
  rw [fillPunctureFun,dif_pos hx]

theorem fillPuncture_cont (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y)) :
    Continuous (fillPunctureFun x₀ y₀ e) := by
  let U := (({x₀}:Set X)ᶜ : Set X)
  let V := (({y₀}:Set Y)ᶜ : Set Y)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x=x₀
  · subst x
    change Tendsto (fillPunctureFun x₀ y₀ e) (𝓝 x₀) (𝓝 (fillPunctureFun x₀ y₀ e x₀))
    rw [fillPuncture_center]
    apply Filter.tendsto_def.mpr
    intro s hs
    obtain ⟨S,hSs,hS,hyS⟩ := mem_nhds_iff.mp hs
    let K : Set V := (Subtype.val : V→Y) ⁻¹' Sᶜ
    have hK : IsCompact (K : Set V) := by
      rw [Subtype.isCompact_iff]
      have hh : Sᶜ ⊆ Set.range (Subtype.val : V→Y) := by
        intro q hq
        refine ⟨⟨q,?_⟩,rfl⟩
        intro h
        change q=y₀ at h
        exact hq (h.symm ▸ hyS)
      rw [show K = (Subtype.val : V→Y) ⁻¹' Sᶜ from rfl,image_preimage_eq_of_subset hh]
      exact hS.isClosed_compl.isCompact
    let B := (fun z : V => (e.symm z).val) '' K
    have hB : IsCompact B := hK.image (continuous_subtype_val.comp e.symm.continuous)
    have hb : x₀∈Bᶜ := by
      rintro ⟨z,_,hz⟩
      exact (e.symm z).prop (by simpa using hz)
    apply Filter.mem_of_superset (hB.isClosed.isOpen_compl.mem_nhds hb)
    intro z hz
    apply hSs
    by_cases hc : z=x₀
    · rw [hc,fillPuncture_center]
      exact hyS
    · let Z : U := ⟨z,hc⟩
      rw [show fillPunctureFun x₀ y₀ e z=(e Z).val from fillPuncture_off _ _ _ Z]
      by_contra hQ
      apply hz
      exact ⟨e Z,hQ,congrArg Subtype.val (e.symm_apply_apply Z)⟩
  · have hX : x∈U := hx
    apply ContinuousOn.continuousAt _ (hU.mem_nhds hX)
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    funext z
    exact fillPuncture_off _ _ _ z

theorem fillPuncture_inv (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y)) (x : X) :
    fillPunctureFun y₀ x₀ e.symm (fillPunctureFun x₀ y₀ e x)=x := by
  by_cases h : x=x₀
  · rw [h,fillPuncture_center,fillPuncture_center]
  · rw [fillPuncture_off _ _ _ ⟨x,h⟩,fillPuncture_off _ _ _ (e ⟨x,h⟩),e.symm_apply_apply]

noncomputable def fillPuncture (x₀ : X) (y₀ : Y)
    (e : (({x₀}:Set X)ᶜ : Set X) ≃ₜ (({y₀}:Set Y)ᶜ : Set Y)) : X ≃ₜ Y where
  toFun := fillPunctureFun x₀ y₀ e
  invFun := fillPunctureFun y₀ x₀ e.symm
  left_inv := fillPuncture_inv x₀ y₀ e
  right_inv := fillPuncture_inv y₀ x₀ e.symm
  continuous_toFun := fillPuncture_cont x₀ y₀ e
  continuous_invFun := fillPuncture_cont y₀ x₀ e.symm

end FillPunctures


section CalibrateCap
open scoped InnerProductSpace
noncomputable def calibrateCap (p q : S 3) (h j : ℝ)
    (h₀ : -1<h) (h₁ : h<1) (j₀ : -1<j) (j₁ : j<1) : S 3 ≃ₜ S 3 :=
  let s := capRadius j/capRadius h
  let hs : 0<s := div_pos (capRadius_pos j j₀ j₁) (capRadius_pos h h₀ h₁)
  fillPuncture p q ((puncture 3 p).trans
    ((Homeomorph.smulOfNeZero s hs.ne').trans (puncture 3 q).symm))

theorem calibrateCap_inside (p q : S 3) (h j : ℝ)
    (h₀ : -1<h) (h₁ : h<1) (j₀ : -1<j) (j₁ : j<1) (x : S 3) :
    ⟪p.val,x.val⟫_ℝ≤h ↔ ⟪q.val,(calibrateCap p q h j h₀ h₁ j₀ j₁ x).val⟫_ℝ≤j := by
  by_cases hx : x=p
  · subst x
    change _ ↔ ⟪q.val,(fillPunctureFun p q _ p).val⟫_ℝ≤j
    rw [fillPuncture_center,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere q]
    norm_num
    constructor <;> intro h <;> linarith
  · let x' : (({p}:Set (S 3))ᶜ : Set (S 3)) := ⟨x,hx⟩
    let y := puncture 3 p x'
    let s := capRadius j/capRadius h
    have hs : 0<s := div_pos (capRadius_pos j j₀ j₁) (capRadius_pos h h₀ h₁)
    have Hp := puncture_cap_iff p h h₀ h₁ y
    rw [(puncture 3 p).symm_apply_apply] at Hp
    change ⟪p.val,x'.val.val⟫_ℝ≤_ ↔ _ at Hp
    have Hq := puncture_cap_iff q j j₀ j₁ (s • y)
    change _ ↔ ⟪q.val,(fillPunctureFun p q _ x'.val).val⟫_ℝ≤j
    rw [fillPuncture_off]
    change ⟪p.val,x'.val.val⟫_ℝ≤h ↔ ⟪q.val,((puncture 3 q).symm (s • y)).val.val⟫_ℝ≤j
    rw [Hp,Hq,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have hh := capRadius_pos h h₀ h₁
    have hj := capRadius_pos j j₀ j₁
    change ‖y‖≤capRadius h ↔ capRadius j/capRadius h*‖y‖≤capRadius j
    rw [div_mul_eq_mul_div,div_le_iff₀ hh]
    exact (mul_le_mul_iff_of_pos_left hj).symm

noncomputable def capCalibrateHomeo (p q : S 3) (h j : ℝ)
    (h₀ : -1<h) (h₁ : h<1) (j₀ : -1<j) (j₁ : j<1) : RoundCap p h ≃ₜ RoundCap q j :=
  (calibrateCap p q h j h₀ h₁ j₀ j₁).subtype
    (calibrateCap_inside p q h j h₀ h₁ j₀ j₁)

noncomputable def equatorLinear : E 4 ≃L[ℝ] E 3 × E 1 :=
  EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=3) (m:=1)

noncomputable def equatorChart : S 3 ≃ₜ Metric.sphere (0:E 3 × E 1) 1 :=
  sphereTransport equatorLinear

noncomputable def stdCapPole : S 3 :=
  ⟨EuclideanSpace.single (3:Fin 4) (1:ℝ),by
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_single]; norm_num⟩

noncomputable def stdCapLevel : ℝ := -Real.sqrt (1/2)

theorem stdCapLevel_bounds : -1<stdCapLevel ∧ stdCapLevel<1 := by
  have h1 : Real.sqrt (1/2)<1 := by
    calc
      _ < Real.sqrt (1:ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = _ := Real.sqrt_one
  have h0 : 0≤Real.sqrt (1/2) := Real.sqrt_nonneg _
  unfold stdCapLevel
  constructor <;> linarith

noncomputable def unitMinusOne : E 1 := EuclideanSpace.single (0:Fin 1) (-1:ℝ)

theorem oneDim_norm (v : E 1) : ‖v‖ = |v 0| := by
  have h := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) (by norm_num:2≠0)).mp
    (by simpa [sq_abs] using h)

theorem equator_sq (x : E 4) :
    ‖x‖^2=‖(equatorLinear x).1‖^2+‖(equatorLinear x).2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin (3+1), (x i)^2) =
    (∑ i : Fin 3, (x (Fin.castAdd 1 i))^2) + (∑ i : Fin 1,(x (Fin.natAdd 3 i))^2)
  exact Fin.sum_univ_add _

theorem equator_height (x : E 4) : ⟪stdCapPole.val,x⟫_ℝ=(equatorLinear x).2 0 := by
  simp [stdCapPole,EuclideanSpace.inner_single_left,equatorLinear]
  rfl

theorem equatorChart_cap (x : S 3) :
    ⟪stdCapPole.val,x.val⟫_ℝ≤stdCapLevel ↔ (equatorChart x).val.2=unitMinusOne := by
  let v := equatorLinear x.val
  let t := v.2 0
  have ht : ‖x.val‖=1 := norm_eq_of_mem_sphere x
  have hV : ‖v.1‖^2+‖v.2‖^2=1 := by
    have h := equator_sq x.val
    rw [ht,one_pow] at h
    exact h.symm
  have hn : ‖v.2‖=|t| := oneDim_norm _
  have hV' : ‖v.1‖^2+t^2=1 := by rwa [hn,sq_abs] at hV
  have hM : ‖v‖=max ‖v.1‖ |t| := by rw [Prod.norm_def,hn]
  have hpos : 0<‖v‖ := norm_pos_iff.mpr (sphereTo_ne equatorLinear x)
  have hz : (Real.sqrt (1/2))^2=1/2 := Real.sq_sqrt (by norm_num)
  rw [equator_height]
  change t≤-Real.sqrt (1/2) ↔ (‖v‖⁻¹ • v.2)=_
  constructor
  · intro h
    have hb : t<0 := h.trans_lt (neg_lt_zero.mpr (by positivity))
    have h2 : (1/2:ℝ)≤t^2 := by
      have hq := (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (abs_nonneg (t:ℝ)) (by norm_num : 2≠0)).2
        (by rw [abs_of_neg hb]; linarith)
      rwa [hz,sq_abs] at hq
    have hv : ‖v.1‖≤|t| := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) (by norm_num : 2≠0)).mp
      rw [sq_abs]
      linarith
    have hW : ‖v‖=-t := by rw [hM,max_eq_right hv,abs_of_neg hb]
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change ‖v‖⁻¹*t = _
    rw [hW]
    change (-t)⁻¹*t = (EuclideanSpace.single (0:Fin 1) (-1:ℝ)) 0
    rw [show (EuclideanSpace.single (0:Fin 1) (-1:ℝ)) 0=(-1:ℝ) by
      simp [EuclideanSpace.single,PiLp.single_apply]]
    field_simp [hb.ne]
  · intro h
    have hh := congrArg (fun y : E 1 => y 0) h
    change ‖v‖⁻¹*t = (EuclideanSpace.single (0:Fin 1) (-1:ℝ)) 0 at hh
    rw [show (EuclideanSpace.single (0:Fin 1) (-1:ℝ)) 0=(-1:ℝ) by
      simp [EuclideanSpace.single,PiLp.single_apply]] at hh
    have he : t = -‖v‖ := by
      have hh' := congrArg (fun z : ℝ => ‖v‖*z) hh
      rw [← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul,mul_neg,mul_one] at hh'
      exact hh'
    have hh' : ‖v.1‖ ≤ -t := by
      rw [he,neg_neg,hM]
      exact le_max_left _ _
    have hnon : 0≤-t := by rw [he,neg_neg]; positivity
    have hsq := (pow_le_pow_iff_left₀ (norm_nonneg _) hnon (by norm_num : 2≠0)).2 hh'
    rw [neg_sq] at hsq
    have hT : Real.sqrt (1/2)≤ -t := by
      apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hnon (by norm_num : 2≠0)).mp
      rw [hz]
      linarith
    linarith

end CalibrateCap


section TraceSigns
open Filter
open scoped Topology
noncomputable def traceZ (s t : unitInterval) : ℝ := (200*Real.pi)*(t.val-s.val)

theorem traceZ_cont (s : unitInterval) : Continuous (traceZ s) := by
  unfold traceZ
  fun_prop

theorem traceZ_self (s : unitInterval) : traceZ s s=0 := by simp [traceZ]

theorem traceZ_pos {s t : unitInterval} : 0<traceZ s t ↔ s<t := by
  change 0<(200*Real.pi)*(t.val-s.val) ↔ s.val<t.val
  rw [mul_pos_iff_of_pos_left (show 0<(200:ℝ)*Real.pi by positivity),sub_pos]

theorem traceZ_neg {s t : unitInterval} : traceZ s t<0 ↔ t<s := by
  change (200*Real.pi)*(t.val-s.val)<0 ↔ t.val<s.val
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (by positivity : 0≤(200:ℝ)*Real.pi) (sub_nonneg.mpr hn))) h
  · exact fun h => mul_neg_of_pos_of_neg (by positivity : 0<(200:ℝ)*Real.pi) (sub_neg.mpr h)

noncomputable def traceLocal (σ : ℝ) (s t : unitInterval) (h : |traceZ s t|≤4) : TrimAngles :=
  ⟨(σ,0,traceZ s t),by
    change |traceZ s t|<50*Real.pi
    linarith [h,Real.one_le_pi_div_two]⟩

theorem traceLocal_first (t : unitInterval) (h : |traceZ firstCut t|≤4) :
    trimIntoRound (traceLocal (-2) firstCut t h)=trefTrace t := by
  let q := angularCoordinates (traceLocal (-2) firstCut t h)
  have hq : q.2=(-2:ℂ) := by
    apply Complex.ext
    · change (-2:ℝ)=(-2:ℂ).re
      norm_num
    · change (0:ℝ)=(-2:ℂ).im
      norm_num
  have hθ : q.1.val / 2=2*Real.pi*(t.val-firstCut.val) := by
    change (traceZ firstCut t)/50/2=_
    unfold traceZ
    ring
  change actualChart q.1 q.2 = _
  rw [hq,chart_trace_minus,hθ]
  unfold trefTrace
  rw [trace_phase_at firstCut t,trace_first,circle_neg_mul]

theorem traceLocal_second (t : unitInterval) (h : |traceZ secondCut t|≤4) :
    trimIntoRound (traceLocal 2 secondCut t h)=trefTrace t := by
  let q := angularCoordinates (traceLocal 2 secondCut t h)
  have hq : q.2=(2:ℂ) := by apply Complex.ext <;> rfl
  have hθ : q.1.val / 2=2*Real.pi*(t.val-secondCut.val) := by
    change (traceZ secondCut t)/50/2=_
    unfold traceZ
    ring
  change actualChart q.1 q.2 = _
  rw [hq,chart_trace_plus,hθ]
  unfold trefTrace
  rw [trace_phase_at secondCut t,trace_second,one_mul]

theorem supportedTwist_firstAxis (z : ℝ) (hz : |z|≤4) (p : TrimAngles)
    (hp : p.val=((-2:ℝ),0,z)) : supportedTwist p=p := by
  have hrad : sqRad p.val≤(4:ℝ)^2 := by
    rw [hp]
    change (0:ℝ)^2+z^2≤4^2
    rw [zero_pow (by norm_num),zero_add,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have hx : |p.val.1|≤4 := by rw [hp]; norm_num
  apply Subtype.ext
  change signedTwist 1 p.val=p.val
  rw [signedTwist,supportTwist_plateau _ hx hrad,hp,one_mul]
  have ht : stripAngle (-2)=0 := by simp [stripAngle]
  rw [ht,smallRotate_zero]

theorem supportedTwist_secondAxis (z : ℝ) (hz : |z|≤4) (p : TrimAngles)
    (hp : p.val=((2:ℝ),0,z)) : (supportedTwist p).val=(2,0,-z) := by
  have hrad : sqRad p.val≤(4:ℝ)^2 := by
    rw [hp]
    change (0:ℝ)^2+z^2≤4^2
    rw [zero_pow (by norm_num),zero_add,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have hx : |p.val.1|≤4 := by rw [hp]; norm_num
  change signedTwist 1 p.val=(2,0,-z)
  rw [signedTwist,supportTwist_plateau _ hx hrad,hp,one_mul]
  have ht : stripAngle 2=Real.pi := by unfold stripAngle; ring
  rw [ht]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [smallRotate,rotateLayer,Real.sin_pi,Real.cos_pi]

theorem untwistedFirst_im_eq (q : RoundComplexSphere) :
    (untwistedFirst q).im=(roundTwist.symm q).val.1.im := by
  have h := roundFiberMove_im circleLatitude circleLatitude_in_disk circleLatitude_im
    (linkStraightener.symm q)
  have he : roundFiberMove circleLatitude circleLatitude_in_disk (linkStraightener.symm q)=roundTwist.symm q :=
    (roundFiberMove circleLatitude circleLatitude_in_disk).apply_symm_apply _
  rw [he] at h
  exact h.symm

theorem actualChart_im (θ : AngleSlit) (b : ℂ) :
    (actualChart θ b).val.1.im = -Real.sqrt (1-‖(betaIn b).val‖^2)*Real.sin θ.val := by
  rw [show (actualChart θ b).val = _ from roundSlit_inverse_coordinates θ b]
  have hh : ‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖=‖(betaIn b).val‖ := by
    change ‖(Circle.exp (3/2*θ.val)).val*(betaIn b).val‖=_
    rw [norm_mul,Circle.norm_coe,one_mul]
  change (Real.sqrt (1-‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖^2) •
    (((-1:Circle)*Circle.exp θ.val).val)).im = _
  rw [hh,circle_neg_mul,Circle.coe_neg,Complex.real_smul,mul_neg,Complex.neg_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  ring

theorem trace_im_formula_first (t : unitInterval) (h : |traceZ firstCut t|≤4) :
    (traceArgumentInput t).im =
      -Real.sqrt (1-‖(betaIn (-2:ℂ)).val‖^2)*Real.sin (traceZ firstCut t/50) := by
  let p := traceLocal (-2) firstCut t h
  have hf : supportedTwist p=p := supportedTwist_firstAxis _ h p rfl
  have he : roundTwist (trimIntoRound p)=trimIntoRound p := by rw [roundTwist_apply,hf]
  unfold traceArgumentInput
  rw [untwistedFirst_im_eq,← traceLocal_first t h]
  change (roundTwist.symm (trimIntoRound p)).val.1.im=_
  rw [← he,roundTwist.symm_apply_apply]
  change (actualChart (angularCoordinates p).1 (angularCoordinates p).2).val.1.im=_
  rw [actualChart_im]
  have hb : (angularCoordinates p).2=(-2:ℂ) := by
    apply Complex.ext
    · change (-2:ℝ)=(-2:ℂ).re; norm_num
    · change (0:ℝ)=(-2:ℂ).im; norm_num
  rw [hb]
  rfl

theorem trace_im_formula_second (t : unitInterval) (h : |traceZ secondCut t|≤4) :
    (traceArgumentInput t).im =
      -Real.sqrt (1-‖(betaIn (2:ℂ)).val‖^2)*Real.sin (-traceZ secondCut t/50) := by
  let p : TrimAngles := ⟨(2,0,-traceZ secondCut t),by
    change |-traceZ secondCut t|<50*Real.pi
    rw [abs_neg]
    linarith [h,Real.one_le_pi_div_two]⟩
  have hf : supportedTwist p=traceLocal 2 secondCut t h := by
    apply Subtype.ext
    have hp : |(-traceZ secondCut t)|≤4 := by simpa using h
    rw [supportedTwist_secondAxis _ hp p rfl]
    change ((2:ℝ),0,-(-traceZ secondCut t))=(2,0,traceZ secondCut t)
    rw [neg_neg]
  have he : roundTwist (trimIntoRound p)=trefTrace t := by
    rw [roundTwist_apply,hf,traceLocal_second]
  unfold traceArgumentInput
  rw [untwistedFirst_im_eq,← he,roundTwist.symm_apply_apply]
  change (actualChart (angularCoordinates p).1 (angularCoordinates p).2).val.1.im=_
  rw [actualChart_im]
  rfl

theorem phase_local_first_sign (t : unitInterval) (h : |traceZ firstCut t|≤4) :
    (t≤firstCut → 0≤(traceArgumentInput t).im) ∧
      (firstCut<t → (traceArgumentInput t).im<0) := by
  have hz (z : ℝ) (h : |z|≤4) : -(Real.pi/2)≤z/50 ∧ z/50<Real.pi := by
    obtain ⟨a,b⟩ := abs_le.mp h
    exact ⟨by linarith [Real.one_le_pi_div_two],by linarith [Real.one_le_pi_div_two]⟩
  obtain ⟨hlo,hhi⟩ := hz _ h
  rw [trace_im_formula_first t h]
  have hh := Real.sqrt_pos_of_pos (disk_amp_pos (betaIn (-2:ℂ)))
  constructor
  · intro ht
    have hn : traceZ firstCut t≤0 := le_of_not_gt (fun H => not_lt_of_ge ht (traceZ_pos.mp H))
    have he := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith : traceZ firstCut t/50≤0) (by linarith : -(Real.pi)≤traceZ firstCut t/50)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.le) he
  · intro ht
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [traceZ_pos.mpr ht]) hhi)

theorem phase_local_second_sign (t : unitInterval) (h : |traceZ secondCut t|≤4) :
    (secondCut≤t → 0≤(traceArgumentInput t).im) ∧
      (t<secondCut → (traceArgumentInput t).im<0) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have hlo : -(Real.pi)≤ -traceZ secondCut t/50 := by linarith [Real.one_le_pi_div_two]
  have hhi : -traceZ secondCut t/50<Real.pi := by linarith [Real.one_le_pi_div_two]
  rw [trace_im_formula_second t h]
  have hh := Real.sqrt_pos_of_pos (disk_amp_pos (betaIn (2:ℂ)))
  constructor
  · intro ht
    have hn : 0≤traceZ secondCut t := le_of_not_gt (fun H => not_lt_of_ge ht (traceZ_neg.mp H))
    have he := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : -traceZ secondCut t/50≤0) hlo
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.le) he
  · intro ht
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [traceZ_neg.mpr ht]) hhi)

end TraceSigns


section ClosedTraceLift
open Filter
open scoped Topology
theorem trefTrace_cont : Continuous trefTrace := by
  have hT : Continuous (fun w : Circle => ((torusSwitch (w,1)).1,(torusSwitch (w,1)).2,baseHeight)) := by
    have hh : Continuous (fun w : Circle => torusSwitch (w,1)) :=
      torusSwitch.continuous.comp (continuous_id.prodMk continuous_const)
    exact (continuous_fst.comp hh).prodMk ((continuous_snd.comp hh).prodMk continuous_const)
  have hR : Continuous (fun w : Circle => tubeAsRound w 1 baseHeight) :=
    roundSphere.continuous.comp (continuous_subtype_val.comp (polarTubeHomeo.symm.continuous.comp hT))
  exact hR.comp (continuous_const.mul (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val)))

theorem traceArgumentInput_cont : Continuous traceArgumentInput :=
  untwistedFirst_cont.comp trefTrace_cont

theorem traceArgumentInput_ne (t : unitInterval) : traceArgumentInput t ≠ 0 := by
  intro he
  exact trefTrace_avoids_L t (by
    have hh := (linkStraightener_mem (linkStraightener.symm (trefTrace t))).mpr he
    rwa [linkStraightener.apply_symm_apply] at hh)

theorem trefTrace_closed : trefTrace 0=trefTrace 1 := by
  unfold trefTrace
  rw [traceCircle_phase,traceCircle_phase]
  change tubeAsRound (Circle.exp (Real.pi/2+2*Real.pi*0)) 1 baseHeight =
    tubeAsRound (Circle.exp (Real.pi/2+2*Real.pi*1)) 1 baseHeight
  simp [Circle.exp_add]

theorem trace_cut_order : firstCut<secondCut := by
  change (1/4:ℝ)<3/4
  norm_num

noncomputable def traceShift : Set unitInterval := Set.Ioo firstCut secondCut
noncomputable def traceCuts : Set unitInterval := {firstCut,secondCut}

theorem trace_slit_off (t : unitInterval) (h : t∉traceCuts) :
    traceArgumentInput t∈Complex.slitPlane := by
  have hh := (traceArgument_negative_iff t).not.mpr h
  change 0<(traceArgumentInput t).re ∨ (traceArgumentInput t).im≠0
  by_cases hi : (traceArgumentInput t).im=0
  · left
    have hr : 0≤(traceArgumentInput t).re := le_of_not_gt (fun he => hh ⟨hi,he⟩)
    refine lt_of_le_of_ne hr (Ne.symm ?_)
    intro he
    exact traceArgumentInput_ne t (Complex.ext (by simpa using he) (by simpa using hi))
  · exact Or.inr hi

theorem traceShift_locally (t : unitInterval) (h : t∉traceCuts) :
    ∀ᶠ z in 𝓝 t, z∈traceShift ↔ t∈traceShift := by
  by_cases ht : t∈traceShift
  · have hE := (isOpen_Ioo.mem_nhds ht : traceShift∈𝓝 t)
    filter_upwards [hE] with z hz
    exact iff_of_true hz ht
  · have ht' : t<firstCut ∨ secondCut<t := by
      by_contra! he
      have ha : firstCut<t := lt_of_le_of_ne he.1 (fun hv => h (Or.inl hv.symm))
      have hb : t<secondCut := lt_of_le_of_ne he.2 (fun hv => h (Or.inr hv))
      exact ht ⟨ha,hb⟩
    rcases ht' with ht'|ht'
    · filter_upwards [gt_mem_nhds ht'] with z hz
      exact iff_of_false (fun hZ => (not_lt_of_ge hZ.1.le) hz) ht
    · filter_upwards [lt_mem_nhds ht'] with z hz
      exact iff_of_false (fun hZ => (not_lt_of_ge hZ.2.le) hz) ht

theorem traceCross_locally (t : unitInterval) (h : t∈traceCuts) :
    (traceArgumentInput t).re<0 ∧
      ∀ᶠ z in 𝓝 t, (z∈traceShift → (traceArgumentInput z).im<0) ∧
        (z∉traceShift → 0≤(traceArgumentInput z).im) := by
  have h' : t=firstCut ∨ t=secondCut := h
  refine ⟨((traceArgument_negative_iff _).mpr h').2,?_⟩
  rcases h' with rfl|rfl
  · have hz : ∀ᶠ z in 𝓝 firstCut, |traceZ firstCut z|<4 := by
      have hc : |traceZ firstCut firstCut|<4 := by rw [traceZ_self]; norm_num
      exact ((traceZ_cont firstCut).abs.tendsto firstCut).eventually (gt_mem_nhds hc)
    filter_upwards [hz,gt_mem_nhds trace_cut_order] with z hz hb
    have H := phase_local_first_sign z hz.le
    exact ⟨fun he => H.2 he.1,fun he => H.1 (le_of_not_gt (fun hl => he ⟨hl,hb⟩))⟩
  · have hz : ∀ᶠ z in 𝓝 secondCut, |traceZ secondCut z|<4 := by
      have hc : |traceZ secondCut secondCut|<4 := by rw [traceZ_self]; norm_num
      exact ((traceZ_cont secondCut).abs.tendsto secondCut).eventually (gt_mem_nhds hc)
    filter_upwards [hz,lt_mem_nhds trace_cut_order] with z hz ha
    have H := phase_local_second_sign z hz.le
    exact ⟨fun he => H.2 he.2,fun he => H.1 (le_of_not_gt (fun hl => he ⟨ha,hl⟩))⟩

noncomputable def closedTraceArg : ContinuousMap unitInterval ℝ :=
  ⟨shiftedArg traceArgumentInput traceShift,
    shiftedArg_cont traceArgumentInput_cont traceShift traceCuts trace_slit_off traceShift_locally traceCross_locally⟩

theorem closedTraceArg_endpoint : closedTraceArg 0=closedTraceArg 1 := by
  classical
  change shiftedArg traceArgumentInput traceShift 0=shiftedArg traceArgumentInput traceShift 1
  have h0 : (0:unitInterval)∉traceShift := by
    intro H
    have hh : (1/4:ℝ)<0 := H.1
    norm_num at hh
  have h1 : (1:unitInterval)∉traceShift := by
    intro H
    have hh : (1:ℝ)<3/4 := H.2
    norm_num at hh
  unfold shiftedArg
  rw [if_neg h0,if_neg h1]
  change Complex.arg (untwistedFirst (trefTrace 0))+0=Complex.arg (untwistedFirst (trefTrace 1))+0
  rw [trefTrace_closed]

noncomputable def trefLoop : Path (⟨trefTrace 0,trefTrace_avoids_L 0⟩ : (roundLinkᶜ : Set RoundComplexSphere))
    (⟨trefTrace 0,trefTrace_avoids_L 0⟩ : (roundLinkᶜ : Set RoundComplexSphere)) where
  toFun t := ⟨trefTrace t,trefTrace_avoids_L t⟩
  continuous_toFun := trefTrace_cont.subtype_mk _
  source' := rfl
  target' := Subtype.ext trefTrace_closed.symm

theorem trefLoop_homotopic_refl : trefLoop.Homotopic (Path.refl _) := by
  let Q := trefLoop.map linkToSolid.continuous
  have hp : ∀ t, Circle.exp (closedTraceArg t)=(Q t).1 := fun t =>
    (shiftedArg_lifts traceShift t (traceArgumentInput_ne t)).trans
      (untwistedFirst_phase (trefTrace t) (trefTrace_avoids_L t)).symm
  have H := path_contractible_by_phase_lift Q closedTraceArg closedTraceArg_endpoint hp
  let g : ContinuousMap (Circle × DiskComplex) (roundLinkᶜ : Set RoundComplexSphere) :=
    ⟨linkToSolid.symm,linkToSolid.symm.continuous⟩
  have H' := H.map g
  have hb := linkToSolid.symm_apply_apply (⟨trefTrace 0,trefTrace_avoids_L 0⟩ : (roundLinkᶜ : Set RoundComplexSphere))
  have H'' := H'.pathCast hb.symm hb.symm
  have hP : (Q.map g.continuous).cast hb.symm hb.symm = trefLoop := by
    apply Path.ext
    funext t
    exact linkToSolid.symm_apply_apply (trefLoop t)
  have hQ : ((Path.refl _).map g.continuous).cast hb.symm hb.symm = Path.refl _ := by
    apply Path.ext
    funext t
    exact hb
  rw [hP,hQ] at H''
  exact H''

end ClosedTraceLift

section ChosenCut
open Filter
open scoped Topology InnerProductSpace

theorem actualChart_re (θ : AngleSlit) (b : ℂ) :
    (actualChart θ b).val.1.re = -Real.sqrt (1-‖(betaIn b).val‖^2)*Real.cos θ.val := by
  rw [show (actualChart θ b).val = _ from roundSlit_inverse_coordinates θ b]
  have hh : ‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖=‖(betaIn b).val‖ := by
    change ‖(Circle.exp (3/2*θ.val)).val*(betaIn b).val‖=_
    rw [norm_mul,Circle.norm_coe,one_mul]
  change (Real.sqrt (1-‖(diskMultiply (Circle.exp (3/2*θ.val)) (betaIn b)).val‖^2) •
    (((-1:Circle)*Circle.exp θ.val).val)).re = _
  rw [hh,circle_neg_mul,Circle.coe_neg,Complex.real_smul,mul_neg,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  ring

theorem circleStrip_bounds (p : CircleStrip) : |p.val.1|≤4 ∧ |p.val.2|≤4 := by
  have h : p.val.1^2+p.val.2^2=16 := p.prop
  constructor
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
    rw [sq_abs]; linarith [sq_nonneg p.val.2]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num : 2≠0)).mp
    rw [sq_abs]; linarith [sq_nonneg p.val.1]

theorem roundLink_re_neg (q : RoundComplexSphere) (hq : q∈roundLink) : q.val.1.re<0 := by
  obtain ⟨p,hp⟩ := hq
  have hb := circleStrip_bounds p
  have he := twisted_identity_chart p.val hb.1 hb.2 1 (circleStrip_avoids p)
  have he' : roundTwist (trimIntoRound (planeCoord p.val))=roundSphere (circleStripPoint p).val := he
  change roundSphere (circleStripPoint p).val=q at hp
  rw [← hp,← he',roundTwist_apply]
  let r := supportedTwist (planeCoord p.val)
  let t := (angularCoordinates r).1
  let b := (angularCoordinates r).2
  change (actualChart t b).val.1.re < 0
  rw [actualChart_re]
  have hR := roundTwisted_plane p.val hb.1 hb.2
  have ht : t.val=p.val.2*Real.sin (stripAngle p.val.1)/50 := by
    change r.val.2.2/50=_
    rw [hR]
    simp [twistedStrip,rotateLayer]
  have hsin : |Real.sin (stripAngle p.val.1)|≤1 := Real.abs_sin_le_one _
  have hx : |t.val|≤4/50 := by
    rw [ht,abs_div,abs_mul,abs_of_nonneg (by norm_num : 0≤(50:ℝ))]
    exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
      ((mul_le_mul_of_nonneg_left hsin (abs_nonneg _)).trans (by simpa using hb.2))
  have hcos : 0<Real.cos t.val := Real.cos_pos_of_mem_Ioo (abs_lt.mp
    (hx.trans_lt (by linarith [Real.one_le_pi_div_two])))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos_of_pos (disk_amp_pos _))) hcos

theorem capPole_avoids_link : coeffStdRound capPole∉roundLink := by
  intro h
  have hh := roundLink_re_neg _ h
  rw [capPole,coeffStdRound.apply_symm_apply,capPole_pair,Complex.ofReal_re] at hh
  exact not_lt_of_ge (Real.sqrt_nonneg _) hh

theorem roundLink_compact : IsCompact roundLink := by
  have hC : IsCompact CircleStrip := by
    apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-4:ℝ) 4 ×ˢ Set.Icc (-4:ℝ) 4)).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro p hp
      have hh := circleStrip_bounds ⟨p,hp⟩
      exact ⟨abs_le.mp hh.1,abs_le.mp hh.2⟩
  letI : CompactSpace CircleStrip := isCompact_iff_compactSpace.mp hC
  exact isCompact_range (roundSphere.continuous.comp
    (continuous_subtype_val.comp circleStripPoint.continuous))

theorem link_separated_cap :
    ∃ w< (1:ℝ), ∀ q∈roundLink, ⟪capPole.val,(coeffStdRound.symm q).val⟫_ℝ≤w := by
  let F : RoundComplexSphere→ℝ := fun q => ⟪capPole.val,(coeffStdRound.symm q).val⟫_ℝ
  have hc : Continuous F := by unfold F; fun_prop
  have hN : roundLink.Nonempty := ⟨_,Set.mem_range_self (⟨(4,0),by change (4:ℝ)^2+0^2=16; norm_num⟩ : CircleStrip)⟩
  obtain ⟨q,hq,hmax⟩ := roundLink_compact.exists_isMaxOn hN hc.continuousOn
  refine ⟨F q,?_ ,fun p hp => hmax hp⟩
  have h1 : ‖capPole.val‖=1 := norm_eq_of_mem_sphere capPole
  have h2 : ‖(coeffStdRound.symm q).val‖=1 := norm_eq_of_mem_sphere _
  refine lt_of_le_of_ne ?_ (fun h => ?_)
  · have H := real_inner_le_norm capPole.val (coeffStdRound.symm q).val
    rwa [h1,h2,mul_one] at H
  · have H := (sphere_ext_iff capPole (coeffStdRound.symm q)).mpr h
    have hh : coeffStdRound capPole=q := by rw [H,coeffStdRound.apply_symm_apply]
    exact capPole_avoids_link (by simpa only [hh] using hq)

noncomputable def windowWidth : ℝ := Real.pi/6

theorem windowWidth_pos : 0<windowWidth := by unfold windowWidth; positivity

structure CapSetup where
  a : ℝ
  h : ℝ
  ρ : ℝ
  a_pos : 0<a
  a_small : a<windowWidth
  h_low : -1<h
  h_high : h<1
  link_below : ∀ q∈roundLink, ⟪capPole.val,(coeffStdRound.symm q).val⟫_ℝ<h
  ρ_pos : 0<ρ
  ρ_small : ρ≤a
  ρ_height : ρ≤1/31
  far : ∀ p : ℝ × TubeHeight, dist p (0,baseHeight)≤ρ →
    ∀ θ∈Set.Icc (-Real.pi) Real.pi, windowWidth≤|θ| → capCoord p.1 p.2 θ<h
  near : ∀ p : ℝ × TubeHeight, dist p (0,baseHeight)≤ρ →
    ∀ θ∈Set.Icc (-a) a, h<capCoord p.1 p.2 θ

theorem exists_cap_setup : Nonempty CapSetup := by
  obtain ⟨w,hw,hL⟩ := link_separated_cap
  obtain ⟨h,hw',hh1,hh0,hfar⟩ := capMargin_uniform windowWidth windowWidth_pos
    (by unfold windowWidth; linarith [Real.pi_pos]) w hw
  obtain ⟨a,ha,ha',hn⟩ := capHeight_near_bound h windowWidth hh1 windowWidth_pos
  have hF := capCoord_uniform_far windowWidth h hfar
  have hN := capCoord_uniform_near a h hn
  obtain ⟨d,hd,hB⟩ := Metric.eventually_nhds_iff.mp (hF.and hN)
  let ρ := min (d/2) (min a (1/31:ℝ))
  have hρ : 0<ρ := lt_min (by positivity) (lt_min ha (by norm_num))
  have hρd : ρ<d := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨⟨a,h,ρ,ha,ha',hh0,hh1,(fun q hp => (hL q hp).trans_lt hw'),hρ,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_ ,?_⟩⟩
  · intro p hp
    exact (hB (hp.trans_lt hρd)).1
  · intro p hp
    exact (hB (hp.trans_lt hρd)).2

noncomputable def capSetup : CapSetup := Classical.choice exists_cap_setup

abbrev CapBox (C : CapSetup) :=
    Set.Icc (-C.ρ) C.ρ × Set.Icc ((4/31:ℝ)-C.ρ) ((4/31:ℝ)+C.ρ)

noncomputable def boxTubeHeight (C : CapSetup) (p : CapBox C) : TubeHeight :=
  ⟨p.2.val,by exact ⟨by linarith [p.2.prop.1,C.ρ_height],by linarith [p.2.prop.2,C.ρ_height]⟩⟩

theorem box_distance (C : CapSetup) (p : CapBox C) :
    dist (p.1.val,boxTubeHeight C p) (0,baseHeight)≤C.ρ := by
  rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,Subtype.dist_eq,Real.dist_eq]
  change max |p.1.val| |p.2.val-(4/31:ℝ)|≤C.ρ
  exact max_le (abs_le.mpr p.1.prop)
    (abs_le.mpr ⟨by linarith [p.2.prop.1],by linarith [p.2.prop.2]⟩)

noncomputable def boxCapFun (C : CapSetup) : ContinuousMap (CapBox C × ℝ) ℝ :=
  ⟨fun p => capCoord p.1.1.val (boxTubeHeight C p.1) p.2,by
    have hb : Continuous (fun p : CapBox C => boxTubeHeight C p) :=
      (continuous_subtype_val.comp continuous_snd).subtype_mk _
    exact capCM.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk hb).comp
      continuous_fst |>.prodMk continuous_snd)⟩

theorem positive_level_monotone (C : CapSetup) (p : CapBox C) :
    StrictAntiOn (fun t => boxCapFun C (p,t)) (Set.Icc C.a windowWidth) := by
  have ha := p.1.prop.1
  have hb := p.1.prop.2
  have hρ := C.ρ_small
  have hb' := C.a_small
  unfold windowWidth at hb'
  change StrictAntiOn (capCoord p.1.val (boxTubeHeight C p)) (Set.Icc C.a windowWidth)
  apply capCoord_monotone
  · linarith [C.a_pos]
  · linarith [C.a_pos]
  · unfold windowWidth
    linarith [Real.pi_pos]
  · unfold windowWidth
    have h := C.a_small
    unfold windowWidth at h
    linarith [Real.pi_pos]

theorem negative_level_reflection (C : CapSetup) (p : CapBox C) (t : ℝ) :
    boxCapFun C (p,-t) = capCoord (-p.1.val) (boxTubeHeight C p) t :=
  capCoord_reflect _ _ _

end ChosenCut


section BoxRoots
open scoped Topology
theorem boxCompact (C : CapSetup) : CompactSpace (CapBox C) := by
  letI : CompactSpace (Set.Icc (-C.ρ) C.ρ) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (Set.Icc ((4/31:ℝ)-C.ρ) ((4/31:ℝ)+C.ρ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

theorem box_flip_mem (C : CapSetup) (p : CapBox C) : -p.1.val∈Set.Icc (-C.ρ) C.ρ :=
  ⟨by linarith [p.1.prop.2],by linarith [p.1.prop.1]⟩

def boxFlip (C : CapSetup) (p : CapBox C) : CapBox C := (⟨-p.1.val,box_flip_mem C p⟩,p.2)

theorem boxFlip_cont (C : CapSetup) : Continuous (boxFlip C) :=
  ((continuous_subtype_val.comp continuous_fst).neg.subtype_mk _).prodMk continuous_snd

theorem boxFlip_height (C : CapSetup) (p : CapBox C) :
    boxTubeHeight C (boxFlip C p)=boxTubeHeight C p := rfl

theorem boxCap_reflect (C : CapSetup) (p : CapBox C) (θ : ℝ) :
    boxCapFun C (p,-θ)=boxCapFun C (boxFlip C p,θ) :=
  capCoord_reflect _ _ _

theorem box_near (C : CapSetup) (p : CapBox C) (θ : ℝ) (hθ : θ∈Set.Icc (-C.a) C.a) :
    C.h<boxCapFun C (p,θ) :=
  C.near _ (box_distance C p) θ hθ

theorem box_far (C : CapSetup) (p : CapBox C) (θ : ℝ) (hθ : θ∈Set.Icc (-Real.pi) Real.pi)
    (hb : windowWidth≤|θ|) : boxCapFun C (p,θ)<C.h :=
  C.far _ (box_distance C p) θ hθ hb

theorem boxCap_period (C : CapSetup) (p : CapBox C) (θ : ℝ) :
    boxCapFun C (p,θ+2*Real.pi)=boxCapFun C (p,θ) := by
  change capCoord p.1.val (boxTubeHeight C p) (θ+2*Real.pi) = _
  change _ = capCoord p.1.val (boxTubeHeight C p) θ
  unfold capCoord
  have he (j : ℕ) :
      Real.cos ((j:ℝ)*(θ+2*Real.pi)+p.1.val)=Real.cos ((j:ℝ)*θ+p.1.val) := by
    rw [show (j:ℝ)*(θ+2*Real.pi)+p.1.val = ((j:ℝ)*θ+p.1.val)+(j:ℝ)*(2*Real.pi) by ring]
    simpa [nsmul_eq_mul] using (Real.cos_periodic.nat_mul j) ((j:ℝ)*θ+p.1.val)
  have h2 := he (2:ℕ)
  have h3 := he (3:ℕ)
  norm_cast at h2 h3
  rw [h2,h3]

theorem exists_posCapRoot (C : CapSetup) :
    ∃ G : ContinuousMap (CapBox C) (Set.Icc C.a windowWidth),
      ∀ p, boxCapFun C (p,(G p).val)=C.h := by
  letI := boxCompact C
  let F : ContinuousMap (CapBox C × Set.Icc C.a windowWidth) ℝ :=
    (boxCapFun C).comp ⟨fun z => (z.1,z.2.val),continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  have ha : ∀ p, C.h≤F (p,⟨C.a,left_mem_Icc.mpr C.a_small.le⟩) := by
    intro p
    exact (box_near C p C.a ⟨by linarith [C.a_pos],le_rfl⟩).le
  have hb : ∀ p, F (p,⟨windowWidth,right_mem_Icc.mpr C.a_small.le⟩)≤C.h := by
    intro p
    have hh : windowWidth∈Set.Icc (-Real.pi) Real.pi := by
      unfold windowWidth
      exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    exact (box_far C p windowWidth hh (le_abs_self _)).le
  exact continuous_threshold C.a_small.le F ha hb
    (fun p x y hxy => (positive_level_monotone C p) x.prop y.prop hxy)

noncomputable def posCapRoot (C : CapSetup) :
    ContinuousMap (CapBox C) (Set.Icc C.a windowWidth) :=
  Classical.choose (exists_posCapRoot C)

theorem posCapRoot_val (C : CapSetup) (p : CapBox C) :
    boxCapFun C (p,(posCapRoot C p).val)=C.h :=
  Classical.choose_spec (exists_posCapRoot C) p

noncomputable def posEnd (C : CapSetup) (p : CapBox C) := (posCapRoot C p).val
noncomputable def negEnd (C : CapSetup) (p : CapBox C) := 2*Real.pi-posEnd C (boxFlip C p)

theorem posEnd_cont (C : CapSetup) : Continuous (posEnd C) :=
  continuous_subtype_val.comp (posCapRoot C).continuous

theorem negEnd_cont (C : CapSetup) : Continuous (negEnd C) :=
  continuous_const.sub ((posEnd_cont C).comp (boxFlip_cont C))

theorem end_level (C : CapSetup) (p : CapBox C) :
    boxCapFun C (p,posEnd C p)=C.h ∧ boxCapFun C (p,negEnd C p)=C.h := by
  refine ⟨posCapRoot_val C p,?_⟩
  rw [negEnd,show 2*Real.pi-posEnd C (boxFlip C p) =
      (-posEnd C (boxFlip C p)) + 2*Real.pi by ring,boxCap_period,boxCap_reflect]
  exact posCapRoot_val C (boxFlip C p)

theorem shifted_right_monotone (C : CapSetup) (p : CapBox C) :
    StrictMonoOn (fun t => boxCapFun C (p,t)) (Set.Icc (2*Real.pi-windowWidth) (2*Real.pi-C.a)) := by
  intro t ht v hv htv
  have ht' : 2*Real.pi-t∈Set.Icc C.a windowWidth := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hv' : 2*Real.pi-v∈Set.Icc C.a windowWidth := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have H := positive_level_monotone C (boxFlip C p) hv' ht' (by linarith : 2*Real.pi-v<2*Real.pi-t)
  change boxCapFun C (boxFlip C p,2*Real.pi-t)<boxCapFun C (boxFlip C p,2*Real.pi-v) at H
  rw [← boxCap_reflect,← boxCap_reflect] at H
  have hh (x : ℝ) : boxCapFun C (p,-(2*Real.pi-x))=boxCapFun C (p,x) := by
    rw [← boxCap_period C p (-(2*Real.pi-x)),show -(2*Real.pi-x)+2*Real.pi=x by ring]
  rwa [hh,hh] at H

theorem box_middle (C : CapSetup) (p : CapBox C)
    (θ : ℝ) (hl : windowWidth<θ) (hh : θ<2*Real.pi-windowWidth) :
    boxCapFun C (p,θ)<C.h := by
  by_cases hθ : θ≤Real.pi
  · apply box_far
    · exact ⟨by linarith [windowWidth_pos,Real.pi_pos],hθ⟩
    · exact hl.le.trans (le_abs_self _)
  · have hθ' : (θ-2*Real.pi)∈Set.Icc (-Real.pi) Real.pi := by
      exact ⟨by linarith [lt_of_not_ge hθ],by linarith [windowWidth_pos,Real.pi_pos]⟩
    have hb : windowWidth≤|θ-2*Real.pi| := by
      rw [abs_of_neg (by linarith [windowWidth_pos])]
      linarith
    have hL := box_far C p (θ-2*Real.pi) hθ' hb
    rwa [← boxCap_period C p (θ-2*Real.pi),sub_add_cancel] at hL

theorem box_near_ends (C : CapSetup) (p : CapBox C)
    (θ : ℝ) (hθ : θ∈Set.Icc 0 (2*Real.pi)) (h : θ<C.a ∨ 2*Real.pi-C.a<θ) :
    C.h<boxCapFun C (p,θ) := by
  rcases h with h|h
  · exact box_near C p θ ⟨by linarith [C.a_pos,hθ.1],h.le⟩
  · have hθ' : θ-2*Real.pi∈Set.Icc (-C.a) C.a :=
      ⟨by linarith,by linarith [hθ.2,C.a_pos]⟩
    have hh := box_near C p _ hθ'
    rwa [← boxCap_period C p (θ-2*Real.pi),sub_add_cancel] at hh

theorem levelSlice_on_interval {f : ℝ→ℝ} {v w a b c d l u τ : ℝ}
    (hv : v≤a) (hw : d≤w)
    (hla : a≤l) (hlb : l≤b) (hbc : b<c) (huc : c≤u) (hud : u≤d)
    (hl : f l=τ) (hu : f u=τ)
    (hleft : StrictAntiOn f (Set.Icc a b)) (hright : StrictMonoOn f (Set.Icc c d))
    (hmid : ∀ x, b<x → x<c → f x<τ)
    (hout : ∀ x∈Set.Icc v w, x<a ∨ d<x → τ<f x) :
    ∀ x∈Set.Icc v w, (f x≤τ ↔ l≤x ∧ x≤u) ∧ (f x=τ ↔ x=l ∨ x=u) := by
  classical
  let g := fun x => if x∈Set.Icc v w then f x else τ+1
  have g_in (x : ℝ) (hx : x∈Set.Icc v w) : g x=f x := by
    change (if x∈Set.Icc v w then f x else τ+1)=f x
    exact if_pos hx
  have g_out (x : ℝ) (hx : x∉Set.Icc v w) : g x=τ+1 := by
    change (if x∈Set.Icc v w then f x else τ+1)=τ+1
    exact if_neg hx
  have h_gl : g l=τ := by
    have hlm : l∈Set.Icc v w := ⟨hv.trans hla,by linarith⟩
    rw [g_in _ hlm,hl]
  have h_gu : g u=τ := by
    have hum : u∈Set.Icc v w := ⟨by linarith,hud.trans hw⟩
    rw [g_in _ hum,hu]
  have hl' : StrictAntiOn g (Set.Icc a b) := by
    intro s hs t ht H
    have hs' : s∈Set.Icc v w := ⟨hv.trans hs.1,by linarith [hs.2]⟩
    have ht' : t∈Set.Icc v w := ⟨hv.trans ht.1,by linarith [ht.2]⟩
    rw [g_in _ ht',g_in _ hs']
    exact hleft hs ht H
  have hr' : StrictMonoOn g (Set.Icc c d) := by
    intro s hs t ht H
    have hs' : s∈Set.Icc v w := ⟨by linarith [hs.1],hs.2.trans hw⟩
    have ht' : t∈Set.Icc v w := ⟨by linarith [ht.1],ht.2.trans hw⟩
    rw [g_in _ hs',g_in _ ht']
    exact hright hs ht H
  have hm' : ∀ x, b<x → x<c → g x<τ := by
    intro x hbx hxc
    have ht' : x∈Set.Icc v w := ⟨by linarith,by linarith⟩
    rw [g_in _ ht']
    exact hmid x hbx hxc
  have ho' : ∀ x, x<a ∨ d<x → τ<g x := by
    intro x h
    by_cases hh : x∈Set.Icc v w
    · rw [g_in _ hh]
      exact hout x hh h
    · rw [g_out _ hh]
      linarith
  intro x hx
  have H := levelSlice hla hlb hbc huc hud h_gl h_gu hl' hr' hm' ho' x
  rw [g_in _ hx] at H
  exact H

theorem box_level (C : CapSetup) (p : CapBox C) (θ : ℝ) (hθ : θ∈Set.Icc 0 (2*Real.pi)) :
    (boxCapFun C (p,θ)≤C.h ↔ posEnd C p≤θ ∧ θ≤negEnd C p) ∧
      (boxCapFun C (p,θ)=C.h ↔ θ=posEnd C p ∨ θ=negEnd C p) := by
  have hp : posEnd C p∈Set.Icc C.a windowWidth := (posCapRoot C p).prop
  have hq : posEnd C (boxFlip C p)∈Set.Icc C.a windowWidth := (posCapRoot C (boxFlip C p)).prop
  have hbc : windowWidth<2*Real.pi-windowWidth := by
    unfold windowWidth; linarith [Real.pi_pos]
  have huc : 2*Real.pi-windowWidth≤negEnd C p := by unfold negEnd; linarith [hq.2]
  have hud : negEnd C p≤2*Real.pi-C.a := by unfold negEnd; linarith [hq.1]
  exact levelSlice_on_interval (f:=fun t => boxCapFun C (p,t)) (v:=0) (w:=2*Real.pi)
    (l:=posEnd C p) (u:=negEnd C p) (τ:=C.h) C.a_pos.le (by linarith [C.a_pos])
    hp.1 hp.2 hbc huc hud (end_level C p).1 (end_level C p).2 (positive_level_monotone C p)
    (shifted_right_monotone C p) (box_middle C p) (box_near_ends C p) θ hθ

end BoxRoots


section OpenTubeChart
open scoped Topology InnerProductSpace
theorem exp_open_interval {a b : ℝ} (hab : b-a≤2*Real.pi) :
    Topology.IsOpenEmbedding (fun t : Set.Ioo a b => Circle.exp t.val) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Circle.exp.continuous.comp continuous_subtype_val
  · intro x y h
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h
    have h1 : -(2*Real.pi)<x.val-y.val := by linarith [x.prop.1,y.prop.2]
    have h2 : x.val-y.val<2*Real.pi := by linarith [x.prop.2,y.prop.1]
    have e0 : x.val-y.val=(k:ℝ)*(2*Real.pi) := by linarith
    rw [e0] at h1 h2
    have hk1 : -(1:ℝ)<(k:ℝ) := by
      apply lt_of_mul_lt_mul_right
      · simpa using h1
      · positivity [Real.pi_pos]
    have hk2 : (k:ℝ)<1 := by
      apply lt_of_mul_lt_mul_right
      · simpa using h2
      · positivity [Real.pi_pos]
    have hk1' : (-1:ℤ)<k := by exact_mod_cast hk1
    have hk2' : k<(1:ℤ) := by exact_mod_cast hk2
    have hk0 : k=0 := by omega
    apply Subtype.ext
    rw [hk0,Int.cast_zero,zero_mul] at e0
    linarith
  · exact isLocalHomeomorph_circleExp.isOpenMap.domRestrict isOpen_Ioo

abbrev OpenCapBox (C : CapSetup) :=
    Set.Ioo (-C.ρ) C.ρ × Set.Ioo ((4/31:ℝ)-C.ρ) ((4/31:ℝ)+C.ρ)

def boxInsert (C : CapSetup) (p : OpenCapBox C) : CapBox C :=
  (⟨p.1.val,⟨p.1.prop.1.le,p.1.prop.2.le⟩⟩,⟨p.2.val,⟨p.2.prop.1.le,p.2.prop.2.le⟩⟩)

theorem boxInsert_cont (C : CapSetup) : Continuous (boxInsert C) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
  ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

noncomputable def boxHeightOpen (C : CapSetup) (p : Set.Ioo ((4/31:ℝ)-C.ρ) ((4/31:ℝ)+C.ρ)) : TubeHeight :=
  ⟨p.val,⟨by linarith [p.prop.1,C.ρ_height],by linarith [p.prop.2,C.ρ_height]⟩⟩

theorem boxHeightOpen_embed (C : CapSetup) :
    Topology.IsOpenEmbedding (boxHeightOpen C) :=
  Topology.IsOpenEmbedding.inclusion (by
    intro p hp
    exact ⟨by linarith [hp.1,C.ρ_height],by linarith [hp.2,C.ρ_height]⟩)
    (isOpen_Ioo.preimage continuous_subtype_val)

abbrev TubeAngles := Set.Ioo (0:ℝ) (2*Real.pi)

noncomputable def capTubeRaw (C : CapSetup) (p : TubeAngles × OpenCapBox C) : S 3 :=
  coeffStdRound.symm (tubeAsRound (capPoleCircle*Circle.exp p.1.val)
    (Circle.exp p.2.1.val) (boxHeightOpen C p.2.2))

theorem roundTube_embed :
    Topology.IsOpenEmbedding (fun q : Circle × Circle × TubeHeight =>
      coeffStdRound.symm (tubeAsRound q.1 q.2.1 q.2.2)) := by
  let T : Circle × Circle × TubeHeight ≃ₜ Circle × Circle × TubeHeight :=
    (Homeomorph.prodAssoc _ _ _).symm.trans
    ((torusSwitch.prodCongr (Homeomorph.refl TubeHeight)).trans (Homeomorph.prodAssoc _ _ _))
  have hW : IsOpen {p : WeightedSphere | p.val.1≠0 ∧ p.val.2≠0} :=
    (isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val))
  exact coeffStdRound.symm.isOpenEmbedding.comp (roundSphere.isOpenEmbedding.comp
    ((hW.isOpenEmbedding_subtypeVal).comp (polarTubeHomeo.symm.isOpenEmbedding.comp T.isOpenEmbedding)))

set_option maxHeartbeats 1000000 in
theorem capTubeRaw_isOpenEmbedding (C : CapSetup) : Topology.IsOpenEmbedding (capTubeRaw C) := by
  have h1 : Topology.IsOpenEmbedding (fun x : TubeAngles => capPoleCircle*Circle.exp x.val) :=
    (Homeomorph.mulLeft capPoleCircle).isOpenEmbedding.comp (exp_open_interval (by linarith))
  have h2 : Topology.IsOpenEmbedding (fun x : Set.Ioo (-C.ρ) C.ρ => Circle.exp x.val) := by
    apply exp_open_interval
    have hh := C.a_small
    unfold windowWidth at hh
    linarith [C.ρ_small,Real.pi_pos]
  let f : TubeAngles → Circle := fun x => capPoleCircle*Circle.exp x.val
  let g : Set.Ioo (-C.ρ) C.ρ → Circle := fun x => Circle.exp x.val
  let k : Circle × Circle × TubeHeight → S 3 :=
    fun q => coeffStdRound.symm (tubeAsRound q.1 q.2.1 q.2.2)
  let fm : TubeAngles × OpenCapBox C → Circle × Circle × TubeHeight :=
    Prod.map f (Prod.map g (boxHeightOpen C))
  have hFm : Topology.IsOpenEmbedding fm := h1.prodMap (h2.prodMap (boxHeightOpen_embed C))
  have hkm : Topology.IsOpenEmbedding (k ∘ fm) := roundTube_embed.comp hFm
  exact hkm

theorem capTubeRaw_level (C : CapSetup) (p : TubeAngles × OpenCapBox C) :
    ⟪capPole.val,(capTubeRaw C p).val⟫_ℝ=boxCapFun C (boxInsert C p.2,p.1.val) :=
  trimmed_cap_formula _ _ _

end OpenTubeChart


section TrimmedTubeMap
open scoped InnerProductSpace
noncomputable def tubePreimage (C : CapSetup) : Set (TubeAngles × OpenCapBox C) :=
  capTubeRaw C ⁻¹' {q : S 3 | ⟪capPole.val,q.val⟫_ℝ≤C.h}

noncomputable def insertedPosEnd (C : CapSetup) (p : OpenCapBox C) :=
  posEnd C (boxInsert C p)

noncomputable def insertedNegEnd (C : CapSetup) (p : OpenCapBox C) :=
  negEnd C (boxInsert C p)

theorem insertedPos_cont (C : CapSetup) : Continuous (insertedPosEnd C) :=
  (posEnd_cont C).comp (boxInsert_cont C)

theorem insertedNeg_cont (C : CapSetup) : Continuous (insertedNegEnd C) :=
  (negEnd_cont C).comp (boxInsert_cont C)

theorem insertedEnd_bounds (C : CapSetup) (p : OpenCapBox C) :
    0 < insertedPosEnd C p ∧ insertedPosEnd C p < insertedNegEnd C p ∧ insertedNegEnd C p < 2*Real.pi := by
  have hx : insertedPosEnd C p∈Set.Icc C.a windowWidth := (posCapRoot C _).prop
  have hy : posEnd C (boxFlip C (boxInsert C p))∈Set.Icc C.a windowWidth := (posCapRoot C _).prop
  refine ⟨C.a_pos.trans_le hx.1,?_⟩
  have hbox : windowWidth<2*Real.pi-windowWidth := by unfold windowWidth; linarith [Real.pi_pos]
  unfold insertedNegEnd negEnd
  exact ⟨by linarith [hx.2,hy.2],by linarith [hy.1,C.a_pos]⟩

theorem tubePreimage_iff (C : CapSetup) (p : TubeAngles × OpenCapBox C) :
    p ∈ tubePreimage C ↔ insertedPosEnd C p.2 ≤ p.1.val ∧ p.1.val ≤ insertedNegEnd C p.2 := by
  change ⟪capPole.val,(capTubeRaw C p).val⟫_ℝ≤C.h ↔ _
  rw [capTubeRaw_level]
  exact (box_level C (boxInsert C p.2) p.1.val ⟨p.1.prop.1.le,p.1.prop.2.le⟩).1

noncomputable def trimmedSwap (C : CapSetup) :
    Between (insertedPosEnd C) (insertedNegEnd C) ≃ₜ tubePreimage C where
  toFun p := by
    let θ : TubeAngles := ⟨p.val.2,⟨(insertedEnd_bounds C p.val.1).1.trans_le p.prop.1,
      p.prop.2.trans_lt (insertedEnd_bounds C p.val.1).2.2⟩⟩
    exact ⟨(θ,p.val.1),(tubePreimage_iff C _).mpr p.prop⟩
  invFun p := ⟨(p.val.2,p.val.1.val),(tubePreimage_iff C _).mp p.prop⟩
  left_inv p := Subtype.ext (Prod.ext rfl rfl)
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  continuous_toFun := by
    have hc : Continuous (fun p : Between (insertedPosEnd C) (insertedNegEnd C) => p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    exact ((hc.subtype_mk _).prodMk (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _

noncomputable def trimmedParameterization (C : CapSetup) :
    (OpenCapBox C × unitInterval) ≃ₜ tubePreimage C :=
  (affineFiber (insertedPosEnd C) (insertedNegEnd C) (insertedPos_cont C) (insertedNeg_cont C)
    (fun p => (insertedEnd_bounds C p).2.1)).trans (trimmedSwap C)

noncomputable def cutTubeCap (C : CapSetup) : ContinuousMap (OpenCapBox C × unitInterval) (RoundCap capPole C.h) :=
  ((ContinuousMap.mk (capTubeRaw C) (capTubeRaw_isOpenEmbedding C).continuous).restrictPreimage
    {q : S 3 | ⟪capPole.val,q.val⟫_ℝ≤C.h}).comp
    ⟨trimmedParameterization C,(trimmedParameterization C).continuous⟩

theorem cutTubeCap_embed (C : CapSetup) : Topology.IsOpenEmbedding (cutTubeCap C) :=
  ((capTubeRaw_isOpenEmbedding C).restrictPreimage _).comp (trimmedParameterization C).isOpenEmbedding

theorem cutTubeCap_angle (C : CapSetup) (p : OpenCapBox C) (t : unitInterval) :
    ((trimmedParameterization C) (p,t)).val.1.val =
      insertedPosEnd C p+t.val*(insertedNegEnd C p-insertedPosEnd C p) := rfl

theorem cutTubeCap_boundary (C : CapSetup) (p : OpenCapBox C) (t : unitInterval) :
    ⟪capPole.val,(cutTubeCap C (p,t)).val.val⟫_ℝ=C.h ↔ t=0 ∨ t=1 := by
  let z := (trimmedParameterization C (p,t)).val
  have hz : z.2=p := rfl
  change ⟪capPole.val,(capTubeRaw C z).val⟫_ℝ=C.h ↔ _
  rw [capTubeRaw_level,hz]
  rw [(box_level C (boxInsert C p) z.1.val ⟨z.1.prop.1.le,z.1.prop.2.le⟩).2]
  change z.1.val=insertedPosEnd C p ∨ z.1.val=insertedNegEnd C p ↔ _
  rw [show z.1.val=insertedPosEnd C p+t.val*(insertedNegEnd C p-insertedPosEnd C p)
    from cutTubeCap_angle C p t]
  let l := insertedPosEnd C p
  let u := insertedNegEnd C p
  have H : l < u := (insertedEnd_bounds C p).2.1
  change l+t.val*(u-l)=l ∨ l+t.val*(u-l)=u ↔ t=0 ∨ t=1
  constructor
  · rintro (h|h)
    · left
      apply Subtype.ext
      have hh : t.val*(u-l)=0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt (sub_pos.mpr H))
    · right
      apply Subtype.ext
      have hh : (t.val-1)*(u-l)=0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt (sub_pos.mpr H)))
  · rintro (rfl|rfl)
    · left
      change l+(0:ℝ)*(u-l)=l
      ring
    · right
      change l+(1:ℝ)*(u-l)=u
      ring

end TrimmedTubeMap


section CalibratedFace
open scoped InnerProductSpace
theorem puncture_cap_eq (p : S 3) (h : ℝ) (hlo : -1<h) (hhi : h<1) (x : E 3) :
    ⟪p.val,((puncture 3 p).symm x).val.val⟫_ℝ = h ↔ ‖x‖=capRadius h := by
  rw [puncture_symm_inner,div_eq_iff (by positivity)]
  have hR : (capRadius h)^2=4*(1+h)/(1-h) :=
    Real.sq_sqrt (div_nonneg (by linarith) (sub_nonneg.mpr hhi.le))
  rw [← (pow_left_inj₀ (norm_nonneg _) (capRadius_pos h hlo hhi).le (by norm_num : 2≠0)),
    hR,eq_div_iff (sub_pos.mpr hhi).ne']
  constructor <;> intro hh <;> nlinarith

theorem calibrateCap_eq (p q : S 3) (h j : ℝ)
    (h₀ : -1<h) (h₁ : h<1) (j₀ : -1<j) (j₁ : j<1) (x : S 3) :
    ⟪p.val,x.val⟫_ℝ=h ↔ ⟪q.val,(calibrateCap p q h j h₀ h₁ j₀ j₁ x).val⟫_ℝ=j := by
  by_cases hx : x=p
  · subst x
    change _ ↔ ⟪q.val,(fillPunctureFun p q _ p).val⟫_ℝ=j
    rw [fillPuncture_center,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere q]
    norm_num
    constructor <;> intro h <;> linarith
  · let x' : (({p}:Set (S 3))ᶜ : Set (S 3)) := ⟨x,hx⟩
    let y := puncture 3 p x'
    let s := capRadius j/capRadius h
    have hs : 0<s := div_pos (capRadius_pos j j₀ j₁) (capRadius_pos h h₀ h₁)
    have Hp := puncture_cap_eq p h h₀ h₁ y
    rw [(puncture 3 p).symm_apply_apply] at Hp
    have Hq := puncture_cap_eq q j j₀ j₁ (s • y)
    change _ ↔ ⟪q.val,(fillPunctureFun p q _ x'.val).val⟫_ℝ=j
    rw [fillPuncture_off]
    change ⟪p.val,x'.val.val⟫_ℝ=h ↔ ⟪q.val,((puncture 3 q).symm (s • y)).val.val⟫_ℝ=j
    rw [Hp,Hq,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have hh := capRadius_pos h h₀ h₁
    have hj := capRadius_pos j j₀ j₁
    change ‖y‖=capRadius h ↔ capRadius j/capRadius h*‖y‖=capRadius j
    rw [div_mul_eq_mul_div,div_eq_iff hh.ne']
    constructor
    · intro he; rw [he]
    · intro he; exact mul_left_cancel₀ hj.ne' he

abbrev EquatorSphere := Metric.sphere (0:E 3 × E 1) 1
abbrev EquatorFace := {q : EquatorSphere // q.val.2=unitMinusOne}

theorem oneDim_unitMinusOne_norm : ‖unitMinusOne‖=1 := by
  rw [oneDim_norm]
  simp [unitMinusOne,EuclideanSpace.single,PiLp.single_apply]

noncomputable def faceBall : EquatorFace ≃ₜ ThreeBall where
  toFun q := ⟨q.val.val.1,by
    have hh := mem_sphere_zero_iff_norm.mp q.val.prop
    change max ‖q.val.val.1‖ ‖q.val.val.2‖=1 at hh
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_max_left _ _).trans_eq hh⟩
  invFun q := ⟨⟨(q.val,unitMinusOne),by
    have h : ‖q.val‖≤1 := by
      have hh := q.prop
      rwa [Metric.mem_closedBall,dist_zero_right] at hh
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,oneDim_unitMinusOne_norm,max_eq_right h]⟩,rfl⟩
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl q.prop.symm))
  right_inv q := Subtype.ext rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const

noncomputable def capFaceChart (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1) :
    RoundCap p h ≃ₜ ThreeBall :=
  (capCalibrateHomeo p stdCapPole h stdCapLevel h₀ h₁ stdCapLevel_bounds.1 stdCapLevel_bounds.2).trans
    ((equatorChart.subtype equatorChart_cap).trans faceBall)

theorem equatorChart_boundary (x : S 3) (h : ⟪stdCapPole.val,x.val⟫_ℝ≤stdCapLevel) :
    ‖(equatorChart x).val.1‖=1 ↔ ⟪stdCapPole.val,x.val⟫_ℝ=stdCapLevel := by
  let v := equatorLinear x.val
  let t := v.2 0
  have ht : ‖x.val‖=1 := norm_eq_of_mem_sphere x
  have hV : ‖v.1‖^2+t^2=1 := by
    have h := equator_sq x.val
    rw [ht,one_pow,oneDim_norm,sq_abs] at h
    exact h.symm
  have hz : (Real.sqrt (1/2))^2=1/2 := Real.sq_sqrt (by norm_num)
  have hpos : 0<‖v‖ := norm_pos_iff.mpr (sphereTo_ne equatorLinear x)
  have ht' := (equatorChart_cap x).mp h
  have hh := congrArg (fun y : E 1 => y 0) ht'
  change ‖v‖⁻¹*t=unitMinusOne 0 at hh
  have hn : unitMinusOne 0=(-1:ℝ) := by simp [unitMinusOne,EuclideanSpace.single,PiLp.single_apply]
  rw [hn] at hh
  have he : t= -‖v‖ := by
    have hh' := congrArg (fun z : ℝ => ‖v‖*z) hh
    rw [← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul,mul_neg,mul_one] at hh'
    exact hh'
  rw [equator_height]
  change ‖‖v‖⁻¹ • v.1‖=1 ↔ t= -Real.sqrt (1/2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_eq_iff_eq_mul₀ hpos.ne',mul_one]
  constructor
  · intro H
    have H' : (‖v‖)^2=1/2 := by rw [he,H] at hV; rw [neg_sq] at hV; linarith
    have hE := (pow_left_inj₀ hpos.le (Real.sqrt_nonneg _) (by norm_num : 2≠0)).mp (H'.trans hz.symm)
    rw [he,hE]
  · intro H
    have hi : ‖v‖=Real.sqrt (1/2) := neg_injective (he.symm.trans H)
    have hp : ‖v.1‖^2=1/2 := by rw [H,neg_sq,hz] at hV; linarith
    exact ((pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by norm_num : 2≠0)).mp
      (hp.trans hz.symm)).trans hi.symm

theorem capFaceChart_boundary (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (q : RoundCap p h) :
    ‖(capFaceChart p h h₀ h₁ q).val‖=1 ↔ ⟪p.val,q.val.val⟫_ℝ=h := by
  let f := calibrateCap p stdCapPole h stdCapLevel h₀ h₁ stdCapLevel_bounds.1 stdCapLevel_bounds.2
  let x := f q.val
  have hx : ⟪stdCapPole.val,x.val⟫_ℝ≤stdCapLevel :=
    (calibrateCap_inside p stdCapPole h stdCapLevel h₀ h₁ stdCapLevel_bounds.1 stdCapLevel_bounds.2 q.val).mp q.prop
  change ‖(equatorChart x).val.1‖=1 ↔ _
  exact (equatorChart_boundary x hx).trans
    (calibrateCap_eq p stdCapPole h stdCapLevel h₀ h₁ stdCapLevel_bounds.1 stdCapLevel_bounds.2 q.val).symm

end CalibratedFace


section AvoidPatch
open scoped Topology
noncomputable def solidCover : ContinuousMap (ℝ × DiskComplex) (Circle × DiskComplex) :=
  ⟨fun p => (Circle.exp p.1,p.2),(Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem solidCover_surj : Function.Surjective solidCover := by
  intro p
  obtain ⟨x,h⟩ := Circle.exp_surjective p.1
  exact ⟨(x,p.2),Prod.ext h rfl⟩

noncomputable def liftedTubeBad (F : ℝ × ℝ → ℝ × ℂ) : Set (ℝ × ℂ) :=
  ⋃ k : ℤ, Set.range (fun x => F x+((k:ℝ)*(2*Real.pi),0))

theorem liftedTubeBad_compl_dense (F : ℝ × ℝ → ℝ × ℂ) (hF : ContDiff ℝ 1 F) :
    Dense (liftedTubeBad F)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [liftedTubeBad,dimH_iUnion,Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
  have hh (k : ℤ) :
      dimH (Set.range (fun x => F x+((k:ℝ)*(2*Real.pi),0))) ≤ 2 := by
    have hc : ContDiff ℝ 1 (fun x => F x+((k:ℝ)*(2*Real.pi),0)) := hF.add contDiff_const
    have hdim := hc.dimH_range_le
    rw [Module.finrank_prod,Module.finrank_self] at hdim
    exact hdim
  exact (iSup_le hh).trans_lt (by norm_num)

theorem solidCover_omit_patch (F : ℝ × ℝ → ℝ × ℂ) (hF : ContDiff ℝ 1 F)
    (V : Set (Circle × DiskComplex)) (ho : IsOpen V) (hn : V.Nonempty) :
    ∃ y∈V, ∀ x (hx : (F x).2∈DiskComplex), (Circle.exp (F x).1, (⟨(F x).2,hx⟩:DiskComplex)) ≠ y := by
  let j : (ℝ×DiskComplex) → ℝ × ℂ := fun q => (q.1,q.2.val)
  have hj : Topology.IsOpenEmbedding j :=
    (Homeomorph.refl ℝ).isOpenEmbedding.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let U := solidCover ⁻¹' V
  have hu : IsOpen U := ho.preimage solidCover.continuous
  have huN : U.Nonempty := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨q,hq⟩ := solidCover_surj z
    exact ⟨q,by rw [show q∈U ↔ solidCover q∈V from Iff.rfl,hq]; exact hz⟩
  have hJU : IsOpen (j '' U) := hj.isOpenMap _ hu
  have hJN : (j '' U).Nonempty := huN.image _
  obtain ⟨y,hy,hbad⟩ := (liftedTubeBad_compl_dense F hF).inter_open_nonempty _ hJU hJN
  obtain ⟨q,hq,rfl⟩ := hy
  refine ⟨solidCover q,hq,?_⟩
  intro x hx he
  have ha : Circle.exp q.1=Circle.exp (F x).1 := (congrArg Prod.fst he).symm
  have hb : q.2.val=(F x).2 := (congrArg (fun z : Circle×DiskComplex => z.2.val) he).symm
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp ha
  apply hbad
  apply Set.mem_iUnion.mpr
  exact ⟨k,⟨x,Prod.ext hk.symm (by simpa using hb.symm)⟩⟩

theorem smooth_complexPair_homotopy (a : ℝ → ℝ) (b : ℝ → ℂ)
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (a₀ : ℝ) (b₀ : ℂ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ =>
      ((1-p.1)*a p.2+p.1*a₀,(1-p.1) • b p.2+p.1 • b₀)) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have ha' : ContDiff ℝ 1 a := ha.of_le le_top
  have hb' : ContDiff ℝ 1 b := hb.of_le le_top
  exact (((contDiff_const.sub h1).mul (ha'.comp h2)).add (h1.mul contDiff_const)).prodMk
    (((contDiff_const.sub h1).smul (hb'.comp h2)).add (h1.smul contDiff_const))

end AvoidPatch


section RelativeSmoothContraction
open scoped Topology
noncomputable def mixVector (t : unitInterval) (x y : ℝ × ℂ) : ℝ × ℂ :=
  (1-t.val) • x+t.val • y

theorem mixVector_dist (t : unitInterval) (x y : ℝ × ℂ) : dist (mixVector t x y) x ≤ dist y x := by
  rw [dist_eq_norm,dist_eq_norm]
  have hh : mixVector t x y-x=t.val • (y-x) := by
    unfold mixVector
    module
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.prop.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.prop.2

noncomputable def relativeSmoothLiftHom {b : Circle × DiskComplex}
    (p q : Path b b) (α β : ContinuousMap unitInterval ℝ)
    (ha : ∀ t, Circle.exp (α t)=(p t).1) (hb : ∀ t,Circle.exp (β t)=(q t).1)
    (h0 : α 0=β 0) (h1 : α 1=β 1) : p.Homotopy q where
  toFun z := (Circle.exp ((1-z.1.val)*α z.2+z.1.val*β z.2),mixDisk z.1 (p z.2).2 (q z.2).2)
  continuous_toFun := by
    have ht : Continuous (fun z : unitInterval × unitInterval => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hc : Continuous (fun z : unitInterval × unitInterval => (1-z.1.val)*α z.2+z.1.val*β z.2) :=
      ((continuous_const.sub ht).mul (α.continuous.comp continuous_snd)).add
        (ht.mul (β.continuous.comp continuous_snd))
    have hd (r : Path b b) : Continuous (fun z : unitInterval × unitInterval => (r z.2).2) :=
      continuous_snd.comp (r.continuous.comp continuous_snd)
    exact (Circle.exp.continuous.comp hc).prodMk
      (mixDisk_cont.comp (continuous_fst.prodMk ((hd p).prodMk (hd q))))
  map_zero_left t := by
    apply Prod.ext
    · change Circle.exp ((1-(0:unitInterval).val)*α t+(0:unitInterval).val*β t)=(p t).1
      simpa using ha t
    · exact mixDisk_zero _ _
  map_one_left t := by
    apply Prod.ext
    · change Circle.exp ((1-(1:unitInterval).val)*α t+(1:unitInterval).val*β t)=(q t).1
      simpa using hb t
    · exact mixDisk_one _ _
  prop' c t ht := by
    change (Circle.exp ((1-c.val)*α t+c.val*β t),mixDisk c (p t).2 (q t).2)=p t
    have hA (t) (he : α t=β t) : (1-c.val)*α t+c.val*β t=α t := by rw [← he]; ring
    rcases ht with hh|hh
    · rw [hh,hA _ h0,ha,p.source,q.source,mixDisk_self]
    · rw [Set.mem_singleton_iff] at hh
      rw [hh,hA _ h1,ha,p.target,q.target,mixDisk_self]

theorem relativeSmoothLiftHom_val {b : Circle × DiskComplex}
    (p q : Path b b) (α β : ContinuousMap unitInterval ℝ)
    (ha : ∀ t,Circle.exp (α t)=(p t).1) (hb : ∀ t,Circle.exp (β t)=(q t).1)
    (h0 : α 0=β 0) (h1 : α 1=β 1) (z : unitInterval × unitInterval) :
    relativeSmoothLiftHom p q α β ha hb h0 h1 z =
      (Circle.exp ((1-z.1.val)*α z.2+z.1.val*β z.2),mixDisk z.1 (p z.2).2 (q z.2).2) := rfl

theorem closed_lift_avoid_patch {b : Circle × DiskComplex}
    (p : Path b b) (α : ContinuousMap unitInterval ℝ) (hα : α 0=α 1)
    (ha : ∀ t, Circle.exp (α t)=(p t).1) (K : Set (Circle × DiskComplex)) (hK : IsClosed K)
    (hKI : (interior K).Nonempty) (hpK : ∀ t,p t∉K) :
    ∃ y∈interior K, ∃ H : p.Homotopy (Path.refl b), ∀ z, H z≠y := by
  let j : (ℝ×DiskComplex)→ℝ × ℂ := fun q => (q.1,q.2.val)
  have hj : Topology.IsOpenEmbedding j := (Homeomorph.refl ℝ).isOpenEmbedding.prodMap
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let U := solidCover ⁻¹' Kᶜ
  have hU : IsOpen U := hK.isOpen_compl.preimage solidCover.continuous
  let x : ContinuousMap unitInterval (ℝ × ℂ) :=
    ⟨fun t => (α t,(p t).2.val),α.continuous.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp p.continuous))⟩
  have hx : Set.range x ⊆ j '' U := by
    rintro _ ⟨t,rfl⟩
    refine ⟨(α t,(p t).2),?_ ,rfl⟩
    change (Circle.exp (α t),(p t).2)∉K
    rw [ha]
    exact hpK t
  obtain ⟨δ,hδ,hTube⟩ := (isCompact_range x.continuous).exists_cthickening_subset_open
    (hj.isOpenMap _ hU) hx
  let pB : ContinuousMap unitInterval ℂ :=
    ⟨fun t => (p t).2.val,continuous_subtype_val.comp (continuous_snd.comp p.continuous)⟩
  obtain ⟨A,hA,hA0,hA1,haNear⟩ := smooth_approx_path_fixed α δ hδ
  obtain ⟨B,hB,hB0,hB1,hbNear⟩ := smooth_approx_complex_fixed pB δ hδ
  let y : unitInterval→ℝ × ℂ := fun t => (A t.val,B t.val)
  have hdist (t : unitInterval) : dist (y t) (x t) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    change dist (A t.val) (α t)<δ ∧ dist (B t.val) (pB t)<δ
    exact ⟨by rw [Real.dist_eq]; exact haNear t, by rw [dist_eq_norm]; exact hbNear t⟩
  have hEdge (s t : unitInterval) : mixVector s (x t) (y t) ∈ j '' U := by
    apply hTube
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_range_self t)
      ((mixVector_dist s (x t) (y t)).trans (hdist t).le)
  have hy (t : unitInterval) : y t ∈ j '' U := by
    have hh := hEdge 1 t
    simpa [mixVector] using hh
  have hdisk (t : unitInterval) : B t.val∈DiskComplex := by
    obtain ⟨q,_,e⟩ := hy t
    have hB' : q.2.val=B t.val := congrArg Prod.snd e
    rw [← hB']
    exact q.2.prop
  let β : ContinuousMap unitInterval ℝ := ⟨fun t => A t.val,hA.continuous.comp continuous_subtype_val⟩
  have hβ0 : β 0=α 0 := hA0
  have hβ1 : β 1=α 1 := hA1
  let q : Path b b :=
    { toFun t := (Circle.exp (β t),⟨B t.val,hdisk t⟩)
      continuous_toFun := (Circle.exp.continuous.comp β.continuous).prodMk
        ((hB.continuous.comp continuous_subtype_val).subtype_mk _)
      source' := by
        apply Prod.ext
        · change Circle.exp (β 0)=b.1
          rw [hβ0,ha,p.source]
        · apply Subtype.ext
          change B 0=b.2.val
          rw [hB0]
          exact congrArg (fun z : Circle×DiskComplex => z.2.val) p.source
      target' := by
        apply Prod.ext
        · change Circle.exp (β 1)=b.1
          rw [hβ1,ha,p.target]
        · apply Subtype.ext
          change B 1=b.2.val
          rw [hB1]
          exact congrArg (fun z : Circle×DiskComplex => z.2.val) p.target }
  let J := relativeSmoothLiftHom p q α β ha (fun _ => rfl) hβ0.symm hβ1.symm
  have hJ (z : unitInterval×unitInterval) : J z∉K := by
    obtain ⟨w,hw,he⟩ := hEdge z.1 z.2
    have hw' : solidCover w∉K := hw
    have hval : solidCover w=J z := by
      apply Prod.ext
      · change Circle.exp w.1 = Circle.exp ((1-z.1.val)*α z.2+z.1.val*β z.2)
        exact congrArg Circle.exp (congrArg Prod.fst he)
      · apply Subtype.ext
        exact congrArg Prod.snd he
    exact hval ▸ hw'
  let G : ℝ×ℝ→ℝ × ℂ := fun z =>
    ((1-z.1)*A z.2 + z.1*α 0,(1-z.1) • B z.2+z.1 • b.2.val)
  have hG : ContDiff ℝ 1 G := smooth_complexPair_homotopy A B hA hB (α 0) b.2.val
  obtain ⟨z,hz,hz'⟩ := solidCover_omit_patch G hG (interior K) isOpen_interior hKI
  let β0 : ContinuousMap unitInterval ℝ := ContinuousMap.const _ (α 0)
  have hb0 : ∀ t, Circle.exp (β0 t)=((Path.refl b) t).1 := by
    intro t
    exact (ha 0).trans (congrArg Prod.fst p.source)
  let H := relativeSmoothLiftHom q (Path.refl b) β β0 (fun _ => rfl) hb0 hβ0 (hβ1.trans hα.symm)
  have hH (u : unitInterval×unitInterval) : H u ≠ z := by
    have hD : (G (u.1.val,u.2.val)).2∈DiskComplex := (mixDisk u.1 (q u.2).2 b.2).prop
    exact hz' _ hD
  refine ⟨z,hz,J.trans H,?_⟩
  intro u
  rw [Path.Homotopy.trans_apply]
  split_ifs
  · exact fun hh => hJ _ (hh ▸ interior_subset hz)
  · exact hH _

end RelativeSmoothContraction


section CapRetraction
open scoped InnerProductSpace
theorem sphere_antipodes_ne (p : S 3) : p≠ -p := by
  intro h
  have h' : p.val= -p.val := congrArg Subtype.val h
  have hh : (2:ℝ) • p.val = 0 := by
    calc (2:ℝ) • p.val = p.val+p.val := two_smul ℝ _
      _ = -p.val+p.val := congrArg (fun q => q+p.val) h'
      _ = 0 := neg_add_cancel _
  exact ne_zero_of_mem_unit_sphere p ((smul_eq_zero.mp hh).resolve_left (by norm_num))

theorem cap_opposite_puncture (p : S 3) :
    (puncture 3 (-p)) ⟨p,sphere_antipodes_ne p⟩=0 := by
  let q : (({-p}:Set (S 3))ᶜ : Set (S 3)) := ⟨p,sphere_antipodes_ne p⟩
  let x := puncture 3 (-p) q
  have h := puncture_symm_inner (-p) x
  rw [(puncture 3 (-p)).symm_apply_apply] at h
  change ⟪-p.val,p.val⟫_ℝ=(‖x‖^2-4)/(‖x‖^2+4) at h
  rw [inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,one_pow] at h
  have ht := (eq_div_iff (show ‖x‖^2+4≠0 by positivity)).mp h
  exact norm_eq_zero.mp (by nlinarith : ‖x‖=0)

theorem removed_cap_norm (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (x : (({-p}:Set (S 3))ᶜ : Set (S 3))) :
    (h≤⟪p.val,x.val.val⟫_ℝ ↔ ‖puncture 3 (-p) x‖≤capRadius (-h)) ∧
    (h=⟪p.val,x.val.val⟫_ℝ ↔ ‖puncture 3 (-p) x‖=capRadius (-h)) := by
  have H := puncture_cap_iff (-p) (-h) (by linarith) (by linarith) (puncture 3 (-p) x)
  have He := puncture_cap_eq (-p) (-h) (by linarith) (by linarith) (puncture 3 (-p) x)
  rw [(puncture 3 (-p)).symm_apply_apply] at H He
  change ⟪-p.val,x.val.val⟫_ℝ ≤ -h ↔ _ at H
  change ⟪-p.val,x.val.val⟫_ℝ = -h ↔ _ at He
  rw [inner_neg_left,neg_le_neg_iff] at H
  rw [inner_neg_left,neg_inj,eq_comm (a:=⟪p.val,x.val.val⟫_ℝ)] at He
  exact ⟨H,He⟩

theorem removed_cap_strict (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (x : (({-p}:Set (S 3))ᶜ : Set (S 3))) :
    h<⟪p.val,x.val.val⟫_ℝ ↔ ‖puncture 3 (-p) x‖<capRadius (-h) := by
  have H := removed_cap_norm p h h₀ h₁ x
  exact lt_iff_le_and_ne.trans ((and_congr H.1 (not_congr H.2)).trans lt_iff_le_and_ne.symm)

noncomputable def scaledMoveCenter (R : ℝ) (hR : 0<R) (c : E 3) (hc : ‖c‖<R) : E 3 ≃ₜ E 3 := by
  let s : E 3 ≃ₜ E 3 := Homeomorph.smulOfNeZero R hR.ne'
  let v := R⁻¹ • c
  have hv : ‖v‖<1 := by
    change ‖R⁻¹ • c‖<1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_lt_iff₀ hR).2 (by simpa using hc)
  exact s.symm.trans ((moveBallCenter v hv).trans s)

theorem scaledMoveCenter_zero (R : ℝ) (hR : 0<R) (c : E 3) (hc : ‖c‖<R) :
    scaledMoveCenter R hR c hc 0=c := by
  change R • (moveBallCenter (R⁻¹ • c) _ (R⁻¹ • (0:E 3))) = c
  rw [smul_zero,moveBallCenter_zero,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]

theorem scaledMoveCenter_fixed (R : ℝ) (hR : 0<R) (c : E 3) (hc : ‖c‖<R)
    (x : E 3) (hx : R≤‖x‖) : scaledMoveCenter R hR c hc x=x := by
  have hh : 1≤‖R⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← div_eq_inv_mul]
    exact (le_div_iff₀ hR).2 (by simpa using hx)
  change R • (moveBallCenter (R⁻¹ • c) _ (R⁻¹ • x)) = x
  rw [moveBallCenter_fixed _ _ _ hh,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]


theorem radial_norm_eq_le (r : ℝ) (x : E 3) (hx : x≠0) (hr : ‖x‖≤r) :
    ‖radial r x‖=r := by
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hm : 1≤r/‖x‖ := (le_div_iff₀ hn).2 (by simpa using hr)
  rw [radial,max_eq_right hm,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hm),
    div_mul_cancel₀ _ hn.ne']

noncomputable def removedCapRetFun (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h))
    (q : S 3) : S 3 := by
  classical
  exact if hn : q ≠ -p then
    ((puncture 3 (-p)).symm (radial (capRadius (-h))
      ((scaledMoveCenter (capRadius (-h)) (capRadius_pos _ (by linarith) (by linarith))
        ((puncture 3 (-p)) ⟨y,hy⟩) hc).symm ((puncture 3 (-p)) ⟨q,hn⟩)))).val
    else q

theorem removedCapRet_punctured (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h))
    (q : S 3) (hn : q ≠ -p) :
    removedCapRetFun p h h₀ h₁ y hy hc q =
    ((puncture 3 (-p)).symm (radial (capRadius (-h))
      ((scaledMoveCenter (capRadius (-h)) (capRadius_pos _ (by linarith) (by linarith))
        ((puncture 3 (-p)) ⟨y,hy⟩) hc).symm ((puncture 3 (-p)) ⟨q,hn⟩)))).val := by
  simp [removedCapRetFun,hn]

theorem removedCapRet_fixed (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h))
    (q : S 3) (hq : ⟪p.val,q.val⟫_ℝ≤h) :
    removedCapRetFun p h h₀ h₁ y hy hc q=q := by
  by_cases hn : q≠ -p
  · let e := puncture 3 (-p)
    let R := capRadius (-h)
    let hR : 0<R := capRadius_pos _ (by linarith) (by linarith)
    let m := scaledMoveCenter R hR (e ⟨y,hy⟩) hc
    let x := e ⟨q,hn⟩
    have hX : R≤‖x‖ := le_of_not_gt (fun ht =>
      not_lt_of_ge hq ((removed_cap_strict p h h₀ h₁ ⟨q,hn⟩).2 ht))
    have hfix : m x=x := scaledMoveCenter_fixed _ _ _ _ _ hX
    have hm : m.symm x=x := m.symm_apply_eq.mpr hfix.symm
    have hx : x≠0 := norm_pos_iff.mp (hR.trans_le hX)
    rw [removedCapRet_punctured _ _ _ _ _ _ _ _ hn]
    change (e.symm (radial R (m.symm x))).val=q
    rw [hm,radial_eq _ _ hx hX,e.symm_apply_apply]
  · simp [removedCapRetFun,hn]

theorem removedCapRet_boundary (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h))
    (q : S 3) (hny : q≠y) (hq : h≤⟪p.val,q.val⟫_ℝ) :
    ⟪p.val,(removedCapRetFun p h h₀ h₁ y hy hc q).val⟫_ℝ=h := by
  have hn : q≠ -p := by
    intro hn
    rw [hn] at hq
    change h≤⟪p.val,-p.val⟫_ℝ at hq
    rw [inner_neg_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,one_pow] at hq
    linarith
  let e := puncture 3 (-p)
  let R := capRadius (-h)
  let hR : 0<R := capRadius_pos _ (by linarith) (by linarith)
  let m := scaledMoveCenter R hR (e ⟨y,hy⟩) hc
  let x := e ⟨q,hn⟩
  let u := m.symm x
  have hx : ‖x‖≤R := (removed_cap_norm p h h₀ h₁ ⟨q,hn⟩).1.mp hq
  have hu : ‖u‖≤R := by
    by_contra! hh
    have H : m u=u := scaledMoveCenter_fixed _ _ _ _ _ hh.le
    rw [show m u=x from m.apply_symm_apply x] at H
    rw [← H] at hh
    exact not_lt_of_ge hx hh
  have hu' : u≠0 := by
    intro hz
    have H := congrArg m hz
    rw [show m u=x from m.apply_symm_apply x, scaledMoveCenter_zero] at H
    exact hny (congrArg Subtype.val (e.injective H))
  rw [removedCapRet_punctured _ _ _ _ _ _ _ _ hn]
  change ⟪p.val,(e.symm (radial R u)).val.val⟫_ℝ=h
  symm
  apply (removed_cap_norm p h h₀ h₁ (e.symm (radial R u))).2.mpr
  rw [e.apply_symm_apply,radial_norm_eq_le _ _ hu' hu]

theorem removedCapRet_maps (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h))
    (q : S 3) (hny : q≠y) :
    ⟪p.val,(removedCapRetFun p h h₀ h₁ y hy hc q).val⟫_ℝ≤h := by
  by_cases hq : ⟪p.val,q.val⟫_ℝ≤h
  · rw [removedCapRet_fixed _ _ _ _ _ _ _ _ hq]
    exact hq
  · exact (removedCapRet_boundary _ _ _ _ _ _ _ _ hny (le_of_not_ge hq)).le

theorem removedCapRet_contOn (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h)) :
    ContinuousOn (removedCapRetFun p h h₀ h₁ y hy hc) ({y}ᶜ : Set (S 3)) := by
  let U : Set (S 3) := ({-p}ᶜ : Set (S 3)) ∩ {y}ᶜ
  let V : Set (S 3) := {q | ⟪p.val,q.val⟫_ℝ<h} ∩ {y}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hV : IsOpen V :=
    (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).inter
      isClosed_singleton.isOpen_compl
  have hs : ({y}ᶜ : Set (S 3))=U∪V := by
    ext q
    constructor
    · intro hq
      by_cases hp : q≠ -p
      · exact Or.inl ⟨hp,hq⟩
      · apply Or.inr
        refine ⟨?_,hq⟩
        have hh : q= -p := Classical.not_not.mp hp
        rw [hh]
        change ⟪p.val,-p.val⟫_ℝ<h
        rwa [inner_neg_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p,one_pow]
    · rintro (hh | hh) <;> exact hh.2
  rw [hs,continuousOn_union_iff_of_isOpen hU hV]
  constructor
  · rw [continuousOn_iff_continuous_restrict]
    let e := puncture 3 (-p)
    let R := capRadius (-h)
    let hR : 0<R := capRadius_pos _ (by linarith) (by linarith)
    let m := scaledMoveCenter R hR (e ⟨y,hy⟩) hc
    let d : U→(({ -p }:Set (S 3))ᶜ : Set (S 3)) := fun q => ⟨q.val,q.prop.1⟩
    have hd : Continuous d := continuous_subtype_val.subtype_mk _
    let u : U→E 3 := fun q => m.symm (e (d q))
    have hu : Continuous u := m.symm.continuous.comp (e.continuous.comp hd)
    have hu' : ∀ q, u q≠0 := by
      intro q hh
      have H := congrArg m hh
      change m (m.symm (e (d q))) = m 0 at H
      rw [m.apply_symm_apply,show m 0=e ⟨y,hy⟩ from scaledMoveCenter_zero _ _ _ _] at H
      exact q.prop.2 (congrArg Subtype.val (e.injective H))
    have hC : Continuous (fun q : U => radial R (u q)) :=
      (continuousOn_radial R).comp_continuous hu (fun q => hu' q)
    have hD : Continuous (fun q : U => (e.symm (radial R (u q))).val) :=
      continuous_subtype_val.comp (e.symm.continuous.comp hC)
    apply hD.congr
    intro q
    exact (removedCapRet_punctured _ _ _ _ _ _ _ _ q.prop.1).symm
  · apply continuousOn_id.congr
    intro q hq
    exact removedCapRet_fixed _ _ _ _ _ _ _ _ (show ⟪p.val,q.val⟫_ℝ<h from hq.1).le

noncomputable def removedCapRet (p : S 3) (h : ℝ) (h₀ : -1<h) (h₁ : h<1)
    (y : S 3) (hy : y≠ -p) (hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h)) :
    ContinuousMap ({y}ᶜ : Set (S 3)) (RoundCap p h) :=
  ⟨fun q => ⟨removedCapRetFun p h h₀ h₁ y hy hc q.val,
    removedCapRet_maps p h h₀ h₁ y hy hc q.val q.prop⟩,
    (continuousOn_iff_continuous_restrict.mp (removedCapRet_contOn p h h₀ h₁ y hy hc)).subtype_mk _⟩

theorem removedCapRet_avoid {p : S 3} {h : ℝ} {h₀ : -1<h} {h₁ : h<1}
    {y : S 3} {hy : y≠ -p} {hc : ‖(puncture 3 (-p)) ⟨y,hy⟩‖<capRadius (-h)}
    {L : Set (S 3)} (hL : ∀ q∈L, ⟪p.val,q.val⟫_ℝ<h) (q : ({y}ᶜ : Set (S 3))) (hq : q.val∉L) :
    (removedCapRet p h h₀ h₁ y hy hc q).val∉L := by
  intro hh
  apply hq
  by_cases hq' : ⟪p.val,q.val.val⟫_ℝ≤h
  · exact (removedCapRet_fixed p h h₀ h₁ y hy hc q.val hq') ▸ hh
  · exact False.elim ((ne_of_lt (hL _ hh))
      (removedCapRet_boundary p h h₀ h₁ y hy hc q.val q.prop (le_of_not_ge hq')))


end CapRetraction

end M397



open Set
namespace M397
section ProjectedTrace
open scoped Topology InnerProductSpace

noncomputable def capLink (C : CapSetup) : Set (RoundCap capPole C.h) :=
  (fun q : RoundCap capPole C.h => coeffStdRound q.val) ⁻¹' roundLink

theorem capLink_closed (C : CapSetup) : IsClosed (capLink C) :=
  roundLink_compact.isClosed.preimage (coeffStdRound.continuous.comp continuous_subtype_val)

theorem cap_patch_exists (C : CapSetup) :
    ∃ q : (roundLinkᶜ : Set RoundComplexSphere),
      C.h<⟪capPole.val,(coeffStdRound.symm q.val).val⟫_ℝ ∧ q.val∉Set.range trefTrace := by
  let η := C.ρ/2
  let Q := tubeAsRound (capPoleCircle*Circle.exp 0) (Circle.exp η) baseHeight
  have ηpos : 0<η := by dsimp [η]; linarith [C.ρ_pos]
  have hρ : dist (η,baseHeight) (0,baseHeight)≤C.ρ := by
    rw [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_pos ηpos]
    exact max_le (by dsimp [η]; linarith [C.ρ_pos]) C.ρ_pos.le
  have hcap : C.h<⟪capPole.val,(coeffStdRound.symm Q).val⟫_ℝ := by
    rw [trimmed_cap_formula]
    exact C.near (η,baseHeight) hρ 0 ⟨by linarith [C.a_pos],C.a_pos.le⟩
  have hL : Q∉roundLink := fun hh => lt_asymm hcap (C.link_below Q hh)
  have hQ : Q∉roundTrefoil := by
    intro hh
    have he : Circle.exp η = Circle.exp 0 := by simpa using ((tubeAsRound_disc _ _ _).mp hh).1
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
    have hk0 : (0:ℝ)<(k:ℝ) := by
      by_contra! hl
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hl (show 0≤2*Real.pi by positivity)]
    have hk1 : (1:ℝ)≤(k:ℝ) := by
      have hi : (0:ℤ)<k := by exact_mod_cast hk0
      exact_mod_cast (show (1:ℤ)≤k by omega)
    have hη' : η<2*Real.pi := by
      have hA := C.ρ_small
      have hB := C.a_small
      dsimp [η,windowWidth] at *
      linarith [Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hk1 (show 0≤2*Real.pi by positivity)]
  exact ⟨⟨Q,hL⟩,hcap,by rintro ⟨t,ht⟩; change trefTrace t=Q at ht; exact hQ (ht ▸ trefTrace_trefoil t)⟩

noncomputable def unSolid : ContinuousMap (Circle × DiskComplex) (S 3) :=
  ⟨fun q => coeffStdRound.symm (linkToSolid.symm q).val,
    coeffStdRound.symm.continuous.comp (continuous_subtype_val.comp linkToSolid.symm.continuous)⟩

theorem trace_contraction_missing (C : CapSetup) :
    ∃ y : Circle × DiskComplex, ∃ H : (trefLoop.map linkToSolid.continuous).Homotopy (Path.refl _),
      C.h<⟪capPole.val,(unSolid y).val⟫_ℝ ∧ ∀ z, H z≠y := by
  let Q := trefLoop.map linkToSolid.continuous
  have hp : ∀ t, Circle.exp (closedTraceArg t)=(Q t).1 := fun t =>
    (shiftedArg_lifts traceShift t (traceArgumentInput_ne t)).trans
      (untwistedFirst_phase (trefTrace t) (trefTrace_avoids_L t)).symm
  let U : Set (Circle × DiskComplex) := {q | C.h<⟪capPole.val,(unSolid q).val⟫_ℝ} ∩ (Set.range Q)ᶜ
  have hU : IsOpen U := (isOpen_lt continuous_const
    (continuous_const.inner (continuous_subtype_val.comp unSolid.continuous))).inter
    (isCompact_range Q.continuous).isClosed.isOpen_compl
  obtain ⟨q,hq,htrace⟩ := cap_patch_exists C
  let v := linkToSolid q
  have hv : v∈U := by
    constructor
    · change C.h<⟪capPole.val,(coeffStdRound.symm (linkToSolid.symm (linkToSolid q)).val).val⟫_ℝ
      rwa [linkToSolid.symm_apply_apply]
    · rintro ⟨t,ht⟩
      exact htrace ⟨t,congrArg Subtype.val (linkToSolid.injective ht)⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU v hv
  let K := Metric.closedBall v (ε/2)
  have hK : K ⊆ U := (Metric.closedBall_subset_ball (show ε/2<ε by linarith)).trans hball
  have hKI : (interior K).Nonempty :=
    ⟨v,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith))⟩
  have hQ (t : unitInterval) : Q t∉K :=
    fun ht => (hK ht).2 (Set.mem_range_self t)
  obtain ⟨y,hy,H,hH⟩ := closed_lift_avoid_patch Q closedTraceArg closedTraceArg_endpoint hp K
    Metric.isClosed_closedBall hKI hQ
  exact ⟨y,H,(hK (interior_subset hy)).1,hH⟩

theorem unSolid_avoids_link (q : Circle × DiskComplex) : coeffStdRound (unSolid q)∉roundLink := by
  change coeffStdRound (coeffStdRound.symm (linkToSolid.symm q).val)∉roundLink
  rw [coeffStdRound.apply_symm_apply]
  exact (linkToSolid.symm q).prop

theorem unSolid_injective : Function.Injective unSolid :=
  coeffStdRound.symm.injective.comp (Subtype.val_injective.comp linkToSolid.symm.injective)

noncomputable def projectedTraceHom (C : CapSetup) (y : Circle × DiskComplex)
    (hy : C.h<⟪capPole.val,(unSolid y).val⟫_ℝ)
    (H : (trefLoop.map linkToSolid.continuous).Homotopy (Path.refl _))
    (hH : ∀ z,H z≠y) :
    ContinuousMap (unitInterval × unitInterval) ((capLink C)ᶜ : Set (RoundCap capPole C.h)) := by
  let Y := unSolid y
  have hY : Y≠ -capPole := by
    intro h
    rw [show unSolid y=Y from rfl,h] at hy
    change C.h<⟪capPole.val,-capPole.val⟫_ℝ at hy
    rw [inner_neg_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere capPole,one_pow] at hy
    linarith [C.h_low]
  have hh : ‖puncture 3 (-capPole) ⟨Y,hY⟩‖<capRadius (-C.h) :=
    (removed_cap_strict capPole C.h C.h_low C.h_high ⟨Y,hY⟩).1 hy
  let R := removedCapRet capPole C.h C.h_low C.h_high Y hY hh
  let G : ContinuousMap (unitInterval × unitInterval) ({Y}ᶜ : Set (S 3)) :=
    ⟨fun z => ⟨unSolid (H z),fun hz => hH z (unSolid_injective hz)⟩,
      (unSolid.continuous.comp H.continuous).subtype_mk _⟩
  have hL (q : S 3) (hq : coeffStdRound q∈roundLink) : ⟪capPole.val,q.val⟫_ℝ<C.h := by
    simpa using C.link_below (coeffStdRound q) hq
  exact ⟨fun z => ⟨R (G z), removedCapRet_avoid hL (G z) (unSolid_avoids_link (H z))⟩,
    (R.continuous.comp G.continuous).subtype_mk _⟩

end ProjectedTrace
end M397



open Set
namespace M397
section EquatorialStraightening
open scoped InnerProductSpace

noncomputable def capCalibration (C : CapSetup) : S 3 ≃ₜ S 3 :=
  calibrateCap capPole stdCapPole C.h stdCapLevel C.h_low C.h_high
    stdCapLevel_bounds.1 stdCapLevel_bounds.2

noncomputable def equatorStraight (C : CapSetup) : EquatorSphere ≃ₜ EquatorSphere :=
  equatorChart.symm.trans ((capCalibration C).symm.trans
    (coeffStdRound.trans (linkStraightener.symm.trans
      (coeffStdRound.symm.trans equatorChart))))

noncomputable def splitSpinLinear : (E 3 × E 2) ≃L[ℝ] ((E 3 × E 1) × E 1) :=
  ((ContinuousLinearEquiv.refl ℝ (E 3)).prodCongr
    (EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (E 3) (E 1) (E 1)).symm

noncomputable def sectionDir : E 2 :=
  (EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1)).symm (unitMinusOne,0)

theorem sectionDir_norm : ‖sectionDir‖=1 := by
  let e := EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1)
  have h : ‖sectionDir‖^2=‖(e sectionDir).1‖^2+‖(e sectionDir).2‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact Fin.sum_univ_add (fun i : Fin (1+1) => (sectionDir i)^2)
  rw [show (EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1)) sectionDir
    = (unitMinusOne,0) from ContinuousLinearEquiv.apply_symm_apply _ _] at h
  simp only [norm_zero,oneDim_unitMinusOne_norm,one_pow,zero_pow (by decide : 2≠0),add_zero] at h
  nlinarith [norm_nonneg sectionDir]

abbrev NestedSphere := Metric.sphere (0:((E 3 × E 1) × E 1)) 1

noncomputable def equatorIncl (p : EquatorSphere) : NestedSphere :=
  ⟨(p.val,0),by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_zero, max_eq_left (norm_nonneg _)]
    exact mem_sphere_zero_iff_norm.mp p.prop⟩

theorem splitSpin_section (q : ThreeBall) :
    sphereTransport splitSpinLinear (spinSection sectionDir sectionDir_norm q) =
      equatorIncl (faceBall.symm q).val := by
  let x := spinSection sectionDir sectionDir_norm q
  have h0 : splitSpinLinear x.val = ((q.val,unitMinusOne),0) := by
    change _ = _
    unfold splitSpinLinear
    rw [ContinuousLinearEquiv.trans_apply]
    change ((q.val,((EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1)) sectionDir).1),
      ((EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=1)) sectionDir).2) = _
    rw [sectionDir,ContinuousLinearEquiv.apply_symm_apply]
  have hn : ‖splitSpinLinear x.val‖=1 := by
    rw [h0]
    exact mem_sphere_zero_iff_norm.mp (equatorIncl (faceBall.symm q).val).prop
  apply Subtype.ext
  change ‖splitSpinLinear x.val‖⁻¹ • splitSpinLinear x.val=_
  rw [hn,inv_one,one_smul,h0]
  rfl

theorem equivEquator_extend_norm (e : EquatorSphere ≃ₜ EquatorSphere) (q : (E 3 × E 1) × E 1) :
    ‖((radialExtend e).prodCongr (Homeomorph.refl (E 1))) q‖=‖q‖ := by
  change max ‖radialExtendFun e q.1‖ ‖q.2‖=max ‖q.1‖ ‖q.2‖
  rw [radialExtendFun_norm]

noncomputable def nestedStraight (C : CapSetup) : NestedSphere ≃ₜ NestedSphere :=
  ((radialExtend (equatorStraight C)).prodCongr (Homeomorph.refl (E 1))).subtype
    (fun q => by simp only [mem_sphere_zero_iff_norm,equivEquator_extend_norm])

theorem nestedStraight_equator (C : CapSetup) (q : EquatorSphere) :
    nestedStraight C (equatorIncl q)=equatorIncl (equatorStraight C q) := by
  apply Subtype.ext
  change (radialExtend (equatorStraight C) q.val, (0:E 1)) = ((equatorStraight C q).val,0)
  rw [radialExtend_on_sphere]

theorem nestedStraight_equator_symm (C : CapSetup) (q : EquatorSphere) :
    (nestedStraight C).symm (equatorIncl q)=equatorIncl ((equatorStraight C).symm q) := by
  apply (nestedStraight C).injective
  rw [Homeomorph.apply_symm_apply, nestedStraight_equator, Homeomorph.apply_symm_apply]

noncomputable def complexAndLast : ((E 3 × E 1) × E 1) ≃L[ℝ] ((ℂ × ℂ) × E 1) :=
  (equatorLinear.symm.trans coeffLinear).prodCongr (ContinuousLinearEquiv.refl ℝ (E 1))

noncomputable def complexSwapLast : ((ℂ × ℂ) × E 1) ≃L[ℝ] ((ℂ × E 1) × ℂ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℂ (E 1)).trans
    (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℂ (E 1))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℂ (E 1) ℂ).symm)

noncomputable def complexAndLast_to_spin : ((ℂ × ℂ) × E 1) ≃L[ℝ] E 3 × E 2 :=
  complexSwapLast.trans
    ((((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).prodCongr
     (ContinuousLinearEquiv.refl ℝ (E 1))).trans
       (EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=2) (m:=1)).symm).prodCongr
       (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv))

noncomputable def flattenSpin : ((E 3 × E 1) × E 1) ≃L[ℝ] E 3 × E 2 :=
  complexAndLast.trans complexAndLast_to_spin

theorem flattenSpin_first_zero (q : (E 3 × E 1) × E 1) :
    (flattenSpin q).1=0 ↔ (coeffLinear (equatorLinear.symm q.1)).1=0 ∧ q.2=0 := by
  let e := EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=2) (m:=1)
  let f := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let z := coeffLinear (equatorLinear.symm q.1)
  change e.symm (f z.1,q.2)=0 ↔ _
  rw [map_eq_zero_iff e.symm e.symm.injective,Prod.mk_eq_zero, map_eq_zero_iff f f.injective]

theorem canonical_equator_coeff (q : EquatorSphere) :
    (coeffLinear (equatorLinear.symm q.val)).1=0 ↔ (coeffStdRound (equatorChart.symm q)).val.1=0 := by
  let x := equatorLinear.symm q.val
  have h : x≠0 := fun hx => (ne_zero_of_mem_unit_sphere q) (equatorLinear.symm.injective (hx.trans (map_zero _).symm))
  have hn : ‖x‖⁻¹≠0 := inv_ne_zero (norm_ne_zero_iff.mpr h)
  change (coeffLinear x).1=0 ↔ (coeffLinear (‖x‖⁻¹ • x)).1=0
  rw [map_smul,Prod.smul_fst,smul_eq_zero]
  simp [hn]

theorem sphereFlatten_first_zero (q : NestedSphere) :
    (sphereTransport flattenSpin q).val.1=0 ↔
      (coeffLinear (equatorLinear.symm q.val.1)).1=0 ∧ q.val.2=0 := by
  have hn : ‖flattenSpin q.val‖⁻¹≠0 := inv_ne_zero (norm_ne_zero_iff.mpr (sphereTo_ne flattenSpin q))
  change ‖flattenSpin q.val‖⁻¹ • (flattenSpin q.val).1=0 ↔ _
  rw [smul_eq_zero,or_iff_right hn,flattenSpin_first_zero]

noncomputable def ambientSpin (C : CapSetup) : SpinBoundary ≃ₜ SpinBoundary :=
  (sphereTransport splitSpinLinear).trans ((nestedStraight C).trans (sphereTransport flattenSpin))

noncomputable def actualLinkBall (C : CapSetup) : Set ThreeBall :=
  capFaceChart capPole C.h C.h_low C.h_high '' capLink C

noncomputable def angularLink (C : CapSetup) : Set SpinBoundary :=
  spinSection sectionDir sectionDir_norm '' actualLinkBall C

theorem equatorStraight_link (C : CapSetup) (q : EquatorSphere) :
    (coeffLinear (equatorLinear.symm (equatorStraight C q).val)).1=0 ↔
      coeffStdRound ((capCalibration C).symm (equatorChart.symm q)) ∈ roundLink := by
  let x := coeffStdRound ((capCalibration C).symm (equatorChart.symm q))
  rw [canonical_equator_coeff]
  change (coeffStdRound (equatorChart.symm (equatorChart (coeffStdRound.symm
    (linkStraightener.symm x))))).val.1=0 ↔ x∈roundLink
  rw [equatorChart.symm_apply_apply, coeffStdRound.apply_symm_apply,← linkStraightener_mem,
    linkStraightener.apply_symm_apply]

theorem capFaceChart_on_equator (C : CapSetup) (q : RoundCap capPole C.h) :
    (faceBall.symm (capFaceChart capPole C.h C.h_low C.h_high q)).val =
      equatorChart (capCalibration C q.val) := by
  change (faceBall.symm (faceBall _)).val=_
  rw [faceBall.symm_apply_apply]
  rfl

theorem ambientSpin_zero_iff (C : CapSetup) (p : SpinBoundary) :
    (ambientSpin C p).val.1=0 ↔ p∈angularLink C := by
  let F := sphereTransport splitSpinLinear
  let q := F p
  change (sphereTransport flattenSpin (nestedStraight C q)).val.1=0 ↔ _
  rw [sphereFlatten_first_zero]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hq₂ : q.val.2=0 := h₂
    let r : EquatorSphere := ⟨q.val.1,by
      have h := mem_sphere_zero_iff_norm.mp q.prop
      change max ‖q.val.1‖ ‖q.val.2‖=1 at h
      simpa [hq₂,max_eq_left (norm_nonneg q.val.1),mem_sphere_zero_iff_norm] using h⟩
    have hq : q=equatorIncl r := Subtype.ext (Prod.ext rfl hq₂)
    rw [hq,nestedStraight_equator] at h₁
    have hh : (coeffLinear (equatorLinear.symm (equatorStraight C r).val)).1=0 := h₁
    let x := (capCalibration C).symm (equatorChart.symm r)
    have hx := (equatorStraight_link C r).mp hh
    have hx' : ⟪capPole.val,x.val⟫_ℝ≤C.h := by
      have ht : ⟪capPole.val,(coeffStdRound.symm (coeffStdRound x)).val⟫_ℝ<C.h :=
        C.link_below _ hx
      rw [coeffStdRound.symm_apply_apply] at ht
      exact ht.le
    let X : RoundCap capPole C.h := ⟨x,hx'⟩
    let v := capFaceChart capPole C.h C.h_low C.h_high X
    have hv : v∈actualLinkBall C := ⟨X,hx,rfl⟩
    have he : (faceBall.symm v).val=r := by
      rw [capFaceChart_on_equator]
      change equatorChart ((capCalibration C) ((capCalibration C).symm (equatorChart.symm r)))=r
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    refine ⟨v,hv,F.injective ?_⟩
    exact (splitSpin_section v).trans (by rw [he,← hq])
  · rintro ⟨v,⟨X,hX,rfl⟩,rfl⟩
    have H := splitSpin_section (capFaceChart capPole C.h C.h_low C.h_high X)
    change q= _ at H
    rw [H,nestedStraight_equator,capFaceChart_on_equator]
    refine ⟨(equatorStraight_link C _).2 ?_,rfl⟩
    change coeffStdRound X.val∈roundLink at hX
    simpa only [equatorChart.symm_apply_apply,Homeomorph.symm_apply_apply] using hX

noncomputable def angularLinkComplement (C : CapSetup) :
    ((angularLink C)ᶜ : Set SpinBoundary) ≃ₜ X :=
  ((ambientSpin C).subtype (fun p => not_congr (ambientSpin_zero_iff C p).symm)).trans
    canonicalCircleComplement


end EquatorialStraightening
end M397


open Set
namespace M397
section CuttingTrace
open scoped InnerProductSpace Topology

noncomputable def boxZero (C : CapSetup) : OpenCapBox C :=
  (⟨0, by constructor <;> linarith [C.ρ_pos]⟩,
   ⟨4/31, by constructor <;> linarith [C.ρ_pos]⟩)

noncomputable def traceP (t : unitInterval) : S 3 := coeffStdRound.symm (trefTrace t)

noncomputable def trace_start (C : CapSetup) : unitInterval :=
  ⟨insertedPosEnd C (boxZero C)/(2*Real.pi), by
    have h := insertedEnd_bounds C (boxZero C)
    refine ⟨div_nonneg h.1.le (by positivity), (div_le_one (by positivity)).2 (h.2.1.trans h.2.2).le⟩⟩

noncomputable def trace_finish (C : CapSetup) : unitInterval :=
  ⟨insertedNegEnd C (boxZero C)/(2*Real.pi), by
    have h := insertedEnd_bounds C (boxZero C)
    exact ⟨div_nonneg (h.1.trans h.2.1).le (by positivity), (div_le_one (by positivity)).2 h.2.2.le⟩⟩

theorem trace_uv (C : CapSetup) : trace_start C≤trace_finish C :=
  div_le_div_of_nonneg_right (insertedEnd_bounds C (boxZero C)).2.1.le (by positivity)

theorem trace_level (C : CapSetup) (t : unitInterval) :
    ⟪capPole.val,(traceP t).val⟫_ℝ≤C.h ↔ trace_start C≤t ∧ t≤trace_finish C := by
  have hθ : 2*Real.pi*t.val∈Set.Icc 0 (2*Real.pi) :=
    ⟨by positivity [t.prop.1], by nlinarith [mul_nonneg (show 0≤2*Real.pi by positivity) (sub_nonneg.mpr t.prop.2)]⟩
  let B := boxZero C
  have h := (box_level C (boxInsert C B) (2*Real.pi*t.val) hθ).1
  have hh : boxCapFun C (boxInsert C B,2*Real.pi*t.val) =
      ⟪capPole.val,(traceP t).val⟫_ℝ := by
    have H := trimmed_cap_formula 0 baseHeight (2*Real.pi*t.val)
    rw [Circle.exp_zero] at H
    exact H.symm
  rw [hh] at h
  have hs : 0<2*Real.pi := by positivity
  rw [h]
  change _ ↔ insertedPosEnd C B/(2*Real.pi)≤t.val ∧ t.val ≤ insertedNegEnd C B/(2*Real.pi)
  rw [div_le_iff₀ hs, le_div_iff₀ hs, mul_comm t.val (2*Real.pi)]
  rfl

theorem trace_edge (C : CapSetup) (t : unitInterval)
    (ht : t≤trace_start C ∨ trace_finish C≤t) :
    C.h≤⟪capPole.val,(traceP t).val⟫_ℝ := by
  by_cases he : t=trace_start C ∨ t=trace_finish C
  · have hθ : 2*Real.pi*t.val∈Set.Icc 0 (2*Real.pi) :=
      ⟨by positivity [t.prop.1], by nlinarith [mul_nonneg (show 0≤2*Real.pi by positivity) (sub_nonneg.mpr t.prop.2)]⟩
    let B := boxZero C
    have h := (box_level C (boxInsert C B) (2*Real.pi*t.val) hθ).2
    have hh : boxCapFun C (boxInsert C B,2*Real.pi*t.val) =
        ⟪capPole.val,(traceP t).val⟫_ℝ := by
      have H := trimmed_cap_formula 0 baseHeight (2*Real.pi*t.val)
      rw [Circle.exp_zero] at H
      exact H.symm
    rw [hh] at h
    apply (h.mpr ?_).ge
    rcases he with he|he
    · left
      rw [he]
      change (2*Real.pi)*(insertedPosEnd C B/(2*Real.pi))=_
      field_simp [Real.pi_ne_zero] <;> rfl
    · right
      rw [he]
      change (2*Real.pi)*(insertedNegEnd C B/(2*Real.pi))=_
      field_simp [Real.pi_ne_zero] <;> rfl
  · by_contra! hn
    have hh := (trace_level C t).mp hn.le
    rcases ht with ht|ht
    · exact he (Or.inl (le_antisymm ht hh.1))
    · exact he (Or.inr (le_antisymm hh.2 ht))

theorem cutTube_core_eq (C : CapSetup) (t : unitInterval) :
    (cutTubeCap C (boxZero C,t)).val =
      traceP (Set.Icc.convexComb (trace_start C) (trace_finish C) t) := by
  let p := boxZero C
  let θ := ((trimmedParameterization C) (p,t)).val.1.val
  have hθ : θ=insertedPosEnd C p+t.val*(insertedNegEnd C p-insertedPosEnd C p) :=
    cutTubeCap_angle C p t
  change coeffStdRound.symm (tubeAsRound (capPoleCircle*Circle.exp θ) (Circle.exp 0) baseHeight) =
    coeffStdRound.symm (tubeAsRound (capPoleCircle*Circle.exp (2*Real.pi*
      ((1-t.val)*(insertedPosEnd C p/(2*Real.pi))+t.val*(insertedNegEnd C p/(2*Real.pi))))) 1 baseHeight)
  rw [Circle.exp_zero]
  congr 4
  rw [hθ]
  field_simp [Real.pi_ne_zero] <;> ring

theorem projected_loop_exists (C : CapSetup) :
    ∃ a : ((capLink C)ᶜ : Set (RoundCap capPole C.h)), ∃ p : Path a a,
      p.Homotopic (Path.refl a) ∧
      (∀ t, ⟪capPole.val,(traceP t).val⟫_ℝ≤C.h → (p t).val.val=traceP t) ∧
      (∀ t, C.h≤⟪capPole.val,(traceP t).val⟫_ℝ →
        ⟪capPole.val,(p t).val.val.val⟫_ℝ=C.h) := by
  obtain ⟨y,H,hy,hH⟩ := trace_contraction_missing C
  let F := projectedTraceHom C y hy H hH
  let Q := trefLoop.map linkToSolid.continuous
  have e₀ (t : unitInterval) : H (0,t)=Q t := H.apply_zero t
  have e₁ (t : unitInterval) : H (1,t)=linkToSolid (trefLoop 0) := H.apply_one t
  have eB (u t : unitInterval) (ht : t=0 ∨ t=1) : H (u,t)=Q 0 := by
    rcases ht with rfl|rfl
    · exact H.prop' _ _ (Or.inl rfl)
    · exact (H.prop' _ _ (Or.inr rfl)).trans (Q.target.trans Q.source.symm)
  have F_eq {p q : unitInterval×unitInterval} (h : H p=H q) : F p=F q := by
    apply Subtype.ext
    apply Subtype.ext
    change removedCapRetFun capPole C.h C.h_low C.h_high _ _ _ (unSolid (H p)) =
      removedCapRetFun capPole C.h C.h_low C.h_high _ _ _ (unSolid (H q))
    rw [h]
  let a := F (0,0)
  let p : Path a a :=
    {toFun := fun t => F (0,t)
     continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
     source' := rfl
     target' := F_eq ((eB 0 1 (Or.inr rfl)).trans (e₀ 0).symm)}
  have hP : p.Homotopic (Path.refl a) := ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := fun _ => rfl
    map_one_left := fun t => F_eq ((e₁ t).trans (e₀ 0).symm)
    prop' := by
      intro u t ht
      exact F_eq ((eB u t ht).trans (eB 0 t ht).symm)
  }⟩
  have hex (t : unitInterval) : unSolid (H (0,t))=traceP t := by
    rw [e₀]
    change coeffStdRound.symm (linkToSolid.symm (linkToSolid (trefLoop t))).val=_
    rw [linkToSolid.symm_apply_apply]
    rfl
  refine ⟨a,p,hP,?_,?_⟩
  · intro t ht
    change removedCapRetFun capPole C.h C.h_low C.h_high _ _ _ (unSolid (H (0,t)))=_
    rw [removedCapRet_fixed _ _ _ _ _ _ _ _ (by rwa [hex])]
    exact hex t
  · intro t ht
    change ⟪capPole.val,(removedCapRetFun capPole C.h C.h_low C.h_high _ _ _ (unSolid (H (0,t)))).val⟫_ℝ=_
    apply removedCapRet_boundary
    · exact fun he => hH _ (unSolid_injective he)
    · rwa [hex]

end CuttingTrace
end M397


open Set
namespace M397
section ProperArc
open scoped InnerProductSpace Topology

noncomputable def arcClock : ArcParameter ≃ₜ unitInterval :=
  iccHomeoI (-1:ℝ) 1 (by norm_num)

theorem arcClock_boundary (t : ArcParameter) : arcClock t=0 ∨ arcClock t=1 ↔ |t.val|=1 := by
  have h : (arcClock t).val=(t.val+1)/2 := by
    rw [arcClock,iccHomeoI_apply_coe]
    ring
  constructor
  · intro ht
    obtain ht|ht := ht
    · have hh := congrArg Subtype.val ht
      change (arcClock t).val=0 at hh
      rw [h] at hh
      rw [show t.val= -1 by linarith]
      norm_num
    · have hh := congrArg Subtype.val ht
      change (arcClock t).val=1 at hh
      rw [h] at hh
      rw [show t.val=1 by linarith]
      norm_num
  · intro ht
    rw [abs_eq (by norm_num : 0≤(1:ℝ))] at ht
    obtain ht|ht := ht
    · right; apply Subtype.ext; change (arcClock t).val=1; rw [h,ht]; norm_num
    · left; apply Subtype.ext; change (arcClock t).val=0; rw [h,ht]; norm_num

noncomputable def midTrefoil (C : CapSetup) : ContinuousMap ArcParameter ThreeBall :=
  ⟨fun t => capFaceChart capPole C.h C.h_low C.h_high (cutTubeCap C (boxZero C,arcClock t)),
   (capFaceChart capPole C.h C.h_low C.h_high).continuous.comp ((cutTubeCap C).continuous.comp
    (continuous_const.prodMk arcClock.continuous))⟩

theorem midTrefoil_boundary (C : CapSetup) (t : ArcParameter) :
    ‖(midTrefoil C t).val‖=1 ↔ |t.val|=1 :=
  (capFaceChart_boundary _ _ _ _ _).trans
    ((cutTubeCap_boundary C (boxZero C) (arcClock t)).trans (arcClock_boundary t))

theorem cap_mid_safe (C : CapSetup) (t : unitInterval) : cutTubeCap C (boxZero C,t)∉capLink C := by
  change coeffStdRound (cutTubeCap C (boxZero C,t)).val∉roundLink
  rw [cutTube_core_eq]
  unfold traceP
  rw [coeffStdRound.apply_symm_apply]
  exact trefTrace_avoids_L _

theorem actualLinkBall_int (C : CapSetup) (v : ThreeBall) (hv : v∈actualLinkBall C) : ‖v.val‖<1 := by
  obtain ⟨q,hq,rfl⟩ := hv
  have h : ⟪capPole.val,q.val.val⟫_ℝ<C.h := by
    change coeffStdRound q.val∈roundLink at hq
    simpa using C.link_below _ hq
  have hle := (capFaceChart capPole C.h C.h_low C.h_high q).prop
  change dist (capFaceChart capPole C.h C.h_low C.h_high q).val 0≤1 at hle
  rw [dist_zero_right] at hle
  exact lt_of_le_of_ne hle
    (fun hh => (ne_of_lt h) ((capFaceChart_boundary _ _ _ _ _).mp hh))

theorem cap_middle_homotopy (C : CapSetup) :
    ∃ F : ContinuousMap (unitInterval × ArcParameter) ThreeBall,
      (∀ t, F (0,t)=midTrefoil C t) ∧
      (∀ s t, |t.val|=1 → ‖(F (s,t)).val‖=1) ∧
      (∀ s t, F (s,t)∉actualLinkBall C) ∧
      (∀ t, ‖(F (1,t)).val‖=1) := by
  obtain ⟨a,p,hp,hfixed,hedge⟩ := projected_loop_exists C
  let u := trace_start C
  let v := trace_finish C
  let b := p u
  let c := p v
  let d := preSubpath p u (show b=p u from rfl)
  let s := midSubpath p u v (show b=p u from rfl) (show c=p v from rfl)
  let e := postSubpath p v (show c=p v from rfl)
  let t := d.symm.trans e.symm
  have hₛ : ((d.trans s).trans e).Homotopic (Path.refl a) :=
    (threeSubpath_homotopic p u v rfl rfl).trans hp
  have hₜ : ((d.trans t).trans e).Homotopic (Path.refl a) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp [t,← Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨H⟩ := path_mid_replace_of_trivial d s t e hₛ hₜ
  let f := capFaceChart capPole C.h C.h_low C.h_high
  let F : ContinuousMap (unitInterval×ArcParameter) ThreeBall :=
    ⟨fun q => f (H (q.1,arcClock q.2)).val,
      f.continuous.comp (continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (arcClock.continuous.comp continuous_snd))))⟩
  have hmid (r : unitInterval) : (s r).val=cutTubeCap C (boxZero C,r) := by
    apply Subtype.ext
    change (p (Set.Icc.convexComb u v r)).val.val=_
    rw [cutTube_core_eq]
    apply hfixed
    apply (trace_level C _).2
    have huu : u≤v := trace_uv C
    change u.val≤(1-r.val)*u.val+r.val*v.val ∧ (1-r.val)*u.val+r.val*v.val≤v.val
    constructor
    · nlinarith [mul_nonneg r.prop.1 (sub_nonneg.mpr (show u.val≤v.val from huu))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr r.prop.2) (sub_nonneg.mpr (show u.val≤v.val from huu))]
  have hpre (r : unitInterval) : ⟪capPole.val,(d r).val.val.val⟫_ℝ=C.h := by
    change ⟪capPole.val,(p (Set.Icc.convexComb 0 u r)).val.val.val⟫_ℝ=C.h
    refine hedge _ (trace_edge _ _ (Or.inl ?_))
    change (1-r.val)*(0:ℝ)+r.val*u.val≤u.val
    linarith [mul_le_mul_of_nonneg_right r.prop.2 u.prop.1]
  have hpost (r : unitInterval) : ⟪capPole.val,(e r).val.val.val⟫_ℝ=C.h := by
    change ⟪capPole.val,(p (Set.Icc.convexComb v 1 r)).val.val.val⟫_ℝ=C.h
    refine hedge _ (trace_edge _ _ (Or.inr ?_))
    change v.val≤(1-r.val)*v.val+r.val*(1:ℝ)
    linarith [mul_le_mul_of_nonneg_left v.prop.2 r.prop.1]
  have hlast (r : unitInterval) : ⟪capPole.val,(t r).val.val.val⟫_ℝ=C.h := by
    rw [show t=d.symm.trans e.symm from rfl,Path.trans_apply]
    split_ifs
    · exact hpre _
    · exact hpost _
  refine ⟨F,?_,?_,?_,?_⟩
  · intro r
    change f (H (0,arcClock r)).val=_
    rw [H.apply_zero]
    exact congrArg f (hmid _)
  · intro z r hr
    apply (capFaceChart_boundary _ _ _ _ _).2
    have ht : arcClock r∈({0,1}:Set unitInterval) := (arcClock_boundary _).2 hr
    change ⟪capPole.val,(H (z,arcClock r)).val.val.val⟫_ℝ=C.h
    have he : H (z,arcClock r)=s (arcClock r) := H.prop' z _ ht
    rw [he,hmid]
    exact (cutTubeCap_boundary C _ _).2 ((arcClock_boundary _).2 hr)
  · intro z r
    rintro ⟨q,hq,he⟩
    have he' : q=(H (z,arcClock r)).val := f.injective he
    exact (H (z,arcClock r)).prop (he' ▸ hq)
  · intro r
    apply (capFaceChart_boundary _ _ _ _ _).2
    rw [H.apply_one]
    exact hlast _

end ProperArc
end M397


open Set
namespace M397
section SmallTube

theorem exists_small_normal (C : CapSetup) :
    ∃ δ>0, δ≤C.ρ ∧ ∀ p : OpenCapBox C, dist p (boxZero C)<δ →
      ∀ t, cutTubeCap C (p,t)∉capLink C := by
  let V : Set (OpenCapBox C × unitInterval) := (cutTubeCap C) ⁻¹' (capLink C)ᶜ
  have hV : IsOpen V := (capLink_closed C).isOpen_compl.preimage (cutTubeCap C).continuous
  have hP : ({boxZero C}:Set (OpenCapBox C)) ×ˢ (Set.univ : Set unitInterval) ⊆ V := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    have he : p=boxZero C := hp
    exact he.symm ▸ cap_mid_safe C t
  obtain ⟨U,W,hU,hW,hp,hw,hUW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hV hP
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hU (boxZero C) (hp rfl)
  let δ := min ε C.ρ
  refine ⟨δ,lt_min hε C.ρ_pos,min_le_right _ _,?_⟩
  intro p hδ t
  exact hUW ⟨hsub (hδ.trans_le (min_le_left _ _)),hw (Set.mem_univ _)⟩

theorem arctan_open_embedding : Topology.IsOpenEmbedding Real.arctan := by
  let f := Real.tanOrderIso.toHomeomorph.symm
  exact (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding)

noncomputable def shrinkAxis (d m x : ℝ) : ℝ := m+d/Real.pi*Real.arctan x

theorem shrinkAxis_open_embedding (d m : ℝ) (hd : 0<d) :
    Topology.IsOpenEmbedding (shrinkAxis d m) := by
  let a : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero (d/Real.pi) (div_ne_zero hd.ne' Real.pi_ne_zero)
  let b : ℝ ≃ₜ ℝ := Homeomorph.addLeft m
  exact b.isOpenEmbedding.comp (a.isOpenEmbedding.comp arctan_open_embedding)

theorem shrinkAxis_dist (d m x : ℝ) (hd : 0<d) : dist (shrinkAxis d m x) m<d := by
  rw [Real.dist_eq,shrinkAxis,add_sub_cancel_left,abs_mul,abs_of_pos (div_pos hd Real.pi_pos)]
  have h := abs_lt.mpr (Real.arctan_mem_Ioo x)
  calc
    d/Real.pi*|Real.arctan x| < d/Real.pi*(Real.pi/2) :=
      mul_lt_mul_of_pos_left h (div_pos hd Real.pi_pos)
    _ = d/2 := by field_simp [Real.pi_ne_zero]
    _ < d := by linarith

noncomputable def realTwo : E 2 ≃L[ℝ] ℝ × ℝ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans Complex.equivRealProdCLM

noncomputable def smallNormal (C : CapSetup) (d : ℝ) (hd : 0<d) (hd' : d≤C.ρ) (x : E 2) : OpenCapBox C :=
  let a := shrinkAxis d 0 (realTwo x).1
  let b := shrinkAxis d (4/31) (realTwo x).2
  have ha : |a|<d := by simpa [Real.dist_eq] using shrinkAxis_dist d 0 (realTwo x).1 hd
  have hb : |b-(4/31:ℝ)|<d := by simpa [Real.dist_eq] using shrinkAxis_dist d (4/31) (realTwo x).2 hd
  ⟨⟨a,abs_lt.mp (ha.trans_le hd')⟩,
   ⟨b, by have hh := abs_lt.mp (hb.trans_le hd'); constructor <;> linarith [hh.1,hh.2]⟩⟩

theorem smallNormal_dist (C : CapSetup) (d : ℝ) (hd : 0<d) (hd' : d≤C.ρ) (x : E 2) :
    dist (smallNormal C d hd hd' x) (boxZero C)<d := by
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨shrinkAxis_dist _ 0 (realTwo x).1 hd,shrinkAxis_dist _ (4/31) (realTwo x).2 hd⟩

theorem smallNormal_zero (C : CapSetup) (d : ℝ) (hd : 0<d) (hd' : d≤C.ρ) :
    smallNormal C d hd hd' 0=boxZero C := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [smallNormal,shrinkAxis,boxZero]

theorem smallNormal_embed (C : CapSetup) (d : ℝ) (hd : 0<d) (hd' : d≤C.ρ) :
    Topology.IsOpenEmbedding (smallNormal C d hd hd') := by
  let g : OpenCapBox C → ℝ×ℝ := Prod.map Subtype.val Subtype.val
  have hg : Topology.IsOpenEmbedding g := isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  apply hg.of_comp
  exact ((shrinkAxis_open_embedding d 0 hd).prodMap (shrinkAxis_open_embedding d (4/31) hd)).comp
    realTwo.toHomeomorph.isOpenEmbedding


noncomputable def smallRaw (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) :
    (ArcParameter×E 2)→OpenCapBox C×unitInterval :=
  fun q => (smallNormal C δ hδ hδ' q.2,arcClock q.1)

theorem smallRaw_embed (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) :
    Topology.IsOpenEmbedding (smallRaw C δ hδ hδ') := by
  let N : E 2→OpenCapBox C := smallNormal C δ hδ hδ'
  let J : ArcParameter→unitInterval := arcClock
  let swap : (ArcParameter×E 2) ≃ₜ E 2×ArcParameter := Homeomorph.prodComm _ _
  have hN : Topology.IsOpenEmbedding N := smallNormal_embed C δ hδ hδ'
  have hJ : Topology.IsOpenEmbedding J := arcClock.isOpenEmbedding
  have H : Topology.IsOpenEmbedding (Prod.map N J) := hN.prodMap hJ
  change Topology.IsOpenEmbedding (Prod.map N J ∘ swap)
  exact H.comp swap.isOpenEmbedding

noncomputable def smallTubeCap (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) :
    ContinuousMap (ArcParameter×E 2) (RoundCap capPole C.h) :=
  (cutTubeCap C).comp ⟨smallRaw C δ hδ hδ',(smallRaw_embed C δ hδ hδ').continuous⟩

noncomputable def smallTubeBall (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) :
    ContinuousMap (ArcParameter×E 2) ThreeBall :=
  ⟨fun q => capFaceChart capPole C.h C.h_low C.h_high (smallTubeCap C δ hδ hδ' q),
    (capFaceChart capPole C.h C.h_low C.h_high).continuous.comp (smallTubeCap C δ hδ hδ').continuous⟩

theorem smallTubeBall_embed (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) :
    Topology.IsOpenEmbedding (smallTubeBall C δ hδ hδ') :=
  (capFaceChart capPole C.h C.h_low C.h_high).isOpenEmbedding.comp
    ((cutTubeCap_embed C).comp (smallRaw_embed C δ hδ hδ'))

theorem smallTubeBall_eval (C : CapSetup) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤C.ρ) (q : ArcParameter×E 2) :
    smallTubeBall C δ hδ hδ' q =
      capFaceChart capPole C.h C.h_low C.h_high (cutTubeCap C (smallNormal C δ hδ hδ' q.2,arcClock q.1)) := rfl

theorem safe_open_tube (C : CapSetup) :
    ∃ g : ContinuousMap (ArcParameter×E 2) ThreeBall,
      Topology.IsOpenEmbedding g ∧
      (∀ q : ArcParameter×E 2, ‖(g q).val‖=1 ↔ |q.1.val|=1) ∧
      (∀ q, g q∉actualLinkBall C) ∧
      (∀ t, g (t,0)=midTrefoil C t) := by
  obtain ⟨δ,hδ,hδ',hSafe⟩ := exists_small_normal C
  let g := smallTubeBall C δ hδ hδ'
  refine ⟨g,smallTubeBall_embed C δ hδ hδ',?_,?_,?_⟩
  · intro q
    rw [show g q = _ from smallTubeBall_eval C δ hδ hδ' q]
    exact (capFaceChart_boundary capPole C.h C.h_low C.h_high _).trans
      ((cutTubeCap_boundary C (smallNormal C δ hδ hδ' q.2) (arcClock q.1)).trans (arcClock_boundary q.1))
  · intro q hq
    rw [show g q=_ from smallTubeBall_eval C δ hδ hδ' q] at hq
    obtain ⟨p,hp,he⟩ := hq
    let f := capFaceChart capPole C.h C.h_low C.h_high
    have he' : f p=f (cutTubeCap C (smallNormal C δ hδ hδ' q.2,arcClock q.1)) := he
    have h2 := f.injective he'
    rw [h2] at hp
    exact hSafe (smallNormal C δ hδ hδ' q.2) (smallNormal_dist C δ hδ hδ' q.2) (arcClock q.1) hp
  · intro t
    rw [show g (t,0)=_ from smallTubeBall_eval C δ hδ hδ' (t,0),smallNormal_zero]
    rfl

end SmallTube
end M397


open Set
namespace M397
section Conclusion397
open scoped InnerProductSpace Topology

theorem trefTrace_complete {q : RoundComplexSphere} (hq : q∈roundTrefoil) :
    ∃ t, trefTrace t=q := by
  let Q := roundSphere.symm q
  have hD : 4*Q.val.1^3+27*Q.val.2^2=0 := hq
  have hW := Q.prop
  change ‖Q.val.1‖^3+‖Q.val.2‖^2=1 at hW
  have h₁ : Q.val.1≠0 := by
    intro hh
    rw [hh] at hD hW
    simp at hD
    have hh' : Q.val.2=0 := hD
    rw [hh'] at hW
    norm_num at hW
  have h₂ : Q.val.2≠0 := by
    intro hh
    rw [hh] at hD hW
    simp at hD
    have hh' : Q.val.1=0 := hD
    rw [hh'] at hW
    norm_num at hW
  let p : WeightedOpen := ⟨Q,h₁,h₂⟩
  let r := polarTubeHomeo p
  let z := torusSwitch.symm (r.1,r.2.1)
  have hz := torusSwitch.apply_symm_apply (r.1,r.2.1)
  have hq' : tubeAsRound z.1 z.2 r.2.2=q := by
    unfold tubeAsRound
    rw [show torusSwitch (z.1,z.2)=(r.1,r.2.1) from hz]
    have he : fromTubePolar (r.1,r.2.1,r.2.2)=p := polarTubeHomeo.symm_apply_apply p
    rw [he]
    exact roundSphere.apply_symm_apply q
  have h := (tubeAsRound_disc _ _ _).mp (hq'.symm ▸ hq)
  have hB : r.2.2=baseHeight := Subtype.ext h.2
  let θ := capPoleCircle.angleDiff z.1
  let t : unitInterval := ⟨θ/(2*Real.pi),
    ⟨div_nonneg (Circle.angleDiff_nonneg _ _) (by positivity),
      (div_le_one (by positivity)).2 (Circle.angleDiff_lt_two_pi _ _).le⟩⟩
  have hp : traceCircle t=z.1 := by
    change capPoleCircle*Circle.exp (2*Real.pi*(θ/(2*Real.pi)))=z.1
    rw [show 2*Real.pi*(θ/(2*Real.pi))=θ by field_simp [Real.pi_ne_zero],mul_comm]
    exact Circle.exp_angleDiff_mul
  exact ⟨t,by rw [trefTrace,hp,← h.1,← hB,hq']⟩

noncomputable def ballKnot (C : CapSetup) : Set ThreeBall := Set.range (midTrefoil C)

theorem ballKnot_iff (C : CapSetup) (q : ThreeBall) :
    q∈ballKnot C ↔
      coeffStdRound ((capFaceChart capPole C.h C.h_low C.h_high).symm q).val∈roundTrefoil := by
  let f := capFaceChart capPole C.h C.h_low C.h_high
  constructor
  · rintro ⟨t,rfl⟩
    change coeffStdRound (f.symm (f (cutTubeCap C (boxZero C,arcClock t)))).val∈roundTrefoil
    rw [f.symm_apply_apply,cutTube_core_eq]
    unfold traceP
    rw [coeffStdRound.apply_symm_apply]
    exact trefTrace_trefoil _
  · intro h
    obtain ⟨t,ht⟩ := trefTrace_complete h
    have hP : traceP t=(f.symm q).val := by
      unfold traceP
      rw [ht,coeffStdRound.symm_apply_apply]
    have hI := (trace_level C t).1 (hP.symm ▸ (f.symm q).prop)
    obtain ⟨r,hr⟩ : ∃ r : unitInterval, Set.Icc.convexComb (trace_start C) (trace_finish C) r=t := by
      let u := trace_start C
      let v := trace_finish C
      have huv : u.val<v.val := div_lt_div_of_pos_right
        (insertedEnd_bounds C (boxZero C)).2.1 (by positivity)
      let r : unitInterval := ⟨(t.val-u.val)/(v.val-u.val),⟨div_nonneg (sub_nonneg.mpr hI.1)
        (sub_pos.mpr huv).le,(div_le_one (sub_pos.mpr huv)).2 (by linarith [show t.val≤v.val from hI.2])⟩⟩
      refine ⟨r,Subtype.ext ?_⟩
      change (1-(t.val-u.val)/(v.val-u.val))*u.val+(t.val-u.val)/(v.val-u.val)*v.val=_
      field_simp [ne_of_gt (sub_pos.mpr huv)] <;> ring
    refine ⟨arcClock.symm r,?_⟩
    change f (cutTubeCap C (boxZero C,arcClock (arcClock.symm r)))=q
    rw [arcClock.apply_symm_apply,← f.apply_symm_apply q]
    congr 1
    apply Subtype.ext
    rw [cutTube_core_eq,hr,hP]

noncomputable def ballToRound (C : CapSetup) :
    ContinuousMap ((ballKnot C)ᶜ : Set ThreeBall) roundTrefoilCompl := by
  let f := capFaceChart capPole C.h C.h_low C.h_high
  exact ⟨fun q => ⟨coeffStdRound (f.symm q.val).val,
    fun h => q.prop ((ballKnot_iff C q.val).2 h)⟩,
    (coeffStdRound.continuous.comp (continuous_subtype_val.comp
      (f.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩

noncomputable def stripBall (C : CapSetup) :
    ContinuousMap CircleStrip ((ballKnot C)ᶜ : Set ThreeBall) := by
  let l := discToRoundCM.comp circleStripPoint
  let f := capFaceChart capPole C.h C.h_low C.h_high
  have hcap (x : CircleStrip) : ⟪capPole.val,(coeffStdRound.symm (l x).val).val⟫_ℝ≤C.h :=
    (C.link_below _ ⟨x,rfl⟩).le
  let g : ContinuousMap CircleStrip ThreeBall :=
    ⟨fun x => f ⟨coeffStdRound.symm (l x).val,hcap x⟩,
      f.continuous.comp
        ((coeffStdRound.symm.continuous.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _)⟩
  exact ⟨fun x => ⟨g x,fun h => (l x).prop (by
    have hh := (ballKnot_iff C (g x)).mp h
    change coeffStdRound (f.symm (f ⟨coeffStdRound.symm (l x).val,hcap x⟩)).val∈roundTrefoil at hh
    rwa [f.symm_apply_apply,coeffStdRound.apply_symm_apply] at hh)⟩,
    g.continuous.subtype_mk _⟩

theorem stripBall_nonnull (C : CapSetup) : ¬(stripBall C).Nullhomotopic := by
  intro H
  have hh := H.comp_right (ballToRound C)
  apply roundLink_nonnull
  have he : (ballToRound C).comp (stripBall C)=discToRoundCM.comp circleStripPoint := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    let f := capFaceChart capPole C.h C.h_low C.h_high
    change coeffStdRound (f.symm (f _)).val=_
    rw [f.symm_apply_apply,coeffStdRound.apply_symm_apply]
  exact he ▸ hh

theorem stripBall_mem (C : CapSetup) (x : CircleStrip) : (stripBall C x).val∈actualLinkBall C := by
  let l := discToRoundCM.comp circleStripPoint
  let u := (l x).val
  have hu : u∈roundLink := ⟨x,rfl⟩
  let q : RoundCap capPole C.h := ⟨coeffStdRound.symm u,(C.link_below u hu).le⟩
  refine ⟨q,?_,rfl⟩
  change coeffStdRound (coeffStdRound.symm u)∈roundLink
  rwa [coeffStdRound.apply_symm_apply]

noncomputable def spinKnot (C : CapSetup) : Set SpinBoundary := spun (ballKnot C)

theorem spinArc_range (C : CapSetup) :
    Set.range (spinArc (midTrefoil C) (fun t => (midTrefoil_boundary C t).2))=spinKnot C := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨spine x, Subtype.ext rfl⟩
  · rintro ⟨t,ht⟩
    have he : (midTrefoil C t).val=q.val.1 := congrArg Subtype.val ht
    have hq := mem_sphere_zero_iff_norm.mp q.prop
    change max ‖q.val.1‖ ‖q.val.2‖=1 at hq
    rw [← he] at hq
    let x : SpinDomain := ⟨(t.val,q.val.2),by
      rw [mem_sphere_zero_iff_norm,Prod.norm_def,Real.norm_eq_abs]
      have hv : ‖q.val.2‖≤1 := (le_max_right _ _).trans_eq hq
      apply le_antisymm (max_le (abs_le.mpr t.prop) hv)
      by_cases hz : ‖q.val.2‖=1
      · rw [hz]; exact le_max_right _ _
      · have h : ‖(midTrefoil C t).val‖=1 := by
          rcases max_cases ‖(midTrefoil C t).val‖ ‖q.val.2‖ with H|H
          · exact H.1.symm.trans hq
          · exact (hz (H.1.symm.trans hq)).elim
        rw [(midTrefoil_boundary C t).1 h]; exact le_max_left _ _⟩
    exact ⟨x,Subtype.ext (Prod.ext he rfl)⟩

theorem spinKnot_compact (C : CapSetup) : IsCompact (spinKnot C) := by
  rw [← spinArc_range C]
  exact isCompact_range (spinArc _ _).continuous

theorem angular_link_closed (C : CapSetup) : IsClosed (angularLink C) := by
  have he : angularLink C = {p : SpinBoundary | (ambientSpin C p).val.1=0} := by
    ext p; exact (ambientSpin_zero_iff C p).symm
  rw [he]
  exact isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp (ambientSpin C).continuous))
    continuous_const

theorem angular_link_sub_spun (C : CapSetup) : angularLink C ⊆ spun (actualLinkBall C) := by
  rintro _ ⟨v,hv,rfl⟩
  change spinProj (spinSection sectionDir sectionDir_norm v) ∈ actualLinkBall C
  exact (congrArg (fun f : ContinuousMap ThreeBall ThreeBall => f v)
    (spin_section sectionDir sectionDir_norm)).symm ▸ hv

noncomputable def stripSpin (C : CapSetup) :
    ContinuousMap CircleStrip ((spinKnot C)ᶜ : Set SpinBoundary) :=
  (spinSectionCompl (ballKnot C) sectionDir sectionDir_norm).comp (stripBall C)

theorem stripSpin_mem (C : CapSetup) (x : CircleStrip) : (stripSpin C x).val∈angularLink C :=
  ⟨_,stripBall_mem C x,rfl⟩

theorem stripSpin_nonnull (C : CapSetup) : ¬(stripSpin C).Nullhomotopic :=
  spin_preserves_nonnull _ _ _ _ (stripBall_nonnull C)

noncomputable def spinDomainChart : S 2 ≃ₜ SpinDomain :=
  sphereTransport ((EuclideanSpace.finAddEquivProd (𝕜:=ℝ) (n:=1) (m:=2)).trans
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (E 2))))

theorem spinKnot_has_null_tube (C : CapSetup) :
    ∃ g : ContinuousMap X ((angularLink C)ᶜ : Set SpinBoundary),
      Topology.IsOpenEmbedding (fun x => (g x).val) ∧ g.Nullhomotopic ∧
        (∀ k∈spinKnot C,∃ x,(g x).val=k) := by
  obtain ⟨F,hF₀,hend,havoid,hlast⟩ := cap_middle_homotopy C
  obtain ⟨core,hcore,hcore'⟩ :=
    spin_null_of_boundary_homotopy (actualLinkBall C) (actualLinkBall_int C) F hend havoid hlast
  let rel : ContinuousMap ((spun (actualLinkBall C))ᶜ : Set SpinBoundary)
      ((angularLink C)ᶜ : Set SpinBoundary) :=
    ⟨fun q => ⟨q.val,fun hh => q.prop (angular_link_sub_spun C hh)⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨g,hGe,hGb,hGs,hG₀⟩ := safe_open_tube C
  have hs (q : SpinDomain×E 2) : tubeSpin g hGb q∉angularLink C := by
    intro hh
    have hP := angular_link_sub_spun C hh
    change spinProj (tubeSpin g hGb q)∈actualLinkBall C at hP
    exact hGs _ hP
  have hc (x : SpinDomain) : ((rel.comp core) x).val=tubeSpin g hGb (x,0) := by
    apply Subtype.ext
    change (core x).val.val=(tubeSpin g hGb (x,0)).val
    rw [hcore',hF₀,tubeSpin_val,hG₀]
  obtain ⟨j,hj,hjn⟩ := tubeSpin_null_of_core _ g hGb hs (rel.comp core) hc (hcore.comp_right rel)
  let d := spinDomainChart.prodCongr (Homeomorph.refl (E 2))
  let D : ContinuousMap X (SpinDomain × E 2) := ⟨d,d.continuous⟩
  refine ⟨j.comp D,?_,hjn.comp_left D,?_⟩
  · have H := (tubeSpin_open_embedding g hGb hGe).comp d.isOpenEmbedding
    exact (show (fun x => (j (D x)).val) = tubeSpin g hGb ∘ d from funext fun x => hj (d x)).symm ▸ H
  · intro k hk
    rw [← spinArc_range C] at hk
    obtain ⟨x,hx⟩ := hk
    refine ⟨d.symm (x,0),?_⟩
    change (j (d (d.symm (x,0)))).val=k
    rw [d.apply_symm_apply,hj]
    apply (show tubeSpin g hGb (x,0)=spinArc (midTrefoil C)
      (fun t => (midTrefoil_boundary C t).2) x from ?_).trans hx
    apply Subtype.ext
    rw [tubeSpin_val,hG₀]
    rfl

end Conclusion397
end M397

namespace M397
open Set
section FinalDisproof
theorem disproof_from_ambient {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [Nonempty X] (B : S 4 ≃ₜ Y) (K₀ L₀ : Set Y)
    (hK₀ : IsCompact K₀) (hL₀ : IsClosed L₀)
    (link₀ : ContinuousMap A (K₀ᶜ : Set Y))
    (hin₀ : ∀ x, (link₀ x).val∈L₀) (hne₀ : ¬link₀.Nullhomotopic)
    (T₀ : (L₀ᶜ : Set Y) ≃ₜ X)
    (f : ContinuousMap X (L₀ᶜ : Set Y))
    (hf : Topology.IsOpenEmbedding (fun x => (f x).val)) (hfn : f.Nullhomotopic)
    (hfc : ∀ q∈K₀,∃ x,(f x).val=q) :
    ¬ (∀ g : ContinuousMap X X, Topology.IsOpenEmbedding g →
        (∃ p : X, g.Homotopic (ContinuousMap.const X p)) →
        ∃ U : Set X, IsOpen U ∧ Set.range g ⊆ U ∧ Nonempty (U ≃ₜ E 4)) := by
  let K := B ⁻¹' K₀
  let L := B ⁻¹' L₀
  let eK : (Kᶜ : Set (S 4)) ≃ₜ (K₀ᶜ : Set Y) := B.subtype (fun _ => Iff.rfl)
  let eL : (Lᶜ : Set (S 4)) ≃ₜ (L₀ᶜ : Set Y) := B.subtype (fun _ => Iff.rfl)
  let iK : C((K₀ᶜ : Set Y),(Kᶜ : Set (S 4))) := ⟨eK.symm,eK.symm.continuous⟩
  let jK : C((Kᶜ : Set (S 4)),(K₀ᶜ : Set Y)) := ⟨eK,eK.continuous⟩
  let link := iK.comp link₀
  have hK : IsCompact K := by
    have h : K=B.symm '' K₀ := by
      ext k
      constructor
      · intro hk
        exact ⟨B k,hk,B.symm_apply_apply k⟩
      · rintro ⟨x,hx,rfl⟩
        change B (B.symm x)∈K₀
        rwa [B.apply_symm_apply]
    rw [h]
    exact hK₀.image B.symm.continuous
  have hL : IsClosed L := hL₀.preimage B.continuous
  have hin (x : A) : (link x).val∈L := by
    change B (eK.symm (link₀ x)).val∈L₀
    have hh := congrArg Subtype.val (eK.apply_symm_apply (link₀ x))
    change B (eK.symm (link₀ x)).val=(link₀ x).val at hh
    rw [hh]
    exact hin₀ x
  have hne : ¬link.Nullhomotopic := by
    intro h
    apply hne₀
    have hh := h.comp_right jK
    have he : jK.comp link=link₀ := by
      apply ContinuousMap.ext
      intro x
      exact eK.apply_symm_apply _
    exact he ▸ hh
  let T := eL.trans T₀
  let J : C((L₀ᶜ : Set Y),X) := ⟨T₀,T₀.continuous⟩
  let g := J.comp f
  have hg : Topology.IsOpenEmbedding g := by
    have h : Topology.IsOpenEmbedding f := by
      let v : (L₀ᶜ : Set Y)→Y := Subtype.val
      have hv : Topology.IsOpenEmbedding v := hL₀.isOpen_compl.isOpenEmbedding_subtypeVal
      exact hv.of_comp f hf
    exact T₀.isOpenEmbedding.comp h
  apply disproof_of_link K L hK hL link hin hne T g hg (hfn.comp_right J)
  intro k hk
  obtain ⟨x,hx⟩ := hfc (B k) hk
  have hkn : k∉L := by
    intro h
    change B k∈L₀ at h
    exact (f x).prop (hx.symm ▸ h)
  exact ⟨hkn,x,(congrArg J (show f x=eL ⟨k,hkn⟩ from Subtype.ext hx))⟩

theorem spun_trefoil_not_engulfed :
    ¬ (∀ g : ContinuousMap X X, Topology.IsOpenEmbedding g →
        (∃ p : X, g.Homotopic (ContinuousMap.const X p)) →
        ∃ U : Set X, IsOpen U ∧ Set.range g ⊆ U ∧ Nonempty (U ≃ₜ E 4)) := by
  letI : Nonempty X := ⟨(⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_single]
    norm_num⟩,0)⟩
  let C := capSetup
  obtain ⟨f,hf,hfn,hfc⟩ := spinKnot_has_null_tube C
  exact disproof_from_ambient spinBoundarySphere (spinKnot C) (angularLink C)
    (spinKnot_compact C) (angular_link_closed C) (stripSpin C) (stripSpin_mem C)
    (stripSpin_nonnull C) (angularLinkComplement C) f hf hfn hfc

end FinalDisproof
end M397

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397410.main) :=
  M397.spun_trefoil_not_engulfed
