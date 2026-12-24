import OMAStatements.S_mo_412578
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Disproof of mo-412578: A foliation with prescribed graph of foliation

No smooth one-dimensional foliation `F` of a Hausdorff smooth surface `M` has Winkelnkemper
graph (holonomy groupoid) `G = HolonomyGroupoid F` smoothly diffeomorphic to `S³` with two
north poles, `S³` with two equators, or `ℝ³` with two origins:

1. Define the non-Hausdorff locus `nhSet X = {x : X | ∃ y ≠ x, ∀ U V open, x ∈ U → y ∈ V →
   (U ∩ V).Nonempty}`, a homeomorphism invariant. For the doubling of a Hausdorff manifold `X`
   along a subset `K` with empty interior, `nhSet` is the union of the two sheet copies of `K`.
   For `G = HolonomyGroupoid F`, continuity of source and target plus transverse holonomy germ
   uniqueness imply that whenever `[α] ∈ nhSet G`, an entire tangential Winkelnkemper slice
   `(-1, 1)²` lies in `nhSet G`. Hence `nhSet G` is infinite whenever nonempty, ruling out `S³`
   with two north poles and `ℝ³` with two origins (`|nhSet| = 2`).
2. For `S³` with two equators, pulling back one sheet copy of the equator gives a clopen subset
   `C₀ ⊆ nhSet G` homeomorphic to `S²`. Connectedness of `(-1, 1)²` keeps every tangential
   Winkelnkemper slice through `c ∈ C₀` inside `C₀`, and the two-dimensional inverse function
   theorem makes each slice an open embedding into `C₀`. Endowing the leaf `L` through the
   source of a basepoint of `C₀` with its leaf one-manifold topology (connected, Hausdorff, and
   locally homeomorphic to `(-1, 1)`), the endpoint map `C₀ → L × L` is a local homeomorphism.
   Since `C₀` is compact Hausdorff and `L × L` is connected Hausdorff, this is a finite-sheeted
   covering map, forcing `L` to be compact (hence universally covered by `ℝ` with positive
   period `P`) and yielding a non-nullhomotopic loop on `S²`, a contradiction.
-/

namespace Mo412578

open scoped ContDiff Manifold Topology
open OMA.S_mo_412578

/-! ### Section 1: Locally constant helper, holonomy tubes, and Winkelnkemper equivalence -/

private lemma EqvGen_to_rel {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Relation.EqvGen r a b) : r a b := by
  induction h with
  | rel _ _ h => exact h
  | refl x => exact hr.refl x
  | symm _ _ _ ih => exact hr.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact hr.trans ih1 ih2

private lemma eq_of_locally_const_Icc {β : Type*} {a b : ℝ} (hab : a ≤ b) {f : ℝ → β}
    (hloc : ∀ s ∈ Set.Icc a b, ∀ᶠ u in 𝓝[Set.Icc a b] s, f u = f s) :
    ∀ s ∈ Set.Icc a b, f s = f a := by
  let S : Set (Set.Icc a b) := {x | f x.1 = f a}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x (hx : f x.1 = f a)
    rcases mem_nhdsWithin.mp (hloc x.1 x.2) with ⟨U, hUo, hxU, hsub⟩
    filter_upwards [(hUo.preimage continuous_subtype_val).mem_nhds hxU] with y hy
    exact (hsub ⟨hy, y.2⟩).trans hx
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x (hx : f x.1 ≠ f a)
    rcases mem_nhdsWithin.mp (hloc x.1 x.2) with ⟨U, hUo, hxU, hsub⟩
    filter_upwards [(hUo.preimage continuous_subtype_val).mem_nhds hxU] with y hy hya
    exact hx ((hsub ⟨hy, y.2⟩).symm.trans hya)
  have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  intro s hs
  have hcl : IsClopen S := ⟨hclosed, hopen⟩
  have huniv : S = Set.univ := hcl.eq_univ ⟨⟨a, le_rfl, hab⟩, rfl⟩
  have : (⟨s, hs⟩ : Set.Icc a b) ∈ S := huniv ▸ Set.mem_univ _
  exact this

@[local simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[local simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma vec2_eta (v : Euc2) : vec2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

private lemma contDiff_vec2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => vec2 p.1 p.2) := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] Euc2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hc : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => (Fin.cons p.1 (Fin.cons p.2 finZeroElim) : Fin 2 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp [contDiff_fst, contDiff_snd]
  exact L.contDiff.comp hc

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) :=
  contDiff_vec2.continuous

private noncomputable def mkEuc3 (a b c : ℝ) : Euc3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[local simp] private lemma mkEuc3_zero (a b c : ℝ) : mkEuc3 a b c 0 = a := rfl
@[local simp] private lemma mkEuc3_one (a b c : ℝ) : mkEuc3 a b c 1 = b := rfl
@[local simp] private lemma mkEuc3_two (a b c : ℝ) : mkEuc3 a b c 2 = c := rfl

private lemma contDiff_mkEuc3 :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => mkEuc3 p.1 p.2.1 p.2.2) := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] Euc3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]; intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  exact L.contDiff.comp hc

private noncomputable def mkEuc4 (a b c d : ℝ) : Euc4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a, b, c, d]

@[local simp] private lemma mkEuc4_apply_0 (a b c d : ℝ) : mkEuc4 a b c d 0 = a := rfl
@[local simp] private lemma mkEuc4_apply_1 (a b c d : ℝ) : mkEuc4 a b c d 1 = b := rfl
@[local simp] private lemma mkEuc4_apply_2 (a b c d : ℝ) : mkEuc4 a b c d 2 = c := rfl
@[local simp] private lemma mkEuc4_apply_3 (a b c d : ℝ) : mkEuc4 a b c d 3 = d := rfl

private lemma contDiff_euc_apply {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => v i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma cont_vec2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => vec2 (f x) (g x)) :=
  continuous_vec2.comp (hf.prodMk hg)

private lemma cont_mk3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => mkEuc3 (f x) (g x) (h x)) :=
  contDiff_mkEuc3.continuous.comp (hf.prodMk (hg.prodMk hh))

private lemma isOpen_openSquare : IsOpen openSquare :=
  (isOpen_Ioo.preimage (contDiff_euc_apply 0).continuous).inter
    (isOpen_Ioo.preimage (contDiff_euc_apply 1).continuous)

private lemma isPreconnected_openSquare : IsPreconnected openSquare := by
  have hconv : Convex ℝ openSquare := by
    rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
    have h0 : (a • u + b • v) 0 = a * u 0 + b * v 0 := by simp
    have h1 : (a • u + b • v) 1 = a * u 1 + b * v 1 := by simp
    exact ⟨h0 ▸ (convex_Ioo (-1) 1) hu0 hv0 ha hb hab,
           h1 ▸ (convex_Ioo (-1) 1) hu1 hv1 ha hb hab⟩
  exact hconv.isPreconnected

private lemma vec2_mem_target {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    {F : SmoothOneFoliation M} {φ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts)
    {a t : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    vec2 a t ∈ φ.target := by
  rw [F.target_eq φ hφ]; exact ⟨ha, ht⟩

private lemma map_mem_openSquare {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    {F : SmoothOneFoliation M} {φ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts)
    {x : M} (hx : x ∈ φ.source) :
    (φ x) 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ (φ x) 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hm : φ x ∈ φ.target := φ.map_source hx
  rwa [F.target_eq φ hφ] at hm

private lemma Ioo_convex {a b u : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - u) * a + u * b ∈ Set.Ioo (-1 : ℝ) 1 :=
  (convex_Ioo (-1) 1) ha hb (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private lemma plaque_seg_const {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {φ ψ : OpenPartialHomeomorph M Euc2}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {a₁ a₂ t : ℝ}
    (ha₁ : a₁ ∈ Set.Ioo (-1 : ℝ) 1) (ha₂ : a₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hsrc : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ.symm (vec2 ((1 - u) * a₁ + u * a₂) t) ∈ ψ.source) :
    (ψ (φ.symm (vec2 a₁ t))) 1 = (ψ (φ.symm (vec2 a₂ t))) 1 := by
  let f : ℝ → ℝ := fun u => (ψ (φ.symm (vec2 ((1 - u) * a₁ + u * a₂) t))) 1
  have hloc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝[Set.Icc 0 1] u, f w = f u := by
    intro u hu
    let vu := vec2 ((1 - u) * a₁ + u * a₂) t
    have hvu : vu ∈ φ.target := vec2_mem_target hφ (Ioo_convex ha₁ ha₂ hu) ht
    have hpc := F.plaque_compat φ hφ ψ hψ vu hvu (hsrc u hu)
    have hcont : Continuous (fun w : ℝ => vec2 ((1 - w) * a₁ + w * a₂) t) :=
      (cont_vec2 (by fun_prop) (by fun_prop))
    filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hpc)] with w hw
    exact hw rfl
  have h1 := eq_of_locally_const_Icc (zero_le_one : (0 : ℝ) ≤ 1) hloc 1 ⟨zero_le_one, le_rfl⟩
  simpa [f] using h1.symm

private lemma plaque_seg_isLeafCurve {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {φ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts)
    {a₁ a₂ t : ℝ} (ha₁ : a₁ ∈ Set.Ioo (-1 : ℝ) 1) (ha₂ : a₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    IsLeafCurve F (fun s => φ.symm (vec2 ((1 - s) * a₁ + s * a₂) t)) := by
  let v : ℝ → Euc2 := fun s => vec2 ((1 - s) * a₁ + s * a₂) t
  have hv_cont : Continuous v := (cont_vec2 (by fun_prop) (by fun_prop))
  have hv_tgt : ∀ s ∈ Set.Icc (0 : ℝ) 1, v s ∈ φ.target :=
    fun s hs => vec2_mem_target hφ (Ioo_convex ha₁ ha₂ hs) ht
  have hα_cont : ContinuousOn (fun s => φ.symm (v s)) (Set.Icc 0 1) :=
    φ.continuousOn_invFun.comp hv_cont.continuousOn hv_tgt
  refine ⟨hα_cont, fun s hs ψ hψ hsrc => ?_⟩
  have hpc := F.plaque_compat φ hφ ψ hψ (v s) (hv_tgt s hs) hsrc
  have hsrc_ev : ∀ᶠ u in 𝓝[Set.Icc 0 1] s, φ.symm (v u) ∈ ψ.source :=
    (hα_cont s hs).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds hsrc)
  filter_upwards [hsrc_ev, nhdsWithin_le_nhds (hv_cont.continuousAt.preimage_mem_nhds hpc)]
    with u hu1 hu2
  exact ⟨hu1, hu2 rfl⟩

/-- Gluing two leafwise curves at a split point `c ∈ (0, 1)`. -/
private lemma isLeafCurve_reparam {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    {F : SmoothOneFoliation M} {α : ℝ → M} (hα : IsLeafCurve F α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hmap : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1)) :
    IsLeafCurve F (fun s => α (g s)) := by
  refine ⟨hα.1.comp hg hmap, fun s hs φ hφ hsrc => ?_⟩
  exact (hg s hs).tendsto_nhdsWithin hmap (hα.2 (g s) (hmap hs) φ hφ hsrc)

private lemma isLeafCurve_glue {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    {F : SmoothOneFoliation M} {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {α β : ℝ → M} (hα : IsLeafCurve F α) (hβ : IsLeafCurve F β) (hjoin : α 1 = β 0) :
    IsLeafCurve F (fun s => if s ≤ c then α (s / c) else β ((s - c) / (1 - c))) := by
  have hc0 : 0 < c := hc.1
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  let γ : ℝ → M := fun s => if s ≤ c then α (s / c) else β ((s - c) / (1 - c))
  have hmapL : ∀ s ∈ Set.Icc (0 : ℝ) c, s / c ∈ Set.Icc (0 : ℝ) 1 :=
    fun s hs => ⟨div_nonneg hs.1 hc0.le, (div_le_one hc0).mpr hs.2⟩
  have hmapR : ∀ s ∈ Set.Icc c 1, (s - c) / (1 - c) ∈ Set.Icc (0 : ℝ) 1 :=
    fun s hs => ⟨div_nonneg (sub_nonneg.mpr hs.1) h1c.le, (div_le_one h1c).mpr (by linarith [hs.2])⟩
  have hγL : ∀ s ≤ c, γ s = α (s / c) := fun s hs => if_pos hs
  have hγR : ∀ s ≥ c, γ s = β ((s - c) / (1 - c)) := fun s hs => by
    by_cases heq : s = c
    · subst heq; simp [γ, div_self hc0.ne', hjoin]
    · exact if_neg (not_le_of_gt (lt_of_le_of_ne hs (Ne.symm heq)))
  have hcL : ContinuousOn γ (Set.Icc 0 c) :=
    (hα.1.comp (by fun_prop) hmapL).congr fun s hs => hγL s hs.2
  have hcR : ContinuousOn γ (Set.Icc c 1) :=
    (hβ.1.comp (by fun_prop) hmapR).congr fun s hs => hγR s hs.1
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    intro s hs
    rcases lt_trichotomy s c with hlt | hsc | hgt
    · exact (hcL s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hlt))
          fun u hu => ⟨hu.1.1, hu.2.le⟩)
    · subst s
      intro U hU
      have h1 := hcL c ⟨hc0.le, le_rfl⟩ hU
      have h2 := hcR c ⟨le_rfl, hc.2.le⟩ hU
      rcases mem_nhdsWithin.mp h1 with ⟨V₁, hV₁, hcV₁, hs₁⟩
      rcases mem_nhdsWithin.mp h2 with ⟨V₂, hV₂, hcV₂, hs₂⟩
      refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hcV₁, hcV₂⟩, fun u hu => ?_⟩
      rcases le_or_gt u c with hle | hgt
      · exact hs₁ ⟨hu.1.1, hu.2.1, hle⟩
      · exact hs₂ ⟨hu.1.2, hgt.le, hu.2.2⟩
    · exact (hcR s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hgt))
          fun u hu => ⟨hu.2.le, hu.1.2⟩)
  refine ⟨hcont, fun s hs φ hφ hsrc => ?_⟩
  have hL_ev : ∀ r ∈ Set.Icc (0 : ℝ) c, γ r ∈ φ.source →
      ∀ᶠ u in 𝓝[Set.Icc 0 c] r, γ u ∈ φ.source ∧ (φ (γ u)) 1 = (φ (γ r)) 1 := by
    intro r hr hgr
    have htd : ContinuousWithinAt (fun u : ℝ => u / c) (Set.Icc 0 c) r := by fun_prop
    have hev := htd.tendsto_nhdsWithin hmapL (hα.2 (r / c) (hmapL r hr) φ hφ (hγL r hr.2 ▸ hgr))
    filter_upwards [self_mem_nhdsWithin, hev] with u hu h
    exact ⟨(hγL u hu.2).symm ▸ h.1, by rw [hγL u hu.2, hγL r hr.2]; exact h.2⟩
  have hR_ev : ∀ r ∈ Set.Icc c 1, γ r ∈ φ.source →
      ∀ᶠ u in 𝓝[Set.Icc c 1] r, γ u ∈ φ.source ∧ (φ (γ u)) 1 = (φ (γ r)) 1 := by
    intro r hr hgr
    have htd : ContinuousWithinAt (fun u : ℝ => (u - c) / (1 - c)) (Set.Icc c 1) r := by fun_prop
    have hev := htd.tendsto_nhdsWithin hmapR
      (hβ.2 ((r - c) / (1 - c)) (hmapR r hr) φ hφ (hγR r hr.1 ▸ hgr))
    filter_upwards [self_mem_nhdsWithin, hev] with u hu h
    exact ⟨(hγR u hu.1).symm ▸ h.1, by rw [hγR u hu.1, hγR r hr.1]; exact h.2⟩
  rcases lt_trichotomy s c with hlt | hsc | hgt
  · rcases mem_nhdsWithin.mp (hL_ev s ⟨hs.1, hlt.le⟩ hsrc) with ⟨V, hV, hsV, hsub⟩
    exact mem_nhdsWithin.mpr ⟨V ∩ Set.Iio c, hV.inter isOpen_Iio, ⟨hsV, hlt⟩,
      fun u hu => hsub ⟨hu.1.1, hu.2.1, hu.1.2.le⟩⟩
  · subst s
    rcases mem_nhdsWithin.mp (hL_ev c ⟨hc0.le, le_rfl⟩ hsrc) with ⟨V₁, hV₁, hcV₁, hs₁⟩
    rcases mem_nhdsWithin.mp (hR_ev c ⟨le_rfl, hc.2.le⟩ hsrc) with ⟨V₂, hV₂, hcV₂, hs₂⟩
    refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hcV₁, hcV₂⟩, fun u hu => ?_⟩
    rcases le_or_gt u c with hle | hgt
    · exact hs₁ ⟨hu.1.1, hu.2.1, hle⟩
    · exact hs₂ ⟨hu.1.2, hgt.le, hu.2.2⟩
  · rcases mem_nhdsWithin.mp (hR_ev s ⟨hgt.le, hs.2⟩ hsrc) with ⟨V, hV, hsV, hsub⟩
    exact mem_nhdsWithin.mpr ⟨V ∩ Set.Ioi c, hV.inter isOpen_Ioi, ⟨hsV, hgt⟩,
      fun u hu => hsub ⟨hu.1.1, hu.1.2.le, hu.2.2⟩⟩

/-- Every leafwise curve splits into `N ≥ 1` equal subintervals each lying in a single plaque. -/
private lemma leafCurve_subdiv {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : LeafCurve F) :
    ∃ (N : ℕ) (_ : 0 < N) (χ : ℕ → OpenPartialHomeomorph M Euc2),
      (∀ k < N, χ k ∈ F.charts) ∧
      ∀ k < N, ∀ s ∈ Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N),
        α.1 s ∈ (χ k).source ∧ (χ k (α.1 s)) 1 = (χ k (α.1 ((k : ℝ) / N))) 1 := by
  have hball : ∀ s : Set.Icc (0 : ℝ) 1, ∃ (φ : OpenPartialHomeomorph M Euc2) (r : ℝ),
      φ ∈ F.charts ∧ 0 < r ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, dist u s.1 < r →
        α.1 u ∈ φ.source ∧ (φ (α.1 u)) 1 = (φ (α.1 s.1)) 1 := by
    intro s
    rcases F.covers (α.1 s.1) with ⟨φ, hφ, hsrc⟩
    rcases Metric.mem_nhdsWithin_iff.mp (α.2.2 s.1 s.2 φ hφ hsrc) with ⟨r, hr, hsub⟩
    exact ⟨φ, r, hφ, hr, fun u hu hd => hsub ⟨hd, hu⟩⟩
  choose φs rs hφs hrs hrspec using hball
  rcases isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc (0 : ℝ) 1 => Metric.ball s.1 (rs s / 2))
    (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (half_pos (hrs ⟨u, hu⟩))⟩)
    with ⟨pts, hpts⟩
  have hne : pts.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hpts (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)) with
      ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  let δ : ℝ := pts.inf' hne fun s => rs s / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun s _ => half_pos (hrs s)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_trans (div_pos one_pos hδ) hN)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNR, mul_comm, ← div_lt_iff₀ hδ]; exact hN
  have hstep : ∀ k : ℕ, ∃ φ ∈ F.charts, k < N →
      ∀ s ∈ Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N),
        α.1 s ∈ φ.source ∧ (φ (α.1 s)) 1 = (φ (α.1 ((k : ℝ) / N))) 1 := by
    intro k
    by_cases hk : k < N
    · have hk0 : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hNR.le, (div_le_one hNR).mpr (Nat.cast_le.mpr hk.le)⟩
      rcases Set.mem_iUnion₂.mp (hpts hk0) with ⟨s₀, hs₀, hdist0⟩
      have hδ_le : δ ≤ rs s₀ / 2 := Finset.inf'_le _ hs₀
      have h0_eq := (hrspec s₀ _ hk0 (lt_trans hdist0 (half_lt_self (hrs s₀)))).2
      refine ⟨φs s₀, hφs s₀, fun _ s hs => ?_⟩
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans hk0.1 hs.1, le_trans hs.2 ((div_le_one hNR).mpr (Nat.cast_le.mpr hk))⟩
      have hds : dist s s₀.1 < rs s₀ := by
        have hd1 : dist s ((k : ℝ) / N) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
          exact lt_of_le_of_lt (by linarith [hs.2]) hinv
        have hd0 : dist ((k : ℝ) / N) s₀.1 < rs s₀ / 2 := hdist0
        linarith [dist_triangle s ((k : ℝ) / N) s₀.1]
      have hsp := hrspec s₀ s hsIcc hds
      exact ⟨hsp.1, hsp.2.trans h0_eq.symm⟩
    · rcases F.covers (α.1 0) with ⟨φ, hφ, _⟩
      exact ⟨φ, hφ, fun h => (hk h).elim⟩
  choose χ hχ hχ_spec using hstep
  exact ⟨N, hN_pos, χ, fun k _ => hχ k, fun k hk => hχ_spec k hk⟩

/-- First-plaque holonomy tube when `α '' [0, c₂]` lies in a single plaque of `π₂`. -/
private lemma holonomyTube_first_plaque {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : LeafCurve F)
    {φ π₂ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts) (hπ₂ : π₂ ∈ F.charts)
    (h0 : α.1 0 ∈ φ.source) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hc₂_le : c₂ ≤ 1)
    (hpl : ∀ s ∈ Set.Icc (0 : ℝ) c₂, α.1 s ∈ π₂.source ∧ (π₂ (α.1 s)) 1 = (π₂ (α.1 0)) 1) :
    ∃ (ε : ℝ) (H : ℝ → ℝ → M) (h : ℝ → ℝ),
      IsHolonomyTube F (fun s => α.1 (c₂ * s)) φ π₂ ε H h := by
  set a₀ := (φ (α.1 0)) 0
  set t₀ := (φ (α.1 0)) 1
  have h0sq := map_mem_openSquare hφ h0
  let aCurve : ℝ → ℝ := fun r => (π₂ (α.1 r)) 0
  have ha_cont : ContinuousOn aCurve (Set.Icc 0 c₂) :=
    (contDiff_euc_apply 0).continuous.comp_continuousOn
      (π₂.continuousOn.comp (α.2.1.mono fun r hr => ⟨hr.1, hr.2.trans hc₂_le⟩)
        fun r hr => (hpl r hr).1)
  have ha_in : ∀ r ∈ Set.Icc (0 : ℝ) c₂, aCurve r ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun r hr => (map_mem_openSquare hπ₂ (hpl r hr).1).1
  have hmin_c : ContinuousOn (fun r => min (aCurve r + 1) (1 - aCurve r)) (Set.Icc 0 c₂) :=
    ContinuousOn.inf (ha_cont.add continuousOn_const) (continuousOn_const.sub ha_cont)
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hc₂⟩ hmin_c
  let η : ℝ := min (aCurve r₀ + 1) (1 - aCurve r₀)
  have hη : 0 < η := lt_min (by linarith [(ha_in r₀ hr₀).1]) (by linarith [(ha_in r₀ hr₀).2])
  have ha_bd : ∀ r ∈ Set.Icc (0 : ℝ) c₂, -1 + η ≤ aCurve r ∧ aCurve r ≤ 1 - η := fun r hr => by
    have hm : η ≤ min (aCurve r + 1) (1 - aCurve r) := hr₀_min hr
    exact ⟨by linarith [le_min_iff.mp hm], by linarith [le_min_iff.mp hm]⟩
  have hpre0 : Set.Ioo (-1 : ℝ) 1 ∩ (fun t => φ.symm (vec2 a₀ t)) ⁻¹' π₂.source ∈ 𝓝 t₀ :=
    ((φ.continuousOn_invFun.comp (cont_vec2 continuous_const continuous_id).continuousOn
      fun t ht => vec2_mem_target hφ h0sq.1 ht).isOpen_inter_preimage
      isOpen_Ioo π₂.open_source).mem_nhds
      ⟨h0sq.2, by
        change φ.symm (vec2 a₀ t₀) ∈ π₂.source
        rw [vec2_eta, φ.left_inv h0]; exact (hpl 0 ⟨le_rfl, hc₂⟩).1⟩
  rcases Metric.mem_nhds_iff.mp hpre0 with ⟨d₁, hd₁, hbd₁⟩
  have hd₁_in : ∀ t ∈ Set.Ioo (t₀ - d₁) (t₀ + d₁),
      t ∈ Set.Ioo (-1 : ℝ) 1 ∧ φ.symm (vec2 a₀ t) ∈ π₂.source :=
    fun t ht => hbd₁ (by rwa [Real.ball_eq_Ioo])
  let h0' : ℝ → ℝ := fun t => (π₂ (φ.symm (vec2 a₀ t))) 1
  let c0' : ℝ → ℝ := fun t => (π₂ (φ.symm (vec2 a₀ t))) 0 - aCurve 0
  have hc0'_0 : c0' t₀ = 0 := by
    dsimp only [c0', aCurve, a₀, t₀]; rw [vec2_eta, φ.left_inv h0, sub_self]
  have hc0'_ca : ContinuousAt c0' t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => φ.symm (vec2 a₀ t)) t₀ :=
      ContinuousAt.comp (g := φ.symm) (f := fun t : ℝ => vec2 a₀ t)
        (φ.continuousOn_invFun.continuousAt
          (φ.open_target.mem_nhds (vec2_mem_target hφ h0sq.1 h0sq.2)))
        (cont_vec2 continuous_const continuous_id).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (π₂ (φ.symm (vec2 a₀ t))) 0) t₀ :=
      (contDiff_euc_apply 0).continuous.continuousAt.comp
        ((π₂.continuousAt (by
          dsimp only [a₀, t₀]; rw [vec2_eta, φ.left_inv h0]; exact (hpl 0 ⟨le_rfl, hc₂⟩).1)).comp h1)
    exact h2.sub continuousAt_const
  rcases Metric.continuousAt_iff.mp hc0'_ca (η / 2) (half_pos hη) with ⟨d₂, hd₂, hbd₂⟩
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  let Jd := Set.Ioo (t₀ - d) (t₀ + d)
  have hJd1 : Jd ⊆ Set.Ioo (t₀ - d₁) (t₀ + d₁) := fun t ht =>
    ⟨by linarith [ht.1, min_le_left d₁ d₂], by linarith [ht.2, min_le_left d₁ d₂]⟩
  have hc0'_sm : ∀ t ∈ Jd, |c0' t| < η / 2 := fun t ht => by
    have hlt : dist t t₀ < d₂ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_right d₁ d₂], by linarith [ht.2, min_le_right d₁ d₂]⟩
    simpa [Real.dist_eq, hc0'_0] using hbd₂ hlt
  have hcin : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Jd,
      aCurve (c₂ * u) + (1 - u) * c0' t ∈ Set.Ioo (-1 : ℝ) 1 := fun u hu t ht => by
    have hbd := ha_bd (c₂ * u) ⟨mul_nonneg hc₂ hu.1, mul_le_of_le_one_right hc₂ hu.2⟩
    have hlt := abs_lt.mp (hc0'_sm t ht)
    exact ⟨by nlinarith [hu.1, hu.2, hbd.1, hlt.1, hlt.2, hη],
           by nlinarith [hu.1, hu.2, hbd.2, hlt.1, hlt.2, hη]⟩
  have hh0'_map : Set.MapsTo h0' Jd (Set.Ioo (-1 : ℝ) 1) :=
    fun t ht => (map_mem_openSquare hπ₂ (hd₁_in t (hJd1 ht)).2).2
  let Hk0 : ℝ → ℝ → M := fun u t =>
    π₂.symm (vec2 (aCurve (c₂ * u) + (1 - u) * c0' t) (h0' t))
  have hφ_cont : ContinuousOn (fun t => π₂ (φ.symm (vec2 a₀ t))) Jd :=
    π₂.continuousOn.comp
      (φ.continuousOn_invFun.comp (cont_vec2 continuous_const continuous_id).continuousOn
        fun t ht => vec2_mem_target hφ h0sq.1 (hd₁_in t (hJd1 ht)).1)
      fun t ht => (hd₁_in t (hJd1 ht)).2
  have ht₀_eq : (φ (α.1 (c₂ * 0))) 1 = t₀ := by simp [t₀]
  refine ⟨d, Hk0, h0', hd, ht₀_eq.symm ▸ fun t ht => (hd₁_in t (hJd1 ht)).1,
    ht₀_eq.symm ▸ hh0'_map, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht₀_eq]
    have h1c : ContinuousOn (fun p : ℝ × ℝ => aCurve (c₂ * p.1)) (Set.Icc 0 1 ×ˢ Jd) :=
      ha_cont.comp (continuousOn_const.mul continuousOn_fst) fun p hp =>
        ⟨mul_nonneg hc₂ hp.1.1, mul_le_of_le_one_right hc₂ hp.1.2⟩
    have hc0'_cont : ContinuousOn c0' Jd :=
      ((contDiff_euc_apply 0).continuous.comp_continuousOn hφ_cont).sub continuousOn_const
    have h2c : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * c0' p.2) (Set.Icc 0 1 ×ˢ Jd) :=
      (continuousOn_const.sub continuousOn_fst).mul
        (hc0'_cont.comp continuousOn_snd fun p hp => hp.2)
    have h3c : ContinuousOn (fun p : ℝ × ℝ => h0' p.2) (Set.Icc 0 1 ×ˢ Jd) :=
      ((contDiff_euc_apply 1).continuous.comp_continuousOn hφ_cont).comp
        continuousOn_snd fun p hp => hp.2
    exact π₂.continuousOn_invFun.comp
      (continuous_vec2.comp_continuousOn ((h1c.add h2c).prodMk h3c))
      (by rintro ⟨u, t⟩ ⟨hu, ht⟩; exact vec2_mem_target hπ₂ (hcin u hu t ht) (hh0'_map ht))
  · rw [ht₀_eq]; intro s hs
    have hr : c₂ * s ∈ Set.Icc (0 : ℝ) c₂ :=
      ⟨mul_nonneg hc₂ hs.1, mul_le_of_le_one_right hc₂ hs.2⟩
    have hh0'_0 : h0' t₀ = (π₂ (α.1 0)) 1 := by
      dsimp only [h0', a₀, t₀]; rw [vec2_eta, φ.left_inv h0]
    have hv2 : vec2 ((π₂ (α.1 (c₂ * s))) 0) ((π₂ (α.1 0)) 1) = π₂ (α.1 (c₂ * s)) := by
      rw [← (hpl _ hr).2]; exact vec2_eta _
    dsimp only [Hk0, aCurve]
    rw [hc0'_0, mul_zero, add_zero, hh0'_0, hv2, π₂.left_inv (hpl _ hr).1]
  · rw [ht₀_eq]; intro t ht
    let v : ℝ → Euc2 := fun u => vec2 (aCurve (c₂ * u) + (1 - u) * c0' t) (h0' t)
    have ha_u : ContinuousOn (fun u : ℝ => aCurve (c₂ * u)) (Set.Icc 0 1) :=
      ha_cont.comp (continuousOn_const.mul continuousOn_id) fun u hu =>
        ⟨mul_nonneg hc₂ hu.1, mul_le_of_le_one_right hc₂ hu.2⟩
    have hl_c : ContinuousOn (fun u : ℝ => (1 - u) * c0' t) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul continuousOn_const
    have hvc : ContinuousOn v (Set.Icc 0 1) :=
      continuous_vec2.comp_continuousOn
        ((ha_u.add hl_c).prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => h0' t) _))
    have hvt : ∀ u ∈ Set.Icc (0 : ℝ) 1, v u ∈ π₂.target :=
      fun u hu => vec2_mem_target hπ₂ (hcin u hu t ht) (hh0'_map ht)
    have hγc : ContinuousOn (fun u => π₂.symm (v u)) (Set.Icc 0 1) :=
      π₂.continuousOn_invFun.comp hvc hvt
    refine ⟨hγc, fun u hu ξ hξ hsrc => ?_⟩
    have hpc := F.plaque_compat π₂ hπ₂ ξ hξ (v u) (hvt u hu) hsrc
    filter_upwards [(hγc u hu).preimage_mem_nhdsWithin (ξ.open_source.mem_nhds hsrc),
      (hvc u hu) hpc] with w hw1 hw2
    exact ⟨hw1, hw2 rfl⟩
  · rw [ht₀_eq]; intro t ht
    have h1d := hd₁_in t (hJd1 ht)
    have heq : Hk0 0 t = φ.symm (vec2 a₀ t) := by
      dsimp only [Hk0, c0', h0']
      rw [mul_zero, sub_zero, one_mul, add_sub_cancel, vec2_eta, π₂.left_inv h1d.2]
    rw [heq]
    have hvt := vec2_mem_target hφ h0sq.1 h1d.1
    exact ⟨φ.map_target hvt, by rw [φ.right_inv hvt]; rfl⟩
  · rw [ht₀_eq]; intro t ht
    have hvt := vec2_mem_target hπ₂ (ha_in c₂ ⟨hc₂, le_rfl⟩) (hh0'_map ht)
    have he1 : Hk0 1 t = π₂.symm (vec2 (aCurve c₂) (h0' t)) := by
      dsimp only [Hk0]; simp only [mul_one, sub_self, zero_mul, add_zero]
    rw [he1]; exact ⟨π₂.map_target hvt, by rw [π₂.right_inv hvt]; rfl⟩

/-- Existence of a holonomy tube for any leafwise curve between any pair of charts at its ends. -/
private lemma holonomyTube_exists {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : LeafCurve F)
    {φ ψ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts)
    (h0 : α.1 0 ∈ φ.source) (h1 : α.1 1 ∈ ψ.source) :
    ∃ (ε : ℝ) (H : ℝ → ℝ → M) (h : ℝ → ℝ), IsHolonomyTube F α.1 φ ψ ε H h := by
  obtain ⟨N, hN_pos, χ, hχ, hχ_spec⟩ := leafCurve_subdiv F α
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  -- Single-plaque extension helper: extend tube from `s ↦ α (c₁ * s)` ending in `π₁`
  -- to `s ↦ α (c₂ * s)` ending in `π₂` when `α '' [c₁, c₂]` lies in a single plaque of `π₂`.
  have hsingle : ∀ {π₁ π₂ : OpenPartialHomeomorph M Euc2} (hπ₁ : π₁ ∈ F.charts)
      (hπ₂ : π₂ ∈ F.charts) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
      {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ},
      IsHolonomyTube F (fun s => α.1 (c * s)) φ π₁ ε H h →
      α.1 c ∈ π₂.source →
      ∃ (ε' : ℝ) (h' : ℝ → ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        Set.MapsTo h' (Set.Ioo ((φ (α.1 0)) 1 - ε') ((φ (α.1 0)) 1 + ε')) (Set.Ioo (-1) 1) ∧
        ContinuousOn h' (Set.Ioo ((φ (α.1 0)) 1 - ε') ((φ (α.1 0)) 1 + ε')) ∧
        (∀ t ∈ Set.Ioo ((φ (α.1 0)) 1 - ε') ((φ (α.1 0)) 1 + ε'),
          H 1 t ∈ plaque π₂ (h' t)) := by
    intro π₁ π₂ _ hπ₂ c _ ε H h htube hac
    set t₀ := (φ (α.1 0)) 1
    rcases htube with ⟨hε, hJsub, hhmap, hHcont, hHt₀, _, _, hH1⟩
    have hH1_cont : ContinuousOn (fun t => H 1 t) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      hHcont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
        ⟨⟨zero_le_one, le_rfl⟩, by simpa [t₀] using ht⟩
    have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
    have hH1_t₀ : H 1 t₀ = α.1 c := by simpa using hHt₀ 1 ⟨zero_le_one, le_rfl⟩
    have hpre : Set.Ioo (t₀ - ε) (t₀ + ε) ∩ (fun t => H 1 t) ⁻¹' π₂.source ∈ 𝓝 t₀ :=
      (hH1_cont.isOpen_inter_preimage isOpen_Ioo π₂.open_source).mem_nhds
        ⟨ht₀_mem, by change H 1 t₀ ∈ π₂.source; rwa [hH1_t₀]⟩
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε', hε', hball⟩
    have hsub : Set.Ioo (t₀ - ε') (t₀ + ε') ⊆
        Set.Ioo (t₀ - ε) (t₀ + ε) ∩ (fun t => H 1 t) ⁻¹' π₂.source :=
      fun t ht => hball (by rwa [Real.ball_eq_Ioo])
    let ε₁ := min ε' ε
    have hε₁ : 0 < ε₁ := lt_min hε' hε
    have hsub₁ : ∀ t ∈ Set.Ioo (t₀ - ε₁) (t₀ + ε₁),
        t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) ∧ H 1 t ∈ π₂.source := fun t ht =>
      hsub ⟨by have := min_le_left ε' ε; linarith [ht.1],
            by have := min_le_left ε' ε; linarith [ht.2]⟩
    refine ⟨ε₁, fun t => (π₂ (H 1 t)) 1, hε₁, min_le_right _ _,
      fun t ht => (map_mem_openSquare hπ₂ (hsub₁ t ht).2).2,
      (contDiff_euc_apply 1).continuous.comp_continuousOn
        (π₂.continuousOn.comp (hH1_cont.mono fun t ht => (hsub₁ t ht).1)
          fun t ht => (hsub₁ t ht).2),
      fun t ht => ⟨(hsub₁ t ht).2, rfl⟩⟩
  -- Induct on `k ≤ N` to build a holonomy tube for `s ↦ α.1 ((k / N) * s)` from `φ` to `π`
  have hind : ∀ k ≤ N, ∃ π ∈ F.charts, α.1 ((k : ℝ) / N) ∈ π.source ∧
      ∃ (ε : ℝ) (H : ℝ → ℝ → M) (h : ℝ → ℝ),
        IsHolonomyTube F (fun s => α.1 (((k : ℝ) / N) * s)) φ π ε H h := by
    intro k hk
    induction k with
    | zero =>
      set t₀ := (φ (α.1 0)) 1
      have h0sq := map_mem_openSquare hφ h0
      let ε : ℝ := min (t₀ - (-1)) (1 - t₀) / 2
      have hε : 0 < ε := half_pos (lt_min (by linarith [h0sq.2.1]) (by linarith [h0sq.2.2]))
      have hJ : Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ Set.Ioo (-1 : ℝ) 1 := fun t ht =>
        ⟨by have h2 : 2 * ε ≤ t₀ + 1 := by have := min_le_left (t₀ - (-1)) (1 - t₀); dsimp [ε]; linarith
            linarith [ht.1],
         by have h2 : 2 * ε ≤ 1 - t₀ := by have := min_le_right (t₀ - (-1)) (1 - t₀); dsimp [ε]; linarith
            linarith [ht.2]⟩
      let H : ℝ → ℝ → M := fun _ t => φ.symm (vec2 ((φ (α.1 0)) 0) t)
      refine ⟨φ, hφ, by simpa using h0, ε, H, id, ?_⟩
      refine ⟨by simpa using hε, by simpa using hJ, fun t ht => hJ (by simpa using ht), ?_, ?_, ?_, ?_, ?_⟩
      · refine φ.continuousOn_invFun.comp (cont_vec2 continuous_const continuous_snd).continuousOn ?_
        rintro ⟨_, t⟩ ⟨_, ht⟩
        exact vec2_mem_target hφ h0sq.1 (hJ (by simpa using ht))
      · intro s _
        simp only [H, Nat.cast_zero, zero_div, zero_mul, vec2_eta, φ.left_inv h0]
      · intro t ht
        have hlc := plaque_seg_isLeafCurve F hφ h0sq.1 h0sq.1 (hJ (by simpa using ht))
        simpa [H, sub_mul, one_mul, sub_add_cancel] using hlc
      · intro t ht
        have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := hJ (by simpa using ht)
        have hvt := vec2_mem_target hφ h0sq.1 ht'
        exact ⟨φ.map_target hvt, by simp [H, φ.right_inv hvt]⟩
      · intro t ht
        have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := hJ (by simpa using ht)
        have hvt := vec2_mem_target hφ h0sq.1 ht'
        exact ⟨φ.map_target hvt, by simp [H, φ.right_inv hvt]⟩
    | succ k ih =>
      have hk_lt : k < N := hk
      rcases ih hk_lt.le with ⟨π₁, hπ₁, _, ε₀, H₀, h₀, htube₀⟩
      let π₂ := χ k
      have hπ₂ : π₂ ∈ F.charts := hχ k hk_lt
      let c₁ : ℝ := (k : ℝ) / N
      let c₂ : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have hc₁_mem : c₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hNR.le, (div_le_one hNR).mpr (Nat.cast_le.mpr hk_lt.le)⟩
      have hc₁_le_c₂ : c₁ ≤ c₂ := div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) hNR.le
      have hpl := hχ_spec k hk_lt
      have hac₁ : α.1 c₁ ∈ π₂.source := (hpl c₁ ⟨le_rfl, hc₁_le_c₂⟩).1
      have hac₂ : α.1 c₂ ∈ π₂.source := (hpl c₂ ⟨hc₁_le_c₂, le_rfl⟩).1
      obtain ⟨ε₁, h', hε₁, hε₁_le, hh'_map, hh'_cont, hH₀_pl⟩ :=
        hsingle hπ₁ hπ₂ hc₁_mem htube₀ hac₁
      set t₀ := (φ (α.1 0)) 1
      -- Bound `(π₂ (α r)) 0` strictly away from `±1` on `[c₁, c₂]`
      let aCurve : ℝ → ℝ := fun r => (π₂ (α.1 r)) 0
      have ha_cont : ContinuousOn aCurve (Set.Icc c₁ c₂) :=
        (contDiff_euc_apply 0).continuous.comp_continuousOn
          (π₂.continuousOn.comp (α.2.1.mono fun r hr =>
            ⟨le_trans hc₁_mem.1 hr.1,
             le_trans hr.2 ((div_le_one hNR).mpr (Nat.cast_le.mpr hk))⟩)
            fun r hr => (hpl r hr).1)
      have ha_in : ∀ r ∈ Set.Icc c₁ c₂, aCurve r ∈ Set.Ioo (-1 : ℝ) 1 :=
        fun r hr => (map_mem_openSquare hπ₂ (hpl r hr).1).1
      have hmargin_cont : ContinuousOn (fun r => min (aCurve r + 1) (1 - aCurve r)) (Set.Icc c₁ c₂) :=
        (ha_cont.add continuousOn_const).inf (continuousOn_const.sub ha_cont)
      obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨c₁, le_rfl, hc₁_le_c₂⟩ hmargin_cont
      let η : ℝ := min (aCurve r₀ + 1) (1 - aCurve r₀)
      have hη : 0 < η := lt_min (by linarith [(ha_in r₀ hr₀).1]) (by linarith [(ha_in r₀ hr₀).2])
      have ha_bd : ∀ r ∈ Set.Icc c₁ c₂, -1 + η ≤ aCurve r ∧ aCurve r ≤ 1 - η := fun r hr => by
        have hle : η ≤ min (aCurve r + 1) (1 - aCurve r) := hr₀_min hr
        exact ⟨by linarith [le_trans hle (min_le_left _ _)],
               by linarith [le_trans hle (min_le_right _ _)]⟩
      -- Shrink ε₂ ≤ ε₁ so `|(π₂ (H₀ 1 t)) 0 - aCurve c₁| < η / 2`
      let corr : ℝ → ℝ := fun t => (π₂ (H₀ 1 t)) 0 - aCurve c₁
      have hJ₁_sub_J₀ : Set.Ioo (t₀ - ε₁) (t₀ + ε₁) ⊆ Set.Ioo (t₀ - ε₀) (t₀ + ε₀) :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hH₀1_cont : ContinuousOn (fun t => H₀ 1 t) (Set.Ioo (t₀ - ε₁) (t₀ + ε₁)) :=
        htube₀.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
          ⟨⟨zero_le_one, le_rfl⟩, by simpa [t₀] using hJ₁_sub_J₀ ht⟩
      have hcorr_cont : ContinuousOn corr (Set.Ioo (t₀ - ε₁) (t₀ + ε₁)) :=
        ((contDiff_euc_apply 0).continuous.comp_continuousOn
          (π₂.continuousOn.comp hH₀1_cont fun t ht => (hH₀_pl t ht).1)).sub continuousOn_const
      have ht₀_J₁ : t₀ ∈ Set.Ioo (t₀ - ε₁) (t₀ + ε₁) := ⟨by linarith, by linarith⟩
      have hH₀1_t₀ : H₀ 1 t₀ = α.1 c₁ := by
        simpa [c₁, t₀] using htube₀.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩
      have hcorr_t₀ : corr t₀ = 0 := by simp [corr, hH₀1_t₀, aCurve]
      have hcorr_ca : ContinuousAt corr t₀ := hcorr_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀_J₁)
      rcases Metric.continuousAt_iff.mp hcorr_ca (η / 2) (half_pos hη) with ⟨δ, hδ, hδ_c⟩
      let ε₂ : ℝ := min ε₁ δ
      have hε₂ : 0 < ε₂ := lt_min hε₁ hδ
      let J₂ : Set ℝ := Set.Ioo (t₀ - ε₂) (t₀ + ε₂)
      have hJ₂_sub₁ : J₂ ⊆ Set.Ioo (t₀ - ε₁) (t₀ + ε₁) := fun t ht =>
        ⟨by have := min_le_left ε₁ δ; linarith [ht.1],
         by have := min_le_left ε₁ δ; linarith [ht.2]⟩
      have hcorr_small : ∀ t ∈ J₂, |corr t| < η / 2 := fun t ht => by
        have hd : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          have := min_le_right ε₁ δ
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa [Real.dist_eq, hcorr_t₀] using hδ_c hd
      have hcoord_in : ∀ r ∈ Set.Icc c₁ c₂, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ J₂,
          aCurve r + (1 - u) * corr t ∈ Set.Ioo (-1 : ℝ) 1 := by
        intro r hr u hu t ht
        have hb := ha_bd r hr
        have hc := abs_lt.mp (hcorr_small t ht)
        have h1u0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
        have h1u1 : 1 - u ≤ 1 := by linarith [hu.1]
        exact ⟨by nlinarith, by nlinarith⟩
      -- Define extended tube `Hnew s t` on `[0, 1] × J₂` with split at `σ := k / (k + 1)`
      let extSeg : ℝ → ℝ → M := fun u t =>
        π₂.symm (vec2 (aCurve ((1 - u) * c₁ + u * c₂) + (1 - u) * corr t) (h' t))
      have hlin_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * c₁ + u * c₂ ∈ Set.Icc c₁ c₂ :=
        fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      have hext_cont : ContinuousOn (Function.uncurry extSeg) (Set.Icc 0 1 ×ˢ J₂) := by
        refine π₂.continuousOn_invFun.comp ?_ ?_
        · refine continuous_vec2.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
          · refine (ha_cont.comp (by fun_prop) fun p hp => hlin_mem p.1 hp.1).add
              (ContinuousOn.mul (by fun_prop)
                ((hcorr_cont.mono hJ₂_sub₁).comp continuousOn_snd fun p hp => hp.2))
          · exact (hh'_cont.mono hJ₂_sub₁).comp continuousOn_snd fun p hp => hp.2
        · rintro ⟨u, t⟩ ⟨hu, ht⟩
          exact vec2_mem_target hπ₂ (hcoord_in _ (hlin_mem u hu) u hu t ht)
            (hh'_map (hJ₂_sub₁ ht))
      have hext_lc : ∀ t ∈ J₂, IsLeafCurve F (fun u => extSeg u t) := by
        intro t ht
        let v : ℝ → Euc2 := fun u =>
          vec2 (aCurve ((1 - u) * c₁ + u * c₂) + (1 - u) * corr t) (h' t)
        have hlin_c : ContinuousOn (fun u : ℝ => (1 - u) * c₁ + u * c₂) (Set.Icc 0 1) :=
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
            (continuousOn_id.mul continuousOn_const)
        have hcorr_c : ContinuousOn (fun u : ℝ => (1 - u) * corr t) (Set.Icc 0 1) :=
          (continuousOn_const.sub continuousOn_id).mul continuousOn_const
        have hv_c : ContinuousOn v (Set.Icc 0 1) :=
          continuous_vec2.comp_continuousOn
            (((ha_cont.comp hlin_c hlin_mem).add hcorr_c).prodMk continuousOn_const)
        have hv_t : ∀ u ∈ Set.Icc (0 : ℝ) 1, v u ∈ π₂.target := fun u hu =>
          vec2_mem_target hπ₂ (hcoord_in _ (hlin_mem u hu) u hu t ht) (hh'_map (hJ₂_sub₁ ht))
        have hγc : ContinuousOn (fun u => π₂.symm (v u)) (Set.Icc 0 1) :=
          π₂.continuousOn_invFun.comp hv_c hv_t
        refine ⟨hγc, fun u hu ξ hξ hsrc => ?_⟩
        have hpc := F.plaque_compat π₂ hπ₂ ξ hξ (v u) (hv_t u hu) hsrc
        filter_upwards [(hγc u hu).preimage_mem_nhdsWithin (ξ.open_source.mem_nhds hsrc),
          (hv_c u hu) hpc] with w hw1 hw2
        exact ⟨hw1, hw2 rfl⟩
      have hext_t₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, extSeg u t₀ = α.1 ((1 - u) * c₁ + u * c₂) := by
        intro u hu
        have hr := hlin_mem u hu
        have ht₀_J₂ : t₀ ∈ J₂ := ⟨by linarith, by linarith⟩
        have hh't₀ : h' t₀ = (π₂ (α.1 c₁)) 1 := by
          have hp2 := (hH₀_pl t₀ (hJ₂_sub₁ ht₀_J₂)).2
          rw [hH₀1_t₀] at hp2; exact hp2.symm
        have hpl_r := (hpl _ hr).2
        dsimp only [extSeg, aCurve]
        rw [hcorr_t₀, mul_zero, add_zero, hh't₀, ← hpl_r, vec2_eta, π₂.left_inv (hpl _ hr).1]
      have hext_1 : ∀ t ∈ J₂, extSeg 1 t ∈ plaque π₂ (h' t) := by
        intro t ht
        have hc2_in : aCurve c₂ ∈ Set.Ioo (-1 : ℝ) 1 := ha_in c₂ ⟨hc₁_le_c₂, le_rfl⟩
        have hvt := vec2_mem_target hπ₂ hc2_in (hh'_map (hJ₂_sub₁ ht))
        have he1 : extSeg 1 t = π₂.symm (vec2 (aCurve c₂) (h' t)) := by
          dsimp only [extSeg]; simp only [sub_self, zero_mul, one_mul, zero_add, add_zero]
        rw [he1]; exact ⟨π₂.map_target hvt, by rw [π₂.right_inv hvt]; rfl⟩
      by_cases hk0 : k = 0
      · have hc₁0 : c₁ = 0 := by simp [c₁, hk0]
        have hc₂_le : c₂ ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr hk)
        obtain ⟨d, Hk0, h0', htk0⟩ := holonomyTube_first_plaque F α hφ hπ₂ h0
          (hc₁0 ▸ hc₁_le_c₂) hc₂_le (by simpa [c₁, c₂, hc₁0] using hpl)
        exact ⟨π₂, hπ₂, hac₂, d, Hk0, h0', htk0⟩
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        let σ : ℝ := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr hk_pos) hk1_pos,
           (div_lt_one hk1_pos).mpr (Nat.cast_lt.mpr k.lt_succ_self)⟩
        have h1σ : 0 < 1 - σ := sub_pos.mpr hσ.2
        let Hnew : ℝ → ℝ → M := fun s t =>
          if s ≤ σ then H₀ (s / σ) t else extSeg ((s - σ) / (1 - σ)) t
        have hjoin : ∀ t ∈ J₂, H₀ 1 t = extSeg 0 t := by
          intro t ht
          have hpl2 := hH₀_pl t (hJ₂_sub₁ ht)
          have hv2 : vec2 ((π₂ (H₀ 1 t)) 0) (h' t) = π₂ (H₀ 1 t) := by
            rw [← hpl2.2]; exact vec2_eta _
          dsimp only [extSeg, corr]
          simp only [sub_zero, one_mul, zero_mul, add_zero, add_sub_cancel]
          rw [hv2, π₂.left_inv hpl2.1]
        have hJ₂_sub₀ : J₂ ⊆ Set.Ioo (t₀ - ε₀) (t₀ + ε₀) := Set.Subset.trans hJ₂_sub₁ hJ₁_sub_J₀
        refine ⟨π₂, hπ₂, hac₂, ε₂, Hnew, h', ?_⟩
        have ht₀_eq : (φ (α.1 (c₂ * 0))) 1 = t₀ := by simp [t₀]
        change IsHolonomyTube F (fun s => α.1 (c₂ * s)) φ π₂ ε₂ Hnew h'
        refine ⟨hε₂, ht₀_eq.symm ▸ Set.Subset.trans hJ₂_sub₀ (by simpa [t₀] using htube₀.2.1),
          ht₀_eq.symm ▸ hh'_map.mono_left hJ₂_sub₁, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ht₀_eq]
          have hmapL : ContinuousOn (fun p : ℝ × ℝ => (p.1 / σ, p.2)) (Set.Icc 0 σ ×ˢ J₂) :=
            (continuousOn_fst.div_const σ).prodMk continuousOn_snd
          have hcL : ContinuousOn (Function.uncurry Hnew) (Set.Icc 0 σ ×ˢ J₂) :=
            (htube₀.2.2.2.1.comp hmapL fun p hp =>
              ⟨⟨div_nonneg hp.1.1 hσ.1.le, (div_le_one hσ.1).mpr hp.1.2⟩,
               by simpa [t₀] using hJ₂_sub₀ hp.2⟩).congr fun p hp => if_pos hp.1.2
          have hmapR : ContinuousOn (fun p : ℝ × ℝ => ((p.1 - σ) / (1 - σ), p.2))
              (Set.Icc σ 1 ×ˢ J₂) :=
            ((continuousOn_fst.sub continuousOn_const).div_const (1 - σ)).prodMk continuousOn_snd
          have hcR : ContinuousOn (Function.uncurry Hnew) (Set.Icc σ 1 ×ˢ J₂) :=
            (hext_cont.comp hmapR fun p hp =>
              ⟨⟨div_nonneg (sub_nonneg.mpr hp.1.1) h1σ.le,
                (div_le_one h1σ).mpr (by linarith [hp.1.2])⟩, hp.2⟩).congr fun p hp => by
              by_cases he : p.1 = σ
              · simp [Function.uncurry, Hnew, he, div_self hσ.1.ne', hjoin p.2 hp.2]
              · exact if_neg (not_le_of_gt (lt_of_le_of_ne hp.1.1 (Ne.symm he)))
          rintro ⟨s, t⟩ ⟨hs, ht⟩
          rcases lt_trichotomy s σ with hlt | rfl | hgt
          · exact (hcL (s, t) ⟨⟨hs.1, hlt.le⟩, ht⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset
                (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, trivial⟩))
                fun p hp => ⟨⟨hp.1.1.1, hp.2.1.le⟩, hp.1.2⟩)
          · intro U hU
            rcases mem_nhdsWithin.mp (hcL (σ, t) ⟨⟨hσ.1.le, le_rfl⟩, ht⟩ hU) with
              ⟨V₁, hV₁, hm₁, hs₁⟩
            rcases mem_nhdsWithin.mp (hcR (σ, t) ⟨⟨le_rfl, hσ.2.le⟩, ht⟩ hU) with
              ⟨V₂, hV₂, hm₂, hs₂⟩
            refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hm₁, hm₂⟩, fun p hp => ?_⟩
            rcases le_or_gt p.1 σ with hle | hgt
            · exact hs₁ ⟨hp.1.1, ⟨hp.2.1.1, hle⟩, hp.2.2⟩
            · exact hs₂ ⟨hp.1.2, ⟨hgt.le, hp.2.1.2⟩, hp.2.2⟩
          · exact (hcR (s, t) ⟨⟨hgt.le, hs.2⟩, ht⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset
                (inter_mem_nhdsWithin _ ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hgt, trivial⟩))
                fun p hp => ⟨⟨hp.2.1.le, hp.1.1.2⟩, hp.1.2⟩)
        · rw [ht₀_eq]; intro s hs
          by_cases hle : s ≤ σ
          · simp only [Hnew, if_pos hle]
            have hu : s / σ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hs.1 hσ.1.le, (div_le_one hσ.1).mpr hle⟩
            have := htube₀.2.2.2.2.1 (s / σ) hu
            simp only [mul_zero] at this
            rw [this]; apply congrArg α.1
            simp only [c₂, σ]; field_simp
          · simp only [Hnew, if_neg hle]
            have hgt : σ < s := lt_of_not_ge hle
            have hu : (s - σ) / (1 - σ) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (sub_nonneg.mpr hgt.le) h1σ.le, (div_le_one h1σ).mpr (by linarith [hs.2])⟩
            rw [hext_t₀ _ hu]; apply congrArg α.1
            have h1σ_eq : 1 - σ = 1 / ((k + 1 : ℕ) : ℝ) := by
              simp only [σ]; field_simp; push_cast; ring
            rw [h1σ_eq]; simp only [c₁, c₂, σ]; field_simp; push_cast; ring
        · rw [ht₀_eq]; intro t ht
          exact isLeafCurve_glue hσ
            (htube₀.2.2.2.2.2.1 t (by simpa [t₀] using hJ₂_sub₀ ht))
            (hext_lc t ht) (hjoin t ht)
        · rw [ht₀_eq]; intro t ht
          simp only [Hnew, if_pos hσ.1.le, zero_div]
          exact htube₀.2.2.2.2.2.2.1 t (by simpa [t₀] using hJ₂_sub₀ ht)
        · rw [ht₀_eq]; intro t ht
          simp only [Hnew, if_neg (not_le_of_gt hσ.2), div_self h1σ.ne']
          exact hext_1 t ht
  rcases hind N le_rfl with ⟨π, hπ, _, ε₀, H₀, h₀, htube₀⟩
  have htube₁ : IsHolonomyTube F α.1 φ π ε₀ H₀ h₀ := by
    simpa [div_self hNR.ne', one_mul] using htube₀
  obtain ⟨ε', h', hε', hε'_le, hh'_map, _, hH1'⟩ :=
    hsingle hπ hψ ⟨zero_le_one, le_rfl⟩ (by simpa using htube₁) h1
  set t₀ := (φ (α.1 0)) 1
  have hsub : Set.Ioo (t₀ - ε') (t₀ + ε') ⊆ Set.Ioo (t₀ - ε₀) (t₀ + ε₀) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨ε', H₀, h', hε', Set.Subset.trans hsub htube₁.2.1, hh'_map,
    htube₁.2.2.2.1.mono (Set.prod_mono_right hsub),
    htube₁.2.2.2.2.1, fun t ht => htube₁.2.2.2.2.2.1 t (hsub ht),
    fun t ht => htube₁.2.2.2.2.2.2.1 t (hsub ht), hH1'⟩

/-- Uniqueness of the transverse holonomy germ for any two tubes of the same curve and charts. -/
private lemma holonomyTube_germ_unique {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : LeafCurve F)
    {φ ψ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts)
    (h0 : α.1 0 ∈ φ.source) (h1 : α.1 1 ∈ ψ.source)
    {ε₁ ε₂ : ℝ} {H₁ H₂ : ℝ → ℝ → M} {h₁ h₂ : ℝ → ℝ}
    (ht₁ : IsHolonomyTube F α.1 φ ψ ε₁ H₁ h₁) (ht₂ : IsHolonomyTube F α.1 φ ψ ε₂ H₂ h₂) :
    h₁ =ᶠ[𝓝 ((φ (α.1 0)) 1)] h₂ := by
  set t₀ := (φ (α.1 0)) 1
  obtain ⟨N, hN_pos, χ, hχ, hχ_spec⟩ := leafCurve_subdiv F α
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  -- Plaque transition lemma: if two paths `p₁ t, p₂ t` tend to `x₀ ∈ π₁.source ∩ π₂.source`
  -- as `t → t₀` and eventually share `(π₁ (p₁ t)) 1 = (π₁ (p₂ t)) 1`, then they eventually
  -- share `(π₂ (p₁ t)) 1 = (π₂ (p₂ t)) 1`.
  have htrans : ∀ {π₁ π₂ : OpenPartialHomeomorph M Euc2}, π₁ ∈ F.charts → π₂ ∈ F.charts →
      ∀ {x₀ : M}, x₀ ∈ π₁.source → x₀ ∈ π₂.source →
      ∀ {p₁ p₂ : ℝ → M}, Filter.Tendsto p₁ (𝓝 t₀) (𝓝 x₀) → Filter.Tendsto p₂ (𝓝 t₀) (𝓝 x₀) →
      (∀ᶠ t in 𝓝 t₀, (π₁ (p₁ t)) 1 = (π₁ (p₂ t)) 1) →
      ∀ᶠ t in 𝓝 t₀, (π₂ (p₁ t)) 1 = (π₂ (p₂ t)) 1 := by
    intro π₁ π₂ hπ₁ hπ₂ x₀ hx₁ hx₂ p₁ p₂ htp₁ htp₂ heq1
    have hopen : IsOpen (π₁.target ∩ π₁.symm ⁻¹' π₂.source) :=
      π₁.continuousOn_invFun.isOpen_inter_preimage π₁.open_target π₂.open_source
    have hmem : π₁ x₀ ∈ π₁.target ∩ π₁.symm ⁻¹' π₂.source :=
      ⟨π₁.map_source hx₁, by simpa [π₁.left_inv hx₁] using hx₂⟩
    rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem) with ⟨r, hr, hball⟩
    have hconv := convex_ball (π₁ x₀) r
    have hcont1 : Filter.Tendsto (fun t => π₁ (p₁ t)) (𝓝 t₀) (𝓝 (π₁ x₀)) :=
      (π₁.continuousAt hx₁).tendsto.comp htp₁
    have hcont2 : Filter.Tendsto (fun t => π₁ (p₂ t)) (𝓝 t₀) (𝓝 (π₁ x₀)) :=
      (π₁.continuousAt hx₁).tendsto.comp htp₂
    filter_upwards [htp₁ (π₁.open_source.mem_nhds hx₁), htp₂ (π₁.open_source.mem_nhds hx₁),
      hcont1 (Metric.ball_mem_nhds _ hr), hcont2 (Metric.ball_mem_nhds _ hr), heq1]
      with t hs1 hs2 hb1 hb2 hc1
    have ha1 := map_mem_openSquare hπ₁ hs1
    have ha2 := map_mem_openSquare hπ₁ hs2
    have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        π₁.symm (vec2 ((1 - u) * (π₁ (p₁ t)) 0 + u * (π₁ (p₂ t)) 0) ((π₁ (p₁ t)) 1)) ∈
          π₂.source := by
      intro u hu
      have hveq : vec2 ((1 - u) * (π₁ (p₁ t)) 0 + u * (π₁ (p₂ t)) 0) ((π₁ (p₁ t)) 1) =
          (1 - u) • π₁ (p₁ t) + u • π₁ (p₂ t) := by
        ext i; fin_cases i
        · simp
        · simp [← hc1]; ring
      rw [hveq]
      exact (hball (hconv hb1 hb2 (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))).2
    have hp := plaque_seg_const F hπ₁ hπ₂ ha1.1 ha2.1 ha1.2 hseg
    have hl1 : π₁.symm (vec2 ((π₁ (p₁ t)) 0) ((π₁ (p₁ t)) 1)) = p₁ t := by
      rw [vec2_eta, π₁.left_inv hs1]
    have hl2 : π₁.symm (vec2 ((π₁ (p₂ t)) 0) ((π₁ (p₁ t)) 1)) = p₂ t := by
      rw [hc1, vec2_eta, π₁.left_inv hs2]
    rwa [hl1, hl2] at hp
  -- Tube continuity at any `s ∈ [0, 1]` and uniform containment on a subinterval `[a, b]`
  have htend : ∀ {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ},
      IsHolonomyTube F α.1 φ ψ ε H h → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun t => H s t) (𝓝 t₀) (𝓝 (α.1 s)) := by
    intro ε H h htb s hs
    have ht₀J : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith [htb.1], by linarith [htb.1]⟩
    have hc : ContinuousOn (fun t => H s t) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      htb.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs, ht⟩
    have hca : Filter.Tendsto (fun t => H s t) (𝓝 t₀) (𝓝 (H s t₀)) :=
      hc.continuousAt (isOpen_Ioo.mem_nhds ht₀J)
    rwa [htb.2.2.2.2.1 s hs] at hca
  have hsub_ev : ∀ {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ},
      IsHolonomyTube F α.1 φ ψ ε H h → ∀ k < N,
      ∀ᶠ t in 𝓝 t₀, (χ k (H (((k + 1 : ℕ) : ℝ) / N) t)) 1 = (χ k (H ((k : ℝ) / N) t)) 1 := by
    intro ε H h htb k hk
    let a : ℝ := (k : ℝ) / N
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) hNR.le
    have haI : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hNR.le, (div_le_one hNR).mpr (Nat.cast_le.mpr hk.le)⟩
    have hbI : b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans haI.1 hab, (div_le_one hNR).mpr (Nat.cast_le.mpr hk)⟩
    have hsubI : Set.Icc a b ⊆ Set.Icc 0 1 := fun s hs => ⟨le_trans haI.1 hs.1, le_trans hs.2 hbI.2⟩
    let J := Set.Ioo (t₀ - ε) (t₀ + ε)
    have ht₀J : t₀ ∈ J := ⟨by linarith [htb.1], by linarith [htb.1]⟩
    -- For each `s ∈ [a, b]`, `(s, t₀)` has an open product neighborhood mapped into `(χ k).source`
    have hopen_pt : ∀ s : Set.Icc a b, ∃ d > 0,
        ∀ u ∈ Set.Icc a b, ∀ t, |u - s.1| < d → |t - t₀| < d →
          t ∈ J ∧ H u t ∈ (χ k).source := by
      intro s
      have hpre := (htb.2.2.2.1 (s.1, t₀) ⟨hsubI s.2, ht₀J⟩).preimage_mem_nhdsWithin
        ((χ k).open_source.mem_nhds (by
          rw [Function.uncurry, htb.2.2.2.2.1 s.1 (hsubI s.2)]; exact (hχ_spec k hk s.1 s.2).1))
      rcases Metric.mem_nhdsWithin_iff.mp hpre with ⟨d₁, hd₁, hbd₁⟩
      let d := min d₁ (ε / 2)
      have hd : 0 < d := lt_min hd₁ (half_pos htb.1)
      refine ⟨d, hd, fun u hu t hus htt => ?_⟩
      have htJ : t ∈ J := by
        rw [abs_lt] at htt; have := min_le_right d₁ (ε / 2)
        exact ⟨by linarith [htt.1], by linarith [htt.2]⟩
      have hdist : dist (u, t) (s.1, t₀) < d₁ :=
        lt_of_lt_of_le (max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])) (min_le_left _ _)
      exact ⟨htJ, hbd₁ ⟨hdist, hsubI hu, htJ⟩⟩
    choose ds hds hdspec using hopen_pt
    rcases isCompact_Icc.elim_finite_subcover
      (fun s : Set.Icc a b => Metric.ball s.1 (ds s)) (fun _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hds ⟨u, hu⟩)⟩)
      with ⟨pts, hpts⟩
    have hne : pts.Nonempty := by
      rcases Set.mem_iUnion₂.mp (hpts (⟨le_rfl, hab⟩ : a ∈ Set.Icc a b)) with ⟨s, hs, _⟩
      exact ⟨s, hs⟩
    let d₀ : ℝ := pts.inf' hne ds
    have hd₀ : 0 < d₀ := (Finset.lt_inf'_iff hne).mpr fun s _ => hds s
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Set.Ioo (t₀ - d₀) (t₀ + d₀))]
      with t ht
    have htt : |t - t₀| < d₀ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hall_src : ∀ u ∈ Set.Icc a b, t ∈ J ∧ H u t ∈ (χ k).source := fun u hu => by
      rcases Set.mem_iUnion₂.mp (hpts hu) with ⟨s, hs, hus⟩
      exact hdspec s u hu t (by simpa [Real.dist_eq] using hus) (lt_of_lt_of_le htt (Finset.inf'_le _ hs))
    have htJ : t ∈ J := (hall_src a ⟨le_rfl, hab⟩).1
    have hlc := htb.2.2.2.2.2.1 t htJ
    refine eq_of_locally_const_Icc hab (f := fun u => (χ k (H u t)) 1) (fun u hu => ?_) b ⟨hab, le_rfl⟩
    exact (hlc.2 u (hsubI hu) (χ k) (hχ k hk) (hall_src u hu).2).filter_mono
      (nhdsWithin_mono u hsubI) |>.mono fun w hw => hw.2
  -- Induction across `k ≤ N`
  have hind : ∀ k ≤ N, ∃ π ∈ F.charts, α.1 ((k : ℝ) / N) ∈ π.source ∧
      ∀ᶠ t in 𝓝 t₀, (π (H₁ ((k : ℝ) / N) t)) 1 = (π (H₂ ((k : ℝ) / N) t)) 1 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨φ, hφ, by simpa using h0, ?_⟩
      have hJ₁ : Set.Ioo (t₀ - ε₁) (t₀ + ε₁) ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨by linarith [ht₁.1], by linarith [ht₁.1]⟩
      have hJ₂ : Set.Ioo (t₀ - ε₂) (t₀ + ε₂) ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨by linarith [ht₂.1], by linarith [ht₂.1]⟩
      filter_upwards [hJ₁, hJ₂] with t h1t h2t
      simp only [Nat.cast_zero, zero_div]
      rw [(ht₁.2.2.2.2.2.2.1 t h1t).2, (ht₂.2.2.2.2.2.2.1 t h2t).2]
    | succ k ih =>
      have hklt : k < N := hk
      rcases ih hklt.le with ⟨π, hπ, haπ, hev⟩
      have hkI : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hNR.le, (div_le_one hNR).mpr (Nat.cast_le.mpr hklt.le)⟩
      have hc_le : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) hNR.le
      have hstart := htrans hπ (hχ k hk) haπ (hχ_spec k hk _ ⟨le_rfl, hc_le⟩).1
        (htend ht₁ _ hkI) (htend ht₂ _ hkI) hev
      refine ⟨χ k, hχ k hk, (hχ_spec k hk _ ⟨hc_le, le_rfl⟩).1, ?_⟩
      filter_upwards [hstart, hsub_ev ht₁ k hk, hsub_ev ht₂ k hk] with t hs he1 he2
      rw [he1, he2, hs]
  rcases hind N le_rfl with ⟨π, hπ, haπ, hev⟩
  simp only [div_self hNR.ne'] at haπ hev
  have hend := htrans hπ hψ haπ h1
    (htend ht₁ 1 ⟨zero_le_one, le_rfl⟩) (htend ht₂ 1 ⟨zero_le_one, le_rfl⟩) hev
  have hJ₁ : Set.Ioo (t₀ - ε₁) (t₀ + ε₁) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₁.1], by linarith [ht₁.1]⟩
  have hJ₂ : Set.Ioo (t₀ - ε₂) (t₀ + ε₂) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₂.1], by linarith [ht₂.1]⟩
  filter_upwards [hend, hJ₁, hJ₂] with t he h1t h2t
  rw [← (ht₁.2.2.2.2.2.2.2 t h1t).2, ← (ht₂.2.2.2.2.2.2.2 t h2t).2, he]

/-- Properties of `tubeCurve`: it is a leafwise curve with expected endpoints and admits a
holonomy tube with the same transverse function `h`. -/
private lemma tubeCurve_isLeafCurve {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {α : ℝ → M} {φ ψ : OpenPartialHomeomorph M Euc2}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ}
    (htb : IsHolonomyTube F α φ ψ ε H h) {v : Euc3}
    (hv : v ∈ chartBox ((φ (α 0)) 1) ε) :
    IsLeafCurve F (tubeCurve φ ψ H h v) ∧
      tubeCurve φ ψ H h v 0 = φ.symm (vec2 (v 0) (v 2)) ∧
      tubeCurve φ ψ H h v 1 = ψ.symm (vec2 (v 1) (h (v 2))) := by
  rcases hv with ⟨hv0, hv1, hv2⟩
  have ht_in : v 2 ∈ Set.Ioo (-1 : ℝ) 1 := htb.2.1 hv2
  have hht_in : h (v 2) ∈ Set.Ioo (-1 : ℝ) 1 := htb.2.2.1 hv2
  have hpl0 := htb.2.2.2.2.2.2.1 (v 2) hv2
  have hpl1 := htb.2.2.2.2.2.2.2 (v 2) hv2
  have ha0 : (φ (H 0 (v 2))) 0 ∈ Set.Ioo (-1 : ℝ) 1 := (map_mem_openSquare hφ hpl0.1).1
  have hb1 : (ψ (H 1 (v 2))) 0 ∈ Set.Ioo (-1 : ℝ) 1 := (map_mem_openSquare hψ hpl1.1).1
  let seg1 : ℝ → M := fun s => φ.symm (vec2 ((1 - s) * v 0 + s * (φ (H 0 (v 2))) 0) (v 2))
  let seg2 : ℝ → M := fun s => H s (v 2)
  let seg3 : ℝ → M := fun s => ψ.symm (vec2 ((1 - s) * (ψ (H 1 (v 2))) 0 + s * v 1) (h (v 2)))
  have hlc1 : IsLeafCurve F seg1 := plaque_seg_isLeafCurve F hφ hv0 ha0 ht_in
  have hlc2 : IsLeafCurve F seg2 := htb.2.2.2.2.2.1 (v 2) hv2
  have hlc3 : IsLeafCurve F seg3 := plaque_seg_isLeafCurve F hψ hb1 hv1 hht_in
  have hj23 : seg2 1 = seg3 0 := by
    simp only [seg2, seg3, sub_zero, one_mul, zero_mul, add_zero, ← hpl1.2, vec2_eta,
      ψ.left_inv hpl1.1]
  let seg23 := fun s => if s ≤ (1 : ℝ) / 2 then seg2 (s / (1 / 2)) else seg3 ((s - 1 / 2) / (1 - 1 / 2))
  have hlc23 : IsLeafCurve F seg23 := isLeafCurve_glue (by norm_num) hlc2 hlc3 hj23
  have hj123 : seg1 1 = seg23 0 := by
    have hs1 : seg1 1 = H 0 (v 2) := by
      have hv2 : vec2 ((φ (H 0 (v 2))) 0) (v 2) = φ (H 0 (v 2)) := by
        nth_rw 2 [← hpl0.2]; exact vec2_eta _
      dsimp only [seg1]; rw [sub_self, zero_mul, one_mul, zero_add, hv2]; exact φ.left_inv hpl0.1
    have hs2 : seg23 0 = H 0 (v 2) := by
      dsimp only [seg23, seg2]; rw [if_pos (by norm_num), zero_div]
    exact hs1.trans hs2.symm
  have hlc123 := isLeafCurve_glue (c := (1 : ℝ) / 3) (by norm_num) hlc1 hlc23 hj123
  have heq : ∀ s, (if s ≤ (1 : ℝ) / 3 then seg1 (s / (1 / 3))
      else seg23 ((s - 1 / 3) / (1 - 1 / 3))) = tubeCurve φ ψ H h v s := by
    intro s
    by_cases h1 : s ≤ (1 : ℝ) / 3
    · simp only [if_pos h1, tubeCurve, seg1]; ring_nf
    · simp only [if_neg h1, tubeCurve, seg23]
      by_cases h2 : s ≤ (2 : ℝ) / 3
      · have h2' : (s - 1 / 3) / (1 - 1 / 3) ≤ (1 : ℝ) / 2 := by norm_num; linarith
        simp only [if_pos h2, if_pos h2', seg2]; ring_nf
      · have h2' : ¬ ((s - 1 / 3) / (1 - 1 / 3) ≤ (1 : ℝ) / 2) := by norm_num; linarith
        simp only [if_neg h2, if_neg h2', seg3]; ring_nf
  have hlc : IsLeafCurve F (tubeCurve φ ψ H h v) := by
    have hfun : (fun s => if s ≤ (1 : ℝ) / 3 then seg1 (s / (1 / 3))
        else seg23 ((s - 1 / 3) / (1 - 1 / 3))) = tubeCurve φ ψ H h v := funext heq
    rwa [hfun] at hlc123
  refine ⟨hlc, ?_, ?_⟩
  · simp [tubeCurve]
  · simp only [tubeCurve, show ¬ ((1 : ℝ) ≤ 1 / 3) by norm_num,
      show ¬ ((1 : ℝ) ≤ 2 / 3) by norm_num, ite_false]
    ring_nf

private lemma tubeCurve_has_tube {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {α : ℝ → M} {φ ψ : OpenPartialHomeomorph M Euc2}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ}
    (htb : IsHolonomyTube F α φ ψ ε H h) {v : Euc3}
    (hv : v ∈ chartBox ((φ (α 0)) 1) ε) :
    ∃ (δ : ℝ) (K : ℝ → ℝ → M),
      IsHolonomyTube F (tubeCurve φ ψ H h v) φ ψ δ K h := by
  set t₀ := (φ (α 0)) 1
  set t₁ := v 2
  rcases hv with ⟨hv0, hv1, hv2⟩
  let δ : ℝ := min (t₁ - (t₀ - ε)) ((t₀ + ε) - t₁) / 2
  have hδ : 0 < δ := half_pos (lt_min (by linarith [hv2.1]) (by linarith [hv2.2]))
  have hsub : Set.Ioo (t₁ - δ) (t₁ + δ) ⊆ Set.Ioo (t₀ - ε) (t₀ + ε) := fun t ht =>
    ⟨by have h2 : 2 * δ ≤ t₁ - (t₀ - ε) := by have := min_le_left (t₁ - (t₀ - ε)) ((t₀ + ε) - t₁); dsimp [δ]; linarith
        linarith [ht.1],
     by have h2 : 2 * δ ≤ (t₀ + ε) - t₁ := by have := min_le_right (t₁ - (t₀ - ε)) ((t₀ + ε) - t₁); dsimp [δ]; linarith
        linarith [ht.2]⟩
  have htc0 : (φ (tubeCurve φ ψ H h v 0)) 1 = t₁ := by
    rw [(tubeCurve_isLeafCurve F hφ hψ htb ⟨hv0, hv1, hv2⟩).2.1,
      φ.right_inv (vec2_mem_target hφ hv0 (htb.2.1 hv2))]
    rfl
  let K : ℝ → ℝ → M := fun s t => tubeCurve φ ψ H h (mkEuc3 (v 0) (v 1) t) s
  have hv_box : ∀ t ∈ Set.Ioo (t₁ - δ) (t₁ + δ), mkEuc3 (v 0) (v 1) t ∈ chartBox t₀ ε :=
    fun t ht => ⟨hv0, hv1, hsub ht⟩
  have hh_cont : ContinuousOn h (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
    have hH1 : ContinuousOn (fun t => H 1 t) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      htb.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
    have hc : ContinuousOn (fun t => (ψ (H 1 t)) 1) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      (contDiff_euc_apply 1).continuous.comp_continuousOn
        (ψ.continuousOn.comp hH1 fun t ht => (htb.2.2.2.2.2.2.2 t ht).1)
    exact hc.congr fun t ht => ((htb.2.2.2.2.2.2.2 t ht).2).symm
  refine ⟨δ, K, ?_⟩
  have hJ : Set.Ioo ((φ (tubeCurve φ ψ H h v 0)) 1 - δ) ((φ (tubeCurve φ ψ H h v 0)) 1 + δ) =
      Set.Ioo (t₁ - δ) (t₁ + δ) := by rw [htc0]
  refine ⟨hδ, by rw [hJ]; exact Set.Subset.trans hsub htb.2.1,
    by rw [hJ]; exact htb.2.2.1.mono_left hsub, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ]
    set J₁ := Set.Ioo (t₁ - δ) (t₁ + δ)
    have hH0c : ContinuousOn (fun t => (φ (H 0 t)) 0) J₁ :=
      (contDiff_euc_apply 0).continuous.comp_continuousOn
        (φ.continuousOn.comp (htb.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
          ⟨⟨le_rfl, zero_le_one⟩, hsub ht⟩) fun t ht => (htb.2.2.2.2.2.2.1 t (hsub ht)).1)
    have hH1c : ContinuousOn (fun t => (ψ (H 1 t)) 0) J₁ :=
      (contDiff_euc_apply 0).continuous.comp_continuousOn
        (ψ.continuousOn.comp (htb.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
          ⟨⟨zero_le_one, le_rfl⟩, hsub ht⟩) fun t ht => (htb.2.2.2.2.2.2.2 t (hsub ht)).1)
    let f1 : ℝ × ℝ → M := fun p =>
      φ.symm (vec2 ((1 - 3 * p.1) * v 0 + 3 * p.1 * (φ (H 0 p.2)) 0) p.2)
    let f2 : ℝ × ℝ → M := fun p => H (3 * p.1 - 1) p.2
    let f3 : ℝ × ℝ → M := fun p =>
      ψ.symm (vec2 ((3 - 3 * p.1) * (ψ (H 1 p.2)) 0 + (3 * p.1 - 2) * v 1) (h p.2))
    have hc1 : ContinuousOn f1 (Set.Icc 0 (1 / 3) ×ˢ J₁) := by
      refine φ.continuousOn_invFun.comp
        (continuous_vec2.comp_continuousOn (ContinuousOn.prodMk
          (ContinuousOn.add (by fun_prop)
            (ContinuousOn.mul (by fun_prop) (hH0c.comp continuousOn_snd fun p hp => hp.2)))
          continuousOn_snd)) fun p hp => ?_
      have hu : 3 * p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have ha0 := (map_mem_openSquare hφ (htb.2.2.2.2.2.2.1 p.2 (hsub hp.2)).1).1
      exact vec2_mem_target hφ (Ioo_convex hv0 ha0 hu) (htb.2.1 (hsub hp.2))
    have hc2 : ContinuousOn f2 (Set.Icc (1 / 3) (2 / 3) ×ˢ J₁) :=
      htb.2.2.2.1.comp (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prodMk
        continuousOn_snd) fun p hp =>
        ⟨⟨by change (0 : ℝ) ≤ 3 * p.1 - 1; linarith [hp.1.1],
          by change 3 * p.1 - 1 ≤ (1 : ℝ); linarith [hp.1.2]⟩, hsub hp.2⟩
    have hc3 : ContinuousOn f3 (Set.Icc (2 / 3) 1 ×ˢ J₁) := by
      refine ψ.continuousOn_invFun.comp
        (continuous_vec2.comp_continuousOn (ContinuousOn.prodMk
          (ContinuousOn.add
            (ContinuousOn.mul (by fun_prop) (hH1c.comp continuousOn_snd fun p hp => hp.2))
            (by fun_prop))
          ((hh_cont.mono hsub).comp continuousOn_snd fun p hp => hp.2))) fun p hp => ?_
      have hu : 3 * p.1 - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hb1 := (map_mem_openSquare hψ (htb.2.2.2.2.2.2.2 p.2 (hsub hp.2)).1).1
      have hconv := Ioo_convex hb1 hv1 hu
      have hrew : (3 - 3 * p.1) * (ψ (H 1 p.2)) 0 + (3 * p.1 - 2) * v 1 =
          (1 - (3 * p.1 - 2)) * (ψ (H 1 p.2)) 0 + (3 * p.1 - 2) * v 1 := by ring
      exact vec2_mem_target hψ (hrew ▸ hconv) (htb.2.2.1 (hsub hp.2))
    have hK1 : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 3) ×ˢ J₁, Function.uncurry K p = f1 p :=
      fun p hp => if_pos hp.1.2
    have hK2 : ∀ p ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3) ×ˢ J₁, Function.uncurry K p = f2 p := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      by_cases he : s = 1 / 3
      · rw [he]
        have hpl := htb.2.2.2.2.2.2.1 t (hsub ht)
        dsimp only [Function.uncurry, K, tubeCurve, f2]
        rw [if_pos le_rfl]
        have h1 : (1 - 3 * ((1 : ℝ) / 3)) * v 0 + 3 * ((1 : ℝ) / 3) * (φ (H 0 t)) 0 = (φ (H 0 t)) 0 := by ring
        have h2 : 3 * ((1 : ℝ) / 3) - 1 = 0 := by ring
        have hv2 : vec2 ((φ (H 0 t)) 0) t = φ (H 0 t) := by nth_rw 2 [← hpl.2]; exact vec2_eta _
        simp only [mkEuc3_zero, mkEuc3_two, h1, h2]
        rw [hv2, φ.left_inv hpl.1]
      · have hgt : (1 : ℝ) / 3 < s := lt_of_le_of_ne hs.1 (Ne.symm he)
        dsimp only [Function.uncurry, K, tubeCurve, f2]
        rw [if_neg (not_le_of_gt hgt), if_pos hs.2, mkEuc3_two]
    have hK3 : ∀ p ∈ Set.Icc ((2 : ℝ) / 3) 1 ×ˢ J₁, Function.uncurry K p = f3 p := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hn1 : ¬ (s ≤ (1 : ℝ) / 3) := by linarith [hs.1]
      by_cases he : s = 2 / 3
      · rw [he]
        have hpl := htb.2.2.2.2.2.2.2 t (hsub ht)
        dsimp only [Function.uncurry, K, tubeCurve, f3]
        rw [if_neg (by norm_num), if_pos le_rfl]
        have h1 : (3 - 3 * ((2 : ℝ) / 3)) * (ψ (H 1 t)) 0 + (3 * ((2 : ℝ) / 3) - 2) * v 1 = (ψ (H 1 t)) 0 := by ring
        have h2 : 3 * ((2 : ℝ) / 3) - 1 = 1 := by ring
        simp only [mkEuc3_two, h1, h2]
        rw [← hpl.2, vec2_eta, ψ.left_inv hpl.1]
      · have hgt : (2 : ℝ) / 3 < s := lt_of_le_of_ne hs.1 (Ne.symm he)
        dsimp only [Function.uncurry, K, tubeCurve, f3]
        rw [if_neg hn1, if_neg (not_le_of_gt hgt), mkEuc3_one, mkEuc3_two]
    have hK1c := hc1.congr hK1
    have hK2c := hc2.congr hK2
    have hK3c := hc3.congr hK3
    -- First glue [0, 1/3] and [1/3, 2/3], then [2/3, 1]
    have hglue : ∀ {a b c : ℝ}, ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ J₁) →
        ContinuousOn (Function.uncurry K) (Set.Icc b c ×ˢ J₁) →
        ContinuousOn (Function.uncurry K) (Set.Icc a c ×ˢ J₁) := by
      intro a b c hL hR ⟨s, t⟩ ⟨hs, ht⟩
      rcases lt_trichotomy s b with hlt | rfl | hgt
      · exact (hL (s, t) ⟨⟨hs.1, hlt.le⟩, ht⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset
            (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, trivial⟩))
            fun p hp => ⟨⟨hp.1.1.1, hp.2.1.le⟩, hp.1.2⟩)
      · intro U hU
        rcases mem_nhdsWithin.mp (hL (s, t) ⟨⟨hs.1, le_rfl⟩, ht⟩ hU) with ⟨V₁, hV₁, hm₁, hs₁⟩
        rcases mem_nhdsWithin.mp (hR (s, t) ⟨⟨le_rfl, hs.2⟩, ht⟩ hU) with ⟨V₂, hV₂, hm₂, hs₂⟩
        refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hm₁, hm₂⟩, fun p hp => ?_⟩
        rcases le_or_gt p.1 s with hle | hgt
        · exact hs₁ ⟨hp.1.1, ⟨hp.2.1.1, hle⟩, hp.2.2⟩
        · exact hs₂ ⟨hp.1.2, ⟨hgt.le, hp.2.1.2⟩, hp.2.2⟩
      · exact (hR (s, t) ⟨⟨hgt.le, hs.2⟩, ht⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset
            (inter_mem_nhdsWithin _ ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hgt, trivial⟩))
            fun p hp => ⟨⟨hp.2.1.le, hp.1.1.2⟩, hp.1.2⟩)
    exact hglue (hglue hK1c hK2c) hK3c
  · rw [htc0]; intro s _
    have hv_eta : mkEuc3 (v 0) (v 1) t₁ = v := by ext i; fin_cases i <;> rfl
    simp [K, hv_eta]
  · rw [hJ]; intro t ht
    exact (tubeCurve_isLeafCurve F hφ hψ htb (hv_box t ht)).1
  · rw [hJ]; intro t ht
    have h0eq := (tubeCurve_isLeafCurve F hφ hψ htb (hv_box t ht)).2.1
    have hvt := vec2_mem_target hφ hv0 (htb.2.1 (hsub ht))
    exact ⟨by simpa [K, h0eq] using φ.map_target hvt, by simp [K, h0eq, φ.right_inv hvt]⟩
  · rw [hJ]; intro t ht
    have h1eq := (tubeCurve_isLeafCurve F hφ hψ htb (hv_box t ht)).2.2
    have hvt := vec2_mem_target hψ hv1 (htb.2.2.1 (hsub ht))
    exact ⟨by simpa [K, h1eq] using ψ.map_target hvt, by simp [K, h1eq, ψ.right_inv hvt]⟩

/-- Chart-independence of `SameHolonomy`: equality of holonomy germs holds in every pair of
distinguished charts containing the endpoints. -/
private lemma sameHolonomy_forall_charts {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {α β : LeafCurve F} (hsh : SameHolonomy F α β)
    {φ' ψ' : OpenPartialHomeomorph M Euc2} (hφ' : φ' ∈ F.charts) (hψ' : ψ' ∈ F.charts)
    (h0' : α.1 0 ∈ φ'.source) (h1' : α.1 1 ∈ ψ'.source)
    {ε₁' ε₂' : ℝ} {H₁' H₂' : ℝ → ℝ → M} {h₁' h₂' : ℝ → ℝ}
    (ht₁' : IsHolonomyTube F α.1 φ' ψ' ε₁' H₁' h₁')
    (ht₂' : IsHolonomyTube F β.1 φ' ψ' ε₂' H₂' h₂') :
    h₁' =ᶠ[𝓝 ((φ' (α.1 0)) 1)] h₂' := by
  rcases hsh with ⟨he0, he1, φ, hφ, ψ, hψ, h0, h1, ε₁, ε₂, H₁, H₂, h₁, h₂, ht₁, ht₂, hgerm⟩
  -- Conjugate any tube `(ε, H, h)` from `φ` to `ψ` into a tube from `φ'` to `ψ'`
  have hconj : ∀ (γ : LeafCurve F) (hγ0 : γ.1 0 = α.1 0) (hγ1 : γ.1 1 = α.1 1)
      {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ},
      IsHolonomyTube F γ.1 φ ψ ε H h →
      ∀ {ε' : ℝ} {H' : ℝ → ℝ → M} {h' : ℝ → ℝ},
      IsHolonomyTube F γ.1 φ' ψ' ε' H' h' →
      ∀ᶠ t' in 𝓝 ((φ' (α.1 0)) 1),
        h' t' = (ψ' (ψ.symm (vec2 ((ψ (α.1 1)) 0)
          (h ((φ (φ'.symm (vec2 ((φ' (α.1 0)) 0) t'))) 1))))) 1 := by
    intro γ hγ0 hγ1 ε H h htb ε' H' h' htb'
    set a₀' := (φ' (α.1 0)) 0
    set t₀' := (φ' (α.1 0)) 1
    set t₀ := (φ (α.1 0)) 1
    set b₁ := (ψ (α.1 1)) 0
    set b₁' := (ψ' (α.1 1)) 0
    have h0'sq := map_mem_openSquare hφ' h0'
    have h1sq := map_mem_openSquare hψ h1
    let τ₀ : ℝ → ℝ := fun t' => (φ (φ'.symm (vec2 a₀' t'))) 1
    let τ₁ : ℝ → ℝ := fun s => (ψ' (ψ.symm (vec2 b₁ s))) 1
    have hτ₀_t₀' : τ₀ t₀' = t₀ := by simp [τ₀, a₀', t₀', t₀, vec2_eta, φ'.left_inv h0']
    have hJ : Set.Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝 t₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [htb.1], by linarith [htb.1]⟩
    have hφ'src : ∀ᶠ t' in 𝓝 t₀',
        t' ∈ Set.Ioo (-1 : ℝ) 1 ∧ φ'.symm (vec2 a₀' t') ∈ φ.source := by
      have hc : ContinuousAt (fun t' => φ'.symm (vec2 a₀' t')) t₀' :=
        (φ'.continuousOn_invFun.continuousAt
          (φ'.open_target.mem_nhds (vec2_mem_target hφ' h0'sq.1 h0'sq.2))).comp
          ((cont_vec2 (by fun_prop) (by fun_prop))).continuousAt
      have hval : φ'.symm (vec2 a₀' t₀') = α.1 0 := by simp [a₀', t₀', vec2_eta, φ'.left_inv h0']
      filter_upwards [isOpen_Ioo.mem_nhds h0'sq.2, hc.tendsto (φ.open_source.mem_nhds (hval.symm ▸ h0))]
        with t' h1t h2t
      exact ⟨h1t, h2t⟩
    have hτ₀_ca : ContinuousAt τ₀ t₀' := by
      rcases Metric.mem_nhds_iff.mp hφ'src with ⟨r, hr, hbr⟩
      have hc : ContinuousOn τ₀ (Metric.ball t₀' r) :=
        (contDiff_euc_apply 1).continuous.comp_continuousOn
          (φ.continuousOn.comp
            (φ'.continuousOn_invFun.comp ((cont_vec2 (by fun_prop) (by fun_prop))).continuousOn
              fun t' ht' => vec2_mem_target hφ' h0'sq.1 (hbr ht').1)
            fun t' ht' => (hbr ht').2)
      exact hc.continuousAt (Metric.ball_mem_nhds t₀' hr)
    have hh_cont : ContinuousAt h t₀ := by
      have htb_J : Set.Ioo ((φ (γ.1 0)) 1 - ε) ((φ (γ.1 0)) 1 + ε) = Set.Ioo (t₀ - ε) (t₀ + ε) := by
        rw [hγ0]
      have hH1 : ContinuousOn (fun t => H 1 t) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
        (htb_J ▸ htb.2.2.2.1).comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
      have hc : ContinuousOn h (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
        ((contDiff_euc_apply 1).continuous.comp_continuousOn
          (ψ.continuousOn.comp hH1 fun t ht => (htb.2.2.2.2.2.2.2 t (htb_J.symm ▸ ht)).1)).congr
          fun t ht => ((htb.2.2.2.2.2.2.2 t (htb_J.symm ▸ ht)).2).symm
      exact hc.continuousAt hJ
    have hh_t₀ : h t₀ = (ψ (α.1 1)) 1 := by
      have ht₀m : t₀ ∈ Set.Ioo ((φ (γ.1 0)) 1 - ε) ((φ (γ.1 0)) 1 + ε) := by
        rw [hγ0]; exact ⟨by linarith [htb.1], by linarith [htb.1]⟩
      have hpl := (htb.2.2.2.2.2.2.2 t₀ ht₀m).2
      have hHt₀ : H 1 t₀ = α.1 1 := by
        have := htb.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩; rwa [hγ0, hγ1] at this
      exact (hHt₀ ▸ hpl).symm
    have hψsrc : ∀ᶠ t' in 𝓝 t₀',
        τ₀ t' ∈ Set.Ioo (t₀ - ε) (t₀ + ε) ∧
        ψ.symm (vec2 b₁ (h (τ₀ t'))) ∈ ψ'.source := by
      have hca : ContinuousAt (fun s => ψ.symm (vec2 b₁ s)) (h t₀) :=
        (ψ.continuousOn_invFun.continuousAt
          (ψ.open_target.mem_nhds (vec2_mem_target hψ h1sq.1 (hh_t₀ ▸ h1sq.2)))).comp
          ((cont_vec2 (by fun_prop) (by fun_prop))).continuousAt
      have hh_ca' : ContinuousAt h (τ₀ t₀') := by rwa [hτ₀_t₀']
      have hca' : ContinuousAt (fun s => ψ.symm (vec2 b₁ s)) (h (τ₀ t₀')) := by rwa [hτ₀_t₀']
      have hcomp : ContinuousAt (fun t' => ψ.symm (vec2 b₁ (h (τ₀ t')))) t₀' :=
        ContinuousAt.comp (g := fun s => ψ.symm (vec2 b₁ s)) hca' (ContinuousAt.comp hh_ca' hτ₀_ca)
      have hval : ψ.symm (vec2 b₁ (h (τ₀ t₀'))) = α.1 1 := by
        simp [hτ₀_t₀', hh_t₀, b₁, vec2_eta, ψ.left_inv h1]
      have hJ'ev : ∀ᶠ t' in 𝓝 t₀', τ₀ t' ∈ Set.Ioo (t₀ - ε) (t₀ + ε) :=
        hτ₀_ca.tendsto (by rw [hτ₀_t₀']; exact hJ)
      have hψ'ev : ∀ᶠ t' in 𝓝 t₀', ψ.symm (vec2 b₁ (h (τ₀ t'))) ∈ ψ'.source :=
        hcomp.tendsto (ψ'.open_source.mem_nhds (by rw [hval]; exact h1'))
      exact hJ'ev.and hψ'ev
    rcases Metric.mem_nhds_iff.mp (hφ'src.and hψsrc) with ⟨δ, hδ, hbδ⟩
    let J' := Set.Ioo (t₀' - δ) (t₀' + δ)
    have hJ' : ∀ t' ∈ J', (t' ∈ Set.Ioo (-1 : ℝ) 1 ∧ φ'.symm (vec2 a₀' t') ∈ φ.source) ∧
        (τ₀ t' ∈ Set.Ioo (t₀ - ε) (t₀ + ε) ∧ ψ.symm (vec2 b₁ (h (τ₀ t'))) ∈ ψ'.source) :=
      fun t' ht' => hbδ (by rwa [Real.ball_eq_Ioo])
    let K : ℝ → ℝ → M := fun s t' =>
      tubeCurve φ ψ H h (mkEuc3 ((φ (φ'.symm (vec2 a₀' t'))) 0) b₁ (τ₀ t')) s
    have hbox : ∀ t' ∈ J',
        mkEuc3 ((φ (φ'.symm (vec2 a₀' t'))) 0) b₁ (τ₀ t') ∈ chartBox ((φ (γ.1 0)) 1) ε := by
      intro t' ht'
      rcases hJ' t' ht' with ⟨⟨_, hφs⟩, ⟨hτJ, _⟩⟩
      exact ⟨(map_mem_openSquare hφ hφs).1, h1sq.1, by rwa [hγ0]⟩
    -- Note `K · t₀'` is `tubeCurve` at `(a₀, b₁, t₀)` (a reparameterization of `γ`)
    let γ_rep : LeafCurve F :=
      ⟨fun s => K s t₀', (tubeCurve_isLeafCurve F hφ hψ htb (hbox t₀' ⟨by linarith, by linarith⟩)).1⟩
    have hK_tube : IsHolonomyTube F γ_rep.1 φ' ψ' δ K (fun t' => τ₁ (h (τ₀ t'))) := by
      have hK0 : ∀ t' ∈ J', K 0 t' = φ'.symm (vec2 a₀' t') := fun t' ht' => by
        rcases hJ' t' ht' with ⟨⟨_, hφs⟩, _⟩
        dsimp only [K]; rw [(tubeCurve_isLeafCurve F hφ hψ htb (hbox t' ht')).2.1]
        simp [τ₀, vec2_eta, φ.left_inv hφs]
      have hK1 : ∀ t' ∈ J', K 1 t' = ψ.symm (vec2 b₁ (h (τ₀ t'))) := fun t' ht' => by
        dsimp only [K]; rw [(tubeCurve_isLeafCurve F hφ hψ htb (hbox t' ht')).2.2]; rfl
      have ht₀'_J' : t₀' ∈ J' := ⟨by linarith, by linarith⟩
      have hγr0 : (φ' (γ_rep.1 0)) 1 = t₀' := by
        show (φ' (K 0 t₀')) 1 = t₀'
        rw [hK0 t₀' ht₀'_J', φ'.right_inv (vec2_mem_target hφ' h0'sq.1 h0'sq.2)]; rfl
      have hJe : Set.Ioo ((φ' (γ_rep.1 0)) 1 - δ) ((φ' (γ_rep.1 0)) 1 + δ) = J' := by rw [hγr0]
      refine ⟨hδ, hJe.symm ▸ fun t' ht' => (hJ' t' ht').1.1,
        hJe.symm ▸ fun t' ht' => (map_mem_openSquare hψ' (hJ' t' ht').2.2).2,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hJe]
        have htb_J : Set.Ioo ((φ (γ.1 0)) 1 - ε) ((φ (γ.1 0)) 1 + ε) = Set.Ioo (t₀ - ε) (t₀ + ε) := by
          rw [hγ0]
        have hφc : ContinuousOn (fun t' => φ (φ'.symm (vec2 a₀' t'))) J' :=
          φ.continuousOn.comp
            (φ'.continuousOn_invFun.comp ((cont_vec2 (by fun_prop) (by fun_prop))).continuousOn
              fun t' ht' => vec2_mem_target hφ' h0'sq.1 (hJ' t' ht').1.1)
            fun t' ht' => (hJ' t' ht').1.2
        have hτc : ContinuousOn τ₀ J' := (contDiff_euc_apply 1).continuous.comp_continuousOn hφc
        have ha0c : ContinuousOn (fun t' => (φ (φ'.symm (vec2 a₀' t'))) 0) J' :=
          (contDiff_euc_apply 0).continuous.comp_continuousOn hφc
        -- Obtain joint continuity of `tubeCurve` from `tubeCurve_has_tube` at `(a₀, b₁, t₀)`
        have hH0c : ContinuousOn (fun t' => (φ (H 0 (τ₀ t'))) 0) J' :=
          (contDiff_euc_apply 0).continuous.comp_continuousOn
            (φ.continuousOn.comp ((htb_J ▸ htb.2.2.2.1).comp
              (continuousOn_const.prodMk hτc) fun t' ht' =>
                ⟨⟨le_rfl, zero_le_one⟩, (hJ' t' ht').2.1⟩)
              fun t' ht' => (htb.2.2.2.2.2.2.1 _ (htb_J.symm ▸ (hJ' t' ht').2.1)).1)
        have hH1c : ContinuousOn (fun t' => ψ (H 1 (τ₀ t'))) J' :=
          ψ.continuousOn.comp ((htb_J ▸ htb.2.2.2.1).comp
            (continuousOn_const.prodMk hτc) fun t' ht' =>
              ⟨⟨zero_le_one, le_rfl⟩, (hJ' t' ht').2.1⟩)
            fun t' ht' => (htb.2.2.2.2.2.2.2 _ (htb_J.symm ▸ (hJ' t' ht').2.1)).1
        have hhc : ContinuousOn (fun t' => h (τ₀ t')) J' :=
          ((contDiff_euc_apply 1).continuous.comp_continuousOn hH1c).congr fun t' ht' =>
            ((htb.2.2.2.2.2.2.2 _ (htb_J.symm ▸ (hJ' t' ht').2.1)).2).symm
        have hc1 : ContinuousOn (Function.uncurry K) (Set.Icc 0 (1 / 3) ×ˢ J') := by
          refine (φ.continuousOn_invFun.comp
            (continuous_vec2.comp_continuousOn (ContinuousOn.prodMk
              (ContinuousOn.add
                (ContinuousOn.mul (by fun_prop) (ha0c.comp continuousOn_snd fun p hp => hp.2))
                (ContinuousOn.mul (by fun_prop) (hH0c.comp continuousOn_snd fun p hp => hp.2)))
              (hτc.comp continuousOn_snd fun p hp => hp.2))) fun p hp => ?_).congr
            fun p hp => if_pos hp.1.2
          have hb := hbox p.2 hp.2
          have haH := (map_mem_openSquare hφ (htb.2.2.2.2.2.2.1 _ hb.2.2).1).1
          exact vec2_mem_target hφ
            (Ioo_convex hb.1 haH ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (htb.2.1 hb.2.2)
        have hc2 : ContinuousOn (Function.uncurry K) (Set.Icc (1 / 3) (2 / 3) ×ˢ J') := by
          have hHc : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)) := by
            rw [← htb_J]; exact htb.2.2.2.1
          refine (hHc.comp
            (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prodMk
              (hτc.comp continuousOn_snd fun p hp => hp.2))
            fun p hp => ⟨⟨by change (0 : ℝ) ≤ 3 * p.1 - 1; linarith [hp.1.1],
              by change 3 * p.1 - 1 ≤ (1 : ℝ); linarith [hp.1.2]⟩,
              (hJ' p.2 hp.2).2.1⟩).congr ?_
          rintro ⟨s, t'⟩ ⟨hs, ht'⟩
          by_cases he : s = 1 / 3
          · rw [he]
            have hpl := htb.2.2.2.2.2.2.1 _ (hbox t' ht').2.2
            dsimp only [Function.uncurry, K, tubeCurve]; rw [if_pos le_rfl]
            have h2 : 3 * ((1 : ℝ) / 3) - 1 = 0 := by ring
            simp only [mkEuc3_zero, mkEuc3_two]
            have h1 : (1 - 3 * ((1 : ℝ) / 3)) * (φ (φ'.symm (vec2 a₀' t'))) 0 +
                3 * ((1 : ℝ) / 3) * (φ (H 0 (τ₀ t'))) 0 = (φ (H 0 (τ₀ t'))) 0 := by ring
            have hpl1 : H 0 (τ₀ t') ∈ φ.source := hpl.1
            have hpl2 : (φ (H 0 (τ₀ t'))) 1 = τ₀ t' := hpl.2
            have hv2 : vec2 ((φ (H 0 (τ₀ t'))) 0) (τ₀ t') = φ (H 0 (τ₀ t')) := by
              nth_rw 2 [← hpl2]; exact vec2_eta _
            change φ.symm (vec2 ((1 - 3 * ((1 : ℝ) / 3)) * (φ (φ'.symm (vec2 a₀' t'))) 0 +
              3 * ((1 : ℝ) / 3) * (φ (H 0 (τ₀ t'))) 0) (τ₀ t')) =
              H (3 * ((1 : ℝ) / 3) - 1) (τ₀ t')
            rw [h1, h2, hv2, φ.left_inv hpl1]
          · dsimp only [Function.uncurry, K, tubeCurve]
            rw [if_neg (not_le_of_gt (lt_of_le_of_ne hs.1 (Ne.symm he))), if_pos hs.2]; rfl
        have hc3 : ContinuousOn (Function.uncurry K) (Set.Icc (2 / 3) 1 ×ˢ J') := by
          let f3 : ℝ × ℝ → M := fun p => ψ.symm (vec2
            ((3 - 3 * p.1) * (ψ (H 1 (τ₀ p.2))) 0 + (3 * p.1 - 2) * b₁) (h (τ₀ p.2)))
          have hf3 : ContinuousOn f3 (Set.Icc (2 / 3) 1 ×ˢ J') :=
            ψ.continuousOn_invFun.comp
              (continuous_vec2.comp_continuousOn (ContinuousOn.prodMk
                (ContinuousOn.add
                  (ContinuousOn.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_fst))
                    (((contDiff_euc_apply 0).continuous.comp_continuousOn hH1c).comp
                      continuousOn_snd fun p hp => hp.2))
                  (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).mul continuousOn_const))
                (hhc.comp continuousOn_snd fun p hp => hp.2))) fun p hp => by
              have hb := hbox p.2 hp.2
              have hbH := (map_mem_openSquare hψ (htb.2.2.2.2.2.2.2 _ hb.2.2).1).1
              have hs1 : (2 : ℝ) / 3 ≤ p.1 := hp.1.1
              have hs2 : p.1 ≤ 1 := hp.1.2
              have hconv : (1 - (3 * p.1 - 2)) * (ψ (H 1 (τ₀ p.2))) 0 + (3 * p.1 - 2) * b₁ ∈
                  Set.Ioo (-1 : ℝ) 1 :=
                Ioo_convex (u := 3 * p.1 - 2) hbH hb.2.1 ⟨by linarith, by linarith⟩
              have hrew : (3 - 3 * p.1) * (ψ (H 1 (τ₀ p.2))) 0 + (3 * p.1 - 2) * b₁ =
                  (1 - (3 * p.1 - 2)) * (ψ (H 1 (τ₀ p.2))) 0 + (3 * p.1 - 2) * b₁ := by ring
              exact vec2_mem_target hψ (hrew ▸ hconv) (htb.2.2.1 hb.2.2)
          refine hf3.congr ?_
          rintro ⟨s, t'⟩ ⟨hs, ht'⟩
          have hs1 : (2 : ℝ) / 3 ≤ s := hs.1
          have hn1 : ¬ (s ≤ (1 : ℝ) / 3) := by linarith
          by_cases he : s = 2 / 3
          · rw [he]
            have hpl1 : H 1 (τ₀ t') ∈ ψ.source := (htb.2.2.2.2.2.2.2 _ (hbox t' ht').2.2).1
            have hpl2 : (ψ (H 1 (τ₀ t'))) 1 = h (τ₀ t') :=
              (htb.2.2.2.2.2.2.2 _ (hbox t' ht').2.2).2
            have hv2 : vec2 ((ψ (H 1 (τ₀ t'))) 0) (h (τ₀ t')) = ψ (H 1 (τ₀ t')) := by
              rw [← hpl2]; exact vec2_eta _
            have h1 : (3 - 3 * ((2 : ℝ) / 3)) * (ψ (H 1 (τ₀ t'))) 0 +
                (3 * ((2 : ℝ) / 3) - 2) * b₁ = (ψ (H 1 (τ₀ t'))) 0 := by ring
            have h2 : 3 * ((2 : ℝ) / 3) - 1 = 1 := by ring
            dsimp only [f3, Function.uncurry, K, tubeCurve]
            rw [if_neg (by norm_num), if_pos le_rfl, mkEuc3_two, h1, h2, hv2, ψ.left_inv hpl1]
          · dsimp only [f3, Function.uncurry, K, tubeCurve]
            rw [if_neg hn1, if_neg (not_le_of_gt (lt_of_le_of_ne hs1 (Ne.symm he))),
              mkEuc3_one, mkEuc3_two]
        have hgl : ∀ {a b c : ℝ}, ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ J') →
            ContinuousOn (Function.uncurry K) (Set.Icc b c ×ˢ J') →
            ContinuousOn (Function.uncurry K) (Set.Icc a c ×ˢ J') := by
          intro a b c hL hR ⟨s, t'⟩ ⟨hs, ht'⟩
          rcases lt_trichotomy s b with hlt | rfl | hgt
          · exact (hL (s, t') ⟨⟨hs.1, hlt.le⟩, ht'⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset
                (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, trivial⟩))
                fun p hp => ⟨⟨hp.1.1.1, hp.2.1.le⟩, hp.1.2⟩)
          · intro U hU
            rcases mem_nhdsWithin.mp (hL (s, t') ⟨⟨hs.1, le_rfl⟩, ht'⟩ hU) with ⟨V₁, hV₁, hm₁, hs₁⟩
            rcases mem_nhdsWithin.mp (hR (s, t') ⟨⟨le_rfl, hs.2⟩, ht'⟩ hU) with ⟨V₂, hV₂, hm₂, hs₂⟩
            refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hm₁, hm₂⟩, fun p hp => ?_⟩
            rcases le_or_gt p.1 s with hle | hgt
            · exact hs₁ ⟨hp.1.1, ⟨hp.2.1.1, hle⟩, hp.2.2⟩
            · exact hs₂ ⟨hp.1.2, ⟨hgt.le, hp.2.1.2⟩, hp.2.2⟩
          · exact (hR (s, t') ⟨⟨hgt.le, hs.2⟩, ht'⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset
                (inter_mem_nhdsWithin _ ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hgt, trivial⟩))
                fun p hp => ⟨⟨hp.2.1.le, hp.1.1.2⟩, hp.1.2⟩)
        exact hgl (hgl hc1 hc2) hc3
      · rw [hγr0]; intro s _; rfl
      · rw [hJe]; intro t' ht'
        exact (tubeCurve_isLeafCurve F hφ hψ htb (hbox t' ht')).1
      · rw [hJe]; intro t' ht'
        have hvt := vec2_mem_target hφ' h0'sq.1 (hJ' t' ht').1.1
        exact ⟨(hK0 t' ht').symm ▸ φ'.map_target hvt, by rw [hK0 t' ht', φ'.right_inv hvt]; rfl⟩
      · rw [hJe]; intro t' ht'
        exact ⟨(hK1 t' ht').symm ▸ (hJ' t' ht').2.2, by rw [hK1 t' ht']⟩
    -- Also reparameterize `H'` with the exact same piecewise-linear map to get a tube of `γ_rep` with `h'`!
    let rep : ℝ → Set.Icc (0 : ℝ) 1 := fun s => Set.projIcc 0 1 zero_le_one (3 * s - 1)
    have hrep_c : Continuous rep := continuous_projIcc.comp (by fun_prop)
    have hγ_rep_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ_rep.1 s = γ.1 (rep s) := by
      intro s hs
      have hH0_0 : H 0 t₀ = α.1 0 := by
        have := htb.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩; rwa [hγ0] at this
      have hH1_0 : H 1 t₀ = α.1 1 := by
        have := htb.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩; rwa [hγ0, hγ1] at this
      have hφ'_0 : φ'.symm (vec2 a₀' t₀') = α.1 0 := by simp [a₀', t₀', vec2_eta, φ'.left_inv h0']
      change K s t₀' = γ.1 (rep s)
      dsimp only [K, tubeCurve]
      split_ifs with hle1 hle2
      · have hr0 : (rep s : ℝ) = 0 :=
          congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (show 3 * s - 1 ≤ 0 by linarith))
        simp only [mkEuc3_zero, mkEuc3_two, hr0, hγ0, hφ'_0, hτ₀_t₀', hH0_0]
        have hcomb : (1 - 3 * s) * (φ (α.1 0)) 0 + 3 * s * (φ (α.1 0)) 0 = (φ (α.1 0)) 0 := by ring
        rw [hcomb]; simp [t₀, vec2_eta, φ.left_inv h0]
      · have hmid : 3 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hrm : (rep s : ℝ) = 3 * s - 1 :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmid)
        simp only [mkEuc3_two, hrm, hτ₀_t₀']
        have := htb.2.2.2.2.1 (3 * s - 1) hmid; rwa [hγ0] at this
      · have hr1 : (rep s : ℝ) = 1 :=
          congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 3 * s - 1 by linarith))
        simp only [mkEuc3_one, mkEuc3_two, hr1, hγ1, hτ₀_t₀', hH1_0, hh_t₀]
        have hcomb : (3 - 3 * s) * b₁ + (3 * s - 2) * b₁ = b₁ := by ring
        rw [hcomb]; simp [b₁, vec2_eta, ψ.left_inv h1]
    let K' : ℝ → ℝ → M := fun s t' => H' (rep s) t'
    have hrep0 : (rep 0 : ℝ) = 0 :=
      congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (by norm_num))
    have hrep1 : (rep 1 : ℝ) = 1 :=
      congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by norm_num))
    have hγr0_eq : γ_rep.1 0 = γ.1 0 := by
      rw [hγ_rep_eq 0 ⟨le_rfl, zero_le_one⟩, hrep0]
    have hγr1_eq : γ_rep.1 1 = γ.1 1 := by
      rw [hγ_rep_eq 1 ⟨zero_le_one, le_rfl⟩, hrep1]
    have hK'_tube : IsHolonomyTube F γ_rep.1 φ' ψ' ε' K' h' := by
      refine ⟨htb'.1, hγr0_eq.symm ▸ htb'.2.1, hγr0_eq.symm ▸ htb'.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hγr0_eq]
        exact htb'.2.2.2.1.comp ((continuous_subtype_val.comp (hrep_c.comp continuous_fst)).prodMk
          continuous_snd).continuousOn fun p hp => ⟨(rep p.1).2, hp.2⟩
      · rw [hγr0_eq]; intro s hs
        change H' (rep s) ((φ' (γ.1 0)) 1) = γ_rep.1 s
        rw [htb'.2.2.2.2.1 (rep s) (rep s).2, hγ_rep_eq s hs]
      · rw [hγr0_eq]; intro t' ht'
        exact isLeafCurve_reparam (htb'.2.2.2.2.2.1 t' ht')
          (continuous_subtype_val.comp hrep_c).continuousOn fun s _ => (rep s).2
      · rw [hγr0_eq]; intro t' ht'
        change H' (rep 0) t' ∈ plaque φ' t'; rw [hrep0]; exact htb'.2.2.2.2.2.2.1 t' ht'
      · rw [hγr0_eq]; intro t' ht'
        change H' (rep 1) t' ∈ plaque ψ' (h' t'); rw [hrep1]; exact htb'.2.2.2.2.2.2.2 t' ht'
    have huniq := holonomyTube_germ_unique F γ_rep hφ' hψ'
      (hγr0_eq.symm ▸ hγ0.symm ▸ h0') (hγr1_eq.symm ▸ hγ1.symm ▸ h1') hK'_tube hK_tube
    rwa [hγr0_eq, hγ0] at huniq
  have hc1 := hconj α rfl rfl ht₁ ht₁'
  have hc2 := hconj β he0.symm he1.symm ht₂ ht₂'
  -- Also `τ₀` tends to `(φ (α 0)) 1`, where `h₁ =ᶠ h₂`
  set a₀' := (φ' (α.1 0)) 0
  set t₀' := (φ' (α.1 0)) 1
  have h0'sq := map_mem_openSquare hφ' h0'
  have hτ₀_ca : ContinuousAt (fun t' => (φ (φ'.symm (vec2 a₀' t'))) 1) t₀' := by
    have hval : φ'.symm (vec2 a₀' t₀') = α.1 0 := by simp [a₀', t₀', vec2_eta, φ'.left_inv h0']
    exact (contDiff_euc_apply 1).continuous.continuousAt.comp
      ((φ.continuousAt (hval.symm ▸ h0)).comp
        ((φ'.continuousOn_invFun.continuousAt
          (φ'.open_target.mem_nhds (vec2_mem_target hφ' h0'sq.1 h0'sq.2))).comp
          ((cont_vec2 (by fun_prop) (by fun_prop))).continuousAt))
  have hτ₀_val : (φ (φ'.symm (vec2 a₀' t₀'))) 1 = (φ (α.1 0)) 1 := by
    simp [a₀', t₀', vec2_eta, φ'.left_inv h0']
  have h12 : ∀ᶠ t' in 𝓝 t₀',
      h₁ ((φ (φ'.symm (vec2 a₀' t'))) 1) = h₂ ((φ (φ'.symm (vec2 a₀' t'))) 1) :=
    hτ₀_ca.tendsto (hτ₀_val.symm ▸ hgerm)
  filter_upwards [hc1, hc2, h12] with t' e1 e2 e12
  rw [e1, e2, e12]

private lemma sameHolonomy_equivalence {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) : Equivalence (SameHolonomy F) where
  refl α := by
    rcases F.covers (α.1 0) with ⟨φ, hφ, h0⟩
    rcases F.covers (α.1 1) with ⟨ψ, hψ, h1⟩
    rcases holonomyTube_exists F α hφ hψ h0 h1 with ⟨ε, H, h, htb⟩
    exact ⟨rfl, rfl, φ, hφ, ψ, hψ, h0, h1, ε, ε, H, H, h, h, htb, htb, Filter.EventuallyEq.rfl⟩
  symm := by
    rintro α β ⟨he0, he1, φ, hφ, ψ, hψ, h0, h1, ε₁, ε₂, H₁, H₂, h₁, h₂, ht₁, ht₂, hgerm⟩
    exact ⟨he0.symm, he1.symm, φ, hφ, ψ, hψ, he0 ▸ h0, he1 ▸ h1,
      ε₂, ε₁, H₂, H₁, h₂, h₁, ht₂, ht₁, he0 ▸ hgerm.symm⟩
  trans := by
    intro α β γ hab hbc
    rcases hab with ⟨he0, he1, φ, hφ, ψ, hψ, h0, h1, ε₁, ε₂, H₁, H₂, h₁, h₂, ht₁, ht₂, hg12⟩
    rcases holonomyTube_exists F γ hφ hψ (hbc.1 ▸ he0 ▸ h0) (hbc.2.1 ▸ he1 ▸ h1) with
      ⟨ε₃, H₃, h₃, ht₃⟩
    have hg23 := sameHolonomy_forall_charts F hbc hφ hψ (he0 ▸ h0) (he1 ▸ h1) ht₂ ht₃
    rw [← he0] at hg23
    exact ⟨he0.trans hbc.1, he1.trans hbc.2.1, φ, hφ, ψ, hψ, h0, h1,
      ε₁, ε₃, H₁, H₃, h₁, h₃, ht₁, ht₃, hg12.trans hg23⟩

private lemma quot_sameHolonomy_eq_iff {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α β : LeafCurve F) :
    Quot.mk (SameHolonomy F) α = Quot.mk (SameHolonomy F) β ↔ SameHolonomy F α β :=
  ⟨fun h => EqvGen_to_rel (sameHolonomy_equivalence F) (Quot.eqvGen_exact h), Quot.sound⟩

private lemma tubeCurve_center_sameHolonomy {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (α : LeafCurve F) {φ ψ : OpenPartialHomeomorph M Euc2}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) (h0 : α.1 0 ∈ φ.source) (h1 : α.1 1 ∈ ψ.source)
    {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ} (htb : IsHolonomyTube F α.1 φ ψ ε H h) :
    let v₀ := mkEuc3 ((φ (α.1 0)) 0) ((ψ (α.1 1)) 0) ((φ (α.1 0)) 1)
    v₀ ∈ chartBox ((φ (α.1 0)) 1) ε ∧ ∃ (γ : LeafCurve F),
      γ.1 = tubeCurve φ ψ H h v₀ ∧ SameHolonomy F γ α := by
  have h0sq := map_mem_openSquare hφ h0
  have h1sq := map_mem_openSquare hψ h1
  set t₀ := (φ (α.1 0)) 1
  let v₀ := mkEuc3 ((φ (α.1 0)) 0) ((ψ (α.1 1)) 0) t₀
  have hv₀ : v₀ ∈ chartBox t₀ ε :=
    ⟨h0sq.1, h1sq.1, by change t₀ - ε < t₀; linarith [htb.1], by change t₀ < t₀ + ε; linarith [htb.1]⟩
  obtain ⟨hlc, he0, he1⟩ := tubeCurve_isLeafCurve F hφ hψ htb hv₀
  obtain ⟨δ, K, hK⟩ := tubeCurve_has_tube F hφ hψ htb hv₀
  have hh_t₀ : h t₀ = (ψ (α.1 1)) 1 := by
    have hpl := (htb.2.2.2.2.2.2.2 t₀ hv₀.2.2).2
    rw [htb.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩] at hpl; exact hpl.symm
  have hγ0 : tubeCurve φ ψ H h v₀ 0 = α.1 0 := by
    rw [he0]; simp [v₀, t₀, vec2_eta, φ.left_inv h0]
  have hγ1 : tubeCurve φ ψ H h v₀ 1 = α.1 1 := by
    rw [he1]; simp [v₀, hh_t₀, vec2_eta, ψ.left_inv h1]
  exact ⟨hv₀, ⟨tubeCurve φ ψ H h v₀, hlc⟩, rfl, hγ0, hγ1, φ, hφ, ψ, hψ,
    by change tubeCurve φ ψ H h v₀ 0 ∈ _; rwa [hγ0],
    by change tubeCurve φ ψ H h v₀ 1 ∈ _; rwa [hγ1],
    δ, ε, K, H, h, h, hK, htb, Filter.EventuallyEq.rfl⟩

/-! ### Section 2: Source/target maps and non-separated 2D slices of `HolonomyGroupoid F` -/

private def gSrc {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) : HolonomyGroupoid F → M :=
  Quot.lift (fun α : LeafCurve F => α.1 0) fun _ _ h => h.1

private def gTgt {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) : HolonomyGroupoid F → M :=
  Quot.lift (fun α : LeafCurve F => α.1 1) fun _ _ h => h.2.1

private lemma smoothOpenEmb_continuousOn {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace Euc3 X]
    [TopologicalSpace Y] [ChartedSpace Euc3 Y]
    {f : X → Y} {U : Set X} (hf : IsSmoothOpenEmbeddingOn f U) : ContinuousOn f U :=
  hf.2.2.2.1.continuousOn

private lemma gSrc_gTgt_continuous {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F) :
    Continuous (gSrc F) ∧ Continuous (gTgt F) := by
  have hpt : ∀ g : HolonomyGroupoid F, ContinuousAt (gSrc F) g ∧ ContinuousAt (gTgt F) g := by
    refine Quot.ind fun α => ?_
    rcases F.covers (α.1 0) with ⟨φ, hφ, h0⟩
    rcases F.covers (α.1 1) with ⟨ψ, hψ, h1⟩
    obtain ⟨ε, H, h, htb⟩ := holonomyTube_exists F α hφ hψ h0 h1
    obtain ⟨w, hw_eq, hw_emb⟩ := hwk α φ hφ ψ hψ h0 h1 ε H h htb
    rcases hw_emb with ⟨hUo, _, hUopen, _, inv, hinv_sm, hinv_left⟩
    obtain ⟨hv₀, γ₀, hγ₀, hsh₀⟩ := tubeCurve_center_sameHolonomy F α hφ hψ h0 h1 htb
    set U := chartBox ((φ (α.1 0)) 1) ε
    have hwg : w (mkEuc3 ((φ (α.1 0)) 0) ((ψ (α.1 1)) 0) ((φ (α.1 0)) 1)) =
        Quot.mk (SameHolonomy F) α :=
      (hw_eq _ hv₀ γ₀ hγ₀).trans (Quot.sound hsh₀)
    have hmem_img : Quot.mk (SameHolonomy F) α ∈ w '' U := ⟨_, hv₀, hwg⟩
    have himg_open : IsOpen (w '' U) := hUopen U Set.Subset.rfl hUo
    have hinv_cont : ContinuousOn inv (w '' U) := hinv_sm.continuousOn
    have hh_cont : ContinuousOn h (Set.Ioo ((φ (α.1 0)) 1 - ε) ((φ (α.1 0)) 1 + ε)) := by
      have hH1 : ContinuousOn (fun t => H 1 t) _ :=
        htb.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
      exact ((contDiff_euc_apply 1).continuous.comp_continuousOn
        (ψ.continuousOn.comp hH1 fun t ht => (htb.2.2.2.2.2.2.2 t ht).1)).congr
        fun t ht => ((htb.2.2.2.2.2.2.2 t ht).2).symm
    have hsrc_on : ContinuousOn (gSrc F) (w '' U) := by
      have hc : ContinuousOn (fun k => φ.symm (vec2 ((inv k) 0) ((inv k) 2))) (w '' U) :=
        φ.continuousOn_invFun.comp
          (continuous_vec2.comp_continuousOn
            (((contDiff_euc_apply 0).continuous.comp_continuousOn hinv_cont).prodMk
             ((contDiff_euc_apply 2).continuous.comp_continuousOn hinv_cont)))
          (by rintro _ ⟨v, hv, rfl⟩; dsimp only [Function.comp_apply]; rw [hinv_left v hv]; exact vec2_mem_target hφ hv.1 (htb.2.1 hv.2.2))
      refine hc.congr ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hlc, he0, _⟩ := tubeCurve_isLeafCurve F hφ hψ htb hv
      dsimp only; rw [hinv_left v hv, hw_eq v hv ⟨_, hlc⟩ rfl]; exact he0
    have htgt_on : ContinuousOn (gTgt F) (w '' U) := by
      have hc : ContinuousOn (fun k => ψ.symm (vec2 ((inv k) 1) (h ((inv k) 2)))) (w '' U) :=
        ψ.continuousOn_invFun.comp
          (continuous_vec2.comp_continuousOn
            (((contDiff_euc_apply 1).continuous.comp_continuousOn hinv_cont).prodMk
             (hh_cont.comp ((contDiff_euc_apply 2).continuous.comp_continuousOn hinv_cont)
               (by rintro _ ⟨v, hv, rfl⟩; dsimp only [Function.comp_apply]; rw [hinv_left v hv]; exact hv.2.2))))
          (by rintro _ ⟨v, hv, rfl⟩; dsimp only [Function.comp_apply]; rw [hinv_left v hv]; exact vec2_mem_target hψ hv.2.1 (htb.2.2.1 hv.2.2))
      refine hc.congr ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hlc, _, he1⟩ := tubeCurve_isLeafCurve F hφ hψ htb hv
      dsimp only; rw [hinv_left v hv, hw_eq v hv ⟨_, hlc⟩ rfl]; exact he1
    exact ⟨hsrc_on.continuousAt (himg_open.mem_nhds hmem_img),
           htgt_on.continuousAt (himg_open.mem_nhds hmem_img)⟩
  exact ⟨continuous_iff_continuousAt.mpr fun g => (hpt g).1,
         continuous_iff_continuousAt.mpr fun g => (hpt g).2⟩

private def NonSep {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  x ≠ y ∧ ∀ U V : Set X, IsOpen U → IsOpen V → x ∈ U → y ∈ V → (U ∩ V).Nonempty

private def nhSet (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∃ y, NonSep x y}

private lemma homeomorph_image_nhSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : e '' nhSet X = nhSet Y := by
  have hns : ∀ x y : X, NonSep x y ↔ NonSep (e x) (e y) := by
    intro x y; constructor
    · rintro ⟨hne, h⟩
      refine ⟨e.injective.ne hne, fun U V hU hV hx hy => ?_⟩
      rcases h (e ⁻¹' U) (e ⁻¹' V) (hU.preimage e.continuous) (hV.preimage e.continuous) hx hy
        with ⟨z, hzU, hzV⟩
      exact ⟨e z, hzU, hzV⟩
    · rintro ⟨hne, h⟩
      refine ⟨fun he => hne (congrArg e he), fun U V hU hV hx hy => ?_⟩
      rcases h (e.symm ⁻¹' U) (e.symm ⁻¹' V) (hU.preimage e.symm.continuous)
        (hV.preimage e.symm.continuous) (by simpa using hx) (by simpa using hy) with ⟨z, hzU, hzV⟩
      exact ⟨e.symm z, hzU, hzV⟩
  ext y; constructor
  · rintro ⟨x, ⟨x', hx⟩, rfl⟩; exact ⟨e x', (hns x x').mp hx⟩
  · rintro ⟨y', hy⟩
    refine ⟨e.symm y, ⟨e.symm y', (hns _ _).mpr (by simpa using hy)⟩, e.apply_symm_apply y⟩

/-- Key 2D slice invariance lemma: for any `g ∈ nhSet (HolonomyGroupoid F)`, the entire
tangential slice `(-1, 1) × (-1, 1) × {t₀}` of a Winkelnkemper chart at `g` lies in `nhSet`. -/
private lemma winkelnkemper_slice_subset_nhSet
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F)
    (α : LeafCurve F) {φ ψ : OpenPartialHomeomorph M Euc2}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts)
    (h0 : α.1 0 ∈ φ.source) (h1 : α.1 1 ∈ ψ.source)
    {ε : ℝ} {H : ℝ → ℝ → M} {h : ℝ → ℝ} (htb : IsHolonomyTube F α.1 φ ψ ε H h)
    {w : Euc3 → HolonomyGroupoid F}
    (hw_eq : ∀ v ∈ chartBox ((φ (α.1 0)) 1) ε, ∀ γ : LeafCurve F,
      γ.1 = tubeCurve φ ψ H h v → w v = Quot.mk (SameHolonomy F) γ)
    (hw_emb : IsSmoothOpenEmbeddingOn w (chartBox ((φ (α.1 0)) 1) ε))
    (hnh : Quot.mk (SameHolonomy F) α ∈ nhSet (HolonomyGroupoid F)) :
    ∀ a ∈ Set.Ioo (-1 : ℝ) 1, ∀ b ∈ Set.Ioo (-1 : ℝ) 1,
      w (mkEuc3 a b ((φ (α.1 0)) 1)) ∈ nhSet (HolonomyGroupoid F) := by
  obtain ⟨hsrc_c, htgt_c⟩ := gSrc_gTgt_continuous F hwk
  rcases hnh with ⟨g', hns⟩
  obtain ⟨β, rfl⟩ := Quot.exists_rep g'
  have hsame0 : α.1 0 = β.1 0 := by
    by_contra hne
    rcases t2_separation hne with ⟨U, V, hU, hV, ha, hb, hd⟩
    rcases hns.2 _ _ (hU.preimage hsrc_c) (hV.preimage hsrc_c) ha hb with ⟨k, hk1, hk2⟩
    exact Set.disjoint_left.mp hd hk1 hk2
  have hsame1 : α.1 1 = β.1 1 := by
    by_contra hne
    rcases t2_separation hne with ⟨U, V, hU, hV, ha, hb, hd⟩
    rcases hns.2 _ _ (hU.preimage htgt_c) (hV.preimage htgt_c) ha hb with ⟨k, hk1, hk2⟩
    exact Set.disjoint_left.mp hd hk1 hk2
  have hb0 : β.1 0 ∈ φ.source := hsame0 ▸ h0
  have hb1 : β.1 1 ∈ ψ.source := hsame1 ▸ h1
  obtain ⟨ε₂, H₂, h₂, htb₂⟩ := holonomyTube_exists F β hφ hψ hb0 hb1
  obtain ⟨w₂, hw₂_eq, hw₂_emb⟩ := hwk β φ hφ ψ hψ hb0 hb1 ε₂ H₂ h₂ htb₂
  set t₀ := (φ (α.1 0)) 1
  have ht₀_β : (φ (β.1 0)) 1 = t₀ := by rw [← hsame0]
  have hbox2 : ∀ {v}, v ∈ chartBox t₀ ε₂ → v ∈ chartBox ((φ (β.1 0)) 1) ε₂ := by
    rw [ht₀_β]; exact id
  intro a ha b hb
  have hv1_0 : mkEuc3 a b t₀ ∈ chartBox t₀ ε :=
    ⟨ha, hb, by change t₀ - ε < t₀; linarith [htb.1], by change t₀ < t₀ + ε; linarith [htb.1]⟩
  have hv2_0 : mkEuc3 a b t₀ ∈ chartBox ((φ (β.1 0)) 1) ε₂ :=
    hbox2 ⟨ha, hb, by change t₀ - ε₂ < t₀; linarith [htb₂.1], by change t₀ < t₀ + ε₂; linarith [htb₂.1]⟩
  refine ⟨w₂ (mkEuc3 a b t₀), ?_, ?_⟩
  · intro heq
    apply hns.1
    obtain ⟨hlc1, _, _⟩ := tubeCurve_isLeafCurve F hφ hψ htb hv1_0
    obtain ⟨hlc2, _, _⟩ := tubeCurve_isLeafCurve F hφ hψ htb₂ hv2_0
    rw [hw_eq _ hv1_0 ⟨_, hlc1⟩ rfl, hw₂_eq _ hv2_0 ⟨_, hlc2⟩ rfl] at heq
    have heq := (quot_sameHolonomy_eq_iff F _ _).mp heq
    obtain ⟨δ₁, K₁, hK₁⟩ := tubeCurve_has_tube F hφ hψ htb hv1_0
    obtain ⟨δ₂, K₂, hK₂⟩ := tubeCurve_has_tube F hφ hψ htb₂ hv2_0
    have htc0 : (φ (tubeCurve φ ψ H h (mkEuc3 a b t₀) 0)) 1 = t₀ := by
      rw [(tubeCurve_isLeafCurve F hφ hψ htb hv1_0).2.1]
      have hvt : vec2 a t₀ ∈ φ.target := vec2_mem_target hφ ha (htb.2.1 hv1_0.2.2)
      change (φ (φ.symm (vec2 a t₀))) 1 = t₀; rw [φ.right_inv hvt]; rfl
    have hsrc_tc : tubeCurve φ ψ H h (mkEuc3 a b t₀) 0 ∈ φ.source := by
      rw [(tubeCurve_isLeafCurve F hφ hψ htb hv1_0).2.1]
      exact φ.map_target (vec2_mem_target hφ ha (htb.2.1 hv1_0.2.2))
    have htgt_tc : tubeCurve φ ψ H h (mkEuc3 a b t₀) 1 ∈ ψ.source := by
      rw [(tubeCurve_isLeafCurve F hφ hψ htb hv1_0).2.2]
      exact ψ.map_target (vec2_mem_target hψ hb (htb.2.2.1 hv1_0.2.2))
    have hgerm := sameHolonomy_forall_charts F heq hφ hψ hsrc_tc htgt_tc hK₁ hK₂
    rw [htc0] at hgerm
    exact Quot.sound ⟨hsame0, hsame1, φ, hφ, ψ, hψ, h0, h1, ε, ε₂, H, H₂, h, h₂, htb, htb₂, hgerm⟩
  · intro U₁ U₂ hU₁ hU₂ hm₁ hm₂
    have hc1 : ContinuousOn (fun t => w (mkEuc3 a b t)) (Set.Ioo (t₀ - ε) (t₀ + ε)) :=
      (smoothOpenEmb_continuousOn hw_emb).comp
        ((cont_mk3 (by fun_prop) (by fun_prop) (by fun_prop))).continuousOn
        fun t ht => ⟨ha, hb, ht⟩
    have hc2 : ContinuousOn (fun t => w₂ (mkEuc3 a b t)) (Set.Ioo (t₀ - ε₂) (t₀ + ε₂)) :=
      (smoothOpenEmb_continuousOn hw₂_emb).comp
        ((cont_mk3 (by fun_prop) (by fun_prop) (by fun_prop))).continuousOn
        fun t ht => hbox2 ⟨ha, hb, ht⟩
    have hev1 : ∀ᶠ t in 𝓝 t₀, w (mkEuc3 a b t) ∈ U₁ :=
      (hc1.continuousAt (isOpen_Ioo.mem_nhds hv1_0.2.2)).preimage_mem_nhds (hU₁.mem_nhds hm₁)
    have hev2 : ∀ᶠ t in 𝓝 t₀, w₂ (mkEuc3 a b t) ∈ U₂ :=
      (hc2.continuousAt (isOpen_Ioo.mem_nhds (ht₀_β ▸ hv2_0.2.2))).preimage_mem_nhds
        (hU₂.mem_nhds hm₂)
    rcases Metric.mem_nhds_iff.mp (hev1.and hev2) with ⟨δ₀, hδ₀, hbδ⟩
    let δ : ℝ := min δ₀ (min ε ε₂)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min htb.1 htb₂.1)
    let B : Set Euc3 := chartBox t₀ δ
    have hBo : IsOpen B :=
      (isOpen_Ioo.preimage (contDiff_euc_apply 0).continuous).inter
        ((isOpen_Ioo.preimage (contDiff_euc_apply 1).continuous).inter
          (isOpen_Ioo.preimage (contDiff_euc_apply 2).continuous))
    have hB1 : B ⊆ chartBox t₀ ε := fun v hv =>
      ⟨hv.1, hv.2.1, by have := le_trans (min_le_right δ₀ _) (min_le_left ε ε₂); linarith [hv.2.2.1],
       by have := le_trans (min_le_right δ₀ _) (min_le_left ε ε₂); linarith [hv.2.2.2]⟩
    have hB2 : B ⊆ chartBox ((φ (β.1 0)) 1) ε₂ := fun v hv => hbox2
      ⟨hv.1, hv.2.1, by have := le_trans (min_le_right δ₀ _) (min_le_right ε ε₂); linarith [hv.2.2.1],
       by have := le_trans (min_le_right δ₀ _) (min_le_right ε ε₂); linarith [hv.2.2.2]⟩
    let v_c := mkEuc3 ((φ (α.1 0)) 0) ((ψ (α.1 1)) 0) t₀
    have hvcB : v_c ∈ B :=
      ⟨(map_mem_openSquare hφ h0).1, (map_mem_openSquare hψ h1).1,
       by change t₀ - δ < t₀; linarith, by change t₀ < t₀ + δ; linarith⟩
    obtain ⟨hv₀1, γ₁, hγ₁, hsh₁⟩ := tubeCurve_center_sameHolonomy F α hφ hψ h0 h1 htb
    obtain ⟨hv₀2, γ₂, hγ₂, hsh₂⟩ := tubeCurve_center_sameHolonomy F β hφ hψ hb0 hb1 htb₂
    have hα_in : Quot.mk (SameHolonomy F) α ∈ w '' B :=
      ⟨v_c, hvcB, (hw_eq _ hv₀1 γ₁ hγ₁).trans (Quot.sound hsh₁)⟩
    have hvc2_eq : mkEuc3 ((φ (β.1 0)) 0) ((ψ (β.1 1)) 0) ((φ (β.1 0)) 1) = v_c := by
      simp [v_c, ← hsame0, ← hsame1, t₀]
    have hβ_in : Quot.mk (SameHolonomy F) β ∈ w₂ '' B :=
      ⟨v_c, hvcB, hvc2_eq ▸ (hw₂_eq _ hv₀2 γ₂ hγ₂).trans (Quot.sound hsh₂)⟩
    rcases hns.2 _ _ (hw_emb.2.2.1 B hB1 hBo) (hw₂_emb.2.2.1 B hB2 hBo) hα_in hβ_in with
      ⟨k, ⟨v₁, hv₁B, rfl⟩, ⟨v₂, hv₂B, hweq⟩⟩
    obtain ⟨hl1, hs1, hr1⟩ := tubeCurve_isLeafCurve F hφ hψ htb (hB1 hv₁B)
    obtain ⟨hl2, hs2, hr2⟩ := tubeCurve_isLeafCurve F hφ hψ htb₂ (hB2 hv₂B)
    have hsh12 : SameHolonomy F ⟨_, hl2⟩ ⟨_, hl1⟩ := (quot_sameHolonomy_eq_iff F _ _).mp
      ((hw₂_eq v₂ (hB2 hv₂B) ⟨_, hl2⟩ rfl).symm.trans (hweq.trans (hw_eq v₁ (hB1 hv₁B) ⟨_, hl1⟩ rfl)))
    -- Match `t₁ = v₁ 2 = v₂ 2` and `h t₁ = h₂ t₁` and `h =ᶠ[𝓝 t₁] h₂`
    have hsrc_eq : φ.symm (vec2 (v₂ 0) (v₂ 2)) = φ.symm (vec2 (v₁ 0) (v₁ 2)) :=
      hs2.symm.trans (hsh12.1.trans hs1)
    have hvec_src : vec2 (v₂ 0) (v₂ 2) = vec2 (v₁ 0) (v₁ 2) :=
      φ.symm.injOn (vec2_mem_target hφ hv₂B.1 (htb₂.2.1 (hB2 hv₂B).2.2))
        (vec2_mem_target hφ hv₁B.1 (htb.2.1 (hB1 hv₁B).2.2)) hsrc_eq
    have ht_eq : v₂ 2 = v₁ 2 := congrArg (fun u : Euc2 => u 1) hvec_src
    set t₁ := v₁ 2
    have htgt_eq : ψ.symm (vec2 (v₂ 1) (h₂ t₁)) = ψ.symm (vec2 (v₁ 1) (h t₁)) := by
      have := hr2.symm.trans (hsh12.2.1.trans hr1); rwa [ht_eq] at this
    have hvec_tgt : vec2 (v₂ 1) (h₂ t₁) = vec2 (v₁ 1) (h t₁) :=
      ψ.symm.injOn (vec2_mem_target hψ hv₂B.2.1 (htb₂.2.2.1 (ht_eq ▸ (hB2 hv₂B).2.2)))
        (vec2_mem_target hψ hv₁B.2.1 (htb.2.2.1 (hB1 hv₁B).2.2)) htgt_eq
    have hh_eq : h₂ t₁ = h t₁ := congrArg (fun u : Euc2 => u 1) hvec_tgt
    obtain ⟨d₁, L₁, hL₁⟩ := tubeCurve_has_tube F hφ hψ htb (hB1 hv₁B)
    obtain ⟨d₂, L₂, hL₂⟩ := tubeCurve_has_tube F hφ hψ htb₂ (hB2 hv₂B)
    have hφ2 : (φ (tubeCurve φ ψ H₂ h₂ v₂ 0)) 1 = t₁ := by
      rw [hs2, ht_eq, φ.right_inv (vec2_mem_target hφ hv₂B.1 (htb.2.1 (hB1 hv₁B).2.2))]; rfl
    have hg_t₁ : h₂ =ᶠ[𝓝 t₁] h := hφ2 ▸ sameHolonomy_forall_charts F hsh12 hφ hψ
      (by change tubeCurve φ ψ H₂ h₂ v₂ 0 ∈ _; rw [hs2]; exact φ.map_target (vec2_mem_target hφ hv₂B.1 (htb₂.2.1 (hB2 hv₂B).2.2)))
      (by change tubeCurve φ ψ H₂ h₂ v₂ 1 ∈ _; rw [hr2]; exact ψ.map_target (vec2_mem_target hψ hv₂B.2.1 (htb₂.2.2.1 (hB2 hv₂B).2.2)))
      hL₂ hL₁
    have hu1B : mkEuc3 a b t₁ ∈ chartBox t₀ ε := ⟨ha, hb, (hB1 hv₁B).2.2⟩
    have hu2B : mkEuc3 a b t₁ ∈ chartBox ((φ (β.1 0)) 1) ε₂ := by
      have hv2m : v₂ 2 ∈ Set.Ioo (t₀ - ε₂) (t₀ + ε₂) := by simpa [ht₀_β] using (hB2 hv₂B).2.2
      rw [ht_eq] at hv2m; exact hbox2 ⟨ha, hb, hv2m⟩
    obtain ⟨hlu1, hsu1, hru1⟩ := tubeCurve_isLeafCurve F hφ hψ htb hu1B
    obtain ⟨hlu2, hsu2, hru2⟩ := tubeCurve_isLeafCurve F hφ hψ htb₂ hu2B
    obtain ⟨e₁, M₁, hM₁⟩ := tubeCurve_has_tube F hφ hψ htb hu1B
    obtain ⟨e₂, M₂, hM₂⟩ := tubeCurve_has_tube F hφ hψ htb₂ hu2B
    have hφu1 : (φ (tubeCurve φ ψ H h (mkEuc3 a b t₁) 0)) 1 = t₁ := by
      rw [hsu1]
      have hvt : vec2 a t₁ ∈ φ.target := vec2_mem_target hφ ha (htb.2.1 hu1B.2.2)
      change (φ (φ.symm (vec2 a t₁))) 1 = t₁; rw [φ.right_inv hvt]; rfl
    have hsame_ab : w (mkEuc3 a b t₁) = w₂ (mkEuc3 a b t₁) := by
      rw [hw_eq _ hu1B ⟨_, hlu1⟩ rfl, hw₂_eq _ hu2B ⟨_, hlu2⟩ rfl]
      exact Quot.sound ⟨hsu1.trans hsu2.symm, hru1.trans (by simp [hru2, hh_eq]),
        φ, hφ, ψ, hψ,
        by change tubeCurve φ ψ H h _ 0 ∈ _; rw [hsu1]; exact φ.map_target (vec2_mem_target hφ ha (htb.2.1 hu1B.2.2)),
        by change tubeCurve φ ψ H h _ 1 ∈ _; rw [hru1]; exact ψ.map_target (vec2_mem_target hψ hb (htb.2.2.1 hu1B.2.2)),
        e₁, e₂, M₁, M₂, h, h₂, hM₁, hM₂, hφu1.symm ▸ hg_t₁.symm⟩
    have hdt₁ : dist t₁ t₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have := min_le_left δ₀ (min ε ε₂)
      exact ⟨by linarith [hv₁B.2.2.1], by linarith [hv₁B.2.2.2]⟩
    exact ⟨w (mkEuc3 a b t₁), (hbδ hdt₁).1, hsame_ab.symm ▸ (hbδ hdt₁).2⟩

private lemma nhSet_holonomy_infinite_of_nonempty
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F)
    (hne : (nhSet (HolonomyGroupoid F)).Nonempty) :
    (nhSet (HolonomyGroupoid F)).Infinite := by
  rcases hne with ⟨g, hg⟩
  obtain ⟨α, rfl⟩ := Quot.exists_rep g
  rcases F.covers (α.1 0) with ⟨φ, hφ, h0⟩
  rcases F.covers (α.1 1) with ⟨ψ, hψ, h1⟩
  obtain ⟨ε, H, h, htb⟩ := holonomyTube_exists F α hφ hψ h0 h1
  obtain ⟨w, hw_eq, hw_emb⟩ := hwk α φ hφ ψ hψ h0 h1 ε H h htb
  have hslice := winkelnkemper_slice_subset_nhSet F hwk α hφ hψ h0 h1 htb hw_eq hw_emb hg
  let f : Set.Ioo (-1 : ℝ) 1 → HolonomyGroupoid F :=
    fun a => w (mkEuc3 a.1 0 ((φ (α.1 0)) 1))
  have hbox : ∀ a : Set.Ioo (-1 : ℝ) 1,
      mkEuc3 a.1 0 ((φ (α.1 0)) 1) ∈ chartBox ((φ (α.1 0)) 1) ε :=
    fun a => ⟨a.2, by norm_num, by change (φ (α.1 0)) 1 - ε < (φ (α.1 0)) 1; linarith [htb.1], by change (φ (α.1 0)) 1 < (φ (α.1 0)) 1 + ε; linarith [htb.1]⟩
  have hinj : Function.Injective f := fun a b hab => Subtype.ext <|
    congrArg (fun v : Euc3 => v 0) (hw_emb.2.1 (hbox a) (hbox b) hab)
  have : Infinite (Set.Ioo (-1 : ℝ) 1) := Set.Ioo.infinite (by norm_num)
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨a, rfl⟩; exact hslice a.1 a.2 0 (by norm_num))

/-! ### Section 3: Non-separated locus of doubled 3-manifolds & Cases (1) and (3) -/

private lemma doubleRel_equivalence (X : Type*) (K : Set X) : Equivalence (DoubleRel X K) where
  refl p := ⟨rfl, Or.inl rfl⟩
  symm h := ⟨h.1.symm, h.2.imp Eq.symm fun hk => h.1 ▸ hk⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, by
    rcases h1.2 with e1 | nk
    · rcases h2.2 with e2 | nk
      · exact Or.inl (e1.trans e2)
      · exact Or.inr (h1.1.symm ▸ nk)
    · exact Or.inr nk⟩

private lemma doubleIncl_eq_iff {X : Type*} {K : Set X} {i j : Fin 2} {x y : X} :
    doubleIncl X K i x = doubleIncl X K j y ↔ x = y ∧ (i = j ∨ x ∉ K) :=
  ⟨fun h => EqvGen_to_rel (doubleRel_equivalence X K) (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

private lemma nhSet_doubled {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Euc3 X]
    {K : Set X} (hint : interior K = ∅)
    [TopologicalSpace (DoubledManifold X K)] [ChartedSpace Euc3 (DoubledManifold X K)]
    (hd : IsDoubledStructure X K) :
    nhSet (DoubledManifold X K) = doubleIncl X K 0 '' K ∪ doubleIncl X K 1 '' K := by
  have hopen : ∀ (i : Fin 2) (U : Set X), IsOpen U → IsOpen (doubleIncl X K i '' U) :=
    fun i U hU => (hd i).2.2.1 U (Set.subset_univ U) hU
  have hcont : ∀ i : Fin 2, Continuous (doubleIncl X K i) :=
    fun i => continuousOn_univ.mp (smoothOpenEmb_continuousOn (hd i))
  ext p; constructor
  · rintro ⟨q, hne, hns⟩
    obtain ⟨⟨x, i⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨⟨y, j⟩, rfl⟩ := Quot.exists_rep q
    have hxy : x = y := by
      by_contra hxy
      rcases t2_separation hxy with ⟨U, V, hU, hV, hx, hy, hdisj⟩
      rcases hns _ _ (hopen i U hU) (hopen j V hV) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ with
        ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have : b = a := (doubleIncl_eq_iff.mp hab).1
      exact Set.disjoint_left.mp hdisj ha (this ▸ hb)
    subst hxy
    have hxK : x ∈ K := by
      by_contra hnot
      exact hne (doubleIncl_eq_iff.mpr ⟨rfl, Or.inr hnot⟩)
    fin_cases i
    · exact Or.inl ⟨x, hxK, rfl⟩
    · exact Or.inr ⟨x, hxK, rfl⟩
  · have hpair : ∀ x ∈ K, ∀ i : Fin 2, NonSep (doubleIncl X K i x) (doubleIncl X K (1 - i) x) := by
      intro x hxK i
      have hij : i ≠ 1 - i := by fin_cases i <;> decide
      refine ⟨fun h => (doubleIncl_eq_iff.mp h).2.elim hij (fun hn => hn hxK),
        fun U V hU hV hxU hxV => ?_⟩
      let W : Set X := doubleIncl X K i ⁻¹' U ∩ doubleIncl X K (1 - i) ⁻¹' V
      have hWo : IsOpen W := (hU.preimage (hcont i)).inter (hV.preimage (hcont (1 - i)))
      have hxW : x ∈ W := ⟨hxU, hxV⟩
      have hnot_sub : ¬ (W ⊆ K) := fun hsub => by
        have : x ∈ interior K := mem_interior.mpr ⟨W, hsub, hWo, hxW⟩
        rw [hint] at this; exact this
      rcases Set.not_subset.mp hnot_sub with ⟨z, hzW, hzK⟩
      have heq : doubleIncl X K i z = doubleIncl X K (1 - i) z :=
        doubleIncl_eq_iff.mpr ⟨rfl, Or.inr hzK⟩
      exact ⟨doubleIncl X K i z, hzW.1, heq.symm ▸ hzW.2⟩
    rintro (⟨x, hxK, rfl⟩ | ⟨x, hxK, rfl⟩)
    · exact ⟨_, hpair x hxK 0⟩
    · exact ⟨_, hpair x hxK 1⟩

private lemma not_diffeomorphic_of_finite_nonempty_K
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F)
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Euc3 X]
    {K : Set X} (hne : K.Nonempty) (hfin : K.Finite) (hint : interior K = ∅) :
    ¬ IsDiffeomorphicToDouble (HolonomyGroupoid F) X K := by
  rintro ⟨τD, csD, _, hd, ⟨Φ⟩⟩
  let _ := τD; let _ := csD
  have hnhD := nhSet_doubled hint hd
  have hnh_eq : Φ.toHomeomorph '' nhSet (HolonomyGroupoid F) = nhSet (DoubledManifold X K) :=
    homeomorph_image_nhSet Φ.toHomeomorph
  have hD_fin : (nhSet (DoubledManifold X K)).Finite :=
    hnhD ▸ (hfin.image _).union (hfin.image _)
  have hD_ne : (nhSet (DoubledManifold X K)).Nonempty := by
    rcases hne with ⟨x, hx⟩; rw [hnhD]; exact ⟨doubleIncl X K 0 x, Or.inl ⟨x, hx, rfl⟩⟩
  have hG_ne : (nhSet (HolonomyGroupoid F)).Nonempty := by
    rcases hD_ne with ⟨y, hy⟩
    rw [← hnh_eq] at hy
    rcases hy with ⟨g, hg, _⟩; exact ⟨g, hg⟩
  have hG_inf := nhSet_holonomy_infinite_of_nonempty F hwk hG_ne
  exact hD_fin.not_infinite (hnh_eq ▸ hG_inf.image Φ.toHomeomorph.injective.injOn)

private lemma norm_sq_euc4 (v : Euc4) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma sphere3_no_isolated (x : Sphere3) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Sphere3, y ∈ Metric.ball x ε ∧ y.1 3 ≠ x.1 3 := by
  -- Rotate in `(i, 3)`-plane where `i ∈ {0, 1, 2}` (if `x 3 = ±1` rotate in `(0, 3)`, else pick `x i ≠ 0`)
  let rot03 : ℝ → Sphere3 := fun θ =>
    ⟨mkEuc4 (Real.cos θ * x.1 0 - Real.sin θ * x.1 3) (x.1 1) (x.1 2)
            (Real.sin θ * x.1 0 + Real.cos θ * x.1 3), by
      rw [mem_sphere_zero_iff_norm]
      have hx := norm_sq_euc4 x.1
      rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at hx
      have hsq := norm_sq_euc4 (mkEuc4 (Real.cos θ * x.1 0 - Real.sin θ * x.1 3) (x.1 1) (x.1 2)
        (Real.sin θ * x.1 0 + Real.cos θ * x.1 3))
      simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3] at hsq
      have hcs := Real.sin_sq_add_cos_sq θ
      have h1 : ‖mkEuc4 (Real.cos θ * x.1 0 - Real.sin θ * x.1 3) (x.1 1) (x.1 2)
        (Real.sin θ * x.1 0 + Real.cos θ * x.1 3)‖ ^ 2 = 1 := by
        rw [hsq]; nlinarith
      nlinarith [norm_nonneg (mkEuc4 (Real.cos θ * x.1 0 - Real.sin θ * x.1 3) (x.1 1) (x.1 2)
        (Real.sin θ * x.1 0 + Real.cos θ * x.1 3))]⟩
  have hrot0 : rot03 0 = x := by
    ext i; fin_cases i <;> simp [rot03]
  have hrot_c : Continuous rot03 := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  by_cases h03 : x.1 0 ≠ 0 ∨ x.1 3 ≠ 0
  · rcases Metric.continuousAt_iff.mp hrot_c.continuousAt ε hε with ⟨δ, hδ, hbδ⟩
    let θ : ℝ := min (δ / 2) 1
    have hθ : 0 < θ := lt_min (half_pos hδ) one_pos
    have hθ_le : θ ≤ 1 := min_le_right _ _
    have hθ_lt_pi : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.two_le_pi])
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθ_lt_pi
    have hcos_ne : Real.cos θ ≠ 1 :=
      ne_of_lt (by
        have hcs := Real.sin_sq_add_cos_sq θ
        have : Real.cos θ ^ 2 < 1 := by nlinarith
        nlinarith [Real.cos_le_one θ])
    -- Pick either `+θ` or `-θ` so `sin(±θ) * x 0 + (cos θ - 1) * x 3 ≠ 0`
    have hne_pm : (rot03 θ).1 3 ≠ x.1 3 ∨ (rot03 (-θ)).1 3 ≠ x.1 3 := by
      by_contra hall
      rcases not_or.mp hall with ⟨hp, hm⟩
      have hp' := not_ne_iff.mp hp
      have hm' := not_ne_iff.mp hm
      simp only [rot03, mkEuc4_apply_3, Real.sin_neg, Real.cos_neg] at hp' hm'
      have hx3_0 : x.1 3 = 0 := by
        have : (Real.cos θ - 1) * x.1 3 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hcos_ne)
      have hx0_0 : x.1 0 = 0 := by
        have : Real.sin θ * x.1 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hsin_pos.ne'
      exact h03.elim (fun h => h hx0_0) (fun h => h hx3_0)
    have hd_pos : dist θ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    rcases hne_pm with h1 | h2
    · exact ⟨rot03 θ, hrot0 ▸ hbδ hd_pos, h1⟩
    · have hd_neg : dist (-θ) 0 < δ := by simpa [Real.dist_eq, abs_neg] using hd_pos
      exact ⟨rot03 (-θ), hrot0 ▸ hbδ hd_neg, h2⟩
  · -- `x 0 = 0` and `x 3 = 0`, so `x 1 ^ 2 + x 2 ^ 2 = 1`: shift `(0, 3)` by `(0, sin θ)` scaling `(x 1, x 2)` by `cos θ`!
    rcases not_or.mp h03 with ⟨hx0, hx3⟩
    have hx0' : x.1 0 = 0 := not_ne_iff.mp hx0
    have hx3' : x.1 3 = 0 := not_ne_iff.mp hx3
    let tilt : ℝ → Sphere3 := fun θ =>
      ⟨mkEuc4 0 (Real.cos θ * x.1 1) (Real.cos θ * x.1 2) (Real.sin θ), by
        rw [mem_sphere_zero_iff_norm]
        have hx := norm_sq_euc4 x.1
        rw [mem_sphere_zero_iff_norm.mp x.2, one_pow, hx0', hx3'] at hx
        have hsq := norm_sq_euc4 (mkEuc4 0 (Real.cos θ * x.1 1) (Real.cos θ * x.1 2) (Real.sin θ))
        simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3] at hsq
        have hcs := Real.sin_sq_add_cos_sq θ
        have h1 : ‖mkEuc4 0 (Real.cos θ * x.1 1) (Real.cos θ * x.1 2) (Real.sin θ)‖ ^ 2 = 1 := by
          rw [hsq]; nlinarith
        nlinarith [norm_nonneg (mkEuc4 0 (Real.cos θ * x.1 1) (Real.cos θ * x.1 2) (Real.sin θ))]⟩
    have ht0 : tilt 0 = x := by ext i; fin_cases i <;> simp [tilt, hx0', hx3']
    have htc : Continuous tilt := by
      refine Continuous.subtype_mk ?_ _
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    rcases Metric.continuousAt_iff.mp htc.continuousAt ε hε with ⟨δ, hδ, hbδ⟩
    let θ : ℝ := min (δ / 2) 1
    have hθ : 0 < θ := lt_min (half_pos hδ) one_pos
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
    refine ⟨tilt θ, ht0 ▸ hbδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)), ?_⟩
    simp [tilt, hx3', hsin.ne']

private lemma case1_northPole {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F) :
    ¬ IsDiffeomorphicToDouble (HolonomyGroupoid F) Sphere3 northPoleS3 := by
  let N : Sphere3 := ⟨mkEuc4 0 0 0 1, by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_sq_euc4 (mkEuc4 0 0 0 1)
    simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3] at h
    nlinarith [norm_nonneg (mkEuc4 0 0 0 1)]⟩
  have hN : northPoleS3 = {N} := by
    ext x; constructor
    · rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> simp [N, h0, h1, h2, h3]
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  have hint : interior northPoleS3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hb⟩
    rcases sphere3_no_isolated x ε hε with ⟨y, hyb, hne⟩
    have hxN : x.1 3 = 1 := (interior_subset hx).2.2.2
    exact hne ((hb hyb).2.2.2.trans hxN.symm)
  exact not_diffeomorphic_of_finite_nonempty_K F hwk ⟨N, hN ▸ rfl⟩
    (hN ▸ Set.finite_singleton N) hint

private lemma case3_r3TwoOrigins {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F) :
    ¬ IsDiffeomorphicToDouble (HolonomyGroupoid F) Euc3 {0} := by
  have hint : interior ({(0 : Euc3)} : Set Euc3) = ∅ := by simp
  exact not_diffeomorphic_of_finite_nonempty_K F hwk ⟨0, rfl⟩ (Set.finite_singleton 0) hint

/-! ### Section 5: Case (2) — `S³` with two equators -/

private abbrev Sphere2 : Type := Metric.sphere (0 : Euc3) 1

private noncomputable def eqIncl (y : Sphere2) : Sphere3 :=
  ⟨mkEuc4 (y.1 0) (y.1 1) (y.1 2) 0, by
    rw [mem_sphere_zero_iff_norm]
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have h3 : ‖y.1‖ ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]
    have h4 := norm_sq_euc4 (mkEuc4 (y.1 0) (y.1 1) (y.1 2) 0)
    simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3] at h4
    rw [hy, one_pow] at h3
    nlinarith [norm_nonneg (mkEuc4 (y.1 0) (y.1 1) (y.1 2) 0)]⟩

private noncomputable def eqProjAmbient (v : Euc4) : Euc3 := mkEuc3 (v 0) (v 1) (v 2)

private lemma eqProj_mem_sphere2 {x : Sphere3} (hx : x ∈ equatorS3) :
    eqProjAmbient x.1 ∈ Metric.sphere (0 : Euc3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h4 := norm_sq_euc4 x.1
  have hx3 : x.1 3 = 0 := hx
  rw [hx1, one_pow, hx3] at h4
  have h3 : ‖eqProjAmbient x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]; simp [eqProjAmbient, Real.norm_eq_abs, sq_abs, add_assoc]
  nlinarith [norm_nonneg (eqProjAmbient x.1)]

private noncomputable def equatorHomeo : equatorS3 ≃ₜ Sphere2 where
  toFun x := ⟨eqProjAmbient x.1.1, eqProj_mem_sphere2 x.2⟩
  invFun y := ⟨eqIncl y, rfl⟩
  left_inv x := by
    ext i; have hx3 : x.1.1 3 = 0 := x.2
    fin_cases i <;> simp [eqIncl, eqProjAmbient, hx3]
  right_inv y := by ext i; fin_cases i <;> simp [eqIncl, eqProjAmbient]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hv : Continuous (fun x : equatorS3 => x.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact cont_mk3 ((contDiff_euc_apply 0).continuous.comp hv)
      ((contDiff_euc_apply 1).continuous.comp hv)
      ((contDiff_euc_apply 2).continuous.comp hv)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp
    · exact (contDiff_euc_apply 0).continuous.comp continuous_subtype_val
    · exact (contDiff_euc_apply 1).continuous.comp continuous_subtype_val
    · exact (contDiff_euc_apply 2).continuous.comp continuous_subtype_val
    · exact continuous_const

private lemma contMDiff_eqIncl : ContMDiff (𝓡 2) (𝓡 3) ∞ eqIncl := by
  have : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Euc4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hval : ContMDiff (𝓡 2) 𝓘(ℝ, Euc4) ∞ (fun y : Sphere2 => (eqIncl y).1) := by
    have hL : ContDiff ℝ ∞ (fun v : Euc3 => mkEuc4 (v 0) (v 1) (v 2) 0) := by
      let L : (Fin 4 → ℝ) ≃L[ℝ] Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm
      refine L.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i <;> simp [contDiff_euc_apply, contDiff_const]
    exact hL.contMDiff.comp contMDiff_coe_sphere
  exact ContMDiff.codRestrict_sphere hval _

/-- Any `C^∞` map `f : Euc2 → Euc2` on an open set `U` whose derivative at `u₀ ∈ U` is injective
maps `U` to a neighborhood of `f u₀` (Inverse Function Theorem in `ℝ²`). -/
private lemma open_map_euc2_of_inj_fderiv {f : Euc2 → Euc2} {U : Set Euc2} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {u₀ : Euc2} (hu₀ : u₀ ∈ U)
    (hinj : Function.Injective (fderiv ℝ f u₀)) :
    f '' U ∈ 𝓝 (f u₀) := by
  have hca : ContDiffAt ℝ ∞ f u₀ := hf.contDiffAt (hUo.mem_nhds hu₀)
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f u₀) u₀ :=
    hca.hasStrictFDerivAt (by simp)
  have hbij : Function.Bijective (fderiv ℝ f u₀) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eL : Euc2 ≃L[ℝ] Euc2 := (LinearEquiv.ofBijective (fderiv ℝ f u₀).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict' : HasStrictFDerivAt f (eL : Euc2 →L[ℝ] Euc2) u₀ := hstrict
  let loc := hstrict'.toOpenPartialHomeomorph f
  have hmem_src : u₀ ∈ loc.source := hstrict'.mem_toOpenPartialHomeomorph_source
  have hopen_inter : IsOpen (loc.source ∩ U) := loc.open_source.inter hUo
  have himg_open : IsOpen (loc '' (loc.source ∩ U)) :=
    loc.isOpen_image_of_subset_source hopen_inter Set.inter_subset_left
  have hfu : f u₀ ∈ loc '' (loc.source ∩ U) := ⟨u₀, ⟨hmem_src, hu₀⟩, rfl⟩
  exact Filter.mem_of_superset (himg_open.mem_nhds hfu) (by
    rintro _ ⟨u, ⟨_, huU⟩, rfl⟩; exact ⟨u, huU, rfl⟩)

/-- Smooth maps from `Sphere3` to `Sphere2` on `equatorS3`: if `ψ : Euc2 → Sphere3` is `C^∞` on
an open set `U`, maps `U` into `equatorS3`, and has a `C^∞` left inverse around `ψ u₀`, then
`equatorHomeo ∘ ψ : U → equatorS3` is an open map! -/
private lemma open_into_equatorS3_of_smooth_left_inv
    {ψ : Euc2 → Sphere3} {U : Set Euc2} (hUo : IsOpen U)
    (hψ : ContMDiffOn (𝓡 2) (𝓡 3) ∞ ψ U)
    (hmaps : ∀ u ∈ U, ψ u ∈ equatorS3)
    (hleft : ∀ u₀ ∈ U, ∃ (W : Set Sphere3) (ret : Sphere3 → Euc2),
      IsOpen W ∧ ψ u₀ ∈ W ∧ ContMDiffOn (𝓡 3) (𝓡 2) ∞ ret W ∧
      ∀ᶠ u in 𝓝 u₀, ret (ψ u) = u) :
    ∀ V ⊆ U, IsOpen V → IsOpen ((fun x : equatorS3 => x.1) ⁻¹' (ψ '' V)) := by
  -- Show `equatorHomeo ∘ ψ̃ : V → Sphere2` maps `V` to an open set in `Sphere2`
  have heqProj_smooth : ContDiff ℝ ∞ eqProjAmbient :=
    contDiff_mkEuc3.comp ((contDiff_euc_apply 0).prodMk
      ((contDiff_euc_apply 1).prodMk (contDiff_euc_apply 2)))
  classical
  have : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Euc4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ψ₂ : Euc2 → Sphere2 := fun u =>
    if h : u ∈ U then ⟨eqProjAmbient (ψ u).1, eqProj_mem_sphere2 (hmaps u h)⟩
    else ⟨mkEuc3 1 0 0, by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
  have hψ₂_sm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ₂ U := by
    have hamb : ContMDiffOn (𝓡 2) 𝓘(ℝ, Euc3) ∞ (fun u => (ψ₂ u).1) U := by
      have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, Euc3) ∞ (fun u => eqProjAmbient (ψ u).1) U :=
        heqProj_smooth.contMDiff.comp_contMDiffOn (contMDiff_coe_sphere.comp_contMDiffOn hψ)
      exact hc.congr fun u hu => by simp only [ψ₂, dif_pos hu]
    intro u₀ hu₀
    rcases Metric.isOpen_iff.mp hUo u₀ hu₀ with ⟨r, hr, hball⟩
    let fwd : Euc2 → Euc2 := fun x => u₀ + (r * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) • x
    have h1pos : ∀ x : Euc2, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
    have hfwd_cd : ContDiff ℝ ∞ fwd := by
      have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => 1 + ‖x‖ ^ 2) :=
        contDiff_const.add (contDiff_norm_sq ℝ)
      have hsc : ContDiff ℝ ∞ (fun x : Euc2 => r * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) :=
        contDiff_const.mul ((hnsq.sqrt fun x => (h1pos x).ne').inv
          fun x => (Real.sqrt_pos.mpr (h1pos x)).ne')
      exact contDiff_const.add (hsc.smul contDiff_id)
    have hfwd_mem : ∀ x : Euc2, fwd x ∈ U := fun x => by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hsq : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (h1pos x)
      rw [abs_of_pos (mul_pos hr (inv_pos.mpr hsq)), mul_assoc]
      have hlt : (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖x‖ < 1 := by
        rw [inv_mul_lt_iff₀ hsq, mul_one]
        exact Real.lt_sqrt_of_sq_lt (by linarith [norm_nonneg x])
      nlinarith
    have hg_sm : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x => ψ₂ (fwd x)) :=
      ContMDiff.codRestrict_sphere
        (hamb.comp_contMDiff hfwd_cd.contMDiff hfwd_mem) fun x => (ψ₂ (fwd x)).2
    let bwd : Euc2 → Euc2 := fun y =>
      (Real.sqrt (r ^ 2 - ‖y - u₀‖ ^ 2))⁻¹ • (y - u₀)
    have hbwd_pos : ∀ y ∈ Metric.ball u₀ r, 0 < r ^ 2 - ‖y - u₀‖ ^ 2 := fun y hy => by
      have hlt : ‖y - u₀‖ < r := by simpa [dist_eq_norm] using hy
      nlinarith [norm_nonneg (y - u₀)]
    have hbwd_cd : ContDiffOn ℝ ∞ bwd (Metric.ball u₀ r) := by
      have hsub_cd : ContDiffOn ℝ ∞ (fun y : Euc2 => r ^ 2 - ‖y - u₀‖ ^ 2) (Metric.ball u₀ r) :=
        (contDiff_const.sub ((contDiff_norm_sq ℝ).comp
          (contDiff_id.sub contDiff_const))).contDiffOn
      have hsq_cd : ContDiffOn ℝ ∞ (fun y : Euc2 => Real.sqrt (r ^ 2 - ‖y - u₀‖ ^ 2))
          (Metric.ball u₀ r) := fun y hy =>
        ((hsub_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).sqrt
          (hbwd_pos y hy).ne').contDiffWithinAt
      have hinv_cd : ContDiffOn ℝ ∞ (fun y : Euc2 => (Real.sqrt (r ^ 2 - ‖y - u₀‖ ^ 2))⁻¹)
          (Metric.ball u₀ r) :=
        hsq_cd.inv fun y hy => (Real.sqrt_pos.mpr (hbwd_pos y hy)).ne'
      exact hinv_cd.smul (contDiff_id.sub contDiff_const).contDiffOn
    have hfb : ∀ y ∈ Metric.ball u₀ r, fwd (bwd y) = y := fun y hy => by
      have hp : 0 < r ^ 2 - ‖y - u₀‖ ^ 2 := hbwd_pos y hy
      have hsp : 0 < Real.sqrt (r ^ 2 - ‖y - u₀‖ ^ 2) := Real.sqrt_pos.mpr hp
      have hnorm : ‖bwd y‖ ^ 2 = ‖y - u₀‖ ^ 2 / (r ^ 2 - ‖y - u₀‖ ^ 2) := by
        dsimp only [bwd]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp), mul_pow, inv_pow,
          Real.sq_sqrt hp.le, div_eq_inv_mul]
      have h1 : 1 + ‖bwd y‖ ^ 2 = r ^ 2 / (r ^ 2 - ‖y - u₀‖ ^ 2) := by
        rw [hnorm, one_add_div hp.ne', sub_add_cancel]
      have hsc : r * (Real.sqrt (1 + ‖bwd y‖ ^ 2))⁻¹ * (Real.sqrt (r ^ 2 - ‖y - u₀‖ ^ 2))⁻¹ = 1 := by
        rw [h1, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, inv_div]
        field_simp [hr.ne', hsp.ne']
      dsimp only [fwd, bwd]
      rw [smul_smul, hsc, one_smul, add_sub_cancel]
    have hcomp_at : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y => ψ₂ (fwd (bwd y))) u₀ :=
      hg_sm.contMDiffAt.comp u₀
        ((hbwd_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contMDiffAt)
    exact (hcomp_at.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        fun y hy => congrArg ψ₂ (hfb y hy).symm)).contMDiffWithinAt
  have heqIncl_ψ₂ : ∀ u ∈ U, eqIncl (ψ₂ u) = ψ u := by
    intro u hu
    have hx3 : (ψ u).1 3 = 0 := hmaps u hu
    have hψu : (ψ₂ u).1 = eqProjAmbient (ψ u).1 := by simp only [ψ₂, dif_pos hu]
    ext i; fin_cases i <;> simp [eqIncl, hψu, eqProjAmbient, hx3]
  intro V hVU hVo
  have hS2_open : IsOpen (ψ₂ '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u₀, hu₀V, rfl⟩
    have hu₀U : u₀ ∈ U := hVU hu₀V
    rcases hleft u₀ hu₀U with ⟨W, ret, hWo, hψW, hret_sm, hret_eq⟩
    set y₀ : Sphere2 := ψ₂ u₀
    let ch := chartAt Euc2 y₀
    have hy₀_src : y₀ ∈ ch.source := mem_chart_source Euc2 y₀
    -- Work on open set `V' ⊆ V` around `u₀` mapped into `ch.source`
    have hψ₂_ca : ContinuousAt ψ₂ u₀ :=
      (hψ₂_sm.continuousOn.continuousAt (hUo.mem_nhds hu₀U))
    let V' : Set Euc2 := V ∩ ψ₂ ⁻¹' ch.source
    have hV'o : IsOpen V' := (hψ₂_sm.continuousOn.mono hVU).isOpen_inter_preimage hVo ch.open_source
    have hu₀V' : u₀ ∈ V' := ⟨hu₀V, hy₀_src⟩
    let f : Euc2 → Euc2 := fun u => ch (ψ₂ u)
    have hf_sm : ContDiffOn ℝ ∞ f V' := by
      have hmd : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f V' :=
        (contMDiffOn_chart (I := 𝓡 2) (x := y₀)).comp
          (hψ₂_sm.mono fun u hu => hVU hu.1) fun u hu => hu.2
      exact contMDiffOn_iff_contDiffOn.mp hmd
    -- Left inverse of `f` near `ch y₀`: `g z := ret (eqIncl (ch.symm z))`
    let g : Euc2 → Euc2 := fun z => ret (eqIncl (ch.symm z))
    have hgy₀ : eqIncl (ch.symm (ch y₀)) ∈ W := by
      rw [ch.left_inv hy₀_src, heqIncl_ψ₂ u₀ hu₀U]; exact hψW
    have hg_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (ch y₀) := by
      have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ ch.symm (ch y₀) :=
        (contMDiffOn_chart_symm (I := 𝓡 2) (x := y₀)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hy₀_src))
      have h2 : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun z => eqIncl (ch.symm z)) (ch y₀) :=
        contMDiff_eqIncl.contMDiffAt.comp (ch y₀) h1
      exact (hret_sm.contMDiffAt (hWo.mem_nhds hgy₀)).comp (ch y₀) h2
    have hg_diff : DifferentiableAt ℝ g (f u₀) :=
      (contMDiffAt_iff_contDiffAt.mp hg_md).differentiableAt (by simp)
    have hf_diff : DifferentiableAt ℝ f u₀ :=
      (hf_sm.contDiffAt (hV'o.mem_nhds hu₀V')).differentiableAt (by simp)
    have hgf_eq : g ∘ f =ᶠ[𝓝 u₀] id := by
      filter_upwards [hV'o.mem_nhds hu₀V', hret_eq] with u hu hru
      show ret (eqIncl (ch.symm (ch (ψ₂ u)))) = u
      rw [ch.left_inv hu.2, heqIncl_ψ₂ u (hVU hu.1), hru]
    have hcomp_fd : (fderiv ℝ g (f u₀)).comp (fderiv ℝ f u₀) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp u₀ hg_diff hf_diff, Filter.EventuallyEq.fderiv_eq hgf_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ f u₀) := fun a b hab => by
      have := congrArg (fderiv ℝ g (f u₀)) hab
      simpa using (by
        have ha : ((fderiv ℝ g (f u₀)).comp (fderiv ℝ f u₀)) a = a := by rw [hcomp_fd]; rfl
        have hb : ((fderiv ℝ g (f u₀)).comp (fderiv ℝ f u₀)) b = b := by rw [hcomp_fd]; rfl
        exact ha.symm.trans (this.trans hb))
    have hnh_f : f '' V' ∈ 𝓝 (f u₀) := open_map_euc2_of_inj_fderiv hV'o hf_sm hu₀V' hinj
    have hpre : ch ⁻¹' (f '' V') ∩ ch.source ∈ 𝓝 y₀ :=
      Filter.inter_mem ((ch.continuousAt hy₀_src).preimage_mem_nhds hnh_f)
        (ch.open_source.mem_nhds hy₀_src)
    refine Filter.mem_of_superset hpre fun y ⟨⟨u, huV', hfu⟩, hys⟩ => ?_
    have hy_eq : ψ₂ u = y := ch.injOn huV'.2 hys hfu
    exact ⟨u, huV'.1, hy_eq⟩
  have hpre_eq : ((fun x : equatorS3 => x.1) ⁻¹' (ψ '' V)) = equatorHomeo ⁻¹' (ψ₂ '' V) := by
    ext x; constructor
    · rintro ⟨u, huV, hxu⟩
      refine ⟨u, huV, ?_⟩
      apply eqIncl |> fun _ => equatorHomeo.symm.injective
      rw [equatorHomeo.symm_apply_apply]
      ext1; show eqIncl (ψ₂ u) = x.1
      rw [heqIncl_ψ₂ u (hVU huV), hxu]
    · rintro ⟨u, huV, hxu⟩
      refine ⟨u, huV, ?_⟩
      have := congrArg (fun y => (equatorHomeo.symm y).1) hxu
      rw [equatorHomeo.symm_apply_apply] at this
      exact (heqIncl_ψ₂ u (hVU huV)).symm.trans this
  rw [hpre_eq]
  exact hS2_open.preimage equatorHomeo.continuous

/-! ### Leaf topology on a leaf of `F` -/

private def InSameLeaf {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (x y : M) : Prop :=
  ∃ α : LeafCurve F, α.1 0 = x ∧ α.1 1 = y

private lemma isLeafCurve_rev {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    {F : SmoothOneFoliation M} {α : ℝ → M} (hα : IsLeafCurve F α) :
    IsLeafCurve F (fun s => α (1 - s)) :=
  isLeafCurve_reparam hα (by fun_prop) fun _ hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma inSameLeaf_refl {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (x : M) : InSameLeaf F x x :=
  ⟨⟨fun _ => x, continuousOn_const, fun _ _ _ _ hsrc =>
    Filter.Eventually.of_forall fun _ => ⟨hsrc, rfl⟩⟩, rfl, rfl⟩

private lemma inSameLeaf_symm {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {x y : M} (h : InSameLeaf F x y) : InSameLeaf F y x := by
  rcases h with ⟨α, h0, h1⟩
  exact ⟨⟨fun s => α.1 (1 - s), isLeafCurve_rev α.2⟩, by simpa using h1, by simpa using h0⟩

private lemma inSameLeaf_trans {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {x y z : M} (h1 : InSameLeaf F x y) (h2 : InSameLeaf F y z) :
    InSameLeaf F x z := by
  rcases h1 with ⟨α, ha0, ha1⟩
  rcases h2 with ⟨β, hb0, hb1⟩
  refine ⟨⟨_, isLeafCurve_glue (c := 1 / 2) (by norm_num) α.2 β.2 (ha1.trans hb0.symm)⟩, ?_, ?_⟩
  · simp [ha0]
  · norm_num; exact hb1

private lemma plaque_inSameLeaf {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) {φ : OpenPartialHomeomorph M Euc2} (hφ : φ ∈ F.charts)
    {a₁ a₂ t : ℝ} (ha₁ : a₁ ∈ Set.Ioo (-1 : ℝ) 1) (ha₂ : a₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    InSameLeaf F (φ.symm (vec2 a₁ t)) (φ.symm (vec2 a₂ t)) :=
  ⟨⟨_, plaque_seg_isLeafCurve F hφ ha₁ ha₂ ht⟩, by simp, by simp⟩

private def plaqueInterval {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M Euc2)
    (t : ℝ) (J : Set ℝ) : Set M :=
  {x ∈ plaque φ t | (φ x) 0 ∈ J}

private abbrev leafTop {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (x₀ : M) : TopologicalSpace {x : M // InSameLeaf F x₀ x} :=
  TopologicalSpace.generateFrom
    {S | ∃ φ ∈ F.charts, ∃ t ∈ Set.Ioo (-1 : ℝ) 1, ∃ J : Set ℝ,
      IsOpen J ∧ S = Subtype.val ⁻¹' plaqueInterval φ t J}

private lemma isOpen_leaf_iff {M : Type*} [TopologicalSpace M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (x₀ : M) (S : Set {x : M // InSameLeaf F x₀ x}) :
    @IsOpen _ (leafTop F x₀) S ↔
      ∀ x ∈ S, ∀ φ ∈ F.charts, x.1 ∈ φ.source →
        ∃ J : Set ℝ, IsOpen J ∧ (φ x.1) 0 ∈ J ∧
          Subtype.val ⁻¹' plaqueInterval φ ((φ x.1) 1) J ⊆ S := by
  let _ := leafTop F x₀
  -- First show that every basic set satisfies the RHS (using `F.plaque_compat`)
  have hbasic : ∀ B : Set {x : M // InSameLeaf F x₀ x}, (∃ φ ∈ F.charts, ∃ t ∈ Set.Ioo (-1 : ℝ) 1, ∃ J : Set ℝ,
      IsOpen J ∧ B = Subtype.val ⁻¹' plaqueInterval φ t J) →
      ∀ x ∈ B, ∀ ψ ∈ F.charts, x.1 ∈ ψ.source →
        ∃ K : Set ℝ, IsOpen K ∧ (ψ x.1) 0 ∈ K ∧
          Subtype.val ⁻¹' plaqueInterval ψ ((ψ x.1) 1) K ⊆ B := by
    rintro _ ⟨φ, hφ, t, _, J, hJo, rfl⟩ x ⟨⟨hxφ, hxt⟩, hxJ⟩ ψ hψ hxψ
    have hsq := map_mem_openSquare hψ hxψ
    let a₀ := (ψ x.1) 0
    let s₀ := (ψ x.1) 1
    have hpc := F.plaque_compat ψ hψ φ hφ (ψ x.1) (ψ.map_source hxψ)
      (by simpa [ψ.left_inv hxψ] using hxφ)
    have hv_cont : Continuous (fun a : ℝ => vec2 a s₀) :=
      cont_vec2 continuous_id continuous_const
    have hcurve : ContinuousAt (fun a : ℝ => ψ.symm (vec2 a s₀)) a₀ :=
      ContinuousAt.comp (g := ψ.symm) (f := fun a : ℝ => vec2 a s₀)
        (ψ.continuousOn_invFun.continuousAt
          (ψ.open_target.mem_nhds (vec2_mem_target hψ hsq.1 hsq.2)))
        hv_cont.continuousAt
    have hval : ψ.symm (vec2 a₀ s₀) = x.1 := by simp [a₀, s₀, vec2_eta, ψ.left_inv hxψ]
    have hJev : ∀ᶠ a in 𝓝 a₀,
        a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ψ.symm (vec2 a s₀) ∈ φ.source ∧
        (φ (ψ.symm (vec2 a s₀))) 0 ∈ J ∧ (φ (ψ.symm (vec2 a s₀))) 1 = t := by
      have hsrc_ev := hcurve.tendsto (φ.open_source.mem_nhds (hval ▸ hxφ))
      have h0_ca : ContinuousAt (fun a => (φ (ψ.symm (vec2 a s₀))) 0) a₀ :=
        (contDiff_euc_apply 0).continuous.continuousAt.comp
          ((φ.continuousAt (hval ▸ hxφ)).comp hcurve)
      have hva₀ : vec2 a₀ s₀ = ψ x.1 := vec2_eta (ψ x.1)
      have hpc_nh : {u : Euc2 | u 1 = (ψ x.1) 1 →
          (φ (ψ.symm u)) 1 = (φ (ψ.symm (ψ x.1))) 1} ∈ 𝓝 (vec2 a₀ s₀) :=
        hva₀.symm ▸ hpc
      have hpc_ev : ∀ᶠ a in 𝓝 a₀, vec2 a s₀ ∈ {u | u 1 = (ψ x.1) 1 →
          (φ (ψ.symm u)) 1 = (φ (ψ.symm (ψ x.1))) 1} :=
        hv_cont.continuousAt.preimage_mem_nhds hpc_nh
      filter_upwards [isOpen_Ioo.mem_nhds hsq.1, hsrc_ev,
        h0_ca.tendsto (hJo.mem_nhds (by simpa [hval] using hxJ)), hpc_ev] with a ha hs h0 hp
      refine ⟨ha, hs, h0, ?_⟩
      have := hp rfl; rwa [ψ.left_inv hxψ, hxt] at this
    rcases Metric.mem_nhds_iff.mp hJev with ⟨δ, hδ, hbδ⟩
    refine ⟨Set.Ioo (a₀ - δ) (a₀ + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun y hy => ?_⟩
    rcases hy with ⟨⟨hyψ, hys⟩, hya⟩
    have hsp : (ψ y.1) 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧
        ψ.symm (vec2 ((ψ y.1) 0) s₀) ∈ φ.source ∧
        (φ (ψ.symm (vec2 ((ψ y.1) 0) s₀))) 0 ∈ J ∧
        (φ (ψ.symm (vec2 ((ψ y.1) 0) s₀))) 1 = t := hbδ (by rwa [Real.ball_eq_Ioo])
    have hyeq : ψ.symm (vec2 ((ψ y.1) 0) s₀) = y.1 := by
      simp [s₀, ← hys, vec2_eta, ψ.left_inv hyψ]
    rw [hyeq] at hsp
    exact ⟨⟨hsp.2.1, hsp.2.2.2⟩, hsp.2.2.1⟩
  constructor
  · intro hS
    induction hS with
    | basic B hB => exact hbasic B hB
    | univ =>
      intro x _ φ hφ hxφ
      exact ⟨Set.univ, isOpen_univ, trivial, Set.subset_univ _⟩
    | inter A B _ _ ihA ihB =>
      intro x ⟨hxA, hxB⟩ φ hφ hxφ
      rcases ihA x hxA φ hφ hxφ with ⟨J₁, hJ₁, hm₁, hs₁⟩
      rcases ihB x hxB φ hφ hxφ with ⟨J₂, hJ₂, hm₂, hs₂⟩
      exact ⟨J₁ ∩ J₂, hJ₁.inter hJ₂, ⟨hm₁, hm₂⟩,
        fun y hy => ⟨hs₁ ⟨hy.1, hy.2.1⟩, hs₂ ⟨hy.1, hy.2.2⟩⟩⟩
    | sUnion 𝒜 _ ih =>
      intro x ⟨A, hA, hxA⟩ φ hφ hxφ
      rcases ih A hA x hxA φ hφ hxφ with ⟨J, hJ, hm, hs⟩
      exact ⟨J, hJ, hm, Set.Subset.trans hs (Set.subset_sUnion_of_mem hA)⟩
  · intro h
    have heq : S = ⋃ (x : S),
        let hcov := F.covers x.1.1
        let φ := hcov.choose
        let hJ := h x.1 x.2 φ hcov.choose_spec.1 hcov.choose_spec.2
        Subtype.val ⁻¹' plaqueInterval φ ((φ x.1.1) 1) hJ.choose := by
      ext y; constructor
      · intro hy
        refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
        set hcov := F.covers y.1
        set φ := hcov.choose
        set hJ := h y hy φ hcov.choose_spec.1 hcov.choose_spec.2
        exact ⟨⟨hcov.choose_spec.2, rfl⟩, hJ.choose_spec.2.1⟩
      · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, hy⟩
        set hcov := F.covers x.1
        set φ := hcov.choose
        set hJ := h x hx φ hcov.choose_spec.1 hcov.choose_spec.2
        exact hJ.choose_spec.2.2 hy
    rw [heq]
    refine isOpen_iUnion fun ⟨x, hx⟩ => TopologicalSpace.isOpen_generateFrom_of_mem ?_
    set hcov := F.covers x.1
    set φ := hcov.choose
    set hJ := h x hx φ hcov.choose_spec.1 hcov.choose_spec.2
    exact ⟨φ, hcov.choose_spec.1, (φ x.1) 1,
      (map_mem_openSquare hcov.choose_spec.1 hcov.choose_spec.2).2,
      hJ.choose, hJ.choose_spec.1, rfl⟩

private lemma leaf_properties {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M) (x₀ : M) :
    let _ := leafTop F x₀
    let L := {x : M // InSameLeaf F x₀ x}
    ConnectedSpace L ∧ T2Space L ∧
      (∀ φ ∈ F.charts, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        (∃ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a t))) →
        ∀ (hpl : ∀ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a t))),
        ∃ e : OpenPartialHomeomorph L ℝ,
          e.source = Subtype.val ⁻¹' plaque φ t ∧ e.target = Set.Ioo (-1) 1 ∧
          (∀ x ∈ e.source, e x = (φ x.1) 0) ∧
          (∀ a (ha : a ∈ Set.Ioo (-1 : ℝ) 1), e.symm a = ⟨φ.symm (vec2 a t), hpl a ha⟩)) ∧
      (∀ x : L, ∃ e : OpenPartialHomeomorph L ℝ,
        x ∈ e.source ∧ e.target = Set.Ioo (-1) 1) := by
  let _ := leafTop F x₀
  let L := {x : M // InSameLeaf F x₀ x}
  -- Continuity of `Subtype.val : L → M` gives `T2Space L`
  have hval_cont : Continuous (Subtype.val : L → M) := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_leaf_iff]
    intro x (hxU : x.1 ∈ U) φ hφ hxφ
    have hsq := map_mem_openSquare hφ hxφ
    let f : ℝ → M := fun a => φ.symm (vec2 a ((φ x.1) 1))
    have hfc : ContinuousOn f (Set.Ioo (-1) 1) :=
      φ.continuousOn_invFun.comp ((cont_vec2 (by fun_prop) (by fun_prop))).continuousOn
        fun a ha => vec2_mem_target hφ ha hsq.2
    have hfx : f ((φ x.1) 0) = x.1 := by simp [f, vec2_eta, φ.left_inv hxφ]
    refine ⟨Set.Ioo (-1) 1 ∩ f ⁻¹' U, hfc.isOpen_inter_preimage isOpen_Ioo hU,
      ⟨hsq.1, by change f ((φ x.1) 0) ∈ U; rwa [hfx]⟩, fun y ⟨⟨hyφ, hyt⟩, _, hyf⟩ => ?_⟩
    have hfy : f ((φ y.1) 0) = y.1 := by simp [f, ← hyt, vec2_eta, φ.left_inv hyφ]
    change y.1 ∈ U; rw [← hfy]; exact hyf
  have hT2 : T2Space L := T2Space.of_injective_continuous Subtype.val_injective hval_cont
  -- Connectedness: every `x : L` is joined to `⟨x₀, refl⟩` by a leaf-continuous curve
  have hconn : ConnectedSpace L := by
    let base : L := ⟨x₀, inSameLeaf_refl F x₀⟩
    have : Nonempty L := ⟨base⟩
    have hpath : ∀ z : L, ∃ γ : ℝ → L, ContinuousOn γ (Set.Icc 0 1) ∧
        γ 0 = base ∧ γ 1 = z := by
      rintro ⟨z, α, ha0, ha1⟩
      have hmem : ∀ s : ℝ, InSameLeaf F x₀ (α.1 (Set.projIcc 0 1 zero_le_one s)) := by
        intro s
        set r : ℝ := (Set.projIcc 0 1 zero_le_one s : ℝ)
        have hr : r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one s).2
        refine ⟨⟨fun u => α.1 (r * u), isLeafCurve_reparam α.2 (by fun_prop) fun u hu =>
          ⟨mul_nonneg hr.1 hu.1, mul_le_one₀ hr.2 hu.1 hu.2⟩⟩,
          by simpa using ha0, by simp⟩
      let γ : ℝ → L := fun s => ⟨α.1 (Set.projIcc 0 1 zero_le_one s), hmem s⟩
      have hγc : ContinuousOn γ (Set.Icc 0 1) := by
        intro s hs U hU
        rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hγV⟩
        rcases F.covers (γ s).1 with ⟨φ, hφ, hxφ⟩
        rcases (isOpen_leaf_iff F x₀ V).mp hVo (γ s) hγV φ hφ hxφ with ⟨J, hJo, hmJ, hJsub⟩
        have hγs : (γ s).1 = α.1 s :=
          congrArg α.1 (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs))
        have hev_pl := α.2.2 s hs φ hφ (hγs ▸ hxφ)
        have hca : ContinuousWithinAt (fun u => (φ (α.1 u)) 0) (Set.Icc 0 1) s :=
          ContinuousAt.comp_continuousWithinAt
            ((contDiff_euc_apply 0).continuous.continuousAt.comp (φ.continuousAt (hγs ▸ hxφ)))
            (α.2.1 s hs)
        have hev_J : ∀ᶠ u in 𝓝[Set.Icc 0 1] s, (φ (α.1 u)) 0 ∈ J :=
          hca.preimage_mem_nhdsWithin (hJo.mem_nhds (hγs ▸ hmJ))
        show ∀ᶠ u in 𝓝[Set.Icc 0 1] s, γ u ∈ U
        filter_upwards [self_mem_nhdsWithin, hev_pl, hev_J] with u hu hpl h0J
        apply hVU; apply hJsub
        have hγu : (γ u).1 = α.1 u :=
          congrArg α.1 (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hu))
        exact ⟨⟨by rw [hγu]; exact hpl.1, by rw [hγu, hγs]; exact hpl.2⟩, by rw [hγu]; exact h0J⟩
      exact ⟨γ, hγc, Subtype.ext (by simpa [γ] using ha0), Subtype.ext (by simpa [γ] using ha1)⟩
    have hpre : IsPreconnected (Set.univ : Set L) :=
      isPreconnected_of_forall_pair fun x _ y _ => by
        rcases hpath x with ⟨γ₁, hc₁, h10, h11⟩
        rcases hpath y with ⟨γ₂, hc₂, h20, h21⟩
        exact ⟨γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1, Set.subset_univ _,
          Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h11⟩,
          Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, h21⟩,
          (isPreconnected_Icc.image γ₁ hc₁).union'
            ⟨base, ⟨0, ⟨le_rfl, zero_le_one⟩, h10⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h20⟩⟩
            (isPreconnected_Icc.image γ₂ hc₂)⟩
    exact { toNonempty := ⟨base⟩, isPreconnected_univ := hpre }
  -- Plaque local homeomorphisms `e : OpenPartialHomeomorph L ℝ`
  have hplaque : ∀ φ ∈ F.charts, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (∃ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a t))) →
      ∀ (hpl : ∀ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a t))),
      ∃ e : OpenPartialHomeomorph L ℝ,
        e.source = Subtype.val ⁻¹' plaque φ t ∧ e.target = Set.Ioo (-1) 1 ∧
        (∀ x ∈ e.source, e x = (φ x.1) 0) ∧
        (∀ a (ha : a ∈ Set.Ioo (-1 : ℝ) 1), e.symm a = ⟨φ.symm (vec2 a t), hpl a ha⟩) := by
    intro φ hφ t ht _ hpl
    let invf : ℝ → L := fun a =>
      if ha : a ∈ Set.Ioo (-1 : ℝ) 1 then ⟨φ.symm (vec2 a t), hpl a ha⟩
      else ⟨x₀, inSameLeaf_refl F x₀⟩
    let e : OpenPartialHomeomorph L ℝ :=
      { toFun := fun x => (φ x.1) 0
        invFun := invf
        source := Subtype.val ⁻¹' plaque φ t
        target := Set.Ioo (-1) 1
        map_source' := fun x hx => (map_mem_openSquare hφ hx.1).1
        map_target' := fun a ha => by
          have hvt := vec2_mem_target hφ ha ht
          simp only [invf, dif_pos ha]
          exact ⟨φ.map_target hvt, by simp [φ.right_inv hvt]⟩
        left_inv' := fun x hx => by
          have ha : (φ x.1) 0 ∈ Set.Ioo (-1 : ℝ) 1 := (map_mem_openSquare hφ hx.1).1
          simp only [invf, dif_pos ha]
          ext1; simp [← hx.2, vec2_eta, φ.left_inv hx.1]
        right_inv' := fun a ha => by
          simp only [invf, dif_pos ha, φ.right_inv (vec2_mem_target hφ ha ht), vec2_zero]
        open_source := TopologicalSpace.isOpen_generateFrom_of_mem
          ⟨φ, hφ, t, ht, Set.univ, isOpen_univ, by ext x; simp [plaqueInterval]⟩
        open_target := isOpen_Ioo
        continuousOn_toFun := by
          have hos : IsOpen ((Subtype.val : L → M) ⁻¹' plaque φ t) :=
            TopologicalSpace.isOpen_generateFrom_of_mem
              ⟨φ, hφ, t, ht, Set.univ, isOpen_univ, by ext x; simp [plaqueInterval]⟩
          rw [continuousOn_open_iff hos]
          intro J hJ
          exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ, hφ, t, ht, J, hJ, rfl⟩
        continuousOn_invFun := by
          rw [continuousOn_open_iff isOpen_Ioo]
          intro S hS
          rw [isOpen_iff_mem_nhds]
          intro a ⟨ha, hinvS⟩
          have hvt := vec2_mem_target hφ ha ht
          have hinv_eq : invf a = ⟨φ.symm (vec2 a t), hpl a ha⟩ := dif_pos ha
          rcases (isOpen_leaf_iff F x₀ S).mp hS (invf a) hinvS φ hφ
            (by rw [hinv_eq]; exact φ.map_target hvt) with ⟨J, hJo, hmJ, hJsub⟩
          have haJ : a ∈ J := by
            rw [hinv_eq, φ.right_inv hvt] at hmJ; exact hmJ
          have ht_eq : (φ (invf a).1) 1 = t := by rw [hinv_eq, φ.right_inv hvt]; rfl
          filter_upwards [(isOpen_Ioo.inter hJo).mem_nhds ⟨ha, haJ⟩] with b ⟨hb, hbJ⟩
          refine ⟨hb, hJsub ?_⟩
          have hvb := vec2_mem_target hφ hb ht
          simp only [invf, dif_pos hb, Set.mem_preimage, plaqueInterval, plaque, ht_eq]
          exact ⟨⟨φ.map_target hvb, by simp [φ.right_inv hvb]⟩, by simp [φ.right_inv hvb, hbJ]⟩ }
    exact ⟨e, rfl, rfl, fun _ _ => rfl, fun a ha => dif_pos ha⟩
  have hloc : ∀ x : L, ∃ e : OpenPartialHomeomorph L ℝ,
      x ∈ e.source ∧ e.target = Set.Ioo (-1) 1 := by
    intro x
    rcases F.covers x.1 with ⟨φ, hφ, hxφ⟩
    have hsq := map_mem_openSquare hφ hxφ
    have hpl : ∀ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a ((φ x.1) 1))) := by
      intro a ha
      have hsym : φ.symm (vec2 ((φ x.1) 0) ((φ x.1) 1)) = x.1 := by
        rw [vec2_eta, φ.left_inv hxφ]
      have h12 := plaque_inSameLeaf F hφ hsq.1 ha hsq.2
      rw [hsym] at h12; exact inSameLeaf_trans F x.2 h12
    obtain ⟨e, he_src, he_tgt, _, _⟩ := hplaque φ hφ ((φ x.1) 1) hsq.2 ⟨_, hsq.1, hpl _ hsq.1⟩ hpl
    exact ⟨e, he_src.symm ▸ ⟨hxφ, rfl⟩, he_tgt⟩
  exact ⟨hconn, hT2, hplaque, hloc⟩

section CoveringObstruction
open scoped unitInterval
open Bundle

private lemma norm_sq_euc3 (v : Euc3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-! ### 1. Disjoint-slice covering criterion & finite-fiber covering from compact T2 -/

private lemma isEvenlyCovered_of_disjoint_slices {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {x : X}
    {ι : Type*} [Nonempty ι]
    (W : Set X) (hW_open : IsOpen W) (hxW : x ∈ W)
    (e : ι → OpenPartialHomeomorph E X)
    (he_eq : ∀ i, ∀ y ∈ (e i).source, e i y = p y)
    (he_tgt : ∀ i, W ⊆ (e i).target)
    (he_disj : ∀ i j, i ≠ j → Disjoint (e i).source (e j).source)
    (he_cover : p ⁻¹' W ⊆ ⋃ i, (e i).source) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  classical
  have hfib_eq : p ⁻¹' {x} = Set.range fun i : ι => (e i).symm x := by
    ext y; constructor
    · intro (hy : p y = x)
      have hyW : y ∈ p ⁻¹' W := by change p y ∈ W; rwa [hy]
      rcases Set.mem_iUnion.mp (he_cover hyW) with ⟨i, hi⟩
      exact ⟨i, by show (e i).symm x = y; rw [← hy, ← he_eq i y hi, (e i).left_inv hi]⟩
    · rintro ⟨i, rfl⟩
      have hs := (e i).map_target (he_tgt i hxW)
      change p ((e i).symm x) = x
      rw [← he_eq i _ hs, (e i).right_inv (he_tgt i hxW)]
  let Fib : Type _ := p ⁻¹' {x}
  have hinj : Function.Injective (fun i : ι => (e i).symm x) := by
    intro i j (hij : (e i).symm x = (e j).symm x)
    by_contra hne
    have h1 : (e i).symm x ∈ (e i).source := (e i).map_target (he_tgt i hxW)
    have h2 : (e i).symm x ∈ (e j).source := by rw [hij]; exact (e j).map_target (he_tgt j hxW)
    exact Set.disjoint_left.mp (he_disj i j hne) h1 h2
  have hex_idx : ∀ s : Fib, ∃ i : ι, (e i).symm x = s.1 := fun s =>
    Set.ext_iff.mp hfib_eq s.1 |>.mp s.2
  let idx : Fib → ι := fun s => Classical.choose (hex_idx s)
  have hidx : ∀ s : Fib, (e (idx s)).symm x = s.1 := fun s => Classical.choose_spec (hex_idx s)
  have hidx_inj : Function.Injective idx := fun s t h =>
    Subtype.ext (by rw [← hidx s, ← hidx t, h])
  have hidx_surj : Function.Surjective idx := fun i => by
    have hm : (e i).symm x ∈ p ⁻¹' {x} := hfib_eq ▸ ⟨i, rfl⟩
    exact ⟨⟨(e i).symm x, hm⟩, hinj (hidx ⟨(e i).symm x, hm⟩)⟩
  let S : ι → Set E := fun i => (e i).source ∩ p ⁻¹' W
  have hS_open : ∀ i, IsOpen (S i) := fun i => by
    have hEq : S i = (e i).source ∩ (e i) ⁻¹' W := by
      ext y; constructor <;> rintro ⟨hy1, hy2⟩
      · exact ⟨hy1, by change e i y ∈ W; rwa [he_eq i y hy1]⟩
      · exact ⟨hy1, by change p y ∈ W; rwa [← he_eq i y hy1]⟩
    rw [hEq]
    exact (e i).continuousOn.isOpen_inter_preimage (e i).open_source hW_open
  have hDisc : DiscreteTopology Fib := discreteTopology_iff_isOpen_singleton.mpr fun s => by
    have hsing : ({s} : Set Fib) = Subtype.val ⁻¹' S (idx s) := by
      ext t; constructor
      · intro hst
        rw [Set.mem_singleton_iff.mp hst]
        have hs1 : (e (idx s)).symm x ∈ (e (idx s)).source :=
          (e (idx s)).map_target (he_tgt (idx s) hxW)
        rw [hidx s] at hs1
        exact ⟨hs1, by change p s.1 ∈ W; rw [show p s.1 = x from s.2]; exact hxW⟩
      · intro ht
        by_contra hne
        have hs1 : s.1 ∈ (e (idx s)).source := by
          rw [← hidx s]; exact (e (idx s)).map_target (he_tgt (idx s) hxW)
        have ht1 : t.1 ∈ (e (idx t)).source := by
          rw [← hidx t]; exact (e (idx t)).map_target (he_tgt (idx t) hxW)
        have : t.1 ∈ (e (idx s)).source := ht.1
        exact Set.disjoint_left.mp (he_disj _ _ (hidx_inj.ne hne)) ht1 this
    rw [hsing]; exact (hS_open (idx s)).preimage continuous_subtype_val
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let s₀ : Fib := ⟨(e i₀).symm x, hfib_eq ▸ ⟨i₀, rfl⟩⟩
  have hmem_unique : ∀ y s, y ∈ S (idx s) → ∀ t, y ∈ S (idx t) → s = t := by
    intro y s hs t ht
    by_contra hne
    exact Set.disjoint_left.mp (he_disj _ _ (hidx_inj.ne hne)) hs.1 ht.1
  let tf : E → X × Fib := fun y =>
    if h : ∃ s : Fib, y ∈ S (idx s) then (p y, Classical.choose h) else (p y, s₀)
  let invf : X × Fib → E := fun q => (e (idx q.2)).symm q.1
  have htf : ∀ s : Fib, ∀ y ∈ S (idx s), tf y = (p y, s) := by
    intro s y hy
    have hex : ∃ t : Fib, y ∈ S (idx t) := ⟨s, hy⟩
    have hch : Classical.choose hex = s := hmem_unique y _ (Classical.choose_spec hex) s hy
    change (if h : ∃ t : Fib, y ∈ S (idx t) then (p y, Classical.choose h) else (p y, s₀)) = _
    rw [dif_pos hex, hch]
  have hcovS : p ⁻¹' W = ⋃ s : Fib, S (idx s) := by
    ext y; constructor
    · intro hy
      rcases Set.mem_iUnion.mp (he_cover hy) with ⟨i, hi⟩
      rcases hidx_surj i with ⟨s, rfl⟩
      exact Set.mem_iUnion.mpr ⟨s, hi, hy⟩
    · rintro ⟨_, ⟨s, rfl⟩, hy⟩; exact hy.2
  have hinv_mem : ∀ w ∈ W, ∀ s : Fib, invf (w, s) ∈ S (idx s) := by
    intro w hw s
    have hsrc : (e (idx s)).symm w ∈ (e (idx s)).source :=
      (e (idx s)).map_target (he_tgt (idx s) hw)
    refine ⟨hsrc, ?_⟩
    change p ((e (idx s)).symm w) ∈ W
    rw [← he_eq (idx s) _ hsrc, (e (idx s)).right_inv (he_tgt (idx s) hw)]
    exact hw
  let tr : Trivialization Fib p :=
    { toFun := tf
      invFun := invf
      source := p ⁻¹' W
      target := W ×ˢ Set.univ
      map_source' := fun y hy => by
        have h1 : (tf y).1 = p y := by dsimp only [tf]; split_ifs <;> rfl
        exact ⟨h1.symm ▸ hy, Set.mem_univ _⟩
      map_target' := fun q hq => (hinv_mem q.1 hq.1 q.2).2
      left_inv' := fun y hy => by
        rw [hcovS] at hy
        rcases Set.mem_iUnion.mp hy with ⟨s, hys⟩
        rw [htf s y hys]
        show (e (idx s)).symm (p y) = y
        rw [← he_eq (idx s) y hys.1, (e (idx s)).left_inv hys.1]
      right_inv' := fun q hq => by
        rcases q with ⟨w, s⟩
        have hm := hinv_mem w hq.1 s
        rw [htf s _ hm]
        refine Prod.ext ?_ rfl
        show p ((e (idx s)).symm w) = w
        rw [← he_eq (idx s) _ hm.1, (e (idx s)).right_inv (he_tgt (idx s) hq.1)]
      open_source := hcovS ▸ isOpen_iUnion fun s => hS_open (idx s)
      open_target := hW_open.prod isOpen_univ
      continuousOn_toFun := by
        intro y hy
        rw [hcovS] at hy
        rcases Set.mem_iUnion.mp hy with ⟨s, hys⟩
        have hp_on : ContinuousOn p (S (idx s)) :=
          ((e (idx s)).continuousOn.mono fun z hz => hz.1).congr fun z hz =>
            (he_eq (idx s) z hz.1).symm
        have hcont_tf : ContinuousOn tf (S (idx s)) :=
          (hp_on.prodMk continuousOn_const).congr fun z hz => htf s z hz
        exact (hcont_tf.continuousAt ((hS_open (idx s)).mem_nhds hys)).continuousWithinAt
      continuousOn_invFun := by
        rintro ⟨w, s⟩ ⟨hw, _⟩
        have hopen_ws : IsOpen (W ×ˢ ({s} : Set Fib)) := hW_open.prod (isOpen_discrete {s})
        have hc : ContinuousOn (fun q : X × Fib => (e (idx s)).symm q.1)
            (W ×ˢ ({s} : Set Fib)) :=
          ((e (idx s)).continuousOn_invFun.mono (he_tgt (idx s))).comp
            continuousOn_fst (fun q hq => hq.1)
        have hcont_ws : ContinuousOn invf (W ×ˢ ({s} : Set Fib)) :=
          hc.congr fun q hq => by
            have hqs : q.2 = s := hq.2
            simp [invf, hqs]
        exact (hcont_ws.continuousAt (hopen_ws.mem_nhds ⟨hw, rfl⟩)).continuousWithinAt
      baseSet := W
      open_baseSet := hW_open
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun y _ => by
        change (tf y).1 = p y; dsimp only [tf]; split_ifs <;> rfl }
  exact IsEvenlyCovered.of_trivialization (t := tr) hxW

private lemma t2_pairwise_disjoint_nhds {E : Type*} [TopologicalSpace E] [T2Space E]
    (F : Finset E) :
    ∃ U : E → Set E, (∀ a ∈ F, IsOpen (U a) ∧ a ∈ U a) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (U a) (U b) := by
  classical
  have hpair : ∀ a b : E, ∃ V W : Set E,
      IsOpen V ∧ IsOpen W ∧ (a ≠ b → a ∈ V ∧ b ∈ W ∧ Disjoint V W) := by
    intro a b
    by_cases h : a = b
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun hne => (hne h).elim⟩
    · rcases t2_separation h with ⟨V, W, hV, hW, ha, hb, hdisj⟩
      exact ⟨V, W, hV, hW, fun _ => ⟨ha, hb, hdisj⟩⟩
  choose V W hVo hWo hVW using hpair
  refine ⟨fun a => (⋂ b ∈ F.erase a, V a b) ∩ (⋂ b ∈ F.erase a, W b a), ?_, ?_⟩
  · intro a _
    refine ⟨(F.erase a).finite_toSet.isOpen_biInter (fun b _ => hVo a b) |>.inter
      ((F.erase a).finite_toSet.isOpen_biInter fun b _ => hWo b a),
      Set.mem_iInter₂.mpr (fun b hb => (hVW a b (Finset.ne_of_mem_erase hb).symm).1),
      Set.mem_iInter₂.mpr (fun b hb => (hVW b a (Finset.ne_of_mem_erase hb)).2.1)⟩
  · intro a ha b hb hab
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    have h1 : z ∈ V a b := Set.mem_iInter₂.mp hza.1 b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
    have h2 : z ∈ W a b := Set.mem_iInter₂.mp hzb.2 a (Finset.mem_erase.mpr ⟨hab, ha⟩)
    exact Set.disjoint_left.mp (hVW a b hab).2.2 h1 h2

lemma isCoveringMap_of_isLocalHomeomorph_compact {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [CompactSpace E] [Nonempty E] [T2Space E]
    [ConnectedSpace X] [T2Space X] {p : E → X} (hp : IsLocalHomeomorph p) :
    IsCoveringMap p ∧ Function.Surjective p ∧ ∀ x : X, (p ⁻¹' {x}).Finite := by
  have hcont : Continuous p := hp.continuous
  have hsurj : Function.Surjective p := by
    have hcl : IsClosed (Set.range p) := (isCompact_range hcont).isClosed
    have hop : IsOpen (Set.range p) := Set.image_univ ▸ hp.isOpenMap Set.univ isOpen_univ
    exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hcl, hop⟩ (Set.range_nonempty p))
  have hfin : ∀ x : X, (p ⁻¹' {x}).Finite := fun x => by
    have hcomp : IsCompact (p ⁻¹' {x}) := (isClosed_singleton.preimage hcont).isCompact
    choose e he_mem he_eq using fun y : E => hp y
    rcases hcomp.elim_finite_subcover (fun y => (e y).source) (fun y => (e y).open_source)
      (fun y _ => Set.mem_iUnion.mpr ⟨y, he_mem y⟩) with ⟨t, ht⟩
    refine (t.finite_toSet.biUnion fun y _ =>
      (show ((e y).source ∩ p ⁻¹' {x}).Finite from ?_)).subset fun z hz => ?_
    · refine Set.Subsingleton.finite fun a ha b hb => (e y).injOn ha.1 hb.1 ?_
      have hpa : p a = e y a := congrFun (he_eq y) a
      have hpb : p b = e y b := congrFun (he_eq y) b
      rw [← hpa, ← hpb, ha.2, hb.2]
    · rcases Set.mem_iUnion₂.mp (ht hz) with ⟨y, hy, hzy⟩
      exact Set.mem_biUnion hy ⟨hzy, hz⟩
  refine ⟨fun x => ?_, hsurj, hfin⟩
  classical
  let F : Finset E := (hfin x).toFinset
  have hmemF : ∀ y, y ∈ F ↔ p y = x := fun y => by simp [F]
  have : Nonempty F := by rcases hsurj x with ⟨y, hy⟩; exact ⟨⟨y, (hmemF y).mpr hy⟩⟩
  rcases t2_pairwise_disjoint_nhds F with ⟨U, hUo, hUd⟩
  choose e₀ he₀_mem he₀_eq using fun y : F => hp y.1
  let e : F → OpenPartialHomeomorph E X := fun y => (e₀ y).restrOpen (U y.1) (hUo y.1 y.2).1
  have hy_src : ∀ y : F, y.1 ∈ (e y).source := fun y => ⟨he₀_mem y, (hUo y.1 y.2).2⟩
  have he_eq : ∀ y : F, ∀ z ∈ (e y).source, e y z = p z := fun y z _ => (congrFun (he₀_eq y) z).symm
  have hx_tgt : ∀ y : F, x ∈ (e y).target := fun y => by
    have : e y y.1 = x := by rw [he_eq y y.1 (hy_src y), (hmemF y.1).mp y.2]
    exact this ▸ (e y).map_source (hy_src y)
  let K : Set E := (⋃ y : F, (e y).source)ᶜ
  have hK_closed : IsClosed K := (isOpen_iUnion fun y => (e y).open_source).isClosed_compl
  have hpK_closed : IsClosed (p '' K) := (hK_closed.isCompact.image hcont).isClosed
  have hx_not_pK : x ∉ p '' K := by
    rintro ⟨z, hzK, hzx⟩
    exact hzK (Set.mem_iUnion.mpr ⟨⟨z, (hmemF z).mpr hzx⟩, hy_src _⟩)
  let W : Set X := (⋂ y : F, (e y).target) ∩ (p '' K)ᶜ
  have hW_open : IsOpen W :=
    (isOpen_iInter_of_finite fun y => (e y).open_target).inter hpK_closed.isOpen_compl
  have hxW : x ∈ W := ⟨Set.mem_iInter.mpr hx_tgt, hx_not_pK⟩
  have he_disj : ∀ a b : F, a ≠ b → Disjoint (e a).source (e b).source := fun a b hab =>
    (hUd a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)).mono
      (fun _ hz => hz.2) (fun _ hz => hz.2)
  have he_cover : p ⁻¹' W ⊆ ⋃ y : F, (e y).source := fun z hz => by
    by_contra hnot
    exact hz.2 ⟨z, hnot, rfl⟩
  exact isEvenlyCovered_of_disjoint_slices W hW_open hxW e he_eq
    (fun y _ hw => Set.mem_iInter.mp hw.1 y) he_disj he_cover

/-! ### 2. Every loop in `S²` is nullhomotopic relative to `{0, 1}` -/

private noncomputable def normalizeSphere2 (v : Euc3) (hv : v ≠ 0) : Sphere2 :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma sphere2_loop_omitting_point_nullhomotopic (γ : C(I, Sphere2)) (hγ : γ 0 = γ 1)
    (q : Sphere2) (hq : ∀ s : I, γ s ≠ q) :
    ∃ H : C(I × I, Sphere2),
      (∀ s, H (0, s) = γ s) ∧ (∀ s, H (1, s) = γ 0) ∧
      (∀ t, H (t, 0) = γ 0) ∧ (∀ t, H (t, 1) = γ 0) := by
  -- Use Mathlib's stereographic projection `stereographic' 2 q : Sphere2 \ {q} ≃ₜ ℝ²`
  have hqnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  let st := stereographic hqnorm
  have hst_src : ∀ s : I, γ s ∈ st.source := fun s => by
    rw [stereographic_source]; exact hq s
  let g : I → (ℝ ∙ q.1)ᗮ := fun s => st (γ s)
  have hg : Continuous g := st.continuousOn.comp_continuous γ.continuous hst_src
  let G : I × I → (ℝ ∙ q.1)ᗮ := fun p =>
    ((1 : ℝ) - (p.1 : ℝ)) • g p.2 + (p.1 : ℝ) • g 0
  have hG : Continuous G :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hg.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hst_inv : Continuous st.symm := by
    rw [← continuousOn_univ, ← stereographic_target hqnorm]; exact st.continuousOn_invFun
  refine ⟨⟨fun p => st.symm (G p), hst_inv.comp hG⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    have hGs : G (0, s) = g s := by
      change ((1 : ℝ) - (0 : ℝ)) • g s + (0 : ℝ) • g 0 = g s; rw [sub_zero, one_smul, zero_smul, add_zero]
    change st.symm (G (0, s)) = γ s; rw [hGs]; exact st.left_inv (hst_src s)
  · intro s
    have hGs : G (1, s) = g 0 := by
      change ((1 : ℝ) - (1 : ℝ)) • g s + (1 : ℝ) • g 0 = g 0; rw [sub_self, zero_smul, one_smul, zero_add]
    change st.symm (G (1, s)) = γ 0; rw [hGs]; exact st.left_inv (hst_src 0)
  · intro t
    have hGt : G (t, 0) = g 0 := by
      change ((1 : ℝ) - (t : ℝ)) • g 0 + (t : ℝ) • g 0 = g 0; rw [sub_smul, one_smul, sub_add_cancel]
    change st.symm (G (t, 0)) = γ 0; rw [hGt]; exact st.left_inv (hst_src 0)
  · intro t
    have hg1 : g 1 = g 0 := congrArg st hγ.symm
    have hGt : G (t, 1) = g 0 := by
      change ((1 : ℝ) - (t : ℝ)) • g 1 + (t : ℝ) • g 0 = g 0
      rw [hg1, sub_smul, one_smul, sub_add_cancel]
    change st.symm (G (t, 1)) = γ 0; rw [hGt]; exact st.left_inv (hst_src 0)

private lemma exists_sphere2_not_in_finite_spans (N : ℕ) (a b : Fin N → Euc3) :
    ∃ q : Sphere2, ∀ k : Fin N, q.1 ∉ Submodule.span ℝ ({a k, b k} : Set Euc3) := by
  -- Every 2-generator span in ℝ³ has a nonzero orthogonal vector `n k`.
  have horth : ∀ k : Fin N, ∃ n : Euc3, n ≠ 0 ∧
      ∀ v ∈ Submodule.span ℝ ({a k, b k} : Set Euc3), @inner ℝ Euc3 _ n v = 0 := by
    intro k
    let W := Submodule.span ℝ ({a k, b k} : Set Euc3)
    have hlt : Module.finrank ℝ W < Module.finrank ℝ Euc3 := by
      have hW : Module.finrank ℝ W ≤ 2 := by
        calc Module.finrank ℝ W
            ≤ ({a k, b k} : Finset Euc3).card := by
              simpa [W] using finrank_span_le_card ({a k, b k} : Set Euc3)
          _ ≤ 2 := Finset.card_le_two
      have hE : Module.finrank ℝ Euc3 = 3 := finrank_euclideanSpace_fin
      omega
    have hne_top : W ≠ ⊤ := fun h => by rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
    have horth_ne : Wᗮ ≠ ⊥ := fun h => by
      have : W = ⊤ := by
        have h1 := W.orthogonal_orthogonal
        rw [h] at h1; simpa using h1.symm
      exact hne_top this
    rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨n, hn, hn0⟩
    exact ⟨n, hn0, fun v hv => (Submodule.mem_orthogonal' W n).mp hn v hv⟩
  choose n hn0 hno using horth
  -- Moment curve `c t = (1, t, t²)`: for each k, `⟪n k, c t⟫` is a nonzero polynomial of deg ≤ 2
  let P : Fin N → Polynomial ℝ := fun k =>
    Polynomial.C (n k 0) + Polynomial.C (n k 1) * Polynomial.X +
      Polynomial.C (n k 2) * Polynomial.X ^ 2
  have hP_ne : ∀ k : Fin N, P k ≠ 0 := fun k h => by
    apply hn0 k
    ext i
    have hc : (P k).coeff i.1 = 0 := by rw [h]; simp
    fin_cases i <;> simp [P, sq] at hc ⊢ <;> exact hc
  classical
  let bad : Finset ℝ := Finset.univ.biUnion fun k : Fin N => (P k).roots.toFinset
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := Infinite.exists_notMem_finset bad
  let v : Euc3 := mkEuc3 1 t (t ^ 2)
  have hv0 : v ≠ 0 := fun h => by
    have : v 0 = 0 := by rw [h]; simp
    norm_num [v] at this
  refine ⟨normalizeSphere2 v hv0, fun k hmem => ?_⟩
  have h0 : @inner ℝ Euc3 _ (n k) ((normalizeSphere2 v hv0).1) = 0 := hno k _ hmem
  rw [normalizeSphere2, inner_smul_right] at h0
  have hinv : (‖v‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv0)
  have hinner : @inner ℝ Euc3 _ (n k) v = 0 := (mul_eq_zero.mp h0).resolve_left hinv
  have heval : (P k).eval t = 0 := by
    have hi : ∑ i : Fin 3, n k i * v i = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
    rw [Fin.sum_univ_three] at hi
    simp only [v, mkEuc3_zero, mkEuc3_one, mkEuc3_two] at hi
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  exact ht (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne k)).mpr heval)⟩)

private lemma chord_norm_pos {u w : Sphere2} (hdist : ‖u.1 - w.1‖ < 1)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - c) • u.1 + c • w.1) ≠ 0 := by
  have heq : (1 - c) • u.1 + c • w.1 = u.1 - c • (u.1 - w.1) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq]
  intro h0
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hcw : ‖c • (u.1 - w.1)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.1]
    by_cases hc0 : c = 0
    · simp [hc0]
    · calc c * ‖u.1 - w.1‖ < c * 1 := mul_lt_mul_of_pos_left hdist (lt_of_le_of_ne hc.1 (Ne.symm hc0))
        _ = c := mul_one c
        _ ≤ 1 := hc.2
  have : ‖u.1‖ = ‖c • (u.1 - w.1)‖ := congrArg norm (sub_eq_zero.mp h0)
  linarith

lemma sphere2_loop_nullhomotopic (γ : C(I, Sphere2)) (hγ : γ 0 = γ 1) :
    ∃ H : C(I × I, Sphere2),
      (∀ s, H (0, s) = γ s) ∧ (∀ s, H (1, s) = γ 0) ∧
      (∀ t, H (t, 0) = γ 0) ∧ (∀ t, H (t, 1) = γ 0) := by
  -- Extend γ to ℝ by clamping to [0, 1]
  let g : ℝ → Sphere2 := fun s => γ (Set.projIcc 0 1 zero_le_one s)
  have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
  have huc : UniformContinuousOn (fun s : ℝ => (g s).1) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_subtype_val.comp hg_cont).continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (1 / 2) (by norm_num) with ⟨δ, hδ, hδ_dist⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    have : (0 : ℝ) < N := lt_trans this hN
    exact Nat.cast_pos.mp this
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN_real, mul_comm, ← div_lt_iff₀ hδ]; exact hN
  -- Piecewise chord approximation `chord s` for `s ∈ [0, 1]`
  let knot : ℕ → Sphere2 := fun k => g ((k : ℝ) / N)
  let rawChord : ℝ → Euc3 := fun s =>
    let k : ℕ := min (N - 1) ⌊s * N⌋₊
    let u : ℝ := s * N - k
    (1 - u) • (knot k).1 + u • (knot (k + 1)).1
  have hpiece : ∀ k < N, ∀ s : ℝ, (k : ℝ) / N ≤ s → s ≤ ((k + 1 : ℕ) : ℝ) / N →
      rawChord s = (1 - (s * N - k)) • (knot k).1 + (s * N - k) • (knot (k + 1)).1 := by
    intro k hk s hlo hhi
    have hsN_lo : (k : ℝ) ≤ s * N := (div_le_iff₀ hN_real).mp hlo
    have hsN_hi : s * N ≤ (k : ℝ) + 1 := by
      have := (le_div_iff₀ hN_real).mp hhi; push_cast at this; exact this
    by_cases htop : s * N = (k : ℝ) + 1
    · by_cases hklast : k = N - 1
      · have hfl : ⌊s * N⌋₊ = k + 1 := by
          rw [htop]; exact_mod_cast Nat.floor_natCast (k + 1)
        have hmin : min (N - 1) ⌊s * N⌋₊ = k := by rw [hfl]; omega
        simp only [rawChord, hmin]
      · have hfl : ⌊s * N⌋₊ = k + 1 := by
          rw [htop]; exact_mod_cast Nat.floor_natCast (k + 1)
        have hmin : min (N - 1) ⌊s * N⌋₊ = k + 1 := by rw [hfl]; omega
        dsimp only [rawChord]
        rw [hmin, htop]; push_cast; simp
    · have hlt : s * N < (k : ℝ) + 1 := lt_of_le_of_ne hsN_hi htop
      have hfl : ⌊s * N⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hsN_lo)).mpr
        ⟨hsN_lo, hlt⟩
      have hmin : min (N - 1) ⌊s * N⌋₊ = k := by rw [hfl]; omega
      simp only [rawChord, hmin]
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k < N,
      (k : ℝ) / N ≤ s ∧ s ≤ ((k + 1 : ℕ) : ℝ) / N := by
    intro s ⟨hs0, hs1⟩
    let k := min (N - 1) ⌊s * N⌋₊
    refine ⟨k, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hN_real]
      by_cases h : ⌊s * N⌋₊ ≤ N - 1
      · simp only [k, min_eq_right h]; exact Nat.floor_le (mul_nonneg hs0 hN_real.le)
      · simp only [k, min_eq_left (le_of_not_ge h)]
        have h1 : (N - 1 : ℕ) + 1 ≤ ⌊s * N⌋₊ := by omega
        have h2 : ((N : ℕ) : ℝ) ≤ s * N := by
          have : (((N - 1) + 1 : ℕ) : ℝ) ≤ s * N :=
            le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (mul_nonneg hs0 hN_real.le))
          rwa [Nat.sub_add_cancel hN_pos] at this
        have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
        linarith
    · rw [le_div_iff₀ hN_real]
      by_cases h : ⌊s * N⌋₊ ≤ N - 1
      · simp only [k, min_eq_right h]; push_cast
        exact (Nat.lt_floor_add_one (s * N)).le
      · simp only [k, min_eq_left (le_of_not_ge h), Nat.sub_add_cancel hN_pos]
        nlinarith
  have hraw_cont : ContinuousOn rawChord (Set.Icc 0 1) := by
    intro s hs
    have hcov : Set.Icc (0 : ℝ) 1 = ⋃ k : Fin N,
        Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N) := by
      ext r; constructor
      · intro hr
        rcases hsub r hr with ⟨k, hk, h1, h2⟩
        exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h1, h2⟩
      · rintro ⟨_, ⟨k, rfl⟩, h1, h2⟩
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hN_real.le) h1,
          le_trans h2 ((div_le_one hN_real).mpr (Nat.cast_le.mpr k.2))⟩
    -- Glue finite closed cover
    have hall : ∀ k : Fin N, ContinuousOn rawChord
        (Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N)) := fun k => by
      let fk : ℝ → Euc3 := fun r =>
        (1 - (r * N - k.1)) • (knot k.1).1 + (r * N - k.1) • (knot (k.1 + 1)).1
      have hfk : Continuous fk := by fun_prop
      exact hfk.continuousOn.congr fun r hr => hpiece k.1 k.2 r hr.1 hr.2
    -- Locally finite closed family in Icc 0 1
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hδk : ∀ k : Fin N, ∃ η > 0, ∀ r ∈ Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N),
        dist r s < η → dist (rawChord r) (rawChord s) < ε := by
      intro k
      by_cases hsk : s ∈ Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N)
      · exact Metric.continuousWithinAt_iff.mp (hall k s hsk) ε hε
      · rcases Metric.mem_nhds_iff.mp (isClosed_Icc.isOpen_compl.mem_nhds hsk) with
          ⟨η, hη, hdisj⟩
        exact ⟨η, hη, fun r hr hrs => (hdisj hrs hr).elim⟩
    choose η hη hη_spec using hδk
    have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, ∀ k : Fin N, η₀ ≤ η k :=
      ⟨Finset.univ.inf' Finset.univ_nonempty η,
        (Finset.lt_inf'_iff _).mpr fun k _ => hη k,
        fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
    refine ⟨η₀, hη₀, fun r hr hrs => ?_⟩
    rcases hsub r hr with ⟨k, hk, h1, h2⟩
    exact hη_spec ⟨k, hk⟩ r ⟨h1, h2⟩ (lt_of_lt_of_le hrs (hle ⟨k, hk⟩))
  have hraw_close : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖rawChord s - (g s).1‖ < 1 / 2 := by
    intro s hs
    rcases hsub s hs with ⟨k, hk, hlo, hhi⟩
    rw [hpiece k hk s hlo hhi]
    set u : ℝ := s * N - k
    have hu0 : 0 ≤ u := sub_nonneg.mpr ((div_le_iff₀ hN_real).mp hlo)
    have hu1 : u ≤ 1 := by
      have := (le_div_iff₀ hN_real).mp hhi; push_cast at this; linarith
    have hk_mem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_real.le, le_trans hlo hs.2⟩
    have hk1_mem : ((k + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hs.1 hhi, (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)⟩
    have hd0 : ‖(knot k).1 - (g s).1‖ < 1 / 2 := by
      have hds : dist ((k : ℝ) / N) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
        have hle : s - (k : ℝ) / N ≤ 1 / N := by
          have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
          linarith
        exact lt_of_le_of_lt hle hinv_lt
      simpa [dist_eq_norm, knot] using hδ_dist ((k : ℝ) / N) hk_mem s hs hds
    have hd1 : ‖(knot (k + 1)).1 - (g s).1‖ < 1 / 2 := by
      have hds : dist (((k + 1 : ℕ) : ℝ) / N) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi)]
        have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
        exact lt_of_le_of_lt (by linarith) hinv_lt
      simpa [dist_eq_norm, knot] using hδ_dist _ hk1_mem s hs hds
    have hdecomp : (1 - u) • (knot k).1 + u • (knot (k + 1)).1 - (g s).1 =
        (1 - u) • ((knot k).1 - (g s).1) + u • ((knot (k + 1)).1 - (g s).1) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [hdecomp]
    calc ‖(1 - u) • ((knot k).1 - (g s).1) + u • ((knot (k + 1)).1 - (g s).1)‖
        ≤ ‖(1 - u) • ((knot k).1 - (g s).1)‖ + ‖u • ((knot (k + 1)).1 - (g s).1)‖ :=
          norm_add_le _ _
      _ = (1 - u) * ‖(knot k).1 - (g s).1‖ + u * ‖(knot (k + 1)).1 - (g s).1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu1),
            Real.norm_of_nonneg hu0]
      _ < (1 - u) * (1 / 2) + u * (1 / 2) := by
          by_cases hu_eq : u = 0
          · rw [hu_eq]; linarith
          · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
            have h1 : (1 - u) * ‖(knot k).1 - (g s).1‖ ≤ (1 - u) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hd0.le (sub_nonneg.mpr hu1)
            have h2 : u * ‖(knot (k + 1)).1 - (g s).1‖ < u * (1 / 2) :=
              mul_lt_mul_of_pos_left hd1 hup
            linarith
      _ = 1 / 2 := by ring
  have hinterp_ne : ∀ (t : I) (s : I),
      ((1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • rawChord s.1) ≠ 0 := by
    intro t s
    have hgs : g s.1 = γ s := by
      have hp : Set.projIcc (0 : ℝ) 1 zero_le_one s.1 = s := Set.projIcc_of_mem zero_le_one s.2
      exact congrArg γ hp
    have hclose := hraw_close s.1 s.2
    rw [hgs] at hclose
    have heq : (1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • rawChord s.1 =
        (γ s).1 + (t : ℝ) • (rawChord s.1 - (γ s).1) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    intro h0
    have hn1 : ‖(γ s).1‖ = 1 := mem_sphere_zero_iff_norm.mp (γ s).2
    have hn2 : ‖(t : ℝ) • (rawChord s.1 - (γ s).1)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hnn : (0 : ℝ) ≤ ‖rawChord s.1 - (γ s).1‖ := norm_nonneg _
      have hle : (t : ℝ) * ‖rawChord s.1 - (γ s).1‖ ≤ (t : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hclose.le ht0
      linarith
    have hnr : ‖(γ s).1‖ = ‖(t : ℝ) • (rawChord s.1 - (γ s).1)‖ := by
      have hneg : (γ s).1 = -((t : ℝ) • (rawChord s.1 - (γ s).1)) :=
        eq_neg_of_add_eq_zero_left h0
      exact (congrArg norm hneg).trans (norm_neg _)
    linarith
  let H₁ : C(I × I, Sphere2) :=
    { toFun := fun p => normalizeSphere2
        ((1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • rawChord p.2.1) (hinterp_ne p.1 p.2)
      continuous_toFun := by
        let num : I × I → Euc3 := fun p =>
          (1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • rawChord p.2.1
        have hrc : Continuous (fun p : I × I => rawChord p.2.1) :=
          hraw_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
        have hnum : Continuous num :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul hrc)
        exact Continuous.subtype_mk
          ((Continuous.inv₀ hnum.norm fun p => norm_ne_zero_iff.mpr (hinterp_ne p.1 p.2)).smul
            hnum) _ }
  let β : C(I, Sphere2) := ⟨fun s => H₁ (1, s), H₁.continuous.comp (Continuous.prodMk_right 1)⟩
  have hraw0 : rawChord 0 = (γ 0).1 := by
    rw [hpiece 0 hN_pos 0 (by simp) (div_nonneg (by positivity) hN_real.le)]
    simp [knot, g]
  have hraw1 : rawChord 1 = (γ 0).1 := by
    have hlo : ((N - 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr (Nat.sub_le N 1))
    have hhi : (1 : ℝ) ≤ ((N - 1 + 1 : ℕ) : ℝ) / N := by
      rw [Nat.sub_add_cancel hN_pos, div_self hN_real.ne']
    rw [hpiece (N - 1) (Nat.sub_lt hN_pos one_pos) 1 hlo hhi]
    have hu : (1 : ℝ) * N - ((N - 1 : ℕ) : ℝ) = 1 := by
      rw [one_mul, Nat.cast_sub hN_pos]; push_cast; ring
    have h1eq : (1 - ((1 : ℝ) * N - ((N - 1 : ℕ) : ℝ))) • (knot (N - 1)).1 +
        ((1 : ℝ) * N - ((N - 1 : ℕ) : ℝ)) • (knot (N - 1 + 1)).1 = (knot N).1 := by
      rw [hu, sub_self, zero_smul, zero_add, one_smul, Nat.sub_add_cancel hN_pos]
    rw [h1eq]
    simp only [knot, div_self hN_real.ne', g]
    have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := by ext; simp
    rw [this, hγ]
  have hH₁_0 : ∀ s, H₁ (0, s) = γ s := fun s => by
    ext; simp [H₁, normalizeSphere2, mem_sphere_zero_iff_norm.mp (γ s).2]
  have hH₁_left : ∀ t, H₁ (t, 0) = γ 0 := fun t => by
    ext
    have : (1 - (t : ℝ)) • (γ 0).1 + (t : ℝ) • rawChord 0 = (γ 0).1 := by
      rw [hraw0, sub_smul, one_smul, sub_add_cancel]
    simp [H₁, normalizeSphere2, this, mem_sphere_zero_iff_norm.mp (γ 0).2]
  have hH₁_right : ∀ t, H₁ (t, 1) = γ 0 := fun t => by
    ext
    have : (1 - (t : ℝ)) • (γ 1).1 + (t : ℝ) • rawChord 1 = (γ 0).1 := by
      rw [hraw1, hγ, sub_smul, one_smul, sub_add_cancel]
    simp [H₁, normalizeSphere2, this, mem_sphere_zero_iff_norm.mp (γ 0).2]
  have hβ_loop : β 0 = β 1 := by simp [β, hH₁_left 1, hH₁_right 1]
  obtain ⟨q, hq⟩ := exists_sphere2_not_in_finite_spans N
    (fun k => (knot k.1).1) (fun k => (knot (k.1 + 1)).1)
  have hβ_omit : ∀ s : I, β s ≠ q := by
    intro s hsq
    rcases hsub s.1 s.2 with ⟨k, hk, hlo, hhi⟩
    apply hq ⟨k, hk⟩
    have hbq : (β s).1 = q.1 := congrArg Subtype.val hsq
    have hβ_val : (β s).1 = ‖rawChord s.1‖⁻¹ • rawChord s.1 := by
      simp [β, H₁, normalizeSphere2]
    rw [← hbq, hβ_val]
    refine Submodule.smul_mem _ _ ?_
    rw [hpiece k hk s.1 hlo hhi]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rcases sphere2_loop_omitting_point_nullhomotopic β hβ_loop q hβ_omit with
    ⟨H₂, hH₂_0, hH₂_1, hH₂_l, hH₂_r⟩
  have hβ0 : β 0 = γ 0 := hH₁_left 1
  -- Concatenate H₁ and H₂ along t ∈ [0, 1]
  let half1 : ℝ → I := fun t => Set.projIcc 0 1 zero_le_one (2 * t)
  let half2 : ℝ → I := fun t => Set.projIcc 0 1 zero_le_one (2 * t - 1)
  let Hfun : I × I → Sphere2 := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H₁ (half1 p.1, p.2) else H₂ (half2 p.1, p.2)
  have hHcont : Continuous Hfun := by
    refine Continuous.if_le
      (H₁.continuous.comp ((continuous_projIcc.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
      (H₂.continuous.comp ((continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have h1 : half1 p.1 = 1 := by ext; simp [half1, hp]
    have h2 : half2 p.1 = 0 := by ext; simp [half2, hp]
    rw [h1, h2, hH₂_0]; rfl
  refine ⟨⟨Hfun, hHcont⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    have h0 : half1 (0 : I) = 0 := by ext; simp [half1]
    change (if ((0 : ℝ) ≤ 1 / 2) then H₁ (half1 (0 : I), s) else _) = γ s
    rw [if_pos (by norm_num), h0, hH₁_0]
  · intro s
    have h1 : half2 (1 : I) = 1 := by ext; norm_num [half2]
    change (if ((1 : ℝ) ≤ 1 / 2) then _ else H₂ (half2 (1 : I), s)) = γ 0
    rw [if_neg (by norm_num), h1, hH₂_1, hβ0]
  · intro t
    change (if (t : ℝ) ≤ 1 / 2 then H₁ (half1 t, 0) else H₂ (half2 t, 0)) = γ 0
    split_ifs <;> simp [hH₁_left, hH₂_l, hβ0]
  · intro t
    change (if (t : ℝ) ≤ 1 / 2 then H₁ (half1 t, 1) else H₂ (half2 t, 1)) = γ 0
    split_ifs <;> simp [hH₁_right, hH₂_r, hβ0]

/-! ### 3. Every nonempty compact connected Hausdorff 1-manifold is covered by periodic `ℝ → L` -/

private lemma strictMonoOn_or_strictAntiOn_of_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    (f a < f b ∧ StrictMonoOn f (Set.Icc a b)) ∨
    (f b < f a ∧ StrictAntiOn f (Set.Icc a b)) := by
  have hmono : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Icc a b) → Set.InjOn g (Set.Icc a b) →
      g a < g b → StrictMonoOn g (Set.Icc a b) := by
    intro g hgc hgi hgab x hx y hy hxy
    have hne : g x ≠ g y := fun h => hxy.ne (hgi hx hy h)
    -- first prove g a ≤ g y for all y ∈ [a, b]
    have hga_lt : ∀ z ∈ Set.Icc a b, a < z → g a < g z := by
      intro z hz haz
      by_contra hle
      have hle' : g z ≤ g a := le_of_not_gt hle
      have hne' : g z ≠ g a := fun h => haz.ne' (hgi hz ⟨le_rfl, hab.le⟩ h)
      have hlt : g z < g a := lt_of_le_of_ne hle' hne'
      have hmem : g a ∈ Set.Icc (g z) (g b) := ⟨hlt.le, hgab.le⟩
      rcases intermediate_value_Icc hz.2 (hgc.mono (Set.Icc_subset_Icc_left haz.le))
        hmem with ⟨w, hw, hgw⟩
      have : w = a := hgi ⟨le_trans haz.le hw.1, hw.2⟩ ⟨le_rfl, hab.le⟩ hgw
      linarith [hw.1]
    by_cases hax : x = a
    · subst hax; exact hga_lt y hy hxy
    · have hax_lt : a < x := lt_of_le_of_ne hx.1 (Ne.symm hax)
      have hgay : g a < g y := hga_lt y hy (lt_trans hax_lt hxy)
      by_contra hle
      have hle' : g y ≤ g x := le_of_not_gt hle
      have hyx : g y < g x := lt_of_le_of_ne hle' hne.symm
      have hmem : g y ∈ Set.Icc (g a) (g x) := ⟨hgay.le, hyx.le⟩
      rcases intermediate_value_Icc hx.1 (hgc.mono (Set.Icc_subset_Icc_right hx.2)) hmem with
        ⟨w, hw, hgw⟩
      have : w = y := hgi ⟨hw.1, le_trans hw.2 hx.2⟩ hy hgw
      linarith [hw.2]
  have hne : f a ≠ f b := fun h => hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, hmono hcont hinj hlt⟩
  · refine Or.inr ⟨hgt, fun x hx y hy hxy => ?_⟩
    have hneg : -f x < -f y :=
      hmono hcont.neg (fun u hu v hv h => hinj hu hv (neg_inj.mp h)) (neg_lt_neg hgt) hx hy hxy
    linarith

private noncomputable def openHomeomorphOfStrictMono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b)) :
    OpenPartialHomeomorph ℝ ℝ := by
  let oe : Set.Icc a b ≃o Set.Icc (f a) (f b) :=
    StrictMonoOn.orderIso f (Set.Icc a b) hmono |> OrderIso.trans <| OrderIso.setCongr _ _ (by
      apply subset_antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨by rcases eq_or_lt_of_le ht.1 with rfl | h; exact le_rfl; exact (hmono ⟨le_rfl, hab.le⟩ ht h).le,
               by rcases eq_or_lt_of_le ht.2 with rfl | h; exact le_rfl; exact (hmono ht ⟨hab.le, le_rfl⟩ h).le⟩
      · exact intermediate_value_Icc hab.le hcont)
  let he : Set.Icc a b ≃ₜ Set.Icc (f a) (f b) := oe.toHomeomorph
  have hfab : f a < f b := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have himg : f '' Set.Ioo a b = Set.Ioo (f a) (f b) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hmono ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
             hmono ⟨ht.1.le, ht.2.le⟩ ⟨hab.le, le_rfl⟩ ht.2⟩
    · intro hy
      rcases intermediate_value_Icc hab.le hcont ⟨hy.1.le, hy.2.le⟩ with ⟨t, ht, hft⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hy.1.ne (by rw [← hft, h]),
                 lt_of_le_of_ne ht.2 fun h => hy.2.ne (by rw [← hft, h])⟩, hft⟩
  exact
    { toFun := f
      invFun := fun y => if hy : y ∈ Set.Icc (f a) (f b) then (he.symm ⟨y, hy⟩).1 else a
      source := Set.Ioo a b
      target := Set.Ioo (f a) (f b)
      map_source' := fun t ht => himg ▸ ⟨t, ht, rfl⟩
      map_target' := fun y hy => by
        have hyc : y ∈ Set.Icc (f a) (f b) := ⟨hy.1.le, hy.2.le⟩
        simp only [dif_pos hyc]
        set t := he.symm ⟨y, hyc⟩
        have hft : f t.1 = y := congrArg Subtype.val (he.apply_symm_apply ⟨y, hyc⟩)
        exact ⟨lt_of_le_of_ne t.2.1 fun h => hy.1.ne (by rw [← hft, ← h]),
               lt_of_le_of_ne t.2.2 fun h => hy.2.ne (by rw [← hft, h])⟩
      left_inv' := fun t ht => by
        have htc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
        have hfc : f t ∈ Set.Icc (f a) (f b) :=
          ⟨(hmono ⟨le_rfl, hab.le⟩ htc ht.1).le, (hmono htc ⟨hab.le, le_rfl⟩ ht.2).le⟩
        simp only [dif_pos hfc]
        have : (⟨f t, hfc⟩ : Set.Icc (f a) (f b)) = he ⟨t, htc⟩ := rfl
        rw [this, he.symm_apply_apply]
      right_inv' := fun y hy => by
        have hyc : y ∈ Set.Icc (f a) (f b) := ⟨hy.1.le, hy.2.le⟩
        simp only [dif_pos hyc]
        exact congrArg Subtype.val (he.apply_symm_apply ⟨y, hyc⟩)
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo
      continuousOn_toFun := hcont.mono Set.Ioo_subset_Icc_self
      continuousOn_invFun := by
        have hc : ContinuousOn (fun y : ℝ => if hy : y ∈ Set.Icc (f a) (f b) then
            (he.symm ⟨y, hy⟩).1 else a) (Set.Ioo (f a) (f b)) := by
          intro y hy
          have hsub : ContinuousOn (fun z : Set.Icc (f a) (f b) => (he.symm z).1) Set.univ :=
            (continuous_subtype_val.comp he.symm.continuous).continuousOn
          have hyc : y ∈ Set.Icc (f a) (f b) := ⟨hy.1.le, hy.2.le⟩
          have h1 : ContinuousAt (fun z : ℝ =>
              (he.symm (Set.projIcc (f a) (f b) hfab.le z)).1) y :=
            (continuous_subtype_val.comp (he.symm.continuous.comp continuous_projIcc)).continuousAt
          have h2 : (fun z : ℝ => (he.symm (Set.projIcc (f a) (f b) hfab.le z)).1) =ᶠ[𝓝 y]
              (fun z : ℝ => if hz : z ∈ Set.Icc (f a) (f b) then (he.symm ⟨z, hz⟩).1 else a) := by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
            have hzc : z ∈ Set.Icc (f a) (f b) := ⟨hz.1.le, hz.2.le⟩
            rw [dif_pos hzc]
            congr 2; ext; simp [Set.projIcc, hzc.1, hzc.2]
          exact (h1.congr h2).continuousWithinAt
        exact hc }

private noncomputable def openHomeomorphOfInjOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    OpenPartialHomeomorph ℝ ℝ := by
  classical
  exact if h : f a < f b then
    openHomeomorphOfStrictMono hab hcont
      ((strictMonoOn_or_strictAntiOn_of_injOn hab hcont hinj).resolve_right
        fun h' => not_lt_of_gt h h'.1).2
  else
    let hanti : StrictAntiOn f (Set.Icc a b) :=
      ((strictMonoOn_or_strictAntiOn_of_injOn hab hcont hinj).resolve_left
        fun h' => h h'.1).2
    let eNeg := openHomeomorphOfStrictMono hab hcont.neg fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)
    eNeg.trans (Homeomorph.neg ℝ).toOpenPartialHomeomorph

private lemma openHomeomorphOfInjOn_spec {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    (openHomeomorphOfInjOn hab hcont hinj).source = Set.Ioo a b ∧
      (∀ t ∈ Set.Ioo a b, openHomeomorphOfInjOn hab hcont hinj t = f t) ∧
      (openHomeomorphOfInjOn hab hcont hinj).target = Set.Ioo (min (f a) (f b)) (max (f a) (f b)) := by
  classical
  rcases strictMonoOn_or_strictAntiOn_of_injOn hab hcont hinj with ⟨hlt, _⟩ | ⟨hgt, _⟩
  · simp only [openHomeomorphOfInjOn, dif_pos hlt, min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨rfl, fun _ _ => rfl, rfl⟩
  · simp only [openHomeomorphOfInjOn, dif_neg (not_lt_of_gt hgt), min_eq_right hgt.le,
      max_eq_left hgt.le]
    refine ⟨by simp [openHomeomorphOfStrictMono],
      fun t _ => by simp [openHomeomorphOfStrictMono], ?_⟩
    ext y; simp [openHomeomorphOfStrictMono, and_comm]

private noncomputable def affineScaleTwo : Homeomorph (Set.Ioo (-1 : ℝ) 1) (Set.Ioo (-2 : ℝ) 2) where
  toFun x := ⟨2 * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩
  invFun y := ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
  left_inv x := by ext; ring
  right_inv y := by ext; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_chart_Ioo_two {L : Type*} [TopologicalSpace L]
    (hloc : ∀ x : L, ∃ e : OpenPartialHomeomorph L ℝ, x ∈ e.source ∧ e.target = Set.Ioo (-1) 1)
    (x : L) :
    ∃ e : OpenPartialHomeomorph L ℝ, x ∈ e.source ∧ e.target = Set.Ioo (-2) 2 ∧ e x = 0 := by
  rcases hloc x with ⟨e₀, hx, htgt⟩
  have hmem : e₀ x ∈ Set.Ioo (-1 : ℝ) 1 := htgt ▸ e₀.map_source hx
  let δ : ℝ := min (e₀ x - (-1)) (1 - e₀ x) / 2
  have hδ : 0 < δ := half_pos (lt_min (by linarith [hmem.1]) (by linarith [hmem.2]))
  let aff : Homeomorph ℝ ℝ :=
    { toFun := fun t => 2 * (t - e₀ x) / δ
      invFun := fun u => e₀ x + δ * u / 2
      left_inv := fun t => by field_simp; ring
      right_inv := fun u => by field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₁ := (e₀.transHomeomorph aff).restrOpen (e₀.source ∩ (aff ∘ e₀) ⁻¹' Set.Ioo (-2) 2)
    (e₀.continuousOn.isOpen_inter_preimage e₀.open_source (isOpen_Ioo.preimage aff.continuous))
  have hx_aff : aff (e₀ x) ∈ Set.Ioo (-2 : ℝ) 2 := by
    show 2 * (e₀ x - e₀ x) / δ ∈ Set.Ioo (-2 : ℝ) 2; simp
  refine ⟨e₁, ⟨hx, hx, hx_aff⟩, ?_, ?_⟩
  · ext u; constructor
    · intro hu
      have hsrc := e₁.map_target hu
      have heq : e₁ (e₁.symm u) = u := e₁.right_inv hu
      rw [← heq]; exact hsrc.2.2
    · intro hu
      have hinv : aff.symm u ∈ e₀.target := by
        rw [htgt]
        change e₀ x + δ * u / 2 ∈ Set.Ioo (-1 : ℝ) 1
        have h1 : 2 * δ ≤ e₀ x - (-1) := by
          have : δ ≤ (e₀ x - (-1)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          linarith
        have h2 : 2 * δ ≤ 1 - e₀ x := by
          have : δ ≤ (1 - e₀ x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          linarith
        constructor <;> nlinarith [hu.1, hu.2]
      have hy_src : e₀.symm (aff.symm u) ∈ e₁.source := by
        have hs := e₀.map_target hinv
        refine ⟨hs, hs, ?_⟩
        change aff (e₀ (e₀.symm (aff.symm u))) ∈ Set.Ioo (-2 : ℝ) 2
        rwa [e₀.right_inv hinv, aff.apply_symm_apply]
      have hy_eq : e₁ (e₀.symm (aff.symm u)) = u := by
        change aff (e₀ (e₀.symm (aff.symm u))) = u
        rw [e₀.right_inv hinv, aff.apply_symm_apply]
      exact hy_eq ▸ e₁.map_source hy_src
  · show 2 * (e₀ x - e₀ x) / δ = 0; simp

lemma isCoveringMap_of_isLocalHomeomorph_periodic {X : Type*}
    [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    {q : ℝ → X} {P : ℝ} (hP : 0 < P) (hper : ∀ t, q (t + P) = q t)
    (hq : IsLocalHomeomorph q) :
    IsCoveringMap q ∧ Function.Surjective q := by
  have hper_int : ∀ (t : ℝ) (k : ℤ), q (t + k * P) = q t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hrew : t + (((n : ℤ) + 1 : ℤ) : ℝ) * P = (t + ((n : ℤ) : ℝ) * P) + P := by
        push_cast; ring
      rw [hrew, hper, ih]
    | pred n ih =>
      have hrew : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P = (t + ((-(n : ℤ) : ℤ) : ℝ) * P) - P := by
        push_cast; ring
      rw [hrew, ← hper (t + ((-(n : ℤ) : ℤ) : ℝ) * P - P), sub_add_cancel, ih]
  have hrange : Set.range q = q '' Set.Icc 0 P := by
    ext x; constructor
    · rintro ⟨t, rfl⟩
      let k : ℤ := ⌊t / P⌋
      refine ⟨t - k * P, ⟨?_, ?_⟩, ?_⟩
      · have := Int.floor_le (t / P); rw [le_div_iff₀ hP] at this; linarith
      · have := (Int.lt_floor_add_one (t / P)).le; rw [div_le_iff₀ hP] at this; linarith
      · have := hper_int (t - k * P) (-k |> neg_neg |> fun _ => k)
        simpa using this.symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hsurj : Function.Surjective q := by
    have hcl : IsClosed (Set.range q) := hrange ▸ (isCompact_Icc.image hq.continuous).isClosed
    have hop : IsOpen (Set.range q) := Set.image_univ ▸ hq.isOpenMap Set.univ isOpen_univ
    exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hcl, hop⟩ (Set.range_nonempty q))
  refine ⟨fun x => ?_, hsurj⟩
  classical
  -- Fiber inside [0, P) is finite
  have hfin_Icc : (q ⁻¹' {x} ∩ Set.Icc 0 P).Finite := by
    have hcomp : IsCompact (q ⁻¹' {x} ∩ Set.Icc 0 P) :=
      isCompact_Icc.inter_left (isClosed_singleton.preimage hq.continuous)
    choose e he_mem he_eq using fun t : ℝ => hq t
    rcases hcomp.elim_finite_subcover (fun t => (e t).source) (fun t => (e t).open_source)
      (fun t _ => Set.mem_iUnion.mpr ⟨t, he_mem t⟩) with ⟨u, hu⟩
    refine (u.finite_toSet.biUnion fun t _ =>
      (show ((e t).source ∩ q ⁻¹' {x}).Finite from ?_)).subset fun s hs => ?_
    · refine Set.Subsingleton.finite fun a ha b hb => (e t).injOn ha.1 hb.1 ?_
      rw [← congrFun (he_eq t) a, ← congrFun (he_eq t) b, ha.2, hb.2]
    · rcases Set.mem_iUnion₂.mp (hu hs) with ⟨t, ht, hst⟩
      exact Set.mem_biUnion ht ⟨hst, hs.1⟩
  have hfin : (q ⁻¹' {x} ∩ Set.Ico 0 P).Finite :=
    hfin_Icc.subset fun t ht => ⟨ht.1, ht.2.1, ht.2.2.le⟩
  let S : Finset ℝ := hfin.toFinset
  have hmemS : ∀ t, t ∈ S ↔ q t = x ∧ t ∈ Set.Ico 0 P := fun t => by simp [S]
  have hS_ne : S.Nonempty := by
    rcases hsurj x with ⟨t, rfl⟩
    let k : ℤ := ⌊t / P⌋
    refine ⟨t - k * P, (hmemS _).mpr ⟨?_, ?_, ?_⟩⟩
    · simpa using (hper_int (t - k * P) k).symm
    · have := Int.floor_le (t / P); rw [le_div_iff₀ hP] at this; linarith
    · have := Int.lt_floor_add_one (t / P); rw [div_lt_iff₀ hP] at this; linarith
  -- Choose δ > 0 so all `Ioo (s + k*P - δ) (s + k*P + δ)` are pairwise disjoint and in local homeos
  choose e₀ he₀_mem he₀_eq using fun s : S => hq s.1
  have hδ_loc : ∀ s : S, ∃ δ > 0, Set.Ioo (s.1 - δ) (s.1 + δ) ⊆ (e₀ s).source := fun s => by
    rcases Metric.mem_nhds_iff.mp ((e₀ s).open_source.mem_nhds (he₀_mem s)) with ⟨δ, hδ, hsub⟩
    exact ⟨δ, hδ, fun t ht => hsub (by rw [Real.ball_eq_Ioo]; exact ht)⟩
  choose δ₁ hδ₁ hδ₁_sub using hδ_loc
  let pairs : Finset (S × S × ℤ) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ ({-1, 0, 1} : Finset ℤ))).filter
      fun p => p.1 ≠ p.2.1 ∨ p.2.2 ≠ 0
  have hpair_pos : ∀ p ∈ pairs, 0 < |(p.1.1 : ℝ) - (p.2.1.1 + p.2.2 * P)| / 3 := by
    intro p hp
    have hflt := (Finset.mem_filter.mp hp).2
    have hne : (p.1.1 : ℝ) ≠ p.2.1.1 + p.2.2 * P := by
      intro heq
      have hs1 := ((hmemS p.1.1).mp p.1.2).2
      have hs2 := ((hmemS p.2.1.1).mp p.2.1.2).2
      have hk0 : p.2.2 = 0 := by
        by_contra hk
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hle1 : (p.2.2 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [hs1.1, hs1.2, hs2.1, hs2.2]
        · have hge1 : (1 : ℝ) ≤ p.2.2 := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith [hs1.1, hs1.2, hs2.1, hs2.2]
      have hseq : p.1 = p.2.1 := by simp [hk0] at heq; exact heq
      exact hflt.elim (fun h => h hseq) (fun h => h hk0)
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have : Nonempty S := hS_ne.to_subtype
  let δ_a : ℝ := min (P / 4) (Finset.univ.inf' Finset.univ_nonempty δ₁)
  have hδ_a : 0 < δ_a := lt_min (by linarith) ((Finset.lt_inf'_iff _).mpr fun s _ => hδ₁ s)
  let δ : ℝ := if h : pairs.Nonempty then
    min δ_a (pairs.inf' h fun p => |(p.1.1 : ℝ) - (p.2.1.1 + p.2.2 * P)| / 3)
  else δ_a
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact lt_min hδ_a ((Finset.lt_inf'_iff h).mpr hpair_pos)
    · exact hδ_a
  have hδ_le_a : δ ≤ δ_a := by
    dsimp only [δ]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_le_P4 : δ ≤ P / 4 := le_trans hδ_le_a (min_le_left _ _)
  have hδ_src : ∀ s : S, Set.Ioo (s.1 - δ) (s.1 + δ) ⊆ (e₀ s).source := fun s => by
    have h2 : δ_a ≤ δ₁ s :=
      le_trans (min_le_right _ _) (Finset.inf'_le δ₁ (Finset.mem_univ s))
    intro t ht
    exact hδ₁_sub s ⟨by linarith [ht.1, hδ_le_a, h2], by linarith [ht.2, hδ_le_a, h2]⟩
  have hdisj_all : ∀ (p₁ p₂ : S × ℤ), p₁ ≠ p₂ →
      Disjoint (Set.Ioo (p₁.1.1 + p₁.2 * P - δ) (p₁.1.1 + p₁.2 * P + δ))
               (Set.Ioo (p₂.1.1 + p₂.2 * P - δ) (p₂.1.1 + p₂.2 * P + δ)) := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ hne
    refine Set.disjoint_left.mpr fun t ht1 ht2 => ?_
    have hdiff : |(s₁.1 : ℝ) - (s₂.1 + ((k₂ - k₁ : ℤ) : ℝ) * P)| < 2 * δ := by
      rw [abs_lt]; push_cast; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
    set m : ℤ := k₂ - k₁
    have hm_mem : m ∈ ({-1, 0, 1} : Finset ℤ) := by
      have hs1 := ((hmemS s₁.1).mp s₁.2).2
      have hs2 := ((hmemS s₂.1).mp s₂.2).2
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases hnot with ⟨hm1, hm0, hm2⟩
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hle2 : (m : ℝ) ≤ -2 := by
          have : m ≤ -2 := by omega
          exact_mod_cast this
        nlinarith [(abs_lt.mp hdiff).2, hs1.1, hs1.2, hs2.1, hs2.2]
      · have hge2 : (2 : ℝ) ≤ m := by
          have : (2 : ℤ) ≤ m := by omega
          exact_mod_cast this
        nlinarith [(abs_lt.mp hdiff).1, hs1.1, hs1.2, hs2.1, hs2.2]
    have hp_mem : (s₁, s₂, m) ∈ pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hm_mem⟩⟩, ?_⟩
      by_contra h
      have h1 : s₁ = s₂ := not_ne_iff.mp (not_or.mp h).1
      have h2 : m = 0 := not_ne_iff.mp (not_or.mp h).2
      exact hne (Prod.ext h1 (sub_eq_zero.mp h2).symm)
    have hne_pairs : pairs.Nonempty := ⟨_, hp_mem⟩
    have hδ_le : δ ≤ |(s₁.1 : ℝ) - (s₂.1 + (m : ℝ) * P)| / 3 := by
      have : δ = min δ_a (pairs.inf' hne_pairs fun p =>
          |(p.1.1 : ℝ) - (p.2.1.1 + p.2.2 * P)| / 3) := dif_pos hne_pairs
      rw [this]
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ hp_mem)
    linarith
  -- Shifted local homeomorphisms `e (s, k)` on `Ioo (s + k*P - δ) (s + k*P + δ)`
  let eBase : S → OpenPartialHomeomorph ℝ X := fun s =>
    (e₀ s).restrOpen (Set.Ioo (s.1 - δ) (s.1 + δ)) isOpen_Ioo
  let e : S × ℤ → OpenPartialHomeomorph ℝ X := fun p =>
    (Homeomorph.addRight (-(p.2 * P))).toOpenPartialHomeomorph.trans (eBase p.1)
  have he_src : ∀ p : S × ℤ, (e p).source = Set.Ioo (p.1.1 + p.2 * P - δ) (p.1.1 + p.2 * P + δ) := by
    rintro ⟨s, k⟩
    ext t
    have hsub := hδ_src s
    simp only [e, eBase, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
      OpenPartialHomeomorph.restrOpen_source, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_addRight, Set.mem_preimage]
    constructor
    · intro h; exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    · intro h
      have hm : t + -(↑k * P) ∈ Set.Ioo (s.1 - δ) (s.1 + δ) :=
        ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨hsub hm, hm⟩
  have he_eq : ∀ p : S × ℤ, ∀ t ∈ (e p).source, e p t = q t := by
    rintro ⟨s, k⟩ t _
    show e₀ s (t + -(↑k * P)) = q t
    rw [← congrFun (he₀_eq s) (t + -(↑k * P))]
    have := hper_int (t - k * P) k
    simpa [sub_eq_add_neg] using this.symm
  have he_tgt_eq : ∀ p : S × ℤ, (e p).target = (eBase p.1).target := fun p => by
    simp [e]
  have hx_tgt : ∀ s : S, x ∈ (eBase s).target := fun s => by
    have hsm : s.1 ∈ (eBase s).source := ⟨he₀_mem s, by linarith, by linarith⟩
    have hval : eBase s s.1 = x := by
      show e₀ s s.1 = x; rw [← congrFun (he₀_eq s) s.1, ((hmemS s.1).mp s.2).1]
    exact hval ▸ (eBase s).map_source hsm
  let K : Set ℝ := Set.Icc 0 P \ ⋃ p : S × ℤ, (e p).source
  have hK_comp : IsCompact K :=
    isCompact_Icc.diff (isOpen_iUnion fun p => (e p).open_source)
  have hx_not_qK : x ∉ q '' K := by
    rintro ⟨t, ⟨htIcc, htnot⟩, hqt⟩
    by_cases htP : t = P
    · have hq0 : q 0 = x := by
        have hp0 : q P = q 0 := by simpa using hper 0
        rw [← hp0, ← htP, hqt]
      let s : S := ⟨0, (hmemS 0).mpr ⟨hq0, le_rfl, hP⟩⟩
      apply htnot (Set.mem_iUnion.mpr ⟨(s, 1), ?_⟩)
      rw [he_src, htP]
      show P ∈ Set.Ioo ((0 : ℝ) + (1 : ℤ) * P - δ) (0 + (1 : ℤ) * P + δ)
      simp [hδ]
    · let s : S := ⟨t, (hmemS t).mpr ⟨hqt, htIcc.1, lt_of_le_of_ne htIcc.2 htP⟩⟩
      apply htnot (Set.mem_iUnion.mpr ⟨(s, 0), ?_⟩)
      rw [he_src]; show t ∈ Set.Ioo (t + (0 : ℤ) * P - δ) (t + (0 : ℤ) * P + δ)
      simp [hδ]
  let W : Set X := (⋂ s : S, (eBase s).target) ∩ (q '' K)ᶜ
  have hW_open : IsOpen W :=
    (isOpen_iInter_of_finite fun s => (eBase s).open_target).inter
      (hK_comp.image hq.continuous).isClosed.isOpen_compl
  have hxW : x ∈ W := ⟨Set.mem_iInter.mpr hx_tgt, hx_not_qK⟩
  have he_cover : q ⁻¹' W ⊆ ⋃ p : S × ℤ, (e p).source := fun t ht => by
    let k : ℤ := ⌊t / P⌋
    have ht0 : t - k * P ∈ Set.Icc 0 P :=
      ⟨by have := Int.floor_le (t / P); rw [le_div_iff₀ hP] at this; linarith,
       by have := (Int.lt_floor_add_one (t / P)).le; rw [div_le_iff₀ hP] at this; linarith⟩
    have hqt0 : q (t - k * P) = q t := by simpa using (hper_int (t - k * P) k).symm
    have hmemU : t - k * P ∈ ⋃ p : S × ℤ, (e p).source := by
      by_contra hnot
      exact ht.2 ⟨t - k * P, ⟨ht0, hnot⟩, hqt0⟩
    rcases Set.mem_iUnion.mp hmemU with ⟨⟨s, m⟩, hsm⟩
    rw [he_src] at hsm
    refine Set.mem_iUnion.mpr ⟨(s, m + k), ?_⟩
    rw [he_src]; push_cast
    exact ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
  exact isEvenlyCovered_of_disjoint_slices W hW_open hxW e he_eq
    (fun p _ hw => he_tgt_eq p ▸ Set.mem_iInter.mp hw.1 p.1)
    (fun p₁ p₂ hne => by rw [he_src, he_src]; exact hdisj_all p₁ p₂ hne)
    he_cover

lemma compact_oneManifold_covered_by_real {L : Type*} [TopologicalSpace L]
    [CompactSpace L] [ConnectedSpace L] [T2Space L] [Nonempty L]
    (hloc : ∀ x : L, ∃ e : OpenPartialHomeomorph L ℝ, x ∈ e.source ∧ e.target = Set.Ioo (-1) 1) :
    ∃ (q : ℝ → L) (P : ℝ), 0 < P ∧ (∀ t, q (t + P) = q t) ∧ IsCoveringMap q := by
  classical
  choose ec hec_mem hec_tgt hec_zero using exists_chart_Ioo_two hloc
  let U : L → Set L := fun x => (ec x).source ∩ ec x ⁻¹' Set.Ioo (-1 / 2) (1 / 2)
  have hUo : ∀ x, IsOpen (U x) := fun x =>
    (ec x).continuousOn.isOpen_inter_preimage (ec x).open_source isOpen_Ioo
  have hxU : ∀ x, x ∈ U x := fun x =>
    ⟨hec_mem x, by change ec x x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2); rw [hec_zero x]; norm_num⟩
  rcases isCompact_univ.elim_finite_subcover U hUo (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    with ⟨pts, hpts⟩
  have hpts_ne : pts.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty L›
    rcases Set.mem_iUnion₂.mp (hpts (Set.mem_univ x₀)) with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  let r : ℕ := pts.card
  let e : pts → OpenPartialHomeomorph L ℝ := fun i => ec i.1
  have he_tgt : ∀ i : pts, (e i).target = Set.Ioo (-2) 2 := fun i => hec_tgt i.1
  have hcov : ∀ y : L, ∃ i : pts, y ∈ (e i).source ∧ e i y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro y
    rcases Set.mem_iUnion₂.mp (hpts (Set.mem_univ y)) with ⟨z, hz, hyz⟩
    exact ⟨⟨z, hz⟩, hyz.1, hyz.2⟩
  let endPt : Bool → ℝ := fun b => if b then 1 else -1
  have hend_mem : ∀ b, endPt b ∈ Set.Ioo (-2 : ℝ) 2 := fun b => by cases b <;> simp [endPt] <;> norm_num
  have hstep_ex : ∀ st : pts × Bool, ∃ (j : pts) (b' : Bool) (δ : ℝ),
      let p := (e st.1).symm (endPt st.2)
      p ∈ (e j).source ∧ e j p ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      0 < δ ∧ δ < 1 / 2 ∧
      (∀ u ∈ Set.Icc (endPt st.2 - δ) (endPt st.2 + δ), (e st.1).symm u ∈ (e j).source) ∧
      (if st.2 = b' then
        StrictMonoOn (fun u => e j ((e st.1).symm u)) (Set.Icc (endPt st.2 - δ) (endPt st.2 + δ))
       else
        StrictAntiOn (fun u => e j ((e st.1).symm u)) (Set.Icc (endPt st.2 - δ) (endPt st.2 + δ))) := by
    rintro ⟨i, b⟩
    let p := (e i).symm (endPt b)
    rcases hcov p with ⟨j, hps, hpm⟩
    have hpre_open : IsOpen ((e i).target ∩ (e i).symm ⁻¹' (e j).source) :=
      (e i).continuousOn_invFun.isOpen_inter_preimage (e i).open_target (e j).open_source
    have hend_in : endPt b ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source :=
      ⟨he_tgt i ▸ hend_mem b, hps⟩
    rcases Metric.mem_nhds_iff.mp (hpre_open.mem_nhds hend_in) with ⟨η, hη, hball⟩
    let δ : ℝ := min (η / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (half_pos hη) (by norm_num)
    have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hsub : ∀ u ∈ Set.Icc (endPt b - δ) (endPt b + δ),
        u ∈ (e i).target ∧ (e i).symm u ∈ (e j).source := fun u hu => by
      have hd : dist u (endPt b) < η := by
        rw [Real.dist_eq, abs_lt]
        have : δ ≤ η / 2 := min_le_left _ _
        constructor <;> linarith [hu.1, hu.2]
      exact hball hd
    let τ : ℝ → ℝ := fun u => e j ((e i).symm u)
    have hτ_cont : ContinuousOn τ (Set.Icc (endPt b - δ) (endPt b + δ)) :=
      (e j).continuousOn.comp ((e i).continuousOn_invFun.mono fun u hu => (hsub u hu).1)
        fun u hu => (hsub u hu).2
    have hτ_inj : Set.InjOn τ (Set.Icc (endPt b - δ) (endPt b + δ)) := fun u hu v hv huv =>
      (e i).symm.injOn (hsub u hu).1 (hsub v hv).1 ((e j).injOn (hsub u hu).2 (hsub v hv).2 huv)
    rcases strictMonoOn_or_strictAntiOn_of_injOn (by linarith) hτ_cont hτ_inj with
      ⟨_, hmono⟩ | ⟨_, hanti⟩
    · exact ⟨j, b, δ, hps, hpm, hδ, hδ_lt, fun u hu => (hsub u hu).2, if_pos rfl ▸ hmono⟩
    · have hne_b : (b = !b) → False := by cases b <;> decide
      exact ⟨j, !b, δ, hps, hpm, hδ, hδ_lt, fun u hu => (hsub u hu).2, if_neg hne_b ▸ hanti⟩
  choose nxtJ nxtB nxtD hnxt_src hnxt_mem hnxt_pos hnxt_lt hnxt_sub hnxt_mono using hstep_ex
  let step : pts × Bool → pts × Bool := fun st => (nxtJ st, nxtB st)
  let st₀ : pts × Bool := (⟨hpts_ne.choose, hpts_ne.choose_spec⟩, true)
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => step^[n] st₀)
  have hex_cyc : ∃ (base : pts × Bool) (m : ℕ), 0 < m ∧ step^[m] base = base := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · refine ⟨step^[a] st₀, b - a, Nat.sub_pos_of_lt h, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab_eq]
    · refine ⟨step^[b] st₀, a - b, Nat.sub_pos_of_lt h, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab_eq.symm]
  rcases hex_cyc with ⟨base, m, hm_pos, hcyc⟩
  let hm_int : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
  let st : ℤ → pts × Bool := fun k => step^[(k % (m : ℤ)).toNat] base
  have hst_per : ∀ k : ℤ, st (k + m) = st k := fun k => by
    simp only [st, Int.add_emod_right]
  have hst_succ : ∀ k : ℤ, st (k + 1) = step (st k) := by
    intro k
    have hr_nn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm_int
    have hr_lt : k % (m : ℤ) < m := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hm_pos)
    set n : ℕ := (k % (m : ℤ)).toNat
    have hn_eq : (n : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr_nn
    have hn_lt : n < m := by exact_mod_cast (hn_eq ▸ hr_lt)
    have hmod1 : (k + 1) % (m : ℤ) = ((n + 1 : ℕ) : ℤ) % (m : ℤ) := by
      have : ((n + 1 : ℕ) : ℤ) = k % (m : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one, hn_eq]
      rw [this, Int.emod_add_emod]
    by_cases hlast : n + 1 = m
    · have h0 : ((k + 1) % (m : ℤ)).toNat = 0 := by
        rw [hmod1, hlast, Int.emod_self]; rfl
      change step^[((k + 1) % (m : ℤ)).toNat] base = step (step^[n] base)
      rw [h0, Function.iterate_zero_apply, ← Function.iterate_succ_apply' step n base]
      change base = step^[n + 1] base; rw [hlast, hcyc]
    · have hlt' : ((n + 1 : ℕ) : ℤ) < m := by exact_mod_cast lt_of_le_of_ne hn_lt hlast
      have h1 : ((k + 1) % (m : ℤ)).toNat = n + 1 := by
        rw [hmod1, Int.emod_eq_of_lt (by positivity) hlt']; exact Int.toNat_natCast (n + 1)
      change step^[((k + 1) % (m : ℤ)).toNat] base = step (step^[n] base)
      rw [h1, Function.iterate_succ_apply']
  let startVal : ℤ → ℝ := fun k =>
    e (st k).1 ((e (st (k - 1)).1).symm (endPt (st (k - 1)).2))
  let endVal : ℤ → ℝ := fun k => endPt (st k).2
  have hst_eq : ∀ k : ℤ, st k = (nxtJ (st (k - 1)), nxtB (st (k - 1))) := fun k => by
    have := hst_succ (k - 1); rwa [sub_add_cancel] at this
  have hstart_mem : ∀ k : ℤ, startVal k ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun k => by
    have heq := congrArg Prod.fst (hst_eq k)
    simpa only [startVal, heq] using hnxt_mem (st (k - 1))
  have hseg : ∀ k : ℤ,
      (if (st k).2 then 1 / 2 < endVal k - startVal k else 1 / 2 < startVal k - endVal k) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        (1 - u) * startVal k + u * endVal k ∈ Set.Ioo (-2 : ℝ) 2) := by
    intro k
    have hs := hstart_mem k
    refine ⟨?_, ?_⟩
    · cases h : (st k).2 <;> simp [endVal, endPt, h] <;> linarith [hs.1, hs.2]
    · intro u hu
      cases h : (st k).2
      · have hd : endVal k = -1 := by simp [endVal, endPt, h]
        rw [hd]; exact ⟨by nlinarith [hs.1, hs.2, hu.1, hu.2], by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩
      · have hd : endVal k = 1 := by simp [endVal, endPt, h]
        rw [hd]; exact ⟨by nlinarith [hs.1, hs.2, hu.1, hu.2], by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩
  let seg : ℤ → ℝ → L := fun k t =>
    let u := t - k
    (e (st k).1).symm ((1 - u) * startVal k + u * endVal k)
  let q : ℝ → L := fun t => seg ⌊t⌋ t
  have hseg_join : ∀ k : ℤ, seg (k - 1) k = seg k k := by
    intro k
    have h1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    simp only [seg, h1, sub_self, sub_zero, zero_mul, one_mul, zero_add, add_zero, startVal, endVal]
    have heq := congrArg Prod.fst (hst_eq k)
    have hsrc : (e (st (k - 1)).1).symm (endPt (st (k - 1)).2) ∈ (e (st k).1).source := by
      rw [heq]; exact hnxt_src (st (k - 1))
    have hsrc : (e (st (k - 1)).1).symm (endPt (st (k - 1)).2) ∈ (e (st k).1).source := by
      have heq := congrArg Prod.fst (hst_eq k); rw [heq]; exact hnxt_src (st (k - 1))
    exact ((e (st k).1).left_inv hsrc).symm
  have hq_seg : ∀ (k : ℤ) (t : ℝ), t ∈ Set.Icc (k : ℝ) (k + 1) → q t = seg k t := by
    intro k t ⟨hlo, hhi⟩
    by_cases htop : t = (k : ℝ) + 1
    · rw [htop]
      have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (k + 1)
      change seg ⌊(k : ℝ) + 1⌋ ((k : ℝ) + 1) = seg k ((k : ℝ) + 1)
      rw [hfl]
      have hj := hseg_join (k + 1)
      simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one] at hj
      exact hj.symm
    · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hlo, lt_of_le_of_ne hhi htop⟩
      simp only [q, hfl]
  have hseg_cont : ∀ k : ℤ, ContinuousOn (seg k) (Set.Icc (k : ℝ) (k + 1)) := fun k => by
    refine (e (st k).1).continuousOn_invFun.comp (by fun_prop) fun t ht => ?_
    rw [he_tgt]
    exact (hseg k).2 (t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq_per : ∀ t : ℝ, q (t + m) = q t := by
    intro t
    have hfl : ⌊t + (m : ℝ)⌋ = ⌊t⌋ + m := by exact_mod_cast Int.floor_add_intCast t m
    have hdiff : t + (m : ℝ) - ((⌊t⌋ + m : ℤ) : ℝ) = t - ⌊t⌋ := by push_cast; ring
    have hkm1 : st (⌊t⌋ + m - 1) = st (⌊t⌋ - 1) := by
      have : ⌊t⌋ + (m : ℤ) - 1 = (⌊t⌋ - 1) + m := by ring
      rw [this, hst_per]
    simp only [q, seg, hfl, hdiff, startVal, endVal, hst_per, hkm1]
  -- Local homeomorphism at every t ∈ ℝ: in chart `e (st k).1`, `q` is continuous injective on a small interval
  have hq_chart : ∀ t₀ : ℝ, ∃ (i : pts) (η : ℝ), 0 < η ∧
      (∀ t ∈ Set.Icc (t₀ - η) (t₀ + η), q t ∈ (e i).source) ∧
      ContinuousOn q (Set.Icc (t₀ - η) (t₀ + η)) ∧
      Set.InjOn (fun t => e i (q t)) (Set.Icc (t₀ - η) (t₀ + η)) := by
    intro t₀
    set k : ℤ := ⌊t₀⌋ with hk_def
    have hk_lo : (k : ℝ) ≤ t₀ := Int.floor_le t₀
    have hk_hi : t₀ < (k : ℝ) + 1 := Int.lt_floor_add_one t₀
    clear_value k
    by_cases hint : t₀ = k
    · subst hint
      let prev := st (k - 1)
      have hst_k : st k = (nxtJ prev, nxtB prev) := hst_eq k
      let δ := nxtD prev
      have hδ_pos : 0 < δ := hnxt_pos prev
      have hδ_lt : δ < 1 / 2 := hnxt_lt prev
      let η : ℝ := δ / 4
      have hη_eq : 4 * η = δ := by dsimp [η]; ring
      have hη_pos : 0 < η := by linarith
      have hη_lt1 : η < 1 / 2 := by linarith
      have hleft_u : ∀ t ∈ Set.Icc ((k : ℝ) - η) k,
          (1 - (t - (k - 1 : ℤ))) * startVal (k - 1) + (t - (k - 1 : ℤ)) * endVal (k - 1) ∈
            Set.Icc (endPt prev.2 - δ) (endPt prev.2 + δ) := by
        intro t ht
        have hs := hstart_mem (k - 1)
        have h1mt : 0 ≤ (k : ℝ) - t := sub_nonneg.mpr ht.2
        have h1mt_hi : (k : ℝ) - t ≤ δ / 4 := by linarith [ht.1, hη_eq]
        have hrew : (1 - (t - ((k - 1 : ℤ) : ℝ))) * startVal (k - 1) +
            (t - ((k - 1 : ℤ) : ℝ)) * endVal (k - 1) =
            endPt prev.2 + ((k : ℝ) - t) * (startVal (k - 1) - endPt prev.2) := by
          simp only [endVal, prev]; push_cast; ring
        rw [hrew]
        have hbd : |startVal (k - 1) - endPt prev.2| ≤ 2 := by
          rw [abs_le]
          cases prev.2
          · change -2 ≤ startVal (k - 1) - (-1) ∧ startVal (k - 1) - (-1) ≤ 2
            exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
          · change -2 ≤ startVal (k - 1) - 1 ∧ startVal (k - 1) - 1 ≤ 2
            exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
        have hprod : |((k : ℝ) - t) * (startVal (k - 1) - endPt prev.2)| ≤ δ / 2 := by
          rw [abs_mul, abs_of_nonneg h1mt]
          nlinarith [abs_nonneg (startVal (k - 1) - endPt prev.2)]
        rw [abs_le] at hprod
        exact ⟨by linarith [hprod.1], by linarith [hprod.2]⟩
      have hsrc : ∀ t ∈ Set.Icc ((k : ℝ) - η) (k + η), q t ∈ (e (st k).1).source := by
        intro t ht
        rcases le_or_gt t k with hle | hgt
        · have hqt : q t = seg (k - 1) t :=
            hq_seg (k - 1) t ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
          rw [hqt]
          have hfst : (st k).1 = nxtJ prev := congrArg Prod.fst hst_k
          rw [hfst]
          exact hnxt_sub prev _ (hleft_u t ⟨ht.1, hle⟩)
        · have hqt : q t = seg k t := hq_seg k t ⟨hgt.le, by linarith [ht.2]⟩
          rw [hqt]
          refine (e (st k).1).map_target ?_
          rw [he_tgt]
          exact (hseg k).2 (t - k) ⟨by linarith, by linarith [ht.2]⟩
      have hcont : ContinuousOn q (Set.Icc ((k : ℝ) - η) (k + η)) := by
        intro t ht
        have hcL : ContinuousOn q (Set.Icc ((k : ℝ) - η) k) :=
          ((hseg_cont (k - 1)).mono fun r hr =>
            ⟨by push_cast; linarith [hr.1], by push_cast; linarith [hr.2]⟩).congr
            fun r hr => hq_seg (k - 1) r ⟨by push_cast; linarith [hr.1], by push_cast; linarith [hr.2]⟩
        have hcR : ContinuousOn q (Set.Icc (k : ℝ) (k + η)) :=
          ((hseg_cont k).mono fun r hr => ⟨hr.1, by linarith [hr.2]⟩).congr
            fun r hr => hq_seg k r ⟨hr.1, by linarith [hr.2]⟩
        rcases lt_trichotomy t k with hlt | rfl | hgt
        · exact (hcL t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hlt) |> Filter.mem_of_superset <|
              fun r hr => ⟨hr.1.1, hr.2.le⟩)
        · intro U hU
          rcases mem_nhdsWithin.mp (hcL k ⟨by linarith, le_rfl⟩ hU) with ⟨V₁, hV₁, hk₁, hs₁⟩
          rcases mem_nhdsWithin.mp (hcR k ⟨le_rfl, by linarith⟩ hU) with ⟨V₂, hV₂, hk₂, hs₂⟩
          refine mem_nhdsWithin.mpr ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hk₁, hk₂⟩, fun r hr => ?_⟩
          rcases le_or_gt r (k : ℝ) with hle | hgt
          · exact hs₁ ⟨hr.1.1, hr.2.1, hle⟩
          · exact hs₂ ⟨hr.1.2, hgt.le, hr.2.2⟩
        · exact (hcR t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hgt) |> Filter.mem_of_superset <|
              fun r hr => ⟨hr.2.le, hr.1.2⟩)
      -- Prove strict monotonicity (if `(st k).2 = true`) or strict antitonicity (if `false`)
      let g : ℝ → ℝ := fun t => e (st k).1 (q t)
      have hgR : ∀ t ∈ Set.Icc (k : ℝ) (k + η),
          g t = (1 - (t - k)) * startVal k + (t - k) * endVal k := by
        intro t ht
        dsimp only [g]
        rw [hq_seg k t ⟨ht.1, by linarith [ht.2]⟩]
        exact (e (st k).1).right_inv (he_tgt _ ▸ (hseg k).2 (t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hgL : ∀ t ∈ Set.Icc ((k : ℝ) - η) k,
          g t = e (nxtJ prev) ((e prev.1).symm
            ((1 - (t - (k - 1 : ℤ))) * startVal (k - 1) + (t - (k - 1 : ℤ)) * endVal (k - 1))) := by
        intro t ht
        dsimp only [g]
        rw [hq_seg (k - 1) t ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩,
          congrArg Prod.fst hst_k]
      have hinj : Set.InjOn g (Set.Icc ((k : ℝ) - η) (k + η)) := by
        have hdirR := (hseg k).1
        have hdirL := (hseg (k - 1)).1
        have hτ := hnxt_mono prev
        have hbk : (st k).2 = nxtB prev := congrArg Prod.snd hst_k
        cases hbk_val : (st k).2
        · -- both halves strictly antitone
          have hantiR : StrictAntiOn g (Set.Icc (k : ℝ) (k + η)) := by
            intro a ha b hb hab
            rw [hgR a ha, hgR b hb]
            have hd : 1 / 2 < startVal k - endVal k := by simpa [hbk_val] using hdirR
            nlinarith
          have hantiL : StrictAntiOn g (Set.Icc ((k : ℝ) - η) k) := by
            intro a ha b hb hab
            rw [hgL a ha, hgL b hb]
            have hnb : nxtB prev = false := hbk.symm.trans hbk_val
            cases hbp : prev.2
            · have hd : 1 / 2 < startVal (k - 1) - endVal (k - 1) := by
                have : (st (k - 1)).2 = false := hbp; simpa [this] using hdirL
              have hτm : StrictMonoOn (fun u => e (nxtJ prev) ((e prev.1).symm u))
                  (Set.Icc (endPt prev.2 - δ) (endPt prev.2 + δ)) := by
                rw [if_pos (hbp.trans hnb.symm)] at hτ; exact hτ
              exact hτm (hleft_u b hb) (hleft_u a ha) (by push_cast; nlinarith)
            · have hd : 1 / 2 < endVal (k - 1) - startVal (k - 1) := by
                have : (st (k - 1)).2 = true := hbp; simpa [this] using hdirL
              have hτa : StrictAntiOn (fun u => e (nxtJ prev) ((e prev.1).symm u))
                  (Set.Icc (endPt prev.2 - δ) (endPt prev.2 + δ)) := by
                rw [if_neg (by rw [hbp, hnb]; decide)] at hτ; exact hτ
              exact hτa (hleft_u a ha) (hleft_u b hb) (by push_cast; nlinarith)
          have hanti : StrictAntiOn g (Set.Icc ((k : ℝ) - η) (k + η)) := by
            intro a ha b hb hab
            rcases le_or_gt b k with hbk' | hbk'
            · exact hantiL ⟨ha.1, by linarith⟩ ⟨hb.1, hbk'⟩ hab
            · rcases le_or_gt (k : ℝ) a with hak' | hak'
              · exact hantiR ⟨hak', ha.2⟩ ⟨hbk'.le, hb.2⟩ hab
              · exact lt_trans (hantiR ⟨le_rfl, by linarith⟩ ⟨hbk'.le, hb.2⟩ hbk')
                  (hantiL ⟨ha.1, hak'.le⟩ ⟨by linarith, le_rfl⟩ hak')
          exact hanti.injOn
        · -- both halves strictly monotone
          have hmonoR : StrictMonoOn g (Set.Icc (k : ℝ) (k + η)) := by
            intro a ha b hb hab
            rw [hgR a ha, hgR b hb]
            have hd : 1 / 2 < endVal k - startVal k := by simpa [hbk_val] using hdirR
            nlinarith
          have hmonoL : StrictMonoOn g (Set.Icc ((k : ℝ) - η) k) := by
            intro a ha b hb hab
            rw [hgL a ha, hgL b hb]
            have hnb : nxtB prev = true := hbk.symm.trans hbk_val
            cases hbp : prev.2
            · have hd : 1 / 2 < startVal (k - 1) - endVal (k - 1) := by
                have : (st (k - 1)).2 = false := hbp; simpa [this] using hdirL
              have hτa : StrictAntiOn (fun u => e (nxtJ prev) ((e prev.1).symm u))
                  (Set.Icc (endPt prev.2 - δ) (endPt prev.2 + δ)) := by
                rw [if_neg (by rw [hbp, hnb]; decide)] at hτ; exact hτ
              exact hτa (hleft_u b hb) (hleft_u a ha) (by push_cast; nlinarith)
            · have hd : 1 / 2 < endVal (k - 1) - startVal (k - 1) := by
                have : (st (k - 1)).2 = true := hbp; simpa [this] using hdirL
              have hτm : StrictMonoOn (fun u => e (nxtJ prev) ((e prev.1).symm u))
                  (Set.Icc (endPt prev.2 - δ) (endPt prev.2 + δ)) := by
                rw [if_pos (hbp.trans hnb.symm)] at hτ; exact hτ
              exact hτm (hleft_u a ha) (hleft_u b hb) (by push_cast; nlinarith)
          have hmono : StrictMonoOn g (Set.Icc ((k : ℝ) - η) (k + η)) := by
            intro a ha b hb hab
            rcases le_or_gt b k with hbk' | hbk'
            · exact hmonoL ⟨ha.1, by linarith⟩ ⟨hb.1, hbk'⟩ hab
            · rcases le_or_gt (k : ℝ) a with hak' | hak'
              · exact hmonoR ⟨hak', ha.2⟩ ⟨hbk'.le, hb.2⟩ hab
              · exact lt_trans (hmonoL ⟨ha.1, hak'.le⟩ ⟨by linarith, le_rfl⟩ hak')
                  (hmonoR ⟨le_rfl, by linarith⟩ ⟨hbk'.le, hb.2⟩ hbk')
          exact hmono.injOn
      exact ⟨(st k).1, η, hη_pos, hsrc, hcont, hinj⟩
    · have hk_lt : (k : ℝ) < t₀ := lt_of_le_of_ne hk_lo (Ne.symm hint)
      let η : ℝ := min (t₀ - k) ((k : ℝ) + 1 - t₀) / 2
      have hη : 0 < η := half_pos (lt_min (by linarith) (by linarith))
      have hsub : Set.Icc (t₀ - η) (t₀ + η) ⊆ Set.Icc (k : ℝ) (k + 1) := fun t ht =>
        ⟨by have : 2 * η ≤ t₀ - k := by
              have := min_le_left (t₀ - (k : ℝ)) ((k : ℝ) + 1 - t₀); dsimp [η]; linarith
            linarith [ht.1],
         by have : 2 * η ≤ (k : ℝ) + 1 - t₀ := by
              have := min_le_right (t₀ - (k : ℝ)) ((k : ℝ) + 1 - t₀); dsimp [η]; linarith
            linarith [ht.2]⟩
      have hg : ∀ t ∈ Set.Icc (t₀ - η) (t₀ + η),
          e (st k).1 (q t) = (1 - (t - k)) * startVal k + (t - k) * endVal k := by
        intro t ht
        have htk := hsub ht
        rw [hq_seg k t htk]
        exact (e (st k).1).right_inv (he_tgt _ ▸ (hseg k).2 (t - k) ⟨by linarith [htk.1], by linarith [htk.2]⟩)
      refine ⟨(st k).1, η, hη, fun t ht => ?_, ?_, ?_⟩
      · have htk := hsub ht
        rw [hq_seg k t htk]
        exact (e (st k).1).map_target (he_tgt _ ▸ (hseg k).2 (t - k) ⟨by linarith [htk.1], by linarith [htk.2]⟩)
      · exact ((hseg_cont k).mono hsub).congr fun t ht => hq_seg k t (hsub ht)
      · intro a ha b hb (hab : e (st k).1 (q a) = e (st k).1 (q b))
        rw [hg a ha, hg b hb] at hab
        have hne : startVal k ≠ endVal k := by
          have hd := (hseg k).1
          cases h : (st k).2 <;> simp [h] at hd <;> linarith
        have : (a - b) * (endVal k - startVal k) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · linarith
        · exact (hne (by linarith)).elim
  have hq_loc : IsLocalHomeomorph q := by
    refine IsLocalHomeomorph.mk q fun t₀ => ?_
    rcases hq_chart t₀ with ⟨i, η, hη, hsrc, hcont, hinj⟩
    let g : ℝ → ℝ := fun t => e i (q t)
    have hg_cont : ContinuousOn g (Set.Icc (t₀ - η) (t₀ + η)) :=
      (e i).continuousOn.comp hcont hsrc
    have hab : t₀ - η < t₀ + η := by linarith
    let eg := openHomeomorphOfInjOn hab hg_cont hinj
    obtain ⟨heg_src, heg_eq, heg_tgt⟩ := openHomeomorphOfInjOn_spec hab hg_cont hinj
    have htgt_sub : eg.target ⊆ (e i).target := by
      rw [heg_tgt, he_tgt]
      have h1 : g (t₀ - η) ∈ Set.Ioo (-2 : ℝ) 2 :=
        he_tgt i ▸ (e i).map_source (hsrc _ ⟨le_rfl, hab.le⟩)
      have h2 : g (t₀ + η) ∈ Set.Ioo (-2 : ℝ) 2 :=
        he_tgt i ▸ (e i).map_source (hsrc _ ⟨hab.le, le_rfl⟩)
      intro y hy
      exact ⟨lt_of_le_of_lt (le_min h1.1.le h2.1.le) hy.1,
             lt_of_lt_of_le hy.2 (max_le h1.2.le h2.2.le)⟩
    let loc := eg.trans (e i).symm
    have hloc_src : loc.source = Set.Ioo (t₀ - η) (t₀ + η) := by
      ext t; constructor
      · intro ht; exact heg_src ▸ ht.1
      · intro ht
        have hts : t ∈ eg.source := heg_src ▸ ht
        exact ⟨hts, htgt_sub (eg.map_source hts)⟩
    refine ⟨loc, hloc_src ▸ ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
    rw [hloc_src] at ht
    show q t = (e i).symm (eg t)
    rw [heg_eq t ht]; exact ((e i).left_inv (hsrc t ⟨ht.1.le, ht.2.le⟩)).symm
  have hP : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  exact ⟨q, m, hP, hq_per, (isCoveringMap_of_isLocalHomeomorph_periodic hP hq_per hq_loc).1⟩

/-! ### 4. Master obstruction: no local homeomorphism `C ≃ₜ S² → L × L` for a 1-manifold `L` -/

theorem no_localHomeomorph_sphere2_to_prod_oneManifold
    {C L : Type*} [TopologicalSpace C] [TopologicalSpace L]
    [ConnectedSpace L] [T2Space L]
    (hC : C ≃ₜ Sphere2)
    (hloc : ∀ x : L, ∃ e : OpenPartialHomeomorph L ℝ, x ∈ e.source ∧ e.target = Set.Ioo (-1) 1)
    {proj : C → L × L} (hproj : IsLocalHomeomorph proj) : False := by
  have : CompactSpace C := hC.symm.compactSpace
  have hnp : Sphere2 := ⟨mkEuc3 1 0 0, by
    rw [mem_sphere_zero_iff_norm]
    have hsq := norm_sq_euc3 (mkEuc3 1 0 0)
    simp only [mkEuc3_zero, mkEuc3_one, mkEuc3_two] at hsq
    nlinarith [norm_nonneg (mkEuc3 1 0 0)]⟩
  have : Nonempty C := ⟨hC.symm hnp⟩
  have : T2Space C := hC.symm.t2Space
  obtain ⟨hcovπ, hsurjπ, hfinπ⟩ := isCoveringMap_of_isLocalHomeomorph_compact hproj
  have : Nonempty L := ⟨(proj (hC.symm hnp)).1⟩
  have : CompactSpace L := ⟨by
    have hsurj1 : Function.Surjective (fun c : C => (proj c).1) := fun x => by
      rcases hsurjπ (x, x) with ⟨c, hc⟩; exact ⟨c, congrArg Prod.fst hc⟩
    rw [← hsurj1.range_eq]
    exact isCompact_range (continuous_fst.comp hproj.continuous)⟩
  obtain ⟨q, P, hP, hq_per, hcovq⟩ := compact_oneManifold_covered_by_real hloc
  have hq_per_nat : ∀ (t : ℝ) (n : ℕ), q (t + n * P) = q t := by
    intro t n; induction n with
    | zero => simp
    | succ k ih =>
      have : t + ((k + 1 : ℕ) : ℝ) * P = (t + k * P) + P := by push_cast; ring
      rw [this, hq_per, ih]
  let x₀ : L := q 0
  rcases hsurjπ (x₀, x₀) with ⟨c₀, hc₀⟩
  -- Iterate path lifting of the base loop `s ↦ (q (s * P), x₀)`
  let baseLoop : C(I, L × L) :=
    ⟨fun s => (q ((s : ℝ) * P), x₀),
      (hcovq.continuous.comp (continuous_subtype_val.mul continuous_const)).prodMk continuous_const⟩
  have hbl0 : baseLoop 0 = (x₀, x₀) := by simp [baseLoop, x₀]
  have hbl1 : baseLoop 1 = (x₀, x₀) := by
    simp only [baseLoop, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul, Prod.mk.injEq, and_true]
    have := hq_per 0; simpa [x₀] using this
  let fib := {c : C // proj c = (x₀, x₀)}
  have : Finite fib := (hfinπ (x₀, x₀)).to_subtype
  let mono : fib → fib := fun c =>
    let γ := hcovπ.liftPath baseLoop c.1 (hbl0.trans c.2.symm)
    ⟨γ 1, by
      have := congrFun (hcovπ.liftPath_lifts baseLoop c.1 (hbl0.trans c.2.symm)) 1
      simpa [γ, hbl1] using this⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => mono^[n] ⟨c₀, hc₀⟩)
  obtain ⟨c₁, m, hm_pos, hfix⟩ : ∃ (c₁ : fib) (m : ℕ), 0 < m ∧ mono^[m] c₁ = c₁ := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact ⟨mono^[a] ⟨c₀, hc₀⟩, b - a, Nat.sub_pos_of_lt h,
        by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab_eq]⟩
    · exact ⟨mono^[b] ⟨c₀, hc₀⟩, a - b, Nat.sub_pos_of_lt h,
        by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab_eq.symm]⟩
  -- Build a single lifted loop of `s ↦ (q (s * (m * P)), x₀)` and verify endpoint `mono^[m] c₁`
  let bigBase : C(I, L × L) :=
    ⟨fun s => (q ((s : ℝ) * ((m : ℝ) * P)), x₀),
      (hcovq.continuous.comp (continuous_subtype_val.mul continuous_const)).prodMk continuous_const⟩
  have hbig0 : bigBase 0 = proj c₁.1 := by simp [bigBase, x₀, c₁.2]
  let bigLift : C(I, C) := hcovπ.liftPath bigBase c₁.1 hbig0
  have hbig_lifts : ∀ s : I, proj (bigLift s) = bigBase s :=
    congrFun (hcovπ.liftPath_lifts bigBase c₁.1 hbig0)
  have hbig_step : ∀ k (hk : k ≤ m),
      bigLift ⟨(k : ℝ) / m, div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m),
        (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hk)⟩ =
      (mono^[k] c₁).1 := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨((0 : ℕ) : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg 0) (Nat.cast_nonneg m),
          (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hk)⟩ : I) = 0 := by ext; simp
      rw [h0]; exact hcovπ.liftPath_zero bigBase c₁.1 hbig0
    | succ j ih =>
      have hj : j ≤ m := Nat.le_of_succ_le hk
      let hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      let subIdx : I → I := fun s =>
        ⟨((j : ℝ) + (s : ℝ)) / m,
          div_nonneg (add_nonneg (Nat.cast_nonneg j) s.2.1) hmR.le,
          (div_le_one hmR).mpr (by
            have : ((j + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hk; push_cast at this; linarith [s.2.2])⟩
      have hsub_cont : Continuous subIdx := Continuous.subtype_mk (by fun_prop) _
      let segLift : C(I, C) := ⟨fun s => bigLift (subIdx s), bigLift.continuous.comp hsub_cont⟩
      let cj := mono^[j] c₁
      let stdLift := hcovπ.liftPath baseLoop cj.1 (hbl0.trans cj.2.symm)
      have hcomp : proj ∘ segLift = proj ∘ stdLift := by
        ext s : 1
        simp only [Function.comp_apply, segLift, ContinuousMap.coe_mk, hbig_lifts]
        have hstd : proj (stdLift s) = baseLoop s :=
          congrFun (hcovπ.liftPath_lifts baseLoop cj.1 (hbl0.trans cj.2.symm)) s
        rw [hstd]
        simp only [bigBase, baseLoop, subIdx, ContinuousMap.coe_mk, Prod.mk.injEq, and_true]
        have hrew : ((j : ℝ) + (s : ℝ)) / (m : ℝ) * ((m : ℝ) * P) = (s : ℝ) * P + (j : ℝ) * P := by
          field_simp; ring
        rw [hrew, hq_per_nat]
      have h0eq : segLift 0 = stdLift 0 := by
        rw [hcovπ.liftPath_zero]
        simpa [segLift, subIdx, cj] using ih hj
      have heq := hcovπ.eq_of_comp_eq segLift.continuous stdLift.continuous hcomp 0 h0eq
      have h1 := congrFun heq 1
      rw [Function.iterate_succ_apply']
      simpa [segLift, subIdx, stdLift, mono, cj, Nat.cast_add, Nat.cast_one] using h1
  have hbig_closed : bigLift 0 = bigLift 1 := by
    have h0 := hcovπ.liftPath_zero bigBase c₁.1 hbig0
    have h1 := hbig_step m le_rfl
    have hone : (⟨(m : ℝ) / m, div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
        (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr le_rfl⟩ : I) = 1 := by
      ext; exact div_self (Nat.cast_ne_zero.mpr hm_pos.ne')
    rw [hone, hfix] at h1
    rw [h0, h1]
  -- Transfer `bigLift` to `Sphere2`, contract rel `{0, 1}`, and project to `L`
  let sphLoop : C(I, Sphere2) := ⟨hC ∘ bigLift, hC.continuous.comp bigLift.continuous⟩
  have hsph_closed : sphLoop 0 = sphLoop 1 := congrArg hC hbig_closed
  obtain ⟨Hsph, hH0, hH1, hHl, hHr⟩ := sphere2_loop_nullhomotopic sphLoop hsph_closed
  let HL : C(I × I, L) :=
    ⟨fun p => (proj (hC.symm (Hsph p))).1,
      continuous_fst.comp (hproj.continuous.comp (hC.symm.continuous.comp Hsph.continuous))⟩
  have hHL_l : ∀ t : I, HL (t, 0) = x₀ := fun t => by
    simp only [HL, ContinuousMap.coe_mk, hHl t, sphLoop, Function.comp_apply,
      Homeomorph.symm_apply_apply, hbig_lifts 0, bigBase, Set.Icc.coe_zero, zero_mul, x₀]
  let p0 : C(I, L) := ⟨fun s => HL (0, s), HL.continuous.comp (Continuous.prodMk_right 0)⟩
  let p1 : C(I, L) := ⟨fun s => HL (1, s), HL.continuous.comp (Continuous.prodMk_right 1)⟩
  have hhom : p0.HomotopicRel p1 ({0, 1} : Set I) :=
    ⟨{ toContinuousMap := HL
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := fun t s hs => by
         rcases hs with rfl | rfl
         · change HL (t, 0) = HL (0, 0); rw [hHL_l t, hHL_l 0]
         · change HL (t, 1) = HL (0, 1); simp [HL, hHr t, hHr 0] }⟩
  have hp0_src : p0 0 = q 0 := hHL_l 0
  have hp1_src : p1 0 = q 0 := hHL_l 1
  have hend_eq : hcovq.liftPath p0 0 hp0_src 1 = hcovq.liftPath p1 0 hp1_src 1 :=
    hcovq.liftPath_apply_one_eq_of_homotopicRel hhom 0 hp0_src hp1_src
  have hlhs : hcovq.liftPath p0 0 hp0_src 1 = (m : ℝ) * P := by
    let lin : C(I, ℝ) := ⟨fun s => (s : ℝ) * ((m : ℝ) * P), continuous_subtype_val.mul continuous_const⟩
    have hcomp : q ∘ hcovq.liftPath p0 0 hp0_src = q ∘ lin := by
      rw [hcovq.liftPath_lifts]
      ext s
      simp [p0, HL, hH0 s, sphLoop, hbig_lifts s, bigBase, lin]
    have h0 : hcovq.liftPath p0 0 hp0_src 0 = lin 0 := by
      rw [hcovq.liftPath_zero]; simp [lin]
    have heq := hcovq.eq_of_comp_eq (ContinuousMap.continuous _) lin.continuous hcomp 0 h0
    simpa [lin] using congrFun heq 1
  have hrhs : hcovq.liftPath p1 0 hp1_src 1 = 0 := by
    let cst : C(I, ℝ) := ContinuousMap.const I 0
    have hcomp : q ∘ hcovq.liftPath p1 0 hp1_src = q ∘ cst := by
      rw [hcovq.liftPath_lifts]
      ext s
      simp [p1, HL, hH1 s, sphLoop, hbig_lifts 0, bigBase, cst, x₀]
    have h0 : hcovq.liftPath p1 0 hp1_src 0 = cst 0 := by
      rw [hcovq.liftPath_zero]; rfl
    have heq := hcovq.eq_of_comp_eq (ContinuousMap.continuous _) cst.continuous hcomp 0 h0
    simpa [cst] using congrFun heq 1
  have hmP_pos : (0 : ℝ) < (m : ℝ) * P := mul_pos (Nat.cast_pos.mpr hm_pos) hP
  linarith

end CoveringObstruction

/-- Case (2): `HolonomyGroupoid F` cannot be `C^∞` diffeomorphic to `S³` with two equators. -/
private lemma case2_equator {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc2 M]
    (F : SmoothOneFoliation M)
    [TopologicalSpace (HolonomyGroupoid F)] [ChartedSpace Euc3 (HolonomyGroupoid F)]
    (hwk : IsWinkelnkemperStructure F) :
    ¬ IsDiffeomorphicToDouble (HolonomyGroupoid F) Sphere3 equatorS3 := by
  rintro ⟨τD, csD, _, hd, ⟨Φ⟩⟩
  let _ : TopologicalSpace (DoubledManifold Sphere3 equatorS3) := τD
  let _ : ChartedSpace Euc3 (DoubledManifold Sphere3 equatorS3) := csD
  have hint : interior equatorS3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hb⟩
    rcases sphere3_no_isolated x ε hε with ⟨y, hyb, hne⟩
    have hx0 : x.1 3 = 0 := interior_subset (s := equatorS3) hx
    have hy0 : y.1 3 = 0 := hb hyb
    exact hne (hy0.trans hx0.symm)
  have hnhD := nhSet_doubled hint hd
  set ι₀ := doubleIncl Sphere3 equatorS3 0
  set ι₁ := doubleIncl Sphere3 equatorS3 1
  rcases hd 0 with ⟨_, hι₀_inj, hι₀_open, hι₀_sm, ret₀, hret₀_sm, hret₀_left⟩
  have hR₀_open : IsOpen (Set.range ι₀) := Set.image_univ ▸ hι₀_open Set.univ Set.Subset.rfl isOpen_univ
  have hι₀_cont : Continuous ι₀ := continuousOn_univ.mp hι₀_sm.continuousOn
  have hret₀_cont : ContinuousOn ret₀ (Set.range ι₀) :=
    (Set.image_univ (f := ι₀)) ▸ hret₀_sm.continuousOn
  -- Sheet 0 equator `E₀ := ι₀ '' equatorS3` and its preimage `C₀ := Φ.symm '' E₀` in `G`
  let E₀ : Set (DoubledManifold Sphere3 equatorS3) := ι₀ '' equatorS3
  let C₀ : Set (HolonomyGroupoid F) := Φ.symm '' E₀
  have hE₀_sub_nh : E₀ ⊆ nhSet (DoubledManifold Sphere3 equatorS3) :=
    fun _ hp => hnhD ▸ Or.inl hp
  have hE₀_eq_inter : E₀ = nhSet (DoubledManifold Sphere3 equatorS3) ∩ Set.range ι₀ := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hE₀_sub_nh ⟨x, hx, rfl⟩, ⟨x, rfl⟩⟩
    · rintro ⟨hpnh, ⟨z, rfl⟩⟩
      rw [hnhD] at hpnh
      rcases hpnh with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
      · have hxz : x = z := (doubleIncl_eq_iff.mp heq).1
        exact ⟨x, hx, heq⟩
      · rcases doubleIncl_eq_iff.mp heq with ⟨rfl, hfin | hnot⟩
        · exact absurd hfin (by decide)
        · exact (hnot hx).elim
  have hE₁_disj : Disjoint (ι₁ '' equatorS3) (Set.range ι₀) :=
    Set.disjoint_left.mpr (by
      rintro _ ⟨x, hx, rfl⟩ ⟨z, heq⟩
      rcases doubleIncl_eq_iff.mp heq with ⟨rfl, hfin | hnot⟩
      · exact absurd hfin (by decide)
      · exact hnot hx)
  -- `C₀ ≃ₜ Sphere2`
  let eE₀ : equatorS3 ≃ₜ E₀ :=
    { toFun := fun x => ⟨ι₀ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun p => ⟨ret₀ p.1, by
        rcases p.2 with ⟨x, hx, hxp⟩; rw [← hxp, hret₀_left x trivial]; exact hx⟩
      left_inv := fun x => Subtype.ext (hret₀_left x.1 trivial)
      right_inv := fun p => Subtype.ext (by
        rcases p.2 with ⟨x, _, hxp⟩; dsimp only; rw [← hxp, hret₀_left x trivial])
      continuous_toFun := (hι₀_cont.comp continuous_subtype_val).subtype_mk
        (fun x => ⟨x.1, x.2, rfl⟩)
      continuous_invFun := (hret₀_cont.comp_continuous continuous_subtype_val
        (by rintro ⟨_, x, _, rfl⟩; exact ⟨x, rfl⟩)).subtype_mk
        (fun p => by
          show ret₀ p.1 ∈ equatorS3
          rcases p.2 with ⟨x, hx, hxp⟩; rw [← hxp, hret₀_left x trivial]; exact hx) }
  let eC₀E₀ : C₀ ≃ₜ E₀ :=
    { toFun := fun c => ⟨Φ c.1, by
        rcases c.2 with ⟨p, hp, hpc⟩; rw [← hpc, Φ.apply_symm_apply p]; exact hp⟩
      invFun := fun p => ⟨Φ.symm p.1, ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun c => Subtype.ext (Φ.symm_apply_apply c.1)
      right_inv := fun p => Subtype.ext (Φ.apply_symm_apply p.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk
        (fun c => by
          show Φ c.1 ∈ E₀
          rcases c.2 with ⟨p, hp, hpc⟩; rw [← hpc, Φ.apply_symm_apply p]; exact hp)
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun p => ⟨p.1, p.2, rfl⟩) }
  let hC₀_sph : C₀ ≃ₜ Sphere2 := eC₀E₀.trans (eE₀.symm.trans equatorHomeo)
  -- Key slice lemma: for every `c ∈ C₀`, a Winkelnkemper slice `σ : openSquare → G` at `c`
  -- maps `openSquare` into `C₀` AND maps open subsets of `openSquare` to open sets in `C₀`.
  have hC₀_eq_inter : C₀ = nhSet (HolonomyGroupoid F) ∩ Φ ⁻¹' Set.range ι₀ := by
    have hnhG : nhSet (HolonomyGroupoid F) = Φ ⁻¹' nhSet (DoubledManifold Sphere3 equatorS3) := by
      ext g; constructor
      · intro hg
        have : Φ.toHomeomorph g ∈ Φ.toHomeomorph '' nhSet (HolonomyGroupoid F) := ⟨g, hg, rfl⟩
        rwa [homeomorph_image_nhSet] at this
      · intro hg
        rw [← homeomorph_image_nhSet Φ.toHomeomorph] at hg
        rcases hg with ⟨g', hg', heq⟩
        exact Φ.injective heq ▸ hg'
    ext g; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ nhSet (DoubledManifold Sphere3 equatorS3) ∩ Set.range ι₀ := by
        rwa [← hE₀_eq_inter]
      refine ⟨?_, ?_⟩
      · rw [hnhG, Set.mem_preimage, Φ.apply_symm_apply p]; exact hp'.1
      · rw [Set.mem_preimage, Φ.apply_symm_apply p]; exact hp'.2
    · intro ⟨hg1, hg2⟩
      rw [hnhG] at hg1
      have hp : Φ g ∈ E₀ := hE₀_eq_inter.symm ▸ ⟨hg1, hg2⟩
      exact ⟨Φ g, hp, Φ.symm_apply_apply g⟩
  have hC₀_open_in_nh : ∀ g ∈ C₀, ∃ W : Set (HolonomyGroupoid F),
      IsOpen W ∧ g ∈ W ∧ nhSet (HolonomyGroupoid F) ∩ W ⊆ C₀ := fun g hg =>
    ⟨Φ ⁻¹' Set.range ι₀, hR₀_open.preimage Φ.continuous, (hC₀_eq_inter ▸ hg).2,
      fun _ hk => hC₀_eq_inter.symm ▸ hk⟩
  have hC₀_closed_in_nh : IsClosed ((Subtype.val : nhSet (HolonomyGroupoid F) → _) ⁻¹' C₀) := by
    have hR₁_open : IsOpen (Set.range ι₁) :=
      Set.image_univ ▸ (hd 1).2.2.1 Set.univ Set.Subset.rfl isOpen_univ
    have hcompl : ((Subtype.val : nhSet (HolonomyGroupoid F) → _) ⁻¹' C₀)ᶜ =
        (Subtype.val : nhSet (HolonomyGroupoid F) → _) ⁻¹' (Φ ⁻¹' Set.range ι₁) := by
      ext ⟨g, hg⟩; simp only [Set.mem_compl_iff, Set.mem_preimage]
      have hΦg : Φ g ∈ nhSet (DoubledManifold Sphere3 equatorS3) := by
        rw [← homeomorph_image_nhSet Φ.toHomeomorph]; exact ⟨g, hg, rfl⟩
      rw [hnhD] at hΦg
      constructor
      · intro hnot
        rcases hΦg with h0 | ⟨x, hx, heq⟩
        · have h0E : Φ g ∈ E₀ := h0
          rw [hE₀_eq_inter] at h0E
          have h0' : Φ g ∈ Set.range ι₀ := h0E.2
          have hgC : g ∈ C₀ := by rw [hC₀_eq_inter]; exact ⟨hg, h0'⟩
          exact (hnot hgC).elim
        · exact ⟨x, heq⟩
      · intro h1 hC
        have h0 : Φ g ∈ E₀ := by
          rcases hC with ⟨p, hp, heq⟩
          have : Φ g = p := by rw [← heq, Φ.apply_symm_apply p]
          rwa [this]
        rcases h0 with ⟨x, hx, heq0⟩
        rcases h1 with ⟨z, heq1⟩
        rcases doubleIncl_eq_iff.mp (heq0.trans heq1.symm) with ⟨rfl, hfin | hnot⟩
        · exact absurd hfin (by decide)
        · exact hnot hx
    rw [← isOpen_compl_iff, hcompl]
    exact (hR₁_open.preimage Φ.continuous).preimage continuous_subtype_val
  have hC₀_clopen_nh : IsClopen ((Subtype.val : nhSet (HolonomyGroupoid F) → _) ⁻¹' C₀) := by
    refine ⟨hC₀_closed_in_nh, ?_⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨g, hg⟩ hgC
    rcases hC₀_open_in_nh g hgC with ⟨W, hWo, hgW, hsub⟩
    filter_upwards [(hWo.preimage continuous_subtype_val).mem_nhds hgW] with k hk
    exact hsub ⟨k.2, hk⟩
  have hslice_C₀ : ∀ c : C₀, ∃ (φ ψ : OpenPartialHomeomorph M Euc2) (t₀ s₀ : ℝ)
      (σ : Euc2 → C₀),
      φ ∈ F.charts ∧ ψ ∈ F.charts ∧
      t₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧ s₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (∃ u₀ ∈ openSquare, σ u₀ = c) ∧
      ContinuousOn σ openSquare ∧ Set.InjOn σ openSquare ∧
      (∀ V ⊆ openSquare, IsOpen V → IsOpen (σ '' V)) ∧
      (∀ u ∈ openSquare, gSrc F (σ u).1 = φ.symm (vec2 (u 0) t₀) ∧
                         gTgt F (σ u).1 = ψ.symm (vec2 (u 1) s₀)) := by
    intro c
    obtain ⟨α, hα⟩ := Quot.exists_rep c.1
    rcases F.covers (α.1 0) with ⟨φ, hφ, h0⟩
    rcases F.covers (α.1 1) with ⟨ψ, hψ, h1⟩
    obtain ⟨ε, H, h, htb⟩ := holonomyTube_exists F α hφ hψ h0 h1
    obtain ⟨w, hw_eq, hw_emb⟩ := hwk α φ hφ ψ hψ h0 h1 ε H h htb
    set t₀ := (φ (α.1 0)) 1
    set s₀ := (ψ (α.1 1)) 1
    have h0sq := map_mem_openSquare hφ h0
    have h1sq := map_mem_openSquare hψ h1
    have ht₀_J : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith [htb.1], by linarith [htb.1]⟩
    have hht₀ : h t₀ = s₀ := by
      have hpl := (htb.2.2.2.2.2.2.2 t₀ ht₀_J).2
      rw [htb.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩] at hpl; exact hpl.symm
    let ins : Euc2 → Euc3 := fun u => mkEuc3 (u 0) (u 1) t₀
    have hins_sm : ContDiff ℝ ∞ ins :=
      contDiff_mkEuc3.comp ((contDiff_euc_apply 0).prodMk
        ((contDiff_euc_apply 1).prodMk contDiff_const))
    have hins_box : ∀ u ∈ openSquare, ins u ∈ chartBox t₀ ε :=
      fun u hu => ⟨hu.1, hu.2, ht₀_J⟩
    have hc_nh : Quot.mk (SameHolonomy F) α ∈ nhSet (HolonomyGroupoid F) := by
      have hc2 : Quot.mk (SameHolonomy F) α ∈ C₀ := hα.symm ▸ c.2
      rw [hC₀_eq_inter] at hc2; exact hc2.1
    have hsl_nh : ∀ u ∈ openSquare, w (ins u) ∈ nhSet (HolonomyGroupoid F) :=
      fun u hu => winkelnkemper_slice_subset_nhSet F hwk α hφ hψ h0 h1 htb hw_eq hw_emb hc_nh
        (u 0) hu.1 (u 1) hu.2
    let u₀ : Euc2 := vec2 ((φ (α.1 0)) 0) ((ψ (α.1 1)) 0)
    have hu₀ : u₀ ∈ openSquare := ⟨h0sq.1, h1sq.1⟩
    obtain ⟨hv₀, γ₀, hγ₀, hsh₀⟩ := tubeCurve_center_sameHolonomy F α hφ hψ h0 h1 htb
    have hwu₀ : w (ins u₀) = c.1 :=
      ((hw_eq _ hv₀ γ₀ hγ₀).trans (Quot.sound hsh₀)).trans hα
    -- Connected `openSquare` lands wholly in clopen `C₀` of `nhSet G`!
    have hsl_C₀ : ∀ u ∈ openSquare, w (ins u) ∈ C₀ := by
      classical
      let fnh : Euc2 → nhSet (HolonomyGroupoid F) := fun u =>
        if hu : u ∈ openSquare then ⟨w (ins u), hsl_nh u hu⟩ else ⟨c.1, hα ▸ hc_nh⟩
      have hfnh_c : ContinuousOn fnh openSquare := by
        have hw_c : ContinuousOn (fun u => w (ins u)) openSquare :=
          (smoothOpenEmb_continuousOn hw_emb).comp hins_sm.continuous.continuousOn hins_box
        have hval_c : ContinuousOn (fun u => (fnh u).1) openSquare :=
          hw_c.congr fun u hu => by simp only [fnh, dif_pos hu]
        exact continuousOn_iff_continuous_domRestrict.mpr
          ((continuousOn_iff_continuous_domRestrict.mp hval_c).subtype_mk fun u => (fnh u.1).2)
      have himg_pre : IsPreconnected (fnh '' openSquare) :=
        isPreconnected_openSquare.image fnh hfnh_c
      have hu₀_in : fnh u₀ ∈ fnh '' openSquare ∩ (Subtype.val ⁻¹' C₀) :=
        ⟨⟨u₀, hu₀, rfl⟩, by
          change (fnh u₀).1 ∈ C₀; simp only [fnh, dif_pos hu₀]; rw [hwu₀]; exact c.2⟩
      have hsub := IsPreconnected.subset_isClopen himg_pre hC₀_clopen_nh ⟨fnh u₀, hu₀_in⟩
      intro u hu
      have hfu : (fnh u).1 ∈ C₀ := hsub ⟨u, hu, rfl⟩
      simpa only [fnh, dif_pos hu] using hfu
    -- Apply `open_into_equatorS3_of_smooth_left_inv` to `ψS := ret₀ ∘ Φ ∘ w ∘ ins`!
    let ψS : Euc2 → Sphere3 := fun u => ret₀ (Φ (w (ins u)))
    have hΦw_in_R₀ : ∀ u ∈ openSquare, Φ (w (ins u)) ∈ Set.range ι₀ :=
      fun u hu => (hC₀_eq_inter ▸ hsl_C₀ u hu).2
    have hψS_eq : ∀ u ∈ openSquare, ι₀ (ψS u) = Φ (w (ins u)) := fun u hu => by
      rcases hΦw_in_R₀ u hu with ⟨x, hx⟩
      dsimp only [ψS]; rw [← hx, hret₀_left x trivial]
    have hψS_maps : ∀ u ∈ openSquare, ψS u ∈ equatorS3 := fun u hu => by
      have hC := hsl_C₀ u hu
      rcases hC with ⟨p, ⟨x, hx, rfl⟩, heq⟩
      have h1 : Φ (w (ins u)) = ι₀ x := by rw [← heq, Φ.apply_symm_apply (ι₀ x)]
      dsimp only [ψS]; rw [h1, hret₀_left x trivial]; exact hx
    have hret₀_sm' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ret₀ (Set.range ι₀) :=
      (Set.image_univ (f := ι₀)) ▸ hret₀_sm
    have hψS_sm : ContMDiffOn (𝓡 2) (𝓡 3) ∞ ψS openSquare :=
      hret₀_sm'.comp (Φ.contMDiff.comp_contMDiffOn
        (hw_emb.2.2.2.1.comp hins_sm.contMDiff.contMDiffOn hins_box)) hΦw_in_R₀
    rcases hw_emb.2.2.2.2 with ⟨invW, hinvW_sm, hinvW_left⟩
    let proj2 : Euc3 → Euc2 := fun v => vec2 (v 0) (v 1)
    have hproj2_sm : ContDiff ℝ ∞ proj2 :=
      contDiff_vec2.comp ((contDiff_euc_apply 0).prodMk (contDiff_euc_apply 1))
    have hleft : ∀ u₁ ∈ openSquare, ∃ (W : Set Sphere3) (ret : Sphere3 → Euc2),
        IsOpen W ∧ ψS u₁ ∈ W ∧ ContMDiffOn (𝓡 3) (𝓡 2) ∞ ret W ∧
        ∀ᶠ u in 𝓝 u₁, ret (ψS u) = u := by
      intro u₁ hu₁
      let Wimg : Set (HolonomyGroupoid F) := w '' chartBox t₀ ε
      have hWimg_o : IsOpen Wimg := hw_emb.2.2.1 _ Set.Subset.rfl hw_emb.1
      let W : Set Sphere3 := (Φ.symm ∘ ι₀) ⁻¹' Wimg
      have hWo : IsOpen W := hWimg_o.preimage (Φ.symm.continuous.comp hι₀_cont)
      have hu₁W : ψS u₁ ∈ W := by
        show Φ.symm (ι₀ (ψS u₁)) ∈ Wimg
        rw [hψS_eq u₁ hu₁, Φ.symm_apply_apply (w (ins u₁))]; exact ⟨ins u₁, hins_box u₁ hu₁, rfl⟩
      let ret : Sphere3 → Euc2 := fun x => proj2 (invW (Φ.symm (ι₀ x)))
      have hret_sm : ContMDiffOn (𝓡 3) (𝓡 2) ∞ ret W :=
        hproj2_sm.contMDiff.comp_contMDiffOn
          (hinvW_sm.comp (Φ.symm.contMDiff.comp (contMDiffOn_univ.mp hι₀_sm)).contMDiffOn
            fun _ hx => hx)
      have hev : ∀ᶠ u in 𝓝 u₁, ret (ψS u) = u := by
        filter_upwards [isOpen_openSquare.mem_nhds hu₁] with u hu
        show proj2 (invW (Φ.symm (ι₀ (ψS u)))) = u
        rw [hψS_eq u hu, Φ.symm_apply_apply (w (ins u)), hinvW_left (ins u) (hins_box u hu)]
        exact vec2_eta u
      exact ⟨W, ret, hWo, hu₁W, hret_sm, hev⟩
    have hopen_eq := open_into_equatorS3_of_smooth_left_inv isOpen_openSquare hψS_sm hψS_maps hleft
    classical
    let σ : Euc2 → C₀ := fun u =>
      if hu : u ∈ openSquare then ⟨w (ins u), hsl_C₀ u hu⟩ else c
    have hσ_cont : ContinuousOn σ openSquare := by
      have hval_c : ContinuousOn (fun u => (σ u).1) openSquare :=
        ((smoothOpenEmb_continuousOn hw_emb).comp hins_sm.continuous.continuousOn hins_box).congr
          fun u hu => by simp only [σ, dif_pos hu]; rfl
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp hval_c).subtype_mk fun u => (σ u.1).2)
    have hσ_inj : Set.InjOn σ openSquare := fun u₁ hu₁ u₂ hu₂ heq => by
      simp only [σ, dif_pos hu₁, dif_pos hu₂, Subtype.mk.injEq] at heq
      have hveq := hw_emb.2.1 (hins_box u₁ hu₁) (hins_box u₂ hu₂) heq
      ext i; fin_cases i
      · exact congrArg (fun v : Euc3 => v 0) hveq
      · exact congrArg (fun v : Euc3 => v 1) hveq
    have hσ_open : ∀ V ⊆ openSquare, IsOpen V → IsOpen (σ '' V) := by
      intro V hVU hVo
      let eqToC₀ : equatorS3 ≃ₜ C₀ := eE₀.trans eC₀E₀.symm
      have himg_eq : σ '' V = eqToC₀ '' ((fun x : equatorS3 => x.1) ⁻¹' (ψS '' V)) := by
        ext z; constructor
        · rintro ⟨u, huV, rfl⟩
          have hu := hVU huV
          refine ⟨⟨ψS u, hψS_maps u hu⟩, ⟨u, huV, rfl⟩, ?_⟩
          ext1; show Φ.symm (ι₀ (ψS u)) = (σ u).1
          simp only [σ, dif_pos hu]; rw [hψS_eq u hu, Φ.symm_apply_apply (w (ins u))]
        · rintro ⟨⟨x, hx⟩, ⟨u, huV, rfl⟩, rfl⟩
          have hu := hVU huV
          refine ⟨u, huV, ?_⟩
          ext1; simp only [σ, dif_pos hu]
          show w (ins u) = Φ.symm (ι₀ (ψS u))
          rw [hψS_eq u hu, Φ.symm_apply_apply (w (ins u))]
      rw [himg_eq]
      exact eqToC₀.isOpenMap _ (hopen_eq V hVU hVo)
    have hσ_ends : ∀ u ∈ openSquare,
        gSrc F (σ u).1 = φ.symm (vec2 (u 0) t₀) ∧ gTgt F (σ u).1 = ψ.symm (vec2 (u 1) s₀) := by
      intro u hu
      obtain ⟨hlc, hs, hr⟩ := tubeCurve_isLeafCurve F hφ hψ htb (hins_box u hu)
      simp only [σ, dif_pos hu, hw_eq _ (hins_box u hu) ⟨_, hlc⟩ rfl]
      refine ⟨hs, ?_⟩
      change tubeCurve φ ψ H h (ins u) 1 = ψ.symm (vec2 (u 1) s₀)
      simpa [ins, hht₀] using hr
    exact ⟨φ, ψ, t₀, s₀, σ, hφ, hψ, h0sq.2, h1sq.2,
      ⟨u₀, hu₀, by simp only [σ, dif_pos hu₀]; exact Subtype.ext hwu₀⟩,
      hσ_cont, hσ_inj, hσ_open, hσ_ends⟩
  -- Pick basepoint `c₀ ∈ C₀` and leaf `L` through `x₀ := gSrc F c₀.1`
  have hnp2 : Sphere2 := ⟨mkEuc3 1 0 0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
  let c₀ : C₀ := hC₀_sph.symm hnp2
  let x₀ : M := gSrc F c₀.1
  let _ : TopologicalSpace {x : M // InSameLeaf F x₀ x} := leafTop F x₀
  let L := {x : M // InSameLeaf F x₀ x}
  obtain ⟨hL_conn, hL_T2, hL_plaque, hL_loc⟩ := leaf_properties F x₀
  -- Every `c ∈ C₀` has `gSrc F c.1` and `gTgt F c.1` in `L` (clopen in connected `C₀`)
  have hrank3 : 1 < Module.rank ℝ Euc3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hs2 : ConnectedSpace Sphere2 :=
    Subtype.connectedSpace (isConnected_sphere hrank3 (0 : Euc3) (by norm_num))
  have hC₀_conn : ConnectedSpace C₀ := hC₀_sph.symm.surjective.connectedSpace hC₀_sph.symm.continuous
  have hleaf_open : ∀ y : M, IsOpen {c : C₀ | InSameLeaf F y (gSrc F c.1)} := by
    intro y
    rw [isOpen_iff_mem_nhds]
    intro c (hc : InSameLeaf F y (gSrc F c.1))
    obtain ⟨φ, _, t₀, _, σ, hφ, _, ht₀, _, ⟨u₀, hu₀, hσu₀⟩, _, _, hσ_open, hσ_ends⟩ := hslice_C₀ c
    have hopen : IsOpen (σ '' openSquare) := hσ_open openSquare Set.Subset.rfl isOpen_openSquare
    filter_upwards [hopen.mem_nhds ⟨u₀, hu₀, hσu₀⟩] with c' hc'
    rcases hc' with ⟨u, hu, rfl⟩
    have hc_eq : gSrc F c.1 = φ.symm (vec2 (u₀ 0) t₀) := hσu₀ ▸ (hσ_ends u₀ hu₀).1
    rw [(hσ_ends u hu).1]
    exact inSameLeaf_trans F hc (hc_eq ▸ plaque_inSameLeaf F hφ hu₀.1 hu.1 ht₀)
  have hC₀_in_L : ∀ c : C₀, InSameLeaf F x₀ (gSrc F c.1) ∧ InSameLeaf F x₀ (gTgt F c.1) := by
    have hcl : IsClopen {c : C₀ | InSameLeaf F x₀ (gSrc F c.1)} := by
      refine ⟨?_, hleaf_open x₀⟩
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro c (hc : ¬ InSameLeaf F x₀ (gSrc F c.1))
      filter_upwards [(hleaf_open (gSrc F c.1)).mem_nhds (inSameLeaf_refl F _)] with c' hc' h0'
      exact hc (inSameLeaf_trans F h0' (inSameLeaf_symm F hc'))
    have huniv : {c : C₀ | InSameLeaf F x₀ (gSrc F c.1)} = Set.univ :=
      hcl.eq_univ ⟨c₀, inSameLeaf_refl F x₀⟩
    intro c
    have hs : InSameLeaf F x₀ (gSrc F c.1) := by
      have hm : c ∈ {c : C₀ | InSameLeaf F x₀ (gSrc F c.1)} := by rw [huniv]; trivial
      exact hm
    have hst : InSameLeaf F (gSrc F c.1) (gTgt F c.1) := by
      obtain ⟨α, hα⟩ := Quot.exists_rep c.1; rw [← hα]; exact ⟨α, rfl, rfl⟩
    exact ⟨hs, inSameLeaf_trans F hs hst⟩
  -- Build local homeomorphism `proj : C₀ → L × L`
  let proj : C₀ → L × L := fun c =>
    (⟨gSrc F c.1, (hC₀_in_L c).1⟩, ⟨gTgt F c.1, (hC₀_in_L c).2⟩)
  have hproj_loc : IsLocalHomeomorph proj := by
    refine IsLocalHomeomorph.mk proj fun c => ?_
    obtain ⟨φ, ψ, t₀, s₀, σ, hφ, hψ, ht₀, hs₀, ⟨u₀, hu₀, hσu₀⟩, hσ_c, hσ_inj, hσ_open, hσ_ends⟩ :=
      hslice_C₀ c
    have hpl1 : ∀ a ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (φ.symm (vec2 a t₀)) := fun a ha => by
      have hu : vec2 a (u₀ 1) ∈ openSquare := ⟨ha, hu₀.2⟩
      have := (hC₀_in_L (σ (vec2 a (u₀ 1)))).1
      rwa [(hσ_ends _ hu).1] at this
    have hpl2 : ∀ b ∈ Set.Ioo (-1 : ℝ) 1, InSameLeaf F x₀ (ψ.symm (vec2 b s₀)) := fun b hb => by
      have hu : vec2 (u₀ 0) b ∈ openSquare := ⟨hu₀.1, hb⟩
      have := (hC₀_in_L (σ (vec2 (u₀ 0) b))).2
      rwa [(hσ_ends _ hu).2] at this
    obtain ⟨e₁, he₁_s, he₁_t, he₁_f, he₁_inv⟩ := hL_plaque φ hφ t₀ ht₀ ⟨0, by norm_num, hpl1 0 (by norm_num)⟩ hpl1
    obtain ⟨e₂, he₂_s, he₂_t, he₂_f, he₂_inv⟩ := hL_plaque ψ hψ s₀ hs₀ ⟨0, by norm_num, hpl2 0 (by norm_num)⟩ hpl2
    -- Build `eσ : OpenPartialHomeomorph C₀ (L × L)` on `σ '' openSquare` -> `e₁.source ×ˢ e₂.source`
    let invP : L × L → C₀ := fun p => σ (vec2 (e₁ p.1) (e₂ p.2))
    have hinvP_in : ∀ p ∈ e₁.source ×ˢ e₂.source, vec2 (e₁ p.1) (e₂ p.2) ∈ openSquare :=
      fun p hp => ⟨he₁_t ▸ e₁.map_source hp.1, he₂_t ▸ e₂.map_source hp.2⟩
    have hproj_σ : ∀ u ∈ openSquare, proj (σ u) =
        (e₁.symm (u 0), e₂.symm (u 1)) := fun u hu => by
      rw [he₁_inv (u 0) hu.1, he₂_inv (u 1) hu.2]
      exact Prod.ext (Subtype.ext (hσ_ends u hu).1) (Subtype.ext (hσ_ends u hu).2)
    let loc : OpenPartialHomeomorph C₀ (L × L) :=
      { toFun := proj
        invFun := invP
        source := σ '' openSquare
        target := e₁.source ×ˢ e₂.source
        map_source' := by
          rintro _ ⟨u, hu, rfl⟩; rw [hproj_σ u hu]
          exact ⟨e₁.map_target (he₁_t.symm ▸ hu.1), e₂.map_target (he₂_t.symm ▸ hu.2)⟩
        map_target' := fun p hp => ⟨vec2 (e₁ p.1) (e₂ p.2), hinvP_in p hp, rfl⟩
        left_inv' := by
          rintro _ ⟨u, hu, rfl⟩
          dsimp only [invP]; rw [hproj_σ u hu,
            e₁.right_inv (he₁_t.symm ▸ hu.1), e₂.right_inv (he₂_t.symm ▸ hu.2), vec2_eta]
        right_inv' := fun p hp => by
          dsimp only [invP]; rw [hproj_σ _ (hinvP_in p hp)]
          exact Prod.ext (e₁.left_inv hp.1) (e₂.left_inv hp.2)
        open_source := hσ_open openSquare Set.Subset.rfl isOpen_openSquare
        open_target := e₁.open_source.prod e₂.open_source
        continuousOn_toFun := by
          rw [continuousOn_open_iff (hσ_open openSquare Set.Subset.rfl isOpen_openSquare)]
          intro W hW
          let fW : Euc2 → L × L := fun u => (e₁.symm (u 0), e₂.symm (u 1))
          have hfW_c : ContinuousOn fW openSquare :=
            (e₁.continuousOn_invFun.comp (contDiff_euc_apply 0).continuous.continuousOn
              fun u hu => he₁_t.symm ▸ hu.1).prodMk
            (e₂.continuousOn_invFun.comp (contDiff_euc_apply 1).continuous.continuousOn
              fun u hu => he₂_t.symm ▸ hu.2)
          have hV_o : IsOpen (openSquare ∩ fW ⁻¹' W) :=
            hfW_c.isOpen_inter_preimage isOpen_openSquare hW
          have heq : σ '' openSquare ∩ proj ⁻¹' W = σ '' (openSquare ∩ fW ⁻¹' W) := by
            ext z; constructor
            · rintro ⟨⟨u, hu, rfl⟩, hzW⟩
              have hzW' : proj (σ u) ∈ W := hzW
              rw [hproj_σ u hu] at hzW'
              exact ⟨u, ⟨hu, hzW'⟩, rfl⟩
            · rintro ⟨u, ⟨hu, huW⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, by change proj (σ u) ∈ W; rwa [hproj_σ u hu]⟩
          rw [heq]; exact hσ_open _ Set.inter_subset_left hV_o
        continuousOn_invFun :=
          hσ_c.comp (continuous_vec2.comp_continuousOn
            ((e₁.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
             (e₂.continuousOn.comp continuousOn_snd fun p hp => hp.2))) hinvP_in }
    exact ⟨loc, ⟨u₀, hu₀, hσu₀⟩, fun _ _ => rfl⟩
  exact no_localHomeomorph_sphere2_to_prod_oneManifold hC₀_sph hL_loc hproj_loc

end Mo412578

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412578.main) := by
  rintro ⟨M, τM, hT2, _, csM, _, F, τG, csG, _, hwk, h1 | h2 | h3⟩
  · exact Mo412578.case1_northPole F hwk h1
  · exact Mo412578.case2_equator F hwk h2
  · exact Mo412578.case3_r3TwoOrigins F hwk h3
