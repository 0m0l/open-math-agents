import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R2
import Mathlib

-- Step Hilbert5.hilbert_fifth_problem.R1.H1.R2.H2
-- Credit: @fufuminiuno-create

/-!
Small compact connected abelian subgroups in a chart.

The new argument after the two credited excerpts proves the following steps.
* Character separation plus Stone-Weierstrass on two copies of a compact
  group realizes algebraic characters of its dual. Divisibility of the reals
  then supplies a nonconstant real one-parameter subgroup.
* For generators whose powers all stay small, smooth a word length cutoff
  by Haar integration. The uniform first difference estimate implies that
  doubling word length enlarges the reachable set only slightly.
* Average a rank-one operator on the regular representation of a compact
  group. A nonzero eigenspace gives a continuous function detecting escape
  under squaring. Apply this to a compact limit of word balls. A second
  first-exit construction contradicts maximality on a smaller limit group.
* This proves subgroup trapping. Nesting trapped subgroups gives continuous
  injections of arbitrarily high dimensional cubes into one chart if the
  claimed neighborhood does not exist.

Mathematical references for trapping and the dimension argument:
I. Goldbring, Hilbert's fifth problem for local groups, Ann. Math. 172
(2010), Lemmas 6.1, 9.2, 9.3 and 9.5, https://annals.math.princeton.edu/2010/172-2/p10.
T. Tao, 254A Notes 4, section 5, Propositions 28 and 29 (2011).
The proofs below use ordinary topological groups and ultrafilters.

Source: https://github.com/lefttosolve2/open-math-agents/blob/884ac09521907d6a1639291234f969d334f81f3b/proofs/mo-382825.lean#L56-L9009
Character separation from siddsg7, adapted from the Pontryagin contributors.
Retained the dependency chain through eval_injective_aux with its attribution. Expository comments were abridged to fit the file size limit.
Source: https://github.com/lefttosolve2/open-math-agents/blob/8f1027bc76ee322e0c19a796bed26942371f18dc/proofs/Hilbert5.hilbert_fifth_problem.R1.H2.R1.H3.lean#L4-L3167 (via LTS Wiki)
Dimension obstruction from wispiANt including the credited work of harfe.
The projection calculation in dim_bound also adapts lines 3183-3215.
The excerpts share the Mathlib import and have separate section scopes.
-/
section
/-!
Character separation is adapted from The pontryagin contributors, shosonoda/pontryagin,
commit 4f72437124104369dc18ac380061bc2006f8e392, under the Apache License 2.0.
Modifications adapt the code to the pinned checker and combine the modules.
See LICENSE in this repository.
-/

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function Multiplicative

namespace PontryaginDual

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

section LocallyCompact

variable [LocallyCompactSpace A]

def eval : A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun := fun χ ↦ χ a
      map_one' := rfl
      map_mul' := fun χ ψ ↦ rfl
      continuous_toFun := by
        change Continuous (fun χ : A →ₜ* Circle ↦ χ a)
        exact continuous_eval_const a }
  map_one' := PontryaginDual.ext fun χ ↦ OneHomClass.map_one χ
  map_mul' a b := PontryaginDual.ext fun χ ↦ MulHomClass.map_mul χ a b
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    change Continuous (fun p : A × (A →ₜ* Circle) ↦ p.2 p.1)
    exact continuous_eval.comp continuous_swap

@[simp]
theorem eval_apply (a : A) (χ : PontryaginDual A) : eval a χ = χ a := rfl

def evalInvOfBijectiveOfIsOpenMap
    (hbij : Function.Bijective (eval : A → PontryaginDual (PontryaginDual A)))
    (hopen : IsOpenMap (eval : A → PontryaginDual (PontryaginDual A))) :
    PontryaginDual (PontryaginDual A) →ₜ* A := by
  let e : A ≃* PontryaginDual (PontryaginDual A) :=
    MulEquiv.ofBijective eval.toMonoidHom hbij
  exact
    { e.symm.toMonoidHom with
      continuous_toFun := (Equiv.continuous_symm_iff e.toEquiv).2 (by
        change IsOpenMap (eval : A → PontryaginDual (PontryaginDual A))
        exact hopen) }

end LocallyCompact

section Finite

variable [DiscreteTopology A]

private def ofAddChar (f : AddChar (Additive A) Circle) : PontryaginDual A where
  toFun a := f (.ofMul a)
  map_one' := f.map_zero_eq_one
  map_mul' a b := f.map_add_eq_mul (.ofMul a) (.ofMul b)
  continuous_toFun := continuous_of_discreteTopology

@[simp]
private lemma ofAddChar_apply (f : AddChar (Additive A) Circle) (a : A) :
    ofAddChar f a = f (.ofMul a) := rfl

private def equivAddChar : PontryaginDual A ≃ AddChar (Additive A) Circle where
  toFun f :=
    { toFun := fun a ↦ f a.toMul
      map_zero_eq_one' := OneHomClass.map_one f
      map_add_eq_mul' := fun a b ↦ MulHomClass.map_mul f a.toMul b.toMul }
  invFun := ofAddChar
  left_inv _ := PontryaginDual.ext fun _ ↦ rfl
  right_inv _ := AddChar.ext _ _ fun _ ↦ rfl

private lemma card_dual [Fintype A] :
    Fintype.card (PontryaginDual A) = Fintype.card A := by
  letI : Fintype (Additive A) := Fintype.ofEquiv A Additive.ofMul
  letI : Fintype (AddChar (Additive A) Circle) :=
    Fintype.ofEquiv (AddChar (Additive A) ℂ) AddChar.circleEquivComplex.symm.toEquiv
  calc
    Fintype.card (PontryaginDual A) = Fintype.card (AddChar (Additive A) Circle) :=
      Fintype.card_congr equivAddChar
    _ = Fintype.card (AddChar (Additive A) ℂ) :=
      Fintype.card_congr AddChar.circleEquivComplex.toEquiv
    _ = Fintype.card (Additive A) := AddChar.card_eq
    _ = Fintype.card A := Fintype.card_congr Additive.toMul

private theorem eval_injective [Finite A] :
    Function.Injective (eval : A → PontryaginDual (PontryaginDual A)) := by
  intro a b hab
  have hadd : Additive.ofMul a = Additive.ofMul b := by
    apply AddChar.doubleDualEmb_injective
    apply AddChar.ext _ _
    intro ψ
    let θ : AddChar (Additive A) Circle := AddChar.circleEquivComplex.symm ψ
    have hcircle : θ (.ofMul a) = θ (.ofMul b) := by
      have h := DFunLike.congr_fun hab (ofAddChar θ)
      simpa using h
    rw [← AddChar.circleEquivComplex.apply_symm_apply ψ]
    exact congrArg ((↑) : Circle → ℂ) hcircle
  exact Additive.ofMul.injective hadd

private theorem eval_bijective [Finite A] :
    Function.Bijective (eval : A → PontryaginDual (PontryaginDual A)) := by
  letI := Fintype.ofFinite A
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨eval_injective, ?_⟩
  rw [card_dual, card_dual]

def dualityEquiv [Finite A] : A ≃ₜ* PontryaginDual (PontryaginDual A) :=
  (MulEquiv.ofBijective eval.toMonoidHom eval_bijective).toContinuousMulEquiv (by simp)

@[simp]
theorem dualityEquiv_apply [Finite A] (a : A) (χ : PontryaginDual A) :
    dualityEquiv a χ = χ a := rfl

end Finite

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Slices

variable {E : Type*} [Zero E] {F : X → Y → E}

theorem _root_.HasCompactSupport.uncurry_left [R1Space Y] (x : X)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport (F x) :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem _root_.HasCompactSupport.uncurry_right [R1Space X] (y : Y)
    (hFsupp : HasCompactSupport (uncurry F)) : HasCompactSupport fun x ↦ F x y :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    by_contra h
    have : (x, y) ∈ Function.support (uncurry F) := h
    exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem _root_.HasCompactSupport.exists_support_subset_prod
    (hFsupp : HasCompactSupport (uncurry F)) :
    ∃ K₁ K₂, IsCompact K₁ ∧ IsCompact K₂ ∧ Function.support (uncurry F) ⊆ K₁ ×ˢ K₂ :=
  ⟨_, _, hFsupp.isCompact.image continuous_fst, hFsupp.isCompact.image continuous_snd,
    (subset_tsupport _).trans Set.subset_prod⟩

end Slices

section Integrals

variable {E : Type*} [NormedAddCommGroup E] {F : X → Y → E}
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y}

theorem _root_.Continuous.integrable_uncurry_left [OpensMeasurableSpace Y] [R1Space Y]
    [IsFiniteMeasureOnCompacts ν] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (x : X) :
    Integrable (F x) ν :=
  (hF.uncurry_left x).integrable_of_hasCompactSupport (hFsupp.uncurry_left x)

theorem _root_.Continuous.integrable_uncurry_right [OpensMeasurableSpace X] [R1Space X]
    [IsFiniteMeasureOnCompacts μ] (hF : Continuous (uncurry F))
    (hFsupp : HasCompactSupport (uncurry F)) (y : Y) :
    Integrable (fun x ↦ F x y) μ :=
  (hF.uncurry_right y).integrable_of_hasCompactSupport (hFsupp.uncurry_right y)

variable [NormedSpace ℝ E]

theorem continuous_integral_right [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (hFsupp.isCompact.image continuous_snd)
    hF.continuousOn fun p y _ hy ↦ ?_
  by_contra h
  have : (p, y) ∈ Function.support (uncurry F) := h
  exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem continuous_integral_left [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun y x ↦ F x y)
    (hFsupp.isCompact.image continuous_fst) (hF.comp continuous_swap).continuousOn
    fun q x _ hx ↦ ?_
  by_contra h
  have : (x, q) ∈ Function.support (uncurry F) := h
  exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))

theorem hasCompactSupport_integral_right [R1Space X]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun x ↦ ∫ y, F x y ∂ν :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_fst) fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hx (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

theorem hasCompactSupport_integral_left [R1Space Y]
    (hFsupp : HasCompactSupport (uncurry F)) :
    HasCompactSupport fun y ↦ ∫ x, F x y ∂μ :=
  HasCompactSupport.intro (hFsupp.isCompact.image continuous_snd) fun y hy ↦ by
    have h : ∀ x, F x y = 0 := fun x ↦ by
      by_contra h
      have : (x, y) ∈ Function.support (uncurry F) := h
      exact hy (Set.mem_image_of_mem _ (subset_tsupport _ this))
    simp [h]

theorem integrable_integral_right [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space X] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun x ↦ ∫ y, F x y ∂ν) μ :=
  (continuous_integral_right hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_right hFsupp)

theorem integrable_integral_left [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [R1Space Y] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) (hFsupp : HasCompactSupport (uncurry F)) :
    Integrable (fun y ↦ ∫ x, F x y ∂μ) ν :=
  (continuous_integral_left hF hFsupp).integrable_of_hasCompactSupport
    (hasCompactSupport_integral_left hFsupp)

omit [TopologicalSpace X] [TopologicalSpace Y] in

theorem norm_integral_integral_le_of_support_subset {K₁ : Set X} {K₂ : Set Y}
    (h₁ : μ K₁ ≠ ∞) (h₂ : ν K₂ ≠ ∞)
    (hsupp : Function.support (uncurry F) ⊆ K₁ ×ˢ K₂) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C) :
    ‖∫ x, ∫ y, F x y ∂ν ∂μ‖ ≤ C * μ.real K₁ * ν.real K₂ := by
  have h₀ : ∀ x y, x ∉ K₁ ∨ y ∉ K₂ → F x y = 0 := by
    intro x y hxy
    by_contra h
    have hs : (x, y) ∈ Function.support (uncurry F) := h
    rcases hxy with hx | hy
    · exact hx (hsupp hs).1
    · exact hy (hsupp hs).2
  have hinner : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K₂ := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ h₀ x y (Or.inr hy)]
    exact norm_setIntegral_le_of_norm_le_const h₂.lt_top fun y _ ↦ hC x y
  have houter : ∀ x ∉ K₁, (∫ y, F x y ∂ν) = 0 := fun x hx ↦ by
    have h : ∀ y, F x y = 0 := fun y ↦ h₀ x y (Or.inl hx)
    simp [h]
  calc ‖∫ x, ∫ y, F x y ∂ν ∂μ‖
      = ‖∫ x in K₁, ∫ y, F x y ∂ν ∂μ‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero houter]
    _ ≤ C * ν.real K₂ * μ.real K₁ :=
        norm_setIntegral_le_of_norm_le_const h₁.lt_top fun x _ ↦ hinner x
    _ = C * μ.real K₁ * ν.real K₂ := by ring

end Integrals

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

section MtranslateCore

variable {G : Type*} [CommGroup G] {E : Type*}

def mtranslate (a : G) (f : G → E) : G → E := fun x ↦ f (a⁻¹ * x)

@[simp]
theorem mtranslate_apply (a : G) (f : G → E) (x : G) : mtranslate a f x = f (a⁻¹ * x) := rfl

@[simp]
theorem mtranslate_one (f : G → E) : mtranslate (1 : G) f = f := by
  funext x
  simp [mtranslate]

theorem mtranslate_mtranslate (a b : G) (f : G → E) :
    mtranslate a (mtranslate b f) = mtranslate (a * b) f := by
  funext x
  simp [mtranslate, mul_assoc]

theorem support_mtranslate [Zero E] (a : G) (f : G → E) :
    support (mtranslate a f) = a • support f := by
  ext x
  simp only [mem_support, mtranslate_apply, mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

end MtranslateCore

section MtranslateTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*}

theorem _root_.Continuous.mtranslate [TopologicalSpace E] {f : G → E} (hf : Continuous f) (a : G) :
    Continuous (mtranslate a f) :=
  hf.comp (continuous_const_mul a⁻¹)

theorem tsupport_mtranslate [Zero E] (a : G) (f : G → E) :
    tsupport (mtranslate a f) = a • tsupport f :=
  (congrArg closure (support_mtranslate a f)).trans (closure_smul a (support f))

theorem _root_.HasCompactSupport.mtranslate [Zero E] {f : G → E} (hf : HasCompactSupport f)
    (a : G) :
    HasCompactSupport (mtranslate a f) := by
  have h := IsCompact.smul a hf
  rwa [← tsupport_mtranslate] at h

end MtranslateTopology

section Bump

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem exists_normalized_bump (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      tsupport h ⊆ U ∧ ∫ x, h x ∂μ = 1 := by

  obtain ⟨V, hVU, hVopen, hV1⟩ := mem_nhds_iff.mp hU
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hV1)

  obtain ⟨u, hu1, hu0, hucomp, hu01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have husupp : tsupport u ⊆ U := by
    have h1 : support u ⊆ interior L := fun x hx ↦ by
      by_contra hxL
      exact hx (hu0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVU)
  have hu_int : Integrable (⇑u) μ := u.continuous.integrable_of_hasCompactSupport hucomp
  have hu_one : (u : G → ℝ) 1 = 1 := hu1 rfl
  have hpos : 0 < ∫ x, u x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1) u.continuous hu_int
      (fun x ↦ (hu01 x).1) (by rw [hu_one]; exact one_ne_zero)
  refine ⟨fun x ↦ (∫ y, u y ∂μ)⁻¹ * u x, continuous_const.mul u.continuous, hucomp.mul_left,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hu01 x).1, ?_, ?_⟩
  · refine (closure_mono fun x hx ↦ ?_).trans husupp
    simp only [mem_support] at hx ⊢
    exact fun h0 ↦ hx (by rw [h0, mul_zero])
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

end Bump

section MtranslateIntegral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E]

theorem eLpNorm_mtranslate {p : ℝ≥0∞} {f : G → E} (hf : AEStronglyMeasurable f μ) (a : G) :
    eLpNorm (mtranslate a f) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_mul_left μ a⁻¹)

theorem MemLp.mtranslate {p : ℝ≥0∞} {f : G → E} (hf : MemLp f p μ) (a : G) :
    MemLp (mtranslate a f) p μ :=
  hf.comp_measurePreserving (measurePreserving_mul_left μ a⁻¹)

theorem integral_mtranslate [NormedSpace ℝ E] (a : G) (f : G → E) :
    ∫ x, mtranslate a f x ∂μ = ∫ x, f x ∂μ :=
  integral_mul_left_eq_self f a⁻¹

end MtranslateIntegral

section TranslateLp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

def translateLp (a : G) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ where
  toLinearMap :=
    { toFun := Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹)
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have h3 := (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c f)
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • f)
            (measurePreserving_mul_left μ a⁻¹),
          Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹), h3,
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x)
            (measurePreserving_mul_left μ a⁻¹) f)] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply]
        rw [hx1, hx3, hx4]
        simp only [Function.comp_apply, Pi.smul_apply, hx2] }
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

theorem translateLp_apply (a : G) (f : Lp ℂ p μ) :
    translateLp μ p a f =
      Lp.compMeasurePreserving (fun x ↦ a⁻¹ * x) (measurePreserving_mul_left μ a⁻¹) f :=
  rfl

theorem coeFn_translateLp (a : G) (f : Lp ℂ p μ) :
    ⇑(translateLp μ p a f) =ᵐ[μ] mtranslate a ⇑f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a⁻¹)

@[simp]
theorem translateLp_one (f : Lp ℂ p μ) : translateLp μ p 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp μ p 1 f] with x hx
  simpa using hx

theorem translateLp_mul (a b : G) (f : Lp ℂ p μ) :
    translateLp μ p (a * b) f = translateLp μ p a (translateLp μ p b f) := by
  refine Lp.ext ?_
  have h3 : (⇑(translateLp μ p b f) ∘ fun x : G ↦ a⁻¹ * x)
      =ᵐ[μ] (mtranslate b ⇑f ∘ fun x : G ↦ a⁻¹ * x) :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp μ p b f)
  filter_upwards [coeFn_translateLp μ p (a * b) f,
    coeFn_translateLp μ p a (translateLp μ p b f), h3] with x hx1 hx2 hx3
  have hx3' : (translateLp μ p b f : G → ℂ) (a⁻¹ * x) = mtranslate b (⇑f) (a⁻¹ * x) := hx3
  rw [hx1, hx2]
  simp only [mtranslate_apply]
  rw [hx3']
  simp [mul_assoc]

@[simp]
theorem norm_translateLp (a : G) (f : Lp ℂ p μ) : ‖translateLp μ p a f‖ = ‖f‖ :=
  (translateLp μ p a).norm_map f

variable [LocallyCompactSpace G] [μ.Regular]

theorem continuous_translateLp (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Continuous fun a : G ↦ translateLp μ p a f := by
  have hgc : Continuous fun a : G ↦ (⟨fun x : G ↦ a⁻¹ * x, by fun_prop⟩ : C(G, G)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_fst.inv.mul continuous_snd
  simp only [translateLp_apply]
  exact Continuous.compMeasurePreservingLp (continuous_const : Continuous fun _ : G ↦ f) hgc
    (fun a ↦ measurePreserving_mul_left μ a⁻¹) hp

end TranslateLp

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function MeasureTheory Set Topology Filter
open scoped ENNReal Pointwise ComplexConjugate

namespace MeasureTheory

section MstarDef

variable {G : Type*} [CommGroup G]

def mstar (f : G → ℂ) : G → ℂ := fun x => conj (f x⁻¹)

@[simp]
theorem mstar_apply (f : G → ℂ) (x : G) : mstar f x = conj (f x⁻¹) := rfl

@[simp]
theorem mstar_mstar (f : G → ℂ) : mstar (mstar f) = f := by
  funext x
  simp

end MstarDef

section MstarTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → ℂ}

theorem _root_.Continuous.mstar (hf : Continuous f) : Continuous (mstar f) :=
  Complex.continuous_conj.comp (hf.comp continuous_inv)

theorem tsupport_mstar (f : G → ℂ) : tsupport (mstar f) = (tsupport f)⁻¹ := by
  have hsupp : support (mstar f) = (support f)⁻¹ := by
    ext x
    simp only [mem_support, mstar_apply, ne_eq, starRingEnd_apply, star_eq_zero, Set.mem_inv]
  unfold tsupport
  rw [hsupp, ← inv_closure]

theorem _root_.HasCompactSupport.mstar (hf : HasCompactSupport f) :
    HasCompactSupport (mstar f) := by
  have h := IsCompact.inv hf
  rwa [← tsupport_mstar] at h

end MstarTopology

section MconvDef

variable {G : Type*} [CommGroup G] [MeasurableSpace G]

def mconv (μ : Measure G) (f g : G → ℂ) : G → ℂ := fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ

theorem mconv_apply (μ : Measure G) (f g : G → ℂ) (x : G) :
    mconv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := rfl

end MconvDef

section Kernel

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {f g : G → ℂ}

theorem mconv_kernel_continuous (hf : Continuous f) (hg : Continuous g) :
    Continuous (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  (hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))

theorem mconv_kernel_support_subset :
    support (uncurry fun x y : G => f y * g (y⁻¹ * x)) ⊆
      (tsupport f * tsupport g) ×ˢ tsupport f := by
  rintro ⟨x, y⟩ hp
  have hp' : f y * g (y⁻¹ * x) ≠ 0 := hp
  have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hp'))
  have h2 : y⁻¹ * x ∈ tsupport g :=
    subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hp'))
  refine Set.mem_prod.mpr ⟨?_, h1⟩
  have h3 := Set.mul_mem_mul h1 h2
  rwa [mul_inv_cancel_left] at h3

private theorem mconv_kernel_hasCompactSupport (hf' : HasCompactSupport f)
    (hg' : HasCompactSupport g) :
    HasCompactSupport (uncurry fun x y : G => f y * g (y⁻¹ * x)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) mconv_kernel_support_subset

end Kernel

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem integral_mstar (f : G → ℂ) : ∫ x, mstar f x ∂μ = conj (∫ x, f x ∂μ) :=
  (integral_inv_eq_self (fun x => conj (f x)) μ).trans integral_conj

theorem measurePreserving_inv_mul (x : G) : MeasurePreserving (fun y => y⁻¹ * x) μ μ :=
  (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)

theorem eLpNorm_comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (fun x => f x⁻¹) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_inv μ)

theorem MemLp.comp_inv {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : G → E}
    (hf : MemLp f p μ) : MemLp (fun x => f x⁻¹) p μ :=
  hf.comp_measurePreserving (Measure.measurePreserving_inv μ)

theorem eLpNorm_mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (mstar f) p μ = eLpNorm f p μ :=
  (eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)).trans (eLpNorm_comp_inv μ hf)

theorem MemLp.mstar {p : ℝ≥0∞} {f : G → ℂ} (hf : MemLp f p μ) :
    MemLp (mstar f) p μ :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable (hf.comp_inv μ).1,
    by rw [eLpNorm_mstar μ hf.1]; exact hf.2⟩

theorem eLpNorm_shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : AEStronglyMeasurable g μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) p μ = eLpNorm g p μ :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_inv_mul μ x)

theorem MemLp.shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {g : G → E}
    (hg : MemLp g p μ) (x : G) : MemLp (fun y => g (y⁻¹ * x)) p μ :=
  hg.comp_measurePreserving (measurePreserving_inv_mul μ x)

theorem memLp_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    MemLp (fun y => g (y⁻¹ * x)) 2 μ :=
  hg.shift μ x

theorem eLpNorm_two_shift {g : G → ℂ} (hg : MemLp g 2 μ) (x : G) :
    eLpNorm (fun y => g (y⁻¹ * x)) 2 μ = eLpNorm g 2 μ :=
  eLpNorm_shift μ hg.1 x

theorem mconv_congr_ae {f f' g g' : G → ℂ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    mconv μ f g = mconv μ f' g' := by
  funext x
  refine integral_congr_ae ?_
  have h : (fun y => g (y⁻¹ * x)) =ᵐ[μ] fun y => g' (y⁻¹ * x) :=
    (measurePreserving_inv_mul μ x).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hf, h] with y hy1 hy2
  exact congrArg₂ (· * ·) hy1 hy2

private theorem integral_integral_mconv_kernel {f g : G → ℂ}
    (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ∫ y, f y * g (y⁻¹ * x) ∂μ ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  refine (integral_integral_swap_of_hasCompactSupport
    (mconv_kernel_continuous hf hg) (mconv_kernel_hasCompactSupport hf' hg')).trans ?_
  calc ∫ y, ∫ x, f y * g (y⁻¹ * x) ∂μ ∂μ
      = ∫ y, f y * ∫ x, g x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, f y * g (y⁻¹ * x) ∂μ = f y * ∫ x, g x ∂μ
        rw [integral_const_mul, integral_mul_left_eq_self g y⁻¹]
    _ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := integral_mul_const _ f

variable {f g h : G → ℂ}

theorem _root_.Continuous.mconv (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) : Continuous (mconv μ f g) :=
  continuous_integral_right (mconv_kernel_continuous hf hg)
    (mconv_kernel_hasCompactSupport hf' hg')

theorem _root_.HasCompactSupport.mconv (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    HasCompactSupport (mconv μ f g) :=
  hasCompactSupport_integral_right (mconv_kernel_hasCompactSupport hf' hg')

theorem tsupport_mconv_subset (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) :
    tsupport (mconv μ f g) ⊆ tsupport f * tsupport g := by
  refine closure_minimal (fun x hx => ?_) (hf'.isCompact.mul hg'.isCompact).isClosed
  by_contra hxmem
  have hzero : ∀ y, f y * g (y⁻¹ * x) = 0 := fun y => by
    by_contra hy
    refine hxmem ?_
    have h1 : y ∈ tsupport f := subset_tsupport f (mem_support.mpr (left_ne_zero_of_mul hy))
    have h2 : y⁻¹ * x ∈ tsupport g :=
      subset_tsupport g (mem_support.mpr (right_ne_zero_of_mul hy))
    have h3 := Set.mul_mem_mul h1 h2
    rwa [mul_inv_cancel_left] at h3
  exact hx (by simp [mconv_apply, hzero])

theorem integral_mconv_eq_mul (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, mconv μ f g x ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ :=
  integral_integral_mconv_kernel μ hf hf' hg hg'

theorem integral_norm_mconv_le (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    ∫ x, ‖mconv μ f g x‖ ∂μ ≤ (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := by
  have hFc : Continuous (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_continuous hf hg).norm
  have hFsupp : HasCompactSupport (uncurry fun x y : G => ‖f y * g (y⁻¹ * x)‖) :=
    (mconv_kernel_hasCompactSupport hf' hg').norm
  have h1 : Integrable (fun x => ‖mconv μ f g x‖) μ :=
    ((hf.mconv μ hf' hg hg').integrable_of_hasCompactSupport (hf'.mconv μ hg')).norm
  have h2 : Integrable (fun x => ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ) μ :=
    integrable_integral_right hFc hFsupp
  have h3 : ∀ x, ‖mconv μ f g x‖ ≤ ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ := fun x =>
    norm_integral_le_integral_norm _
  calc ∫ x, ‖mconv μ f g x‖ ∂μ
      ≤ ∫ x, ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ := integral_mono h1 h2 h3
    _ = ∫ y, ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hFc hFsupp
    _ = ∫ y, ‖f y‖ * ∫ x, ‖g x‖ ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ
        calc ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ
            = ∫ x, ‖f y‖ * ‖g (y⁻¹ * x)‖ ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              exact norm_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g (y⁻¹ * x)‖ ∂μ := integral_const_mul _ _
          _ = ‖f y‖ * ∫ x, ‖g x‖ ∂μ := by
              rw [integral_mul_left_eq_self (fun x => ‖g x‖) y⁻¹]
    _ = (∫ x, ‖f x‖ ∂μ) * ∫ x, ‖g x‖ ∂μ := integral_mul_const _ _

theorem mconv_comm (f g : G → ℂ) : mconv μ f g = mconv μ g f := by
  funext x
  refine Eq.trans (integral_div_left_eq_self (fun y => f y * g (y⁻¹ * x)) μ x).symm ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [div_eq_mul_inv, mul_comm]

theorem mconv_assoc (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (hh : Continuous h) (hh' : HasCompactSupport h) :
    mconv μ (mconv μ f g) h = mconv μ f (mconv μ g h) := by
  funext x
  have hKc : Continuous (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) :=
    ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hh.comp (continuous_fst.inv.mul continuous_const))
  have hKsupp : HasCompactSupport (uncurry fun z y : G => f y * g (y⁻¹ * z) * h (z⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) fun p hp => ?_
    have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact mconv_kernel_support_subset hp'
  calc mconv μ (mconv μ f g) h x
      = ∫ z, (∫ y, f y * g (y⁻¹ * z) ∂μ) * h (z⁻¹ * x) ∂μ := rfl
    _ = ∫ z, ∫ y, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hKc hKsupp
    _ = ∫ y, f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        calc ∫ z, f y * g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ
            = ∫ z, f y * (g (y⁻¹ * z) * h (z⁻¹ * x)) ∂μ := by simp_rw [mul_assoc]
          _ = f y * ∫ z, g (y⁻¹ * z) * h (z⁻¹ * x) ∂μ := integral_const_mul _ _
          _ = f y * ∫ z, g z * h (z⁻¹ * (y⁻¹ * x)) ∂μ := by
              refine congrArg (f y * ·) ?_
              refine Eq.trans
                (integral_mul_left_eq_self (fun z => g (y⁻¹ * z) * h (z⁻¹ * x)) y).symm ?_
              refine integral_congr_ae (Eventually.of_forall fun z => ?_)
              simp [mul_assoc]
    _ = mconv μ f (mconv μ g h) x := rfl

theorem mstar_mconv (f g : G → ℂ) : mstar (mconv μ f g) = mconv μ (mstar f) (mstar g) := by
  funext x
  calc mstar (mconv μ f g) x
      = conj (∫ y, f y * g (y⁻¹ * x⁻¹) ∂μ) := rfl
    _ = ∫ y, conj (f y * g (y⁻¹ * x⁻¹)) ∂μ := integral_conj.symm
    _ = ∫ y, conj (f y⁻¹ * g ((y⁻¹)⁻¹ * x⁻¹)) ∂μ :=
        (integral_inv_eq_self (fun y => conj (f y * g (y⁻¹ * x⁻¹))) μ).symm
    _ = ∫ y, mstar f y * mstar g (y⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_comm]

theorem mtranslate_mconv (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ (mtranslate a f) g := by
  funext x
  calc mtranslate a (mconv μ f g) x
      = ∫ y, f y * g (y⁻¹ * (a⁻¹ * x)) ∂μ := rfl
    _ = ∫ y, f (a⁻¹ * (a * y)) * g ((a * y)⁻¹ * x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = ∫ y, f (a⁻¹ * y) * g (y⁻¹ * x) ∂μ :=
        integral_mul_left_eq_self (fun y => f (a⁻¹ * y) * g (y⁻¹ * x)) a
    _ = mconv μ (mtranslate a f) g x := rfl

theorem mconv_mtranslate (a : G) (f g : G → ℂ) :
    mtranslate a (mconv μ f g) = mconv μ f (mtranslate a g) := by
  funext x
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f y * g (y⁻¹ * (a⁻¹ * x)) = f y * mtranslate a g (y⁻¹ * x)
  rw [mtranslate_apply, mul_left_comm y⁻¹ a⁻¹ x]

private theorem mconv_apply_eq_inner {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    mconv μ f g x = inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have hu := MemLp.coeFn_toLp hf.star
  have hv0 := MemLp.coeFn_toLp (hg.comp_inv μ)
  have hv1 := coeFn_translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
  have hv2 : mtranslate x ⇑(MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))
      =ᵐ[μ] mtranslate x fun y => g y⁻¹ :=
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp hv0
  filter_upwards [hu, hv1.trans hv2] with y hy1 hy2
  rw [RCLike.inner_apply, hy1, hy2]
  simp only [mtranslate_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_conj,
    mul_inv_rev, inv_inv]
  exact mul_comm _ _

theorem norm_mconv_le_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (x : G) :
    ‖mconv μ f g x‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [mconv_apply_eq_inner μ hf hg x]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [norm_translateLp, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_star, eLpNorm_comp_inv μ hg.1]

theorem continuous_mconv_of_memLp_two {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Continuous (mconv μ f g) := by
  have key : mconv μ f g = fun x => inner ℂ (MemLp.toLp (star f) hf.star)
      (translateLp μ 2 x (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ))) :=
    funext fun x => mconv_apply_eq_inner μ hf hg x
  rw [key]
  exact continuous_const.inner
    (continuous_translateLp μ 2 ENNReal.ofNat_ne_top
      (MemLp.toLp (fun y => g y⁻¹) (hg.comp_inv μ)))

theorem mconv_mstar_self_one (f : G → ℂ) :
    mconv μ f (mstar f) 1 = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt : ∀ y : G, f y * mstar f (y⁻¹ * 1) = ((‖f y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [mstar_apply, mul_one, inv_inv, RCLike.mul_conj]
    norm_cast
  calc mconv μ f (mstar f) 1
      = ∫ y, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact hpt y
    _ = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal

end Haar

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function MeasureTheory Set Topology Filter
open scoped ENNReal Pointwise ComplexConjugate ComplexOrder Uniformity

section Algebra

variable {G : Type*} [CommGroup G]

def IsPositiveType (f : G → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j)

theorem IsPositiveType.apply_one_nonneg {f : G → ℂ} (hf : IsPositiveType f) : 0 ≤ f 1 := by
  simpa using hf 1 (fun _ => 1) fun _ => 1

private theorem IsPositiveType.sum_two {f : G → ℂ} (hf : IsPositiveType f) (x : G)
    (c₁ c₂ : ℂ) :
    0 ≤ conj c₁ * c₁ * f 1 + conj c₁ * c₂ * f x + conj c₂ * c₁ * f x⁻¹ +
      conj c₂ * c₂ * f 1 := by
  have h := hf 2 ![1, x] ![c₁, c₂]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, one_mul, mul_one, inv_mul_cancel] at h
  calc (0 : ℂ) ≤ _ := h
    _ = conj c₁ * c₁ * f 1 + conj c₁ * c₂ * f x + conj c₂ * c₁ * f x⁻¹ +
        conj c₂ * c₂ * f 1 := by ring

theorem IsPositiveType.apply_inv {f : G → ℂ} (hf : IsPositiveType f) (x : G) :
    f x⁻¹ = conj (f x) := by
  have him1 : (f 1).im = 0 := ((Complex.nonneg_iff.mp hf.apply_one_nonneg).2).symm
  have h1 := hf.sum_two x 1 1
  have h2 := hf.sum_two x 1 Complex.I
  simp only [map_one, one_mul, mul_one, Complex.conj_I] at h1 h2

  have e1 : (f x).im + (f x⁻¹).im = 0 := by
    have := (Complex.nonneg_iff.mp h1).2
    simp only [Complex.add_im, him1] at this
    linarith

  have e2 : (f x).re - (f x⁻¹).re = 0 := by
    have := (Complex.nonneg_iff.mp h2).2
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, him1] at this
    linarith
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

theorem IsPositiveType.norm_apply_le {f : G → ℂ} (hf : IsPositiveType f) (x : G) :
    ‖f x‖ ≤ (f 1).re := by
  have h1 : 0 ≤ (f 1).re := (Complex.nonneg_iff.mp hf.apply_one_nonneg).1
  rcases eq_or_ne (f x) 0 with h | h
  · simpa [h] using h1

  set N : ℂ := ((‖f x‖ : ℝ) : ℂ) with hN
  have key := hf.sum_two x N (-conj (f x))
  have cm : conj (f x) * f x = N * N := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast [hN]
    ring
  have e : conj N * N * f 1 + conj N * (-conj (f x)) * f x + conj (-conj (f x)) * N * f x⁻¹ +
      conj (-conj (f x)) * (-conj (f x)) * f 1 = 2 * (N * N) * f 1 - 2 * (N * (N * N)) := by
    rw [hf.apply_inv x]
    simp only [map_neg, Complex.conj_conj, hN, Complex.conj_ofReal]
    linear_combination (f 1 - 2 * ((‖f x‖ : ℝ) : ℂ)) * cm
  rw [e] at key
  have key2 : 0 ≤ ((2 * ‖f x‖ * ‖f x‖ : ℝ) : ℂ) * f 1 - ((2 * ‖f x‖ * ‖f x‖ * ‖f x‖ : ℝ) : ℂ) := by
    convert key using 2 <;> · push_cast [hN]; ring
  have hre := (Complex.nonneg_iff.mp key2).1
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr h
  have h2 : 0 < 2 * ‖f x‖ * ‖f x‖ := by positivity
  refine le_of_mul_le_mul_left ?_ h2
  linarith

theorem isPositiveType_zero : IsPositiveType (0 : G → ℂ) := by
  intro n x c
  simp

theorem IsPositiveType.add {f g : G → ℂ} (hf : IsPositiveType f) (hg : IsPositiveType g) :
    IsPositiveType (f + g) := by
  intro n x c
  have key : ∑ i, ∑ j, conj (c i) * c j * (f + g) ((x i)⁻¹ * x j) =
      (∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j)) +
        ∑ i, ∑ j, conj (c i) * c j * g ((x i)⁻¹ * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [key]
  exact add_nonneg (hf n x c) (hg n x c)

theorem IsPositiveType.smul_of_nonneg {f : G → ℂ} (hf : IsPositiveType f) {r : ℝ}
    (hr : 0 ≤ r) : IsPositiveType (r • f) := by
  intro n x c
  have key : ∑ i, ∑ j, conj (c i) * c j * (r • f) ((x i)⁻¹ * x j) =
      (r : ℂ) * ∑ i, ∑ j, conj (c i) * c j * f ((x i)⁻¹ * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Complex.real_smul]
    ring
  rw [key]
  exact mul_nonneg (by exact_mod_cast hr) (hf n x c)

end Algebra

section Characters

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private theorem sum_sum_char_eq (χ : PontryaginDual G) {n : ℕ} (x : Fin n → G)
    (c : Fin n → ℂ) :
    ∑ i, ∑ j, conj (c i) * c j * ((χ ((x i)⁻¹ * x j) : ℂ)) =
      conj (∑ i, c i * χ (x i)) * ∑ i, c i * χ (x i) := by
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hval : ((χ ((x i)⁻¹ * x j) : ℂ)) = conj ((χ (x i) : ℂ)) * (χ (x j) : ℂ) := by
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [hval, map_mul]
  ring

theorem isPositiveType_char (χ : PontryaginDual G) :
    IsPositiveType (fun x => (χ x : ℂ)) := by
  intro n x c
  rw [sum_sum_char_eq χ x c]
  simpa only [starRingEnd_apply] using star_mul_self_nonneg (∑ i, c i * (χ (x i) : ℂ))

theorem isPositiveType_integral_char {mΓ : MeasurableSpace (PontryaginDual G)}
    [OpensMeasurableSpace (PontryaginDual G)] (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] :
    IsPositiveType (fun x => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) := by
  intro n x c
  have hcont : ∀ z : G, Continuous fun χ : PontryaginDual G => (χ z : ℂ) := fun z => by
    refine continuous_subtype_val.comp ?_
    change Continuous fun χ : G →ₜ* Circle => χ z
    exact continuous_eval_const z
  have hint : ∀ z : G, Integrable (fun χ : PontryaginDual G => (χ z : ℂ)) σ := fun z => by
    refine (integrable_const (1 : ℝ)).mono' (hcont z).aestronglyMeasurable ?_
    exact Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ z))
  calc ∑ i, ∑ j, conj (c i) * c j * ∫ χ : PontryaginDual G, (χ ((x i)⁻¹ * x j) : ℂ) ∂σ
      = ∫ χ : PontryaginDual G, ∑ i, ∑ j, conj (c i) * c j * (χ ((x i)⁻¹ * x j) : ℂ) ∂σ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          ((hint _).const_mul _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => ((hint _).const_mul _)]
        exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ = ∫ χ : PontryaginDual G, ((‖∑ i, c i * (χ (x i) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂σ := by
        congr 1
        funext χ
        rw [sum_sum_char_eq χ x c, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((∫ χ : PontryaginDual G, ‖∑ i, c i * (χ (x i) : ℂ)‖ ^ 2 ∂σ : ℝ) : ℂ) :=
        integral_ofReal
    _ ≥ 0 := by
        rw [ge_iff_le, Complex.zero_le_real]
        exact integral_nonneg fun χ => sq_nonneg _

end Characters

section ConvolutionSquare

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem isPositiveType_mconv_mstar_of_memLp_two {g : G → ℂ} (hg : MemLp g 2 μ) :
    IsPositiveType (mconv μ g (mstar g)) := by
  intro n x c

  set Q : Fin n → G → ℂ := fun i y => conj (c i) * g ((x i)⁻¹ * y) with hQdef
  have hQ : ∀ i, MemLp (Q i) 2 μ := fun i => (MemLp.mtranslate μ hg (x i)).const_mul _
  have hint : ∀ i j : Fin n, Integrable (fun y => Q i y * conj (Q j y)) μ := fun i j =>
    (hQ i).integrable_mul ((hQ j).star)

  have hterm : ∀ i j : Fin n, conj (c i) * c j * mconv μ g (mstar g) ((x i)⁻¹ * x j) =
      ∫ y, Q i y * conj (Q j y) ∂μ := by
    intro i j
    have h1 : mconv μ g (mstar g) ((x i)⁻¹ * x j) =
        ∫ y, g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y)) ∂μ := by
      calc mconv μ g (mstar g) ((x i)⁻¹ * x j)
          = ∫ y, g ((x i)⁻¹ * (x i * y)) * conj (g ((x j)⁻¹ * (x i * y))) ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            change g y * mstar g (y⁻¹ * ((x i)⁻¹ * x j)) = _
            rw [mstar_apply]
            congr 2
            · rw [inv_mul_cancel_left]
            · simp [mul_inv_rev, mul_comm, mul_assoc, mul_left_comm]
        _ = ∫ y, g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y)) ∂μ :=
            integral_mul_left_eq_self
              (fun y => g ((x i)⁻¹ * y) * conj (g ((x j)⁻¹ * y))) (x i)
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hQdef, map_mul, Complex.conj_conj]
    ring
  calc ∑ i, ∑ j, conj (c i) * c j * mconv μ g (mstar g) ((x i)⁻¹ * x j)
      = ∑ i, ∑ j, ∫ y, Q i y * conj (Q j y) ∂μ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∫ y, ∑ i, ∑ j, Q i y * conj (Q j y) ∂μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        exact Finset.sum_congr rfl fun i _ =>
          (integral_finsetSum _ fun j _ => hint i j).symm
    _ = ∫ y, ((‖∑ i, Q i y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1
        funext y
        rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((∫ y, ‖∑ i, Q i y‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
    _ ≥ 0 := by
        rw [ge_iff_le, Complex.zero_le_real]
        exact integral_nonneg fun y => sq_nonneg _

theorem isPositiveType_mconv_mstar {g : G → ℂ} (hg : Continuous g)
    (hg' : HasCompactSupport g) : IsPositiveType (mconv μ g (mstar g)) :=
  isPositiveType_mconv_mstar_of_memLp_two μ (hg.memLp_of_hasCompactSupport hg')

end ConvolutionSquare

section UniformHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E]

theorem Continuous.exists_nhds_one_forall_norm_sub_le {f : G → E} (hf : Continuous f)
    (hf' : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (x : G), ∀ w ∈ W, ‖f (x * w) - f x‖ ≤ ε := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have huc : UniformContinuous f := hf'.uniformContinuous_of_continuous hf
  have h2 : {p : G × G | dist (f p.1) (f p.2) < ε} ∈ 𝓤 G :=
    huc (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_one' G] at h2
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp h2
  refine ⟨V, hV, fun x w hw => ?_⟩
  have hmem : ((x, x * w) : G × G) ∈ (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' V := by
    simpa [mul_inv_cancel_comm] using hw
  have := hVsub hmem
  rw [Set.mem_setOf_eq, dist_eq_norm] at this
  rw [norm_sub_rev]
  exact this.le

theorem Continuous.exists_nhds_one_forall_norm_sub_le_of_isCompact [LocallyCompactSpace G]
    {φ : G → E} (hφ : Continuous φ) {L : Set G} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (1 : G), ∀ z ∈ L, ∀ w ∈ W, ‖φ (z * w) - φ z‖ ≤ ε := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G

  obtain ⟨C, hCcomp, hCmem⟩ := exists_compact_mem_nhds (1 : G)
  have hL' : IsCompact (L * C) := hL.mul hCcomp
  have huc : UniformContinuousOn φ (L * C) :=
    hL'.uniformContinuousOn_of_continuous hφ.continuousOn
  have h2 : {p : G × G | dist (φ p.1) (φ p.2) < ε} ∈ 𝓤 G ⊓ 𝓟 ((L * C) ×ˢ (L * C)) :=
    huc (Metric.dist_mem_uniformity hε)
  rw [Filter.mem_inf_principal] at h2
  rw [uniformity_eq_comap_nhds_one' G] at h2
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp h2
  refine ⟨V ∩ C, Filter.inter_mem hV hCmem, fun z hz w hw => ?_⟩
  have hz1 : z ∈ L * C := by
    have := Set.mul_mem_mul hz (mem_of_mem_nhds hCmem)
    rwa [mul_one] at this
  have hz2 : z * w ∈ L * C := Set.mul_mem_mul hz hw.2
  have hmem : ((z, z * w) : G × G) ∈
      (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' V := by
    simpa [mul_inv_cancel_comm] using hw.1
  have := hVsub hmem ⟨hz1, hz2⟩
  rw [Set.mem_setOf_eq, dist_eq_norm] at this
  rw [norm_sub_rev]
  exact this.le

end UniformHelpers

section Bridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

private theorem complex_nonneg_of_forall_dist_le {z : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : ℂ, 0 ≤ w ∧ ‖z - w‖ ≤ ε) : 0 ≤ z := by
  rw [Complex.nonneg_iff]
  constructor
  · by_contra hre
    push Not at hre
    obtain ⟨w, hw0, hd⟩ := h (-z.re / 2) (by linarith)
    have hwre : 0 ≤ w.re := (Complex.nonneg_iff.mp hw0).1
    have h1 : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have h2 := abs_le.mp (h1.trans hd)
    linarith [h2.1]
  · by_contra him
    have habs : 0 < |z.im| := abs_pos.mpr fun hh => him hh.symm
    obtain ⟨w, hw0, hd⟩ := h (|z.im| / 2) (by linarith)
    have hwim : 0 = w.im := (Complex.nonneg_iff.mp hw0).2
    have h1 : |(z - w).im| ≤ ‖z - w‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, ← hwim, sub_zero] at h1
    have h2 := h1.trans hd
    linarith

private theorem exists_nhds_one_kernel_estimate {φ f : G → ℂ} (hφc : Continuous φ)
    (hf : Continuous f) (hf' : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W ∈ 𝓝 (1 : G), ∀ z ∈ tsupport f, ∀ w ∈ tsupport f, ∀ x ∈ z • W, ∀ y ∈ w • W,
      ‖conj (f y) * f x * φ (y⁻¹ * x) - conj (f w) * f z * φ (w⁻¹ * z)‖ ≤ δ := by
  have hK : IsCompact (tsupport f) := hf'
  have hL : IsCompact ((tsupport f)⁻¹ * tsupport f) := hK.inv.mul hK

  obtain ⟨Cf₀, hCf₀⟩ := hf.bounded_above_of_compact_support hf'
  obtain ⟨Cφ₀, hCφ₀⟩ := hL.exists_bound_of_continuousOn hφc.continuousOn
  set Cf : ℝ := max Cf₀ 0 with hCfdef
  set Cφ : ℝ := max Cφ₀ 0 with hCφdef
  have hCf : ∀ u, ‖f u‖ ≤ Cf := fun u => (hCf₀ u).trans (le_max_left _ _)
  have hCφ : ∀ u ∈ (tsupport f)⁻¹ * tsupport f, ‖φ u‖ ≤ Cφ := fun u hu =>
    (hCφ₀ u hu).trans (le_max_left _ _)
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  have hCφ0 : 0 ≤ Cφ := le_max_right _ _
  have hDpos : 0 < Cf * Cf + 2 * Cf * Cφ + 1 := by nlinarith
  set δ' : ℝ := δ / (Cf * Cf + 2 * Cf * Cφ + 1) with hδ'def
  have hδ' : 0 < δ' := div_pos hδ hDpos

  obtain ⟨W₁, hW₁mem, hW₁⟩ := hf.exists_nhds_one_forall_norm_sub_le hf' hδ'
  obtain ⟨W₂, hW₂mem, hW₂⟩ := hφc.exists_nhds_one_forall_norm_sub_le_of_isCompact hL hδ'
  obtain ⟨V, hVopen, hV1, hVsub⟩ := exists_open_nhds_one_mul_subset hW₂mem
  refine ⟨W₁ ∩ (V ∩ V⁻¹), Filter.inter_mem hW₁mem
    (Filter.inter_mem (hVopen.mem_nhds hV1)
      (inv_mem_nhds_one G (hVopen.mem_nhds hV1))), ?_⟩
  intro z hz w hw x hx y hy
  obtain ⟨v₁, hv₁, hv₁x⟩ := hx
  obtain ⟨v₂, hv₂, hv₂y⟩ := hy
  have hx1 : x = z * v₁ := hv₁x.symm
  have hy1 : y = w * v₂ := hv₂y.symm
  subst hx1 hy1

  have e1 : ‖f (z * v₁) - f z‖ ≤ δ' := hW₁ z v₁ hv₁.1
  have e2 : ‖f (w * v₂) - f w‖ ≤ δ' := hW₁ w v₂ hv₂.1
  have hzL : w⁻¹ * z ∈ (tsupport f)⁻¹ * tsupport f :=
    Set.mul_mem_mul (Set.inv_mem_inv.mpr hw) hz
  have hu : v₂⁻¹ * v₁ ∈ W₂ :=
    hVsub (Set.mul_mem_mul (Set.mem_inv.mp hv₂.2.2) hv₁.2.1)
  have harg : (w * v₂)⁻¹ * (z * v₁) = (w⁻¹ * z) * (v₂⁻¹ * v₁) := by
    simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
  have e3 : ‖φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z)‖ ≤ δ' := by
    rw [harg]
    exact hW₂ _ hzL _ hu
  have hφb : ‖φ (w⁻¹ * z)‖ ≤ Cφ := hCφ _ hzL

  have decomp : conj (f (w * v₂)) * f (z * v₁) * φ ((w * v₂)⁻¹ * (z * v₁)) -
      conj (f w) * f z * φ (w⁻¹ * z) =
      conj (f (w * v₂)) * f (z * v₁) * (φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z)) +
        (conj (f (w * v₂)) - conj (f w)) * f (z * v₁) * φ (w⁻¹ * z) +
          conj (f w) * (f (z * v₁) - f z) * φ (w⁻¹ * z) := by
    ring
  rw [decomp]
  have b1 : ‖conj (f (w * v₂)) * f (z * v₁) * (φ ((w * v₂)⁻¹ * (z * v₁)) - φ (w⁻¹ * z))‖ ≤
      Cf * Cf * δ' := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (hCf _) (hCf _) (norm_nonneg _) hCf0) e3 (norm_nonneg _)
      (mul_nonneg hCf0 hCf0)
  have b2 : ‖(conj (f (w * v₂)) - conj (f w)) * f (z * v₁) * φ (w⁻¹ * z)‖ ≤
      δ' * Cf * Cφ := by
    rw [norm_mul, norm_mul, ← map_sub, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul e2 (hCf _) (norm_nonneg _) hδ'.le) hφb (norm_nonneg _)
      (mul_nonneg hδ'.le hCf0)
  have b3 : ‖conj (f w) * (f (z * v₁) - f z) * φ (w⁻¹ * z)‖ ≤ Cf * δ' * Cφ := by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (hCf _) e1 (norm_nonneg _) hCf0) hφb (norm_nonneg _)
      (mul_nonneg hCf0 hδ'.le)
  have hkey : δ' * (Cf * Cf + 2 * Cf * Cφ + 1) = δ := div_mul_cancel₀ _ hDpos.ne'
  calc ‖_ + _ + _‖ ≤ _ := norm_add₃_le
    _ ≤ Cf * Cf * δ' + δ' * Cf * Cφ + Cf * δ' * Cφ := by
        exact add_le_add (add_le_add b1 b2) b3
    _ ≤ δ := by nlinarith [hδ'.le]

end Bridge

section IntegralPositivity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

theorem IsPositiveType.integral_mconv_nonneg {φ : G → ℂ} (hφ : IsPositiveType φ)
    (hφc : Continuous φ) {f : G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    0 ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ := by
  classical

  have hkc : Continuous (uncurry fun x y : G => conj (f y) * f x * φ (y⁻¹ * x)) :=
    ((Complex.continuous_conj.comp (hf.comp continuous_snd)).mul
      (hf.comp continuous_fst)).mul (hφc.comp (continuous_snd.inv.mul continuous_fst))
  have hksupp : HasCompactSupport (uncurry fun x y : G => conj (f y) * f x * φ (y⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf'.isCompact.prod hf'.isCompact) ?_
    rintro ⟨x, y⟩ hp
    have hp' : conj (f y) * f x * φ (y⁻¹ * x) ≠ 0 := hp
    have h1 : f x ≠ 0 := fun h0 => hp' (by simp [h0])
    have h2 : f y ≠ 0 := fun h0 => hp' (by simp [h0])
    exact ⟨subset_tsupport f (mem_support.mpr h1), subset_tsupport f (mem_support.mpr h2)⟩
  set F : G → ℂ := fun x => ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ with hFdef
  have hFint : Integrable F μ := integrable_integral_right hkc hksupp
  refine complex_nonneg_of_forall_dist_le fun ε hε => ?_

  have hK : IsCompact (tsupport f) := hf'
  have hKmeas : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  set a : ℝ := μ.real (tsupport f) with hadef
  have ha : 0 ≤ a := measureReal_nonneg
  have hεpos' : 0 < ε / ((a + 1) ^ 2) := by positivity
  obtain ⟨W, hWmem, hWest⟩ := exists_nhds_one_kernel_estimate hφc hf hf' hεpos'

  have hU1 : (1 : G) ∈ interior W := mem_interior_iff_mem_nhds.mpr hWmem
  have hcov : ∀ p ∈ tsupport f, p • interior W ∈ 𝓝 p := fun p _ =>
    (isOpen_interior.smul p).mem_nhds ⟨1, hU1, mul_one p⟩
  obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover (fun p => p • interior W) hcov
  set n := t.card with hndef
  set e : ↥t ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe t) with hedef
  set z : Fin n → G := fun i => (e.symm i : G) with hzdef
  have hzK : ∀ i, z i ∈ tsupport f := fun i => htK _ (e.symm i).2
  have hcov' : ∀ p ∈ tsupport f, ∃ i, p ∈ z i • interior W := by
    intro p hp
    have hmem := htcov hp
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q, hq, hpq⟩ := hmem
    exact ⟨e ⟨q, hq⟩, by simpa [hzdef] using hpq⟩

  set A : Fin n → Set G := fun i =>
    (tsupport f ∩ z i • interior W) \ ⋃ j : Fin n, ⋃ _ : j < i, z j • interior W with hAdef
  have hzUopen : ∀ i : Fin n, IsOpen (z i • interior W) := fun i => isOpen_interior.smul _
  have hAmeas : ∀ i, MeasurableSet (A i) := fun i =>
    (hKmeas.inter (hzUopen i).measurableSet).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (hzUopen j).measurableSet)
  have hAK : ∀ i, A i ⊆ tsupport f := fun i p hp => hp.1.1
  have hAsub : ∀ i, A i ⊆ z i • W := fun i p hp =>
    Set.smul_set_mono interior_subset hp.1.2
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.mpr fun p hpi hpj => ?_
      exact hpj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, hpi.1.2⟩⟩)
    · refine Set.disjoint_left.mpr fun p hpi hpj => ?_
      exact hpi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h, hpj.1.2⟩⟩)
  have hAUnion : ⋃ i, A i = tsupport f := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun i => hAK i)
    intro p hp
    have hex : ∃ i, p ∈ z i • interior W := hcov' p hp
    set s : Finset (Fin n) := {i ∈ Finset.univ | p ∈ z i • interior W} with hsdef
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [hsdef, hi]⟩
    have hi₀mem : p ∈ z (s.min' hs) • interior W := by
      have := s.min'_mem hs
      simp only [hsdef, Finset.mem_filter] at this
      exact this.2
    refine Set.mem_iUnion.mpr ⟨s.min' hs, ⟨⟨hp, hi₀mem⟩, ?_⟩⟩
    intro hcon
    simp only [Set.mem_iUnion] at hcon
    obtain ⟨j, hji, hpj⟩ := hcon
    have hle : s.min' hs ≤ j := Finset.min'_le s j (by simp [hsdef, hpj])
    exact absurd hji (not_lt.mpr hle)
  have hμA : ∀ i, μ (A i) ≠ ∞ := fun i =>
    (lt_of_le_of_lt (measure_mono (hAK i)) hK.measure_lt_top).ne

  have hsum_meas : ∑ i, μ.real (A i) = a := by
    have h2 : μ (tsupport f) = ∑ i, μ (A i) := by
      rw [← hAUnion, measure_iUnion hdisj hAmeas, tsum_fintype]
    calc ∑ i, μ.real (A i) = ∑ i, (μ (A i)).toReal := rfl
      _ = (∑ i, μ (A i)).toReal := (ENNReal.toReal_sum fun i _ => hμA i).symm
      _ = (μ (tsupport f)).toReal := by rw [← h2]
      _ = a := rfl

  set c : Fin n → ℂ := fun i => ((μ.real (A i) : ℝ) : ℂ) * f (z i) with hcdef
  refine ⟨∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j), hφ n z c, ?_⟩

  have hSalt : ∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j) =
      ∑ i, ∑ j, ((μ.real (A i) : ℝ) : ℂ) *
        (((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hcdef, map_mul, Complex.conj_ofReal]
    ring

  have hI : ∫ x, F x ∂μ = ∑ i, ∫ x in A i, F x ∂μ := by
    have h0 : ∀ x ∉ tsupport f, F x = 0 := fun x hx => by
      have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hFdef]
      simp [hfx]
    calc ∫ x, F x ∂μ
        = ∫ x in tsupport f, F x ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ x in ⋃ i, A i, F x ∂μ := by rw [hAUnion]
      _ = ∑' i, ∫ x in A i, F x ∂μ :=
          integral_iUnion hAmeas hdisj (by rw [hAUnion]; exact hFint.integrableOn)
      _ = ∑ i, ∫ x in A i, F x ∂μ := tsum_fintype _

  have hFx : ∀ x : G, F x = ∑ j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := by
    intro x
    have h0 : ∀ y ∉ tsupport f, conj (f y) * f x * φ (y⁻¹ * x) = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
    have hxint : Integrable (fun y => conj (f y) * f x * φ (y⁻¹ * x)) μ :=
      hkc.integrable_uncurry_left hksupp x
    calc F x = ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := rfl
      _ = ∫ y in tsupport f, conj (f y) * f x * φ (y⁻¹ * x) ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
      _ = ∫ y in ⋃ j, A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := by rw [hAUnion]
      _ = ∑' j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ :=
          integral_iUnion hAmeas hdisj (by rw [hAUnion]; exact hxint.integrableOn)
      _ = ∑ j, ∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ := tsum_fintype _

  have hSint : ∑ i, ∑ j, conj (c i) * c j * φ ((z i)⁻¹ * z j) =
      ∑ i, ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
        (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ := by
    rw [hSalt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_const, Complex.real_smul, Finset.mul_sum]

  have hbound : ∀ i, ‖(∫ x in A i, F x ∂μ) -
      ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
        (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ‖ ≤
      ε / ((a + 1) ^ 2) * a * μ.real (A i) := by
    intro i
    rw [← integral_sub hFint.integrableOn (integrableOn_const (hμA i))]
    refine norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono (hAK i)) hK.measure_lt_top) ?_
    intro x hx
    rw [hFx x, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j, ‖(∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ) -
        ((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))‖ ≤
        ε / ((a + 1) ^ 2) * μ.real (A j) := by
      intro j
      have hconst : ((μ.real (A j) : ℝ) : ℂ) *
          (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i)) =
          ∫ _ in A j, conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i) ∂μ := by
        rw [setIntegral_const, Complex.real_smul]
      rw [hconst, ← integral_sub ((hkc.integrable_uncurry_left hksupp x).integrableOn)
        (integrableOn_const (hμA j))]
      refine norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt (measure_mono (hAK j)) hK.measure_lt_top) ?_
      intro y hy
      exact hWest (z i) (hzK i) (z j) (hzK j) x (hAsub i hx) y (hAsub j hy)
    calc ∑ j, ‖(∫ y in A j, conj (f y) * f x * φ (y⁻¹ * x) ∂μ) -
          ((μ.real (A j) : ℝ) : ℂ) * (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))‖
        ≤ ∑ j, ε / ((a + 1) ^ 2) * μ.real (A j) := Finset.sum_le_sum fun j _ => hterm j
      _ = ε / ((a + 1) ^ 2) * a := by rw [← Finset.mul_sum, hsum_meas]

  rw [hI, hSint, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(∫ x in A i, F x ∂μ) -
        ∫ _ in A i, (∑ j, ((μ.real (A j) : ℝ) : ℂ) *
          (conj (f (z j)) * f (z i) * φ ((z j)⁻¹ * z i))) ∂μ‖
      ≤ ∑ i, ε / ((a + 1) ^ 2) * a * μ.real (A i) := Finset.sum_le_sum fun i _ => hbound i
    _ = ε / ((a + 1) ^ 2) * a * a := by rw [← Finset.mul_sum, hsum_meas]
    _ ≤ ε := by
        have h2 : a * a ≤ (a + 1) ^ 2 := by nlinarith
        calc ε / ((a + 1) ^ 2) * a * a = ε / ((a + 1) ^ 2) * (a * a) := by ring
          _ ≤ ε / ((a + 1) ^ 2) * ((a + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 hεpos'.le
          _ = ε := div_mul_cancel₀ _ (by positivity)

theorem IsPositiveType.integral_mconv_mstar_mul_nonneg {φ : G → ℂ} (hφ : IsPositiveType φ)
    (hφc : Continuous φ) {f : G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    0 ≤ ∫ x, mconv μ (mstar f) f x * φ x ∂μ := by

  have hk₂c : Continuous (uncurry fun x y : G => mstar f y * f (y⁻¹ * x) * φ x) :=
    (mconv_kernel_continuous hf.mstar hf).mul (hφc.comp continuous_fst)
  have hk₂supp : HasCompactSupport (uncurry fun x y : G => mstar f y * f (y⁻¹ * x) * φ x) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.mstar.isCompact.mul hf'.isCompact).prod hf'.mstar.isCompact) ?_
    rintro ⟨x, y⟩ hp
    exact mconv_kernel_support_subset (left_ne_zero_of_mul hp)
  have hk₃c : Continuous (uncurry fun y x : G => conj (f y) * f x * φ (y⁻¹ * x)) :=
    ((Complex.continuous_conj.comp (hf.comp continuous_fst)).mul
      (hf.comp continuous_snd)).mul (hφc.comp (continuous_fst.inv.mul continuous_snd))
  have hk₃supp : HasCompactSupport (uncurry fun y x : G => conj (f y) * f x * φ (y⁻¹ * x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf'.isCompact.prod hf'.isCompact) ?_
    rintro ⟨y, x⟩ hp
    have hp' : conj (f y) * f x * φ (y⁻¹ * x) ≠ 0 := hp
    have h1 : f y ≠ 0 := fun h0 => hp' (by simp [h0])
    have h2 : f x ≠ 0 := fun h0 => hp' (by simp [h0])
    exact ⟨subset_tsupport f (mem_support.mpr h1), subset_tsupport f (mem_support.mpr h2)⟩
  calc (0 : ℂ)
      ≤ ∫ x, ∫ y, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ :=
        hφ.integral_mconv_nonneg μ hφc hf hf'
    _ = ∫ y, ∫ x, conj (f y) * f x * φ (y⁻¹ * x) ∂μ ∂μ :=
        (integral_integral_swap_of_hasCompactSupport hk₃c hk₃supp).symm
    _ = ∫ y, ∫ x, conj (f y) * f (y * x) * φ (y⁻¹ * (y * x)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact (integral_mul_left_eq_self (fun x => conj (f y) * f x * φ (y⁻¹ * x)) y).symm
    _ = ∫ y, ∫ x, mstar f y⁻¹ * f ((y⁻¹)⁻¹ * x) * φ x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [mstar_apply, inv_inv, inv_mul_cancel_left]
    _ = ∫ y, ∫ x, mstar f y * f (y⁻¹ * x) * φ x ∂μ ∂μ :=
        integral_inv_eq_self (fun y => ∫ x, mstar f y * f (y⁻¹ * x) * φ x ∂μ) μ
    _ = ∫ x, ∫ y, mstar f y * f (y⁻¹ * x) * φ x ∂μ ∂μ :=
        (integral_integral_swap_of_hasCompactSupport hk₂c hk₂supp).symm
    _ = ∫ x, mconv μ (mstar f) f x * φ x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact integral_mul_const (φ x) _

end IntegralPositivity

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open MeasureTheory Filter Set Function Topology ComplexConjugate
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

theorem exists_continuous_eLpNorm_indicator_sub_le (c : ℂ) {s : Set X}
    (hs : MeasurableSet s) (hsμ : μ s < ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) 1 μ ≤ δ ∧
      Continuous g ∧ HasCompactSupport g := by
  obtain ⟨δ₂, δ₂pos, hδ₂⟩ := exists_Lp_half ℂ μ 1 hδ
  obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le ENNReal.one_ne_top c δ₂pos.ne'
  have hη' : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ηpos.ne'

  obtain ⟨k, hks, hk_comp, hμsk⟩ := hs.exists_isCompact_sdiff_lt hsμ.ne hη'
  have hk_meas : MeasurableSet k := hk_comp.isClosed.measurableSet

  obtain ⟨U, hkU, hU_open, -, hμUk⟩ :=
    hk_meas.exists_isOpen_sdiff_lt ((measure_mono hks).trans_lt hsμ).ne hη'

  obtain ⟨f, hf1, hf0, hf_supp, hf_icc⟩ :=
    exists_continuous_one_zero_of_isCompact hk_comp hU_open.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hkU)
  have hg_cont : Continuous fun x => f x • c := (map_continuous f).smul continuous_const
  have hg_supp : HasCompactSupport fun x => f x • c := by
    refine hf_supp.mono fun x hx => ?_
    simp only [Function.mem_support] at hx ⊢
    intro hfx
    exact hx (by rw [hfx, zero_smul])
  refine ⟨fun x => f x • c, ?_, hg_cont, hg_supp⟩

  have hA : eLpNorm ((fun x => f x • c) - k.indicator fun _ => c) 1 μ
      ≤ eLpNorm ((U \ k).indicator fun _ => c) 1 μ := by
    refine eLpNorm_mono fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, hf1 hxk, norm_nonneg]
    · by_cases hxU : x ∈ U
      · simp only [Set.indicator_of_notMem hxk, sub_zero,
          Set.indicator_of_mem (show x ∈ U \ k from ⟨hxU, hxk⟩), norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg c) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_icc x).1]
        exact (hf_icc x).2
      · have hfx : f x = 0 := hf0 hxU
        simp [Set.indicator_of_notMem hxk,
          Set.indicator_of_notMem (fun h : x ∈ U \ k => hxU h.1), hfx]
  have hB : eLpNorm ((k.indicator fun _ => c) - s.indicator fun _ => c) 1 μ
      ≤ eLpNorm ((s \ k).indicator fun _ => c) 1 μ := by
    refine eLpNorm_mono fun x => ?_
    simp only [Pi.sub_apply]
    by_cases hxk : x ∈ k
    · simp [Set.indicator_of_mem hxk, Set.indicator_of_mem (hks hxk), norm_nonneg]
    · by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_notMem hxk, Set.indicator_of_mem hxs,
          Set.indicator_of_mem (show x ∈ s \ k from ⟨hxs, hxk⟩), zero_sub, norm_neg]
        exact le_rfl
      · simp [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxs,
          Set.indicator_of_notMem (fun h : x ∈ s \ k => hxs h.1)]
  have hA_meas : AEStronglyMeasurable ((fun x => f x • c) - k.indicator fun _ => c) μ :=
    hg_cont.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hk_meas)
  have hB_meas : AEStronglyMeasurable
      ((k.indicator fun _ => c) - s.indicator fun _ => c) μ :=
    (aestronglyMeasurable_const.indicator hk_meas).sub
      (aestronglyMeasurable_const.indicator hs)
  have hcomb := hδ₂ _ _ hA_meas hB_meas (hA.trans (hη _ hμUk.le)) (hB.trans (hη _ hμsk.le))
  rw [sub_add_sub_cancel] at hcomb
  exact hcomb.le

theorem exists_hasCompactSupport_integral_norm_sub_le {u : X → ℂ} (hu : Integrable u μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X → ℂ, Continuous v ∧ HasCompactSupport v ∧ Integrable v μ ∧
      ∫ x, ‖u x - v x‖ ∂μ ≤ ε := by
  have h0P : ∀ (c : ℂ) (s : Set X), MeasurableSet s → μ s < ∞ → ∀ (δ : ℝ≥0∞), δ ≠ 0 →
      ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ => c) 1 μ ≤ δ ∧
        Continuous g ∧ HasCompactSupport g :=
    fun c s hs hsμ δ hδ => exists_continuous_eLpNorm_indicator_sub_le c hs hsμ hδ
  have h1P : ∀ f g : X → ℂ, Continuous f ∧ HasCompactSupport f →
      Continuous g ∧ HasCompactSupport g →
      Continuous (f + g) ∧ HasCompactSupport (f + g) :=
    fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  have h2P : ∀ f : X → ℂ, Continuous f ∧ HasCompactSupport f →
      AEStronglyMeasurable f μ := fun f hf => hf.1.aestronglyMeasurable
  have hu1 : MemLp u 1 μ := memLp_one_iff_integrable.2 hu
  obtain ⟨v, hv_norm, hv_cont, hv_supp⟩ :=
    hu1.induction_dense ENNReal.one_ne_top
      (fun g => Continuous g ∧ HasCompactSupport g) h0P h1P h2P
      (ENNReal.ofReal_pos.2 hε).ne'
  have hv_int : Integrable v μ := hv_cont.integrable_of_hasCompactSupport hv_supp
  refine ⟨v, hv_cont, hv_supp, hv_int, ?_⟩
  have hsub : Integrable (fun x => u x - v x) μ := hu.sub' hv_int
  rw [integral_norm_eq_lintegral_enorm hsub.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  have heq : eLpNorm (u - v) 1 μ = ∫⁻ x, ‖u x - v x‖ₑ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [Pi.sub_apply]
  rw [← heq]
  exact hv_norm

theorem norm_L1_le_of_forall_integral_le {u : X → ℂ} (hu : Integrable u μ) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
      ‖∫ x, u x * φ x ∂μ‖ ≤ C) :
    ∫ x, ‖u x‖ ∂μ ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v, hv_cont, hv_supp, hv_int, hv_close⟩ :=
    exists_hasCompactSupport_integral_norm_sub_le hu (half_pos hε)
  have hts_meas : MeasurableSet (tsupport v) := (isClosed_tsupport v).measurableSet
  have hind_int : Integrable ((tsupport v).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff hts_meas).2
      (integrableOn_const (IsCompact.measure_lt_top hv_supp).ne)
  have hind_eq : ∫ x, (tsupport v).indicator (fun _ => (1 : ℝ)) x ∂μ
      = μ.real (tsupport v) := by
    rw [integral_indicator_const (1 : ℝ) hts_meas, smul_eq_mul, mul_one]

  have key : ∫ x, ‖v x‖ ∂μ ≤ ε / 2 + C := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hM0 : (0 : ℝ) ≤ μ.real (tsupport v) := measureReal_nonneg
    have hM1 : (0 : ℝ) < μ.real (tsupport v) + 1 := by linarith
    set δ : ℝ := η / (μ.real (tsupport v) + 1) with hδdef
    have hδ_pos : 0 < δ := div_pos hη hM1
    have hδM : δ * μ.real (tsupport v) ≤ η := by
      rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hM1]
      exact mul_le_mul_of_nonneg_left (by linarith) hη.le

    set φ : X → ℂ := fun y => conj (v y) / Complex.ofReal (max ‖v y‖ δ) with hφdef
    have hmax_pos : ∀ y : X, (0 : ℝ) < max ‖v y‖ δ := fun y => lt_max_of_lt_right hδ_pos
    have hφ_cont : Continuous φ := by
      rw [hφdef]
      refine Continuous.div (Complex.continuous_conj.comp hv_cont)
        (Complex.continuous_ofReal.comp (hv_cont.norm.max continuous_const)) fun y => ?_
      exact Complex.ofReal_ne_zero.mpr (hmax_pos y).ne'
    have hφ_bd : ∀ y, ‖φ y‖ ≤ 1 := by
      intro y
      simp only [hφdef]
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hmax_pos y)]
      exact div_le_one_of_le₀ (le_max_left _ _) (hmax_pos y).le
    have hφ_supp : HasCompactSupport φ := by
      refine hv_supp.mono fun y hy => ?_
      simp only [Function.mem_support] at hy ⊢
      intro hvy
      refine hy ?_
      simp only [hφdef]
      rw [hvy, map_zero, zero_div]
    have hφ_val : ∀ y, v y * φ y = Complex.ofReal (‖v y‖ ^ 2 / max ‖v y‖ δ) := by
      intro y
      simp only [hφdef]
      rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    have hφ_meas : AEStronglyMeasurable φ μ := hφ_cont.aestronglyMeasurable
    have hvφ_int : Integrable (fun y => v y * φ y) μ :=
      hv_int.mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have huφ_int : Integrable (fun y => u y * φ y) μ :=
      hu.mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have hsub_int : Integrable (fun y => (v y - u y) * φ y) μ :=
      (hv_int.sub' hu).mul_bdd hφ_meas (Eventually.of_forall hφ_bd)
    have h1 : Integrable (fun y => (v y * φ y).re) μ := hvφ_int.re
    have h2 : Integrable
        (fun y => δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y) μ :=
      hind_int.const_mul δ

    have hpoint : ∀ y, ‖v y‖ ≤ (v y * φ y).re
        + δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ tsupport v
      · simp only [Set.indicator_of_mem hy, mul_one, hφ_val y, Complex.ofReal_re]
        rcases le_or_gt δ ‖v y‖ with hcase | hcase
        · have hne : ‖v y‖ ≠ 0 := (hδ_pos.trans_le hcase).ne'
          rw [max_eq_left hcase, sq, mul_div_assoc, div_self hne, mul_one]
          linarith
        · have hq : (0 : ℝ) ≤ ‖v y‖ ^ 2 / max ‖v y‖ δ := by positivity
          linarith
      · simp [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
    have hre_int : ∫ y, (v y * φ y).re ∂μ = (∫ y, v y * φ y ∂μ).re := by
      simp_rw [← RCLike.re_to_complex]
      exact integral_re hvφ_int

    have hsplit : ∫ y, v y * φ y ∂μ
        = ∫ y, (v y - u y) * φ y ∂μ + ∫ y, u y * φ y ∂μ := by
      rw [← integral_add hsub_int huφ_int]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have hvφ_le : ‖∫ y, v y * φ y ∂μ‖ ≤ ε / 2 + C := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ (h φ hφ_cont hφ_supp hφ_bd))
      calc ‖∫ y, (v y - u y) * φ y ∂μ‖ ≤ ∫ y, ‖u y - v y‖ ∂μ := by
            refine norm_integral_le_of_norm_le (hu.sub' hv_int).norm
              (Eventually.of_forall fun y => ?_)
            rw [norm_mul, norm_sub_rev]
            exact mul_le_of_le_one_right (norm_nonneg _) (hφ_bd y)
        _ ≤ ε / 2 := hv_close
    calc ∫ y, ‖v y‖ ∂μ
        ≤ ∫ y, ((v y * φ y).re
            + δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y) ∂μ :=
          integral_mono hv_int.norm (h1.add h2) hpoint
      _ = ∫ y, (v y * φ y).re ∂μ
            + ∫ y, δ * (tsupport v).indicator (fun _ => (1 : ℝ)) y ∂μ :=
          integral_add h1 h2
      _ = (∫ y, v y * φ y ∂μ).re + δ * μ.real (tsupport v) := by
          rw [hre_int, integral_const_mul, hind_eq]
      _ ≤ ‖∫ y, v y * φ y ∂μ‖ + δ * μ.real (tsupport v) :=
          add_le_add (RCLike.re_le_norm (∫ y, v y * φ y ∂μ)) le_rfl
      _ ≤ (ε / 2 + C) + δ * μ.real (tsupport v) := add_le_add hvφ_le le_rfl
      _ ≤ ε / 2 + C + η := by linarith
  calc ∫ x, ‖u x‖ ∂μ
      ≤ ∫ x, (‖u x - v x‖ + ‖v x‖) ∂μ :=
        integral_mono hu.norm ((hu.sub' hv_int).norm.add hv_int.norm) fun x => by
          calc ‖u x‖ = ‖u x - v x + v x‖ := by rw [sub_add_cancel]
            _ ≤ ‖u x - v x‖ + ‖v x‖ := norm_add_le _ _
    _ = ∫ x, ‖u x - v x‖ ∂μ + ∫ x, ‖v x‖ ∂μ :=
        integral_add (hu.sub' hv_int).norm hv_int.norm
    _ ≤ ε / 2 + (ε / 2 + C) := add_le_add hv_close key
    _ = C + ε := by ring

theorem ae_eq_zero_of_forall_integral_mul_eq_zero {u : X → ℂ} (hu : Integrable u μ)
    (h : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ → ∫ x, u x * φ x ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  have h0 : ∫ x, ‖u x‖ ∂μ ≤ 0 :=
    norm_L1_le_of_forall_integral_le hu le_rfl fun φ hφc hφs _ => by
      simp [h φ hφc hφs]
  have h1 : (fun x => ‖u x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (u x)) hu.norm).1
      (le_antisymm h0 (integral_nonneg fun x => norm_nonneg _))
  filter_upwards [h1] with x hx
  simpa using hx

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Function MeasureTheory Set Topology Filter
open scoped ENNReal NNReal Pointwise ComplexConjugate

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section CcBilinear

variable {f g k : G → ℂ}

theorem integrable_mconv_integrand (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (x : G) : Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  have hc : Continuous fun y => f y * g (y⁻¹ * x) :=
    hf.mul (hg.comp (continuous_inv.mul continuous_const))
  exact hc.integrable_of_hasCompactSupport hf'.mul_right

theorem mconv_add_left (hf : Continuous f) (hf' : HasCompactSupport f)
    (hk : Continuous k) (hk' : HasCompactSupport k) (hg : Continuous g) :
    mconv μ (f + k) g = mconv μ f g + mconv μ k g := by
  funext x
  calc mconv μ (f + k) g x
      = ∫ y, (f y * g (y⁻¹ * x) + k y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [add_mul]
    _ = mconv μ f g x + mconv μ k g x :=
        integral_add (integrable_mconv_integrand μ hf hf' hg x)
          (integrable_mconv_integrand μ hk hk' hg x)
    _ = (mconv μ f g + mconv μ k g) x := rfl

theorem mconv_smul_left (c : ℂ) (f g : G → ℂ) :
    mconv μ (c • f) g = c • mconv μ f g := by
  funext x
  calc mconv μ (c • f) g x
      = ∫ y, c * (f y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = c * mconv μ f g x := integral_const_mul c _
    _ = (c • mconv μ f g) x := rfl

theorem mconv_add_right (hf : Continuous f) (hg : Continuous g) (hg' : HasCompactSupport g)
    (hk : Continuous k) (hk' : HasCompactSupport k) :
    mconv μ f (g + k) = mconv μ f g + mconv μ f k := by
  rw [mconv_comm μ f (g + k), mconv_comm μ f g, mconv_comm μ f k]
  exact mconv_add_left μ hg hg' hk hk' hf

theorem mconv_smul_right (c : ℂ) (f g : G → ℂ) :
    mconv μ f (c • g) = c • mconv μ f g := by
  rw [mconv_comm μ f (c • g), mconv_comm μ f g]
  exact mconv_smul_left μ c g f

end CcBilinear

section CcClasses

theorem memLp_one_of_cc {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    MemLp f 1 μ :=
  memLp_one_iff_integrable.mpr (hfc.integrable_of_hasCompactSupport hfs)

def toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) : Lp ℂ 1 μ :=
  (memLp_one_of_cc μ hfc hfs).toLp f

theorem coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(toLpCc μ f hfc hfs) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem toLpCc_congr {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (h : f = g) :
    toLpCc μ f hfc hfs = toLpCc μ g hgc hgs := by
  subst h; rfl

theorem norm_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖toLpCc μ f hfc hfs‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

theorem norm_sub_eq_integral (F K : Lp ℂ 1 μ) : ‖F - K‖ = ∫ x, ‖F x - K x‖ ∂μ := by
  simpa only [dist_eq_norm] using L1.dist_eq_integral_dist F K

def ccSubmodule : Submodule ℂ (Lp ℂ 1 μ) where
  carrier := {F | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f}
  add_mem' := by
    rintro F K ⟨f, hfc, hfs, hf⟩ ⟨k, hkc, hks, hk⟩
    exact ⟨f + k, hfc.add hkc, hfs.add hks, (Lp.coeFn_add F K).trans (hf.add hk)⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 1 μ⟩
  smul_mem' := by
    rintro c F ⟨f, hfc, hfs, hf⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (Lp.coeFn_smul c F).trans (hf.const_smul c)⟩

theorem mem_ccSubmodule_iff {F : Lp ℂ 1 μ} :
    F ∈ ccSubmodule μ ↔
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f :=
  Iff.rfl

theorem toLpCc_mem_ccSubmodule (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : toLpCc μ f hfc hfs ∈ ccSubmodule μ :=
  ⟨f, hfc, hfs, coeFn_toLpCc μ f hfc hfs⟩

theorem dense_ccSubmodule : Dense (ccSubmodule μ : Set (Lp ℂ 1 μ)) := by
  rw [Metric.dense_iff]
  intro F r hr
  obtain ⟨v, hvc, hvs, -, hv⟩ := exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp F)) (half_pos hr)
  have hnorm : ‖F - toLpCc μ v hvc hvs‖ ≤ r / 2 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hx]
  refine ⟨toLpCc μ v hvc hvs, Metric.mem_ball.mpr ?_, toLpCc_mem_ccSubmodule μ v hvc hvs⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt hnorm (half_lt_self hr)

theorem denseRange_ccSubtypeL : DenseRange ⇑(ccSubmodule μ).subtypeL :=
  (dense_ccSubmodule μ).denseRange_val

theorem isUniformInducing_ccSubtypeL : IsUniformInducing ⇑(ccSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

theorem funext_of_dense {X : Type*} [TopologicalSpace X] [T2Space X]
    (T S : Lp ℂ 1 μ → X) (hT : Continuous T) (hS : Continuous S)
    (h : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      T (toLpCc μ f hfc hfs) = S (toLpCc μ f hfc hfs)) (F : Lp ℂ 1 μ) :
    T F = S F := by
  have hTS : T = S := by
    refine Continuous.ext_on (dense_ccSubmodule μ) hT hS ?_
    intro F₀ hF₀
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hF₀
    have hrw : F₀ = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    rw [hrw]
    exact h f hfc hfs
  rw [hTS]

end CcClasses

local instance ccSubmoduleNormedAddCommGroup :
    NormedAddCommGroup (ccSubmodule μ) := (ccSubmodule μ).normedAddCommGroup

local instance ccSubmoduleComplexNormedSpace :
    NormedSpace ℂ (ccSubmodule μ) := (ccSubmodule μ).normedSpace

local instance ccOpNormedAddCommGroup :
    NormedAddCommGroup (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance ccOpComplexNormedSpace :
    NormedSpace ℂ (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) :=
  ContinuousLinearMap.toNormedSpace

section CcMul

private theorem ccSubmodule_mem_def (F : ccSubmodule μ) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f :=
  F.2

private def ccRep (F : ccSubmodule μ) : G → ℂ :=
  (ccSubmodule_mem_def μ F).choose

private theorem ccRep_continuous (F : ccSubmodule μ) : Continuous (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.1

private theorem ccRep_hasCompactSupport (F : ccSubmodule μ) : HasCompactSupport (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.2.1

private theorem coeFn_ccRep (F : ccSubmodule μ) : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] ccRep μ F :=
  (ccSubmodule_mem_def μ F).choose_spec.2.2

private theorem ccRep_add (F K : ccSubmodule μ) :
    ccRep μ (F + K) =ᵐ[μ] ccRep μ F + ccRep μ K :=
  (coeFn_ccRep μ (F + K)).symm.trans
    ((Lp.coeFn_add (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)).trans
      ((coeFn_ccRep μ F).add (coeFn_ccRep μ K)))

private theorem ccRep_smul (c : ℂ) (F : ccSubmodule μ) :
    ccRep μ (c • F) =ᵐ[μ] c • ccRep μ F :=
  (coeFn_ccRep μ (c • F)).symm.trans
    ((Lp.coeFn_smul c (F : Lp ℂ 1 μ)).trans ((coeFn_ccRep μ F).const_smul c))

def ccMul (F K : ccSubmodule μ) : Lp ℂ 1 μ :=
  toLpCc μ (mconv μ (ccRep μ F) (ccRep μ K))
    ((ccRep_continuous μ F).mconv μ (ccRep_hasCompactSupport μ F)
      (ccRep_continuous μ K) (ccRep_hasCompactSupport μ K))
    ((ccRep_hasCompactSupport μ F).mconv μ (ccRep_hasCompactSupport μ K))

theorem coeFn_ccMul (F K : ccSubmodule μ) :
    ⇑(ccMul μ F K) =ᵐ[μ] mconv μ (ccRep μ F) (ccRep μ K) :=
  coeFn_toLpCc μ _ _ _

theorem ccMul_eq_toLpCc {F K : ccSubmodule μ} {f k : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hkc : Continuous k) (hks : HasCompactSupport k)
    (hf : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f) (hk : ⇑(K : Lp ℂ 1 μ) =ᵐ[μ] k) :
    ccMul μ F K = toLpCc μ (mconv μ f k) (hfc.mconv μ hfs hkc hks) (hfs.mconv μ hks) := by
  have h : mconv μ (ccRep μ F) (ccRep μ K) = mconv μ f k :=
    mconv_congr_ae μ ((coeFn_ccRep μ F).symm.trans hf) ((coeFn_ccRep μ K).symm.trans hk)
  refine Lp.ext ((coeFn_ccMul μ F K).trans ?_)
  rw [h]
  exact (coeFn_toLpCc μ _ _ _).symm

theorem ccMul_add_left (F F' K : ccSubmodule μ) :
    ccMul μ (F + F') K = ccMul μ F K + ccMul μ F' K := by
  have h : mconv μ (ccRep μ (F + F')) (ccRep μ K)
      = mconv μ (ccRep μ F) (ccRep μ K) + mconv μ (ccRep μ F') (ccRep μ K) := by
    rw [mconv_congr_ae μ (ccRep_add μ F F') (Filter.EventuallyEq.refl _ _)]
    exact mconv_add_left μ (ccRep_continuous μ F) (ccRep_hasCompactSupport μ F)
      (ccRep_continuous μ F') (ccRep_hasCompactSupport μ F') (ccRep_continuous μ K)
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (F + F') K,
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F' K), coeFn_ccMul μ F K, coeFn_ccMul μ F' K]
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem ccMul_smul_left (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ (c • F) K = c • ccMul μ F K := by
  have h : mconv μ (ccRep μ (c • F)) (ccRep μ K)
      = c • mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [mconv_congr_ae μ (ccRep_smul μ c F) (Filter.EventuallyEq.refl _ _)]
    exact mconv_smul_left μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (c • F) K, Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

theorem ccMul_add_right (F K K' : ccSubmodule μ) :
    ccMul μ F (K + K') = ccMul μ F K + ccMul μ F K' := by
  have h : mconv μ (ccRep μ F) (ccRep μ (K + K'))
      = mconv μ (ccRep μ F) (ccRep μ K) + mconv μ (ccRep μ F) (ccRep μ K') := by
    rw [mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_add μ K K')]
    exact mconv_add_right μ (ccRep_continuous μ F) (ccRep_continuous μ K)
      (ccRep_hasCompactSupport μ K) (ccRep_continuous μ K') (ccRep_hasCompactSupport μ K')
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (K + K'),
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F K'), coeFn_ccMul μ F K, coeFn_ccMul μ F K']
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem ccMul_smul_right (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ F (c • K) = c • ccMul μ F K := by
  have h : mconv μ (ccRep μ F) (ccRep μ (c • K))
      = c • mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_smul μ c K)]
    exact mconv_smul_right μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (c • K), Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

theorem norm_ccMul_le (F K : ccSubmodule μ) : ‖ccMul μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  have h1 : ‖ccMul μ F K‖ = ∫ x, ‖mconv μ (ccRep μ F) (ccRep μ K) x‖ ∂μ :=
    norm_toLpCc μ _ _ _
  have h2 : ‖F‖ = ∫ x, ‖ccRep μ F x‖ ∂μ := by
    rw [Submodule.coe_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ F] with x hx
    rw [hx]
  have h3 : ‖K‖ = ∫ x, ‖ccRep μ K x‖ ∂μ := by
    rw [Submodule.coe_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ K] with x hx
    rw [hx]
  rw [h1, h2, h3]
  exact integral_norm_mconv_le μ (ccRep_continuous μ F) (ccRep_hasCompactSupport μ F)
    (ccRep_continuous μ K) (ccRep_hasCompactSupport μ K)

def ccMulCLM : ccSubmodule μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (ccMul μ) (fun F F' K => ccMul_add_left μ F F' K)
      (fun c F K => ccMul_smul_left μ c F K) (fun F K K' => ccMul_add_right μ F K K')
      (fun c F K => ccMul_smul_right μ c F K))
    1 (fun F K => by rw [one_mul]; exact norm_ccMul_le μ F K)

theorem ccMulCLM_apply (F K : ccSubmodule μ) : ccMulCLM μ F K = ccMul μ F K := rfl

theorem norm_ccMulCLM_le : ‖ccMulCLM μ‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end CcMul

section MulCLM

private def mulCLMAux : Lp ℂ 1 μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  (ccMulCLM μ).extend (ccSubmodule μ).subtypeL

def mulCLM : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  ((mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL).flip

theorem mulCLM_coe_coe (F K : ccSubmodule μ) :
    mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ) = ccMul μ F K :=
  calc mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)
      = (mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL
          ((ccSubmodule μ).subtypeL K) (F : Lp ℂ 1 μ) := rfl
    _ = (mulCLMAux μ).flip K (F : Lp ℂ 1 μ) :=
        DFunLike.congr_fun (((mulCLMAux μ).flip).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) K) (F : Lp ℂ 1 μ)
    _ = (ccMulCLM μ).extend (ccSubmodule μ).subtypeL ((ccSubmodule μ).subtypeL F) K := rfl
    _ = ccMulCLM μ F K :=
        DFunLike.congr_fun ((ccMulCLM μ).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) F) K
    _ = ccMul μ F K := rfl

theorem mulCLM_toLpCc (f g : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)
      = toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs) := by
  have h := mulCLM_coe_coe μ ⟨toLpCc μ f hfc hfs, toLpCc_mem_ccSubmodule μ f hfc hfs⟩
    ⟨toLpCc μ g hgc hgs, toLpCc_mem_ccSubmodule μ g hgc hgs⟩
  rw [h]
  exact ccMul_eq_toLpCc μ hfc hfs hgc hgs (coeFn_toLpCc μ f hfc hfs) (coeFn_toLpCc μ g hgc hgs)

theorem opNorm_mulCLM_le : ‖mulCLM μ‖ ≤ 1 := by
  have he : ∀ x : ccSubmodule μ, ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(ccSubmodule μ).subtypeL x‖ := by
    intro x
    rw [NNReal.coe_one, one_mul, Submodule.subtypeL_apply, Submodule.coe_norm]
  have h2 := (ccMulCLM μ).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  have h3 := ((mulCLMAux μ).flip).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  rw [NNReal.coe_one, one_mul] at h2 h3
  calc ‖mulCLM μ‖
      = ‖(mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL‖ :=
        ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖(mulCLMAux μ).flip‖ := h3
    _ = ‖mulCLMAux μ‖ := ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖ccMulCLM μ‖ := h2
    _ ≤ 1 := norm_ccMulCLM_le μ

theorem norm_mulCLM_apply_le (F K : Lp ℂ 1 μ) : ‖mulCLM μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  refine ((mulCLM μ).le_opNorm₂ F K).trans ?_
  calc ‖mulCLM μ‖ * ‖F‖ * ‖K‖
      ≤ 1 * ‖F‖ * ‖K‖ := by
        gcongr
        exact opNorm_mulCLM_le μ
    _ = ‖F‖ * ‖K‖ := by rw [one_mul]

theorem mulCLM_comm (F K : Lp ℂ 1 μ) : mulCLM μ F K = mulCLM μ K F := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      mulCLM μ F (toLpCc μ g hgc hgs) = mulCLM μ (toLpCc μ g hgc hgs) F := by
    intro g hgc hgs
    refine funext_of_dense μ (fun F => mulCLM μ F (toLpCc μ g hgc hgs))
      (fun F => mulCLM μ (toLpCc μ g hgc hgs) F)
      (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
      ((mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro f hfc hfs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g f hgc hgs hfc hfs]
    exact toLpCc_congr μ _ _ _ _ (mconv_comm μ f g)
  refine funext_of_dense μ (fun K => mulCLM μ F K) (fun K => mulCLM μ K F)
    ((mulCLM μ F).continuous) (((mulCLM μ).flip F).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

theorem mulCLM_assoc (F K H : Lp ℂ 1 μ) :
    mulCLM μ (mulCLM μ F K) H = mulCLM μ F (mulCLM μ K H) := by

  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (w : G → ℂ) (hwc : Continuous w) (hws : HasCompactSupport w),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) (toLpCc μ w hwc hws)
        = mulCLM μ (toLpCc μ f hfc hfs)
            (mulCLM μ (toLpCc μ g hgc hgs) (toLpCc μ w hwc hws)) := by
    intro f hfc hfs g hgc hgs w hwc hws
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g w hgc hgs hwc hws,
      mulCLM_toLpCc μ (mconv μ f g) w _ _ hwc hws,
      mulCLM_toLpCc μ f (mconv μ g w) hfc hfs _ _]
    exact toLpCc_congr μ _ _ _ _ (mconv_assoc μ hfc hfs hgc hgs hwc hws)

  have stepH : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g) (H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H) := by
    intro f hfc hfs g hgc hgs
    refine funext_of_dense μ
      (fun H => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H)
      (fun H => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H))
      ((mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp
        (mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro w hwc hws
    exact base f hfc hfs g hgc hgs w hwc hws

  have stepK : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (K H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H) := by
    intro f hfc hfs K H
    refine funext_of_dense μ
      (fun K => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H)
      (fun K => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H))
      ((((mulCLM μ).flip H).continuous).comp (mulCLM μ (toLpCc μ f hfc hfs)).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp (((mulCLM μ).flip H).continuous)) ?_ K
    intro g hgc hgs
    exact stepH f hfc hfs g hgc hgs H

  refine funext_of_dense μ
    (fun F => mulCLM μ (mulCLM μ F K) H) (fun F => mulCLM μ F (mulCLM μ K H))
    ((((mulCLM μ).flip H).continuous).comp (((mulCLM μ).flip K).continuous))
    (((mulCLM μ).flip (mulCLM μ K H)).continuous) ?_ F
  intro f hfc hfs
  exact stepK f hfc hfs K H

end MulCLM

section Star

theorem mstar_congr_ae {f g : G → ℂ} (h : f =ᵐ[μ] g) : mstar f =ᵐ[μ] mstar g := by
  have h2 : (f ∘ fun x : G => x⁻¹) =ᵐ[μ] (g ∘ fun x : G => x⁻¹) :=
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h2] with x hx
  simp only [mstar_apply]
  exact congrArg conj hx

def L1star (F : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  ((Lp.memLp F).mstar μ).toLp (mstar ⇑F)

theorem coeFn_L1star (F : Lp ℂ 1 μ) : ⇑(L1star μ F) =ᵐ[μ] mstar ⇑F :=
  MemLp.coeFn_toLp _

theorem L1star_congr {F : Lp ℂ 1 μ} {f : G → ℂ} (h : ⇑F =ᵐ[μ] f) :
    ⇑(L1star μ F) =ᵐ[μ] mstar f :=
  (coeFn_L1star μ F).trans (mstar_congr_ae μ h)

theorem L1star_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1star μ (toLpCc μ f hfc hfs) = toLpCc μ (mstar f) hfc.mstar hfs.mstar :=
  Lp.ext ((L1star_congr μ (coeFn_toLpCc μ f hfc hfs)).trans (coeFn_toLpCc μ _ _ _).symm)

theorem L1star_add (F K : Lp ℂ 1 μ) :
    L1star μ (F + K) = L1star μ F + L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_add F K),
    Lp.coeFn_add (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp [mstar_apply, Pi.add_apply]

theorem L1star_sub (F K : Lp ℂ 1 μ) :
    L1star μ (F - K) = L1star μ F - L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_sub F K),
    Lp.coeFn_sub (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]
  simp [mstar_apply, Pi.sub_apply]

theorem L1star_smul (c : ℂ) (F : Lp ℂ 1 μ) :
    L1star μ (c • F) = conj c • L1star μ F := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_smul c F),
    Lp.coeFn_smul (conj c) (L1star μ F), coeFn_L1star μ F] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  simp [mstar_apply, Pi.smul_apply, smul_eq_mul]

theorem L1star_L1star (F : Lp ℂ 1 μ) : L1star μ (L1star μ F) = F := by
  refine Lp.ext ?_
  have h1 : ⇑(L1star μ (L1star μ F)) =ᵐ[μ] mstar (mstar ⇑F) :=
    L1star_congr μ (coeFn_L1star μ F)
  simpa [mstar_mstar] using h1

theorem norm_L1star (F : Lp ℂ 1 μ) : ‖L1star μ F‖ = ‖F‖ := by
  rw [L1star, Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact eLpNorm_mstar μ (Lp.aestronglyMeasurable F)

theorem isometry_L1star : Isometry (L1star μ) :=
  Isometry.of_dist_eq fun F K => by
    rw [dist_eq_norm, dist_eq_norm, ← L1star_sub μ F K, norm_L1star μ]

theorem continuous_L1star : Continuous (L1star μ) :=
  (isometry_L1star μ).continuous

theorem L1star_mulCLM (F K : Lp ℂ 1 μ) :
    L1star μ (mulCLM μ F K) = mulCLM μ (L1star μ F) (L1star μ K) := by
  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g),
      L1star μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ (toLpCc μ f hfc hfs)) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro f hfc hfs g hgc hgs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, L1star_toLpCc μ (mconv μ f g) _ _,
      L1star_toLpCc μ f hfc hfs, L1star_toLpCc μ g hgc hgs,
      mulCLM_toLpCc μ (mstar f) (mstar g) _ _ _ _]
    exact toLpCc_congr μ _ _ _ _ (mstar_mconv μ f g)
  have stepF : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      L1star μ (mulCLM μ F (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro g hgc hgs
    refine funext_of_dense μ
      (fun F => L1star μ (mulCLM μ F (toLpCc μ g hgc hgs)))
      (fun F => mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)))
      ((continuous_L1star μ).comp (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous))
      ((((mulCLM μ).flip (L1star μ (toLpCc μ g hgc hgs))).continuous).comp
        (continuous_L1star μ)) ?_
    intro f hfc hfs
    exact base f hfc hfs g hgc hgs
  refine funext_of_dense μ
    (fun K => L1star μ (mulCLM μ F K)) (fun K => mulCLM μ (L1star μ F) (L1star μ K))
    ((continuous_L1star μ).comp ((mulCLM μ F).continuous))
    (((mulCLM μ (L1star μ F)).continuous).comp (continuous_L1star μ)) ?_ K
  intro g hgc hgs
  exact stepF g hgc hgs F

end Star

def L1G (μ : Measure G) : Type _ := Lp ℂ 1 μ

namespace L1G

instance : NormedAddCommGroup (L1G μ) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 1 μ))

instance : NormedSpace ℂ (L1G μ) :=
  inferInstanceAs (NormedSpace ℂ (Lp ℂ 1 μ))

instance : CompleteSpace (L1G μ) :=
  inferInstanceAs (CompleteSpace (Lp ℂ 1 μ))

def ofLp (F : Lp ℂ 1 μ) : L1G μ := F

def toLp (F : L1G μ) : Lp ℂ 1 μ := F

@[simp] theorem toLp_ofLp (F : Lp ℂ 1 μ) : toLp μ (ofLp μ F) = F := rfl
@[simp] theorem ofLp_toLp (F : L1G μ) : ofLp μ (toLp μ F) = F := rfl
@[simp] theorem norm_ofLp (F : Lp ℂ 1 μ) : ‖ofLp μ F‖ = ‖F‖ := rfl
@[simp] theorem norm_toLp (F : L1G μ) : ‖toLp μ F‖ = ‖F‖ := rfl
@[simp] theorem ofLp_add (F K : Lp ℂ 1 μ) : ofLp μ (F + K) = ofLp μ F + ofLp μ K := rfl
@[simp] theorem ofLp_sub (F K : Lp ℂ 1 μ) : ofLp μ (F - K) = ofLp μ F - ofLp μ K := rfl
@[simp] theorem ofLp_smul (c : ℂ) (F : Lp ℂ 1 μ) : ofLp μ (c • F) = c • ofLp μ F := rfl
@[simp] theorem toLp_add (F K : L1G μ) : toLp μ (F + K) = toLp μ F + toLp μ K := rfl
@[simp] theorem toLp_sub (F K : L1G μ) : toLp μ (F - K) = toLp μ F - toLp μ K := rfl
@[simp] theorem toLp_smul (c : ℂ) (F : L1G μ) : toLp μ (c • F) = c • toLp μ F := rfl

instance : NonUnitalNormedCommRing (L1G μ) :=
  let base : NormedAddCommGroup (L1G μ) := inferInstanceAs (NormedAddCommGroup (L1G μ))
  { base with
    mul := fun F K => ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
    left_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (toLp μ F) (toLp μ K + toLp μ H)) = _
      rw [map_add]
      rfl
    right_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (toLp μ F + toLp μ K) (toLp μ H)) = _
      rw [map_add, add_apply]
      rfl
    zero_mul := fun F => by
      show ofLp μ (mulCLM μ 0 (toLp μ F)) = 0
      rw [map_zero, zero_apply]
      rfl
    mul_zero := fun F => by
      show ofLp μ (mulCLM μ (toLp μ F) 0) = 0
      rw [map_zero]
      rfl
    mul_assoc := fun F K H => by
      show ofLp μ (mulCLM μ (mulCLM μ (toLp μ F) (toLp μ K)) (toLp μ H)) = _
      rw [mulCLM_assoc μ]
      rfl
    mul_comm := fun F K => congrArg (ofLp μ) (mulCLM_comm μ (toLp μ F) (toLp μ K))
    norm_mul_le := fun F K => norm_mulCLM_apply_le μ (toLp μ F) (toLp μ K) }

theorem mul_def (F K : L1G μ) : F * K = ofLp μ (mulCLM μ (toLp μ F) (toLp μ K)) := rfl

@[simp] theorem toLp_mul (F K : L1G μ) :
    toLp μ (F * K) = mulCLM μ (toLp μ F) (toLp μ K) := rfl

instance : IsScalarTower ℂ (L1G μ) (L1G μ) where
  smul_assoc c F K := by
    show ofLp μ (mulCLM μ (c • toLp μ F) (toLp μ K))
      = c • ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
    rw [map_smul, smul_apply]
    rfl

instance : SMulCommClass ℂ (L1G μ) (L1G μ) where
  smul_comm c F K := by
    show c • ofLp μ (mulCLM μ (toLp μ F) (toLp μ K))
      = ofLp μ (mulCLM μ (toLp μ F) (c • toLp μ K))
    rw [(mulCLM μ (toLp μ F)).map_smul]
    rfl

instance : StarRing (L1G μ) where
  star F := ofLp μ (L1star μ (toLp μ F))
  star_involutive F := congrArg (ofLp μ) (L1star_L1star μ (toLp μ F))
  star_mul F K := by
    show ofLp μ (L1star μ (mulCLM μ (toLp μ F) (toLp μ K)))
      = ofLp μ (mulCLM μ (L1star μ (toLp μ K)) (L1star μ (toLp μ F)))
    rw [L1star_mulCLM μ, mulCLM_comm μ]
  star_add F K := congrArg (ofLp μ) (L1star_add μ (toLp μ F) (toLp μ K))

theorem star_def (F : L1G μ) : star F = ofLp μ (L1star μ (toLp μ F)) := rfl

instance : StarModule ℂ (L1G μ) where
  star_smul c F := by
    show ofLp μ (L1star μ (c • toLp μ F)) = star c • ofLp μ (L1star μ (toLp μ F))
    rw [L1star_smul μ]
    rfl

theorem norm_star (F : L1G μ) : ‖star F‖ = ‖F‖ :=
  norm_L1star μ (toLp μ F)

instance : NormedStarGroup (L1G μ) :=
  ⟨fun F => le_of_eq (norm_star μ F)⟩

end L1G

section ApproximateIdentity

theorem exists_bump_mconv_close (v : G → ℂ) (hv : Continuous v)
    (hv' : HasCompactSupport v) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ h : G → ℝ, Continuous h → HasCompactSupport h →
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ∫ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ ≤ ε := by
  obtain ⟨C, hCcomp, hCmem⟩ := exists_compact_mem_nhds (1 : G)
  set V : Lp ℂ 1 μ := toLpCc μ v hv hv' with hVdef
  set φ : G → ℝ := fun y => ‖translateLp μ 1 y V - V‖ with hφdef
  have hφcont : Continuous φ :=
    ((continuous_translateLp μ 1 ENNReal.one_ne_top V).sub continuous_const).norm
  have hφ1 : φ 1 = 0 := by
    simp only [hφdef, translateLp_one, sub_self, norm_zero]

  have hφeq : ∀ y : G, ∫ x, ‖v (y⁻¹ * x) - v x‖ ∂μ = φ y := by
    intro y
    have h2 : ⇑(translateLp μ 1 y V) =ᵐ[μ] mtranslate y v :=
      (coeFn_translateLp μ 1 y V).trans
        ((measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp
          (coeFn_toLpCc μ v hv hv'))
    simp only [hφdef]
    rw [L1.norm_eq_integral_norm]
    refine (integral_congr_ae ?_).symm
    filter_upwards [Lp.coeFn_sub (translateLp μ 1 y V) V, h2, coeFn_toLpCc μ v hv hv']
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
    rfl
  refine ⟨interior C ∩ {y | φ y < ε},
    inter_mem (interior_mem_nhds.mpr hCmem)
      ((isOpen_lt hφcont continuous_const).mem_nhds (by simp [hφ1, hε])), ?_⟩
  intro h hc hs h0 hsupp hint
  have hsuppC : tsupport h ⊆ C :=
    hsupp.trans (inter_subset_left.trans interior_subset)
  have hsuppφ : ∀ y ∈ tsupport h, φ y < ε := fun y hy => (hsupp hy).2
  have hcℂ : Continuous fun y => ((h y : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
  have hsℂ : HasCompactSupport fun y => ((h y : ℝ) : ℂ) :=
    hs.comp_left Complex.ofReal_zero
  have hintℂ : ∫ y, ((h y : ℝ) : ℂ) ∂μ = 1 := by
    have h1 : ∫ y, ((h y : ℝ) : ℂ) ∂μ = ((∫ y, h y ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h1, hint, Complex.ofReal_one]

  have hdiff_int : Integrable (fun x => ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖) μ :=
    (((hcℂ.mconv μ hsℂ hv hv').sub hv).integrable_of_hasCompactSupport
      ((hsℂ.mconv μ hv').sub hv')).norm

  have hWc : Continuous (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) :=
    (hc.comp continuous_snd).mul
      ((hv.comp (continuous_snd.inv.mul continuous_fst)).sub (hv.comp continuous_fst)).norm
  have hWsupp : HasCompactSupport (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hCcomp.mul hv'.isCompact).union hv'.isCompact).prod hs.isCompact) ?_
    rintro ⟨x, y⟩ hp
    have hp' : h y * ‖v (y⁻¹ * x) - v x‖ ≠ 0 := hp
    have hy : y ∈ tsupport h :=
      subset_tsupport h (mem_support.mpr (left_ne_zero_of_mul hp'))
    have hvxne : v (y⁻¹ * x) - v x ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hp' (by rw [h0, norm_zero])
    refine Set.mem_prod.mpr ⟨?_, hy⟩
    by_cases hx : v x = 0
    · left
      have hne : v (y⁻¹ * x) ≠ 0 := fun h0 => hvxne (by rw [h0, hx, sub_zero])
      have hmem : y⁻¹ * x ∈ tsupport v := subset_tsupport v (mem_support.mpr hne)
      have hprod := Set.mul_mem_mul (hsuppC hy) hmem
      rwa [mul_inv_cancel_left] at hprod
    · right
      exact subset_tsupport v (mem_support.mpr hx)

  have hpt : ∀ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖
      ≤ ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ := by
    intro x
    have hint1 : Integrable (fun y => ((h y : ℝ) : ℂ) * v (y⁻¹ * x)) μ :=
      integrable_mconv_integrand μ hcℂ hsℂ hv x
    have hint2 : Integrable (fun y => ((h y : ℝ) : ℂ) * v x) μ :=
      (hcℂ.integrable_of_hasCompactSupport hsℂ).mul_const (v x)
    have hvx : v x = ∫ y, ((h y : ℝ) : ℂ) * v x ∂μ := by
      rw [integral_mul_const, hintℂ, one_mul]
    have hdiff : mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x
        = ∫ y, ((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x) ∂μ := by
      rw [mconv_apply]
      conv_lhs => rw [hvx]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    show ‖((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x)‖ = h y * ‖v (y⁻¹ * x) - v x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 y)]

  have hinner : ∀ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ = h y * φ y := by
    intro y
    rw [integral_const_mul, hφeq y]
  have hle : ∀ y, h y * φ y ≤ h y * ε := by
    intro y
    rcases eq_or_ne (h y) 0 with hy | hy
    · simp [hy]
    · have hymem : y ∈ tsupport h := subset_tsupport h (mem_support.mpr hy)
      exact mul_le_mul_of_nonneg_left (hsuppφ y hymem).le (h0 y)
  have hint_left : Integrable (fun y => h y * φ y) μ :=
    (integrable_integral_left hWc hWsupp).congr (Eventually.of_forall hinner)
  have hint_right : Integrable (fun y => h y * ε) μ :=
    (hc.integrable_of_hasCompactSupport hs).mul_const ε
  calc ∫ x, ‖mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ
      ≤ ∫ x, ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_mono hdiff_int (integrable_integral_right hWc hWsupp) hpt
    _ = ∫ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hWc hWsupp
    _ = ∫ y, h y * φ y ∂μ := integral_congr_ae (Eventually.of_forall hinner)
    _ ≤ ∫ y, h y * ε ∂μ := integral_mono hint_left hint_right hle
    _ = ε := by rw [integral_mul_const, hint, one_mul]

namespace L1G

def bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) : L1G μ :=
  ofLp μ (toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero))

theorem norm_bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∫ x, h x ∂μ = 1) : ‖bump μ h hc hs‖ = 1 := by
  show ‖toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero)‖ = 1
  rw [norm_toLpCc]
  calc ∫ x, ‖((h x : ℝ) : ℂ)‖ ∂μ
      = ∫ x, h x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ‖((h x : ℝ) : ℂ)‖ = h x
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    _ = 1 := h1

theorem exists_bump_mul_close (F : L1G μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h),
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ‖bump μ h hc hs * F - F‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨v, hvc, hvs, -, hv⟩ := exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp (toLp μ F))) hε3
  obtain ⟨U, hU, hUprop⟩ := exists_bump_mconv_close μ v hvc hvs hε3
  refine ⟨U, hU, ?_⟩
  intro h hc hs h0 hsupp hint

  set Bp : Lp ℂ 1 μ := toLpCc μ (fun y => ((h y : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hc) (hs.comp_left Complex.ofReal_zero) with hBpdef
  set Fp : Lp ℂ 1 μ := toLp μ F with hFpdef
  set Vp : Lp ℂ 1 μ := toLpCc μ v hvc hvs with hVpdef
  have hBnorm : ‖Bp‖ = 1 := norm_bump μ h hc hs h0 hint
  have hFV : ‖Fp - Vp‖ ≤ ε / 3 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hVpdef, hx]
  have hBV : ‖mulCLM μ Bp Vp - Vp‖ ≤ ε / 3 := by
    rw [hBpdef, hVpdef,
      mulCLM_toLpCc μ (fun y => ((h y : ℝ) : ℂ)) v _ _ hvc hvs, norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hUprop h hc hs h0 hsupp hint)
    filter_upwards [coeFn_toLpCc μ (mconv μ (fun y => ((h y : ℝ) : ℂ)) v) _ _,
      coeFn_toLpCc μ v hvc hvs] with x h1 h2
    rw [h1, h2]
  show ‖mulCLM μ Bp Fp - Fp‖ ≤ ε
  have hdecomp : mulCLM μ Bp Fp - Fp
      = mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp) := by
    rw [map_sub]
    abel
  calc ‖mulCLM μ Bp Fp - Fp‖
      = ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp)‖ := by rw [hdecomp]
    _ ≤ ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp)‖ + ‖Vp - Fp‖ := norm_add_le _ _
    _ ≤ ‖mulCLM μ Bp (Fp - Vp)‖ + ‖mulCLM μ Bp Vp - Vp‖ + ‖Vp - Fp‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖Bp‖ * ‖Fp - Vp‖ + (ε / 3) + (ε / 3) :=
        add_le_add (add_le_add (norm_mulCLM_apply_le μ Bp (Fp - Vp)) hBV)
          (by rw [norm_sub_rev]; exact hFV)
    _ ≤ 1 * (ε / 3) + (ε / 3) + (ε / 3) := by
        rw [hBnorm, one_mul, one_mul]
        exact add_le_add (add_le_add hFV le_rfl) le_rfl
    _ = ε := by ring

end L1G

end ApproximateIdentity

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function Real Set Topology

namespace Circle

theorem closure_centeredArc {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    closure (centeredArc r) = {z : Circle | |Complex.arg z| ≤ r} := by
  have himg : Circle.exp '' Icc (-r) r = {z : Circle | |Complex.arg z| ≤ r} := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rcases eq_or_lt_of_le ((neg_le_neg hrπ).trans ht1) with heq | hlt
      · have hrpi : π ≤ r := by rw [← heq] at ht1; linarith
        have hexp : Circle.exp t = Circle.exp π := by
          rw [← heq, show -π = π - 2 * π by ring, Circle.exp_sub_two_pi]
        simp only [Set.mem_setOf_eq, hexp,
          Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
        rw [abs_of_nonneg Real.pi_nonneg]
        linarith
      · simp only [Set.mem_setOf_eq, Circle.arg_exp hlt (ht2.trans hrπ)]
        exact abs_le.mpr ⟨ht1, ht2⟩
    · intro hz
      exact ⟨Complex.arg z, abs_le.mp hz, Circle.exp_arg z⟩
  rw [← himg]
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono fun t ht ↦ ?_)
      ((isCompact_Icc.image Circle.exp.continuous).isClosed)) ?_
  · exact abs_le.mp ht.le
  · rw [show Icc (-r) r = closure (Ioo (-r) r) from (closure_Ioo (by linarith)).symm]
    refine (image_closure_subset_closure_image Circle.exp.continuous).trans (closure_mono ?_)
    exact Set.image_mono fun t ht ↦ abs_lt.mpr ⟨ht.1, ht.2⟩

theorem mem_closure_centeredArc {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) {z : Circle} :
    z ∈ closure (centeredArc r) ↔ |Complex.arg z| ≤ r := by
  rw [closure_centeredArc hr hrπ]
  exact Iff.rfl

theorem abs_arg_le_div_of_pow_mem_centeredArc {z : Circle} {m : ℕ} (hm : 0 < m)
    (h : ∀ k, 1 ≤ k → k ≤ m → z ^ k ∈ closure (Circle.centeredArc (π / 4))) :
    |Complex.arg z| ≤ π / (4 * m) := by
  have hπ := Real.pi_pos
  have hmem : ∀ k, 1 ≤ k → k ≤ m → |Complex.arg ((z ^ k : Circle) : ℂ)| ≤ π / 4 := fun k h1 h2 ↦
    (mem_closure_centeredArc (by positivity) (by linarith)).mp (h k h1 h2)
  have h1 : |Complex.arg (z : ℂ)| ≤ π / 4 := by simpa using hmem 1 le_rfl hm
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ m → (k : ℝ) * |Complex.arg (z : ℂ)| ≤ π / 4 := by
    intro k
    induction k with
    | zero => exact fun hk ↦ absurd hk (by omega)
    | succ n ih =>
      intro _ hnm
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h1
      · have hih : (n : ℝ) * |Complex.arg (z : ℂ)| ≤ π / 4 := ih hn (Nat.le_of_succ_le hnm)
        have hcast : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have habs : |((n : ℝ) + 1) * Complex.arg (z : ℂ)| ≤ π / 2 := by
          rw [abs_mul, abs_of_nonneg hcast, add_mul, one_mul]
          linarith
        obtain ⟨hb1, hb2⟩ := abs_le.mp habs
        have hzpow : (z ^ (n + 1) : Circle)
            = Circle.exp (((n : ℝ) + 1) * Complex.arg (z : ℂ)) := by
          rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ← nsmul_eq_mul,
            Circle.exp_nsmul, Circle.exp_arg]
        have harg : Complex.arg ((z ^ (n + 1) : Circle) : ℂ)
            = ((n : ℝ) + 1) * Complex.arg (z : ℂ) := by
          rw [hzpow]
          exact Circle.arg_exp (by linarith) (by linarith)
        have hle := hmem (n + 1) (by omega) hnm
        rw [harg, abs_mul, abs_of_nonneg hcast] at hle
        calc ((n + 1 : ℕ) : ℝ) * |Complex.arg (z : ℂ)|
            = ((n : ℝ) + 1) * |Complex.arg (z : ℂ)| := by push_cast; ring
          _ ≤ π / 4 := hle
  have hfin := key m hm le_rfl
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (m : ℝ))]
  calc |Complex.arg (z : ℂ)| * (4 * (m : ℝ))
      = 4 * ((m : ℝ) * |Complex.arg (z : ℂ)|) := by ring
    _ ≤ 4 * (π / 4) := by linarith
    _ = π := by ring

theorem norm_coe_sub_one_le_abs_arg (z : Circle) :
    ‖(z : ℂ) - 1‖ ≤ |Complex.arg z| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg (z : ℂ))
  rwa [mul_comm, ← Circle.coe_exp, Circle.exp_arg, Real.norm_eq_abs] at h

end Circle

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

instance : ContinuousEvalConst (PontryaginDual G) G Circle :=
  inferInstanceAs (ContinuousEvalConst (G →ₜ* Circle) G Circle)

def polar (S : Set G) : Set (PontryaginDual G) :=
  {χ | ∀ x ∈ S, χ x ∈ closure (Circle.centeredArc (π / 4))}

@[simp]
theorem mem_polar {S : Set G} {χ : PontryaginDual G} :
    χ ∈ polar S ↔ ∀ x ∈ S, χ x ∈ closure (Circle.centeredArc (π / 4)) :=
  Iff.rfl

theorem one_mem_polar (S : Set G) : (1 : PontryaginDual G) ∈ polar S := by
  intro x _
  rw [one_apply]
  refine subset_closure ((Circle.mem_centeredArc (by linarith [Real.pi_pos])).mpr ?_)
  simpa using (by positivity : (0 : ℝ) < π / 4)

theorem polar_anti {S T : Set G} (h : S ⊆ T) : polar T ⊆ polar S :=
  fun _ hχ x hx ↦ hχ x (h hx)

theorem isClosed_polar (S : Set G) : IsClosed (polar S) := by
  have : polar S = ⋂ x ∈ S,
      (fun χ : PontryaginDual G ↦ χ x) ⁻¹' closure (Circle.centeredArc (π / 4)) := by
    ext χ
    simp only [mem_polar, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isClosed_biInter fun x _ ↦ isClosed_closure.preimage (continuous_eval_const x)

private theorem equicontinuousAt_one_polar [IsTopologicalGroup G] {U : Set G}
    (hU : U ∈ nhds (1 : G)) :
    EquicontinuousAt
      (fun f : {f : G →* Circle | ∀ x ∈ U, f x ∈ closure (Circle.centeredArc (π / 4))} ↦
        (f : G → Circle)) 1 := by
  rw [Circle.hasBasis_centeredArc_div_two_pow.uniformity_of_nhds_one.equicontinuousAt_iff_right]
  refine fun n _ ↦ ?_
  have hV : (⋂ k ∈ Finset.Icc 1 (2 ^ (n + 1)), (· ^ k) ⁻¹' U) ∈ nhds (1 : G) := by
    rw [Filter.biInter_finset_mem]
    exact fun k _ ↦ (continuous_pow k).continuousAt.preimage_mem_nhds (by rwa [one_pow])
  refine Filter.eventually_iff_exists_mem.mpr ⟨_, hV, fun y hy ⟨f, hf⟩ ↦ ?_⟩
  change f y / f 1 ∈ Circle.centeredArc (π / 2 ^ (n + 1))
  rw [_root_.map_one, div_one,
    Circle.mem_centeredArc (div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two))]
  have hpow : ∀ k, 1 ≤ k → k ≤ 2 ^ (n + 1) →
      f y ^ k ∈ closure (Circle.centeredArc (π / 4)) := by
    intro k hk1 hk2
    rw [← map_pow]
    exact hf _ (Set.mem_iInter₂.mp hy k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))
  calc |Complex.arg (f y : ℂ)|
      ≤ π / (4 * ((2 ^ (n + 1) : ℕ) : ℝ)) :=
        Circle.abs_arg_le_div_of_pow_mem_centeredArc (by positivity) hpow
    _ < π / 2 ^ (n + 1) := by
        have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        apply div_lt_div_of_pos_left Real.pi_pos h2
        push_cast
        linarith

theorem isCompact_polar [IsTopologicalGroup G] {U : Set G} (hU : U ∈ nhds (1 : G)) :
    IsCompact (polar U) := by
  have h := equicontinuous_of_equicontinuousAt_one _ (equicontinuousAt_one_polar hU)
  let S1 : Set (G →* Circle) :=
    {f | ∀ x ∈ U, f x ∈ closure (Circle.centeredArc (π / 4))}
  replace h : Equicontinuous ((↑) : S1 → G → Circle) := h
  let S2 : Set (PontryaginDual G) := polar U
  let S3 : Set C(G, Circle) := ContinuousMonoidHom.toContinuousMap '' S2
  let S4 : Set (G → Circle) := (↑) '' S3
  have hS4 : S4 = (↑) '' S1 := by
    ext u
    constructor
    · rintro ⟨-, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, h.continuous ⟨f, hf⟩⟩, ⟨⟨f, h.continuous ⟨f, hf⟩⟩, hf, rfl⟩, rfl⟩
  replace h : Equicontinuous ((↑) : S3 → G → Circle) := by
    rw [equicontinuous_iff_range, ← Set.image_eq_range] at h ⊢
    rwa [← hS4] at h
  replace hS4 : S4 = Set.pi U (fun _ ↦ closure (Circle.centeredArc (π / 4))) ∩
      Set.range ((↑) : (G →* Circle) → G → Circle) := by
    simp_rw [hS4, Set.ext_iff, Set.mem_image, S1, Set.mem_setOf_eq]
    exact fun u ↦ ⟨fun ⟨g, hg, hu⟩ ↦ hu ▸ ⟨hg, g, rfl⟩, fun ⟨hg, g, hu⟩ ↦ ⟨g, hu ▸ hg, hu⟩⟩
  replace hS4 : IsClosed S4 :=
    hS4.symm ▸ (isClosed_set_pi fun _ _ ↦ isClosed_closure).inter
      (MonoidHom.isClosed_range_coe G Circle)
  exact (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).isCompact_iff.mpr
    (ArzelaAscoli.isCompact_of_equicontinuous S3 hS4.isCompact h)

theorem hasBasis_nhds_one :
    (nhds (1 : PontryaginDual G)).HasBasis
      (fun p : Set G × ℝ ↦ IsCompact p.1 ∧ 0 < p.2 ∧ p.2 ≤ π)
      (fun p ↦ {χ | ∀ x ∈ p.1, χ x ∈ Circle.centeredArc p.2}) := by
  rw [Filter.hasBasis_iff]
  intro t
  constructor
  · intro ht
    have hcomap := (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).basis_nhds
      (x := (1 : PontryaginDual G))
      (nhds_basis_uniformity' ContinuousMap.hasBasis_compactConvergenceUniformity)
    obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ := hcomap.mem_iff.mp ht
    obtain ⟨n, -, hn⟩ := Circle.hasBasis_centeredArc_div_two_pow.mem_iff.mp
      (UniformSpace.ball_mem_nhds (1 : Circle) hV)
    exact ⟨(K, π / 2 ^ (n + 1)),
      ⟨hK, by positivity, div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two)⟩,
      fun χ hχ ↦ hsub fun x hx ↦ hn (hχ x hx)⟩
  · rintro ⟨⟨K, r⟩, ⟨hK, hr, hrπ⟩, hsub⟩
    refine Filter.mem_of_superset ?_ hsub
    have hopen : IsOpen {χ : PontryaginDual G | ∀ x ∈ K, χ x ∈ Circle.centeredArc r} :=
      isOpen_induced (ContinuousMap.isOpen_setOf_mapsTo hK (Circle.isOpen_centeredArc r))
    refine hopen.mem_nhds fun x hx ↦ ?_
    rw [Circle.mem_centeredArc hrπ]
    simpa using hr

theorem hasBasis_nhds [IsTopologicalGroup G] (χ₀ : PontryaginDual G) :
    (nhds χ₀).HasBasis
      (fun p : Set G × ℝ ↦ IsCompact p.1 ∧ 0 < p.2 ∧ p.2 ≤ π)
      (fun p ↦ {χ | ∀ x ∈ p.1, χ x / χ₀ x ∈ Circle.centeredArc p.2}) := by
  have h := (hasBasis_nhds_one (G := G)).comap (· * χ₀⁻¹)
  rw [nhds_translation_mul_inv] at h
  refine h.to_hasBasis (fun p hp ↦ ⟨p, hp, fun χ hχ x hx ↦ ?_⟩)
    (fun p hp ↦ ⟨p, hp, fun χ hχ x hx ↦ ?_⟩)
  · have h' := hχ x hx
    rwa [div_eq_mul_inv] at h'
  · rw [div_eq_mul_inv]
    exact hχ x hx

theorem eventually_mem_centeredArc {K : Set G} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) (hrπ : r ≤ π) :
    ∀ᶠ χ in nhds (1 : PontryaginDual G), ∀ x ∈ K, χ x ∈ Circle.centeredArc r :=
  hasBasis_nhds_one.mem_of_mem (i := (K, r)) ⟨hK, hr, hrπ⟩

theorem eventually_uniform_arc {K : Set G} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) (hrπ : r ≤ π) :
    ∀ᶠ χ in nhds (1 : PontryaginDual G), ∀ x ∈ K, ‖(χ x : ℂ) - 1‖ < r := by
  filter_upwards [eventually_mem_centeredArc hK hr hrπ] with χ hχ x hx
  exact (Circle.norm_coe_sub_one_le_abs_arg (χ x)).trans_lt
    ((Circle.mem_centeredArc hrπ).mp (hχ x hx))

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Real Set Topology
open scoped ComplexConjugate ENNReal

namespace Circle

theorem sqrt_two_div_two_le_norm_coe_sub_one {z : Circle}
    (hz : π / 4 ≤ |Complex.arg (z : ℂ)|) :
    Real.sqrt 2 / 2 ≤ ‖(z : ℂ) - 1‖ := by
  obtain ⟨t, ht1, ht2, rfl⟩ : ∃ t : ℝ, -π < t ∧ t ≤ π ∧ Circle.exp t = z :=
    ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Circle.exp_arg z⟩
  rw [Circle.arg_exp ht1 ht2] at hz
  rw [Circle.coe_exp]
  have hcos : Real.cos t ≤ Real.sqrt 2 / 2 := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (abs_le.mpr ⟨ht1.le, ht2⟩) hz
  have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq t, Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt 2 - 3 / 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end Circle

namespace PontryaginDual

section DualHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

theorem norm_coe_sub_coe (χ χ₀ : PontryaginDual G) (x : G) :
    ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ = ‖((χ / χ₀) x : ℂ) - 1‖ := by
  have hsplit : (χ x : ℂ) - (χ₀ x : ℂ) = (((χ / χ₀) x : ℂ) - 1) * (χ₀ x : ℂ) := by
    have hdiv : (χ / χ₀) x = χ x / χ₀ x := rfl
    rw [hdiv, Circle.coe_div, sub_mul, one_mul,
      div_mul_cancel₀ _ (Circle.coe_ne_zero (χ₀ x))]
  rw [hsplit, norm_mul, Circle.norm_coe, mul_one]

end DualHelpers

section Def

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

def fourierTransform (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

theorem fourierTransform_apply (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ f χ = ∫ x, f x * conj (χ x : ℂ) ∂μ := rfl

theorem fourierTransform_congr_ae {μ : Measure G} {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    fourierTransform μ f = fourierTransform μ g := by
  funext χ
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem fourierTransform_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) :
    fourierTransform μ (c • f) = c • fourierTransform μ f := by
  funext χ
  calc fourierTransform μ (c • f) χ
      = ∫ x, c * (f x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [mul_assoc]
    _ = c * fourierTransform μ f χ := integral_const_mul _ _
    _ = (c • fourierTransform μ f) χ := rfl

theorem norm_fourierTransform_le (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    ‖fourierTransform μ f χ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  rw [fourierTransform_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

end Def

section Haar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

variable {f g : G → ℂ}

theorem _root_.MeasureTheory.Integrable.mul_conj_char (hf : Integrable f μ)
    (χ : PontryaginDual G) : Integrable (fun x => f x * conj (χ x : ℂ)) μ :=
  hf.mul_bdd (c := 1)
    ((Complex.continuous_conj.comp
      (continuous_induced_dom.comp (map_continuous χ))).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [RCLike.norm_conj, Circle.norm_coe])

theorem fourierTransform_add (hf : Integrable f μ) (hg : Integrable g μ) :
    fourierTransform μ (f + g) = fourierTransform μ f + fourierTransform μ g := by
  funext χ
  calc fourierTransform μ (f + g) χ
      = ∫ x, (f x * conj (χ x : ℂ) + g x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, add_mul]
    _ = fourierTransform μ f χ + fourierTransform μ g χ :=
        integral_add (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
    _ = (fourierTransform μ f + fourierTransform μ g) χ := rfl

theorem fourierTransform_sub (hf : Integrable f μ) (hg : Integrable g μ) :
    fourierTransform μ (f - g) = fourierTransform μ f - fourierTransform μ g := by
  funext χ
  calc fourierTransform μ (f - g) χ
      = ∫ x, (f x * conj (χ x : ℂ) - g x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, sub_mul]
    _ = fourierTransform μ f χ - fourierTransform μ g χ :=
        integral_sub (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
    _ = (fourierTransform μ f - fourierTransform μ g) χ := rfl

theorem norm_fourierTransform_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (χ : PontryaginDual G) :
    ‖fourierTransform μ f χ - fourierTransform μ g χ‖ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  have hsub : ∫ x, (f x - g x) * conj (χ x : ℂ) ∂μ
      = fourierTransform μ f χ - fourierTransform μ g χ :=
    calc ∫ x, (f x - g x) * conj (χ x : ℂ) ∂μ
        = ∫ x, (f x * conj (χ x : ℂ) - g x * conj (χ x : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          ring
      _ = fourierTransform μ f χ - fourierTransform μ g χ :=
          integral_sub (hf.mul_conj_char μ χ) (hg.mul_conj_char μ χ)
  rw [← hsub]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

theorem fourierTransform_mstar (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ (mstar f) χ = conj (fourierTransform μ f χ) := by
  calc fourierTransform μ (mstar f) χ
      = ∫ x, conj (f x⁻¹ * conj (χ x⁻¹ : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [mstar_apply, _root_.map_mul, map_inv, Circle.coe_inv_eq_conj, RCLike.conj_conj]
    _ = ∫ x, conj (f x * conj (χ x : ℂ)) ∂μ :=
        integral_inv_eq_self (fun x => conj (f x * conj (χ x : ℂ))) μ
    _ = conj (fourierTransform μ f χ) := integral_conj

theorem fourierTransform_mtranslate (f : G → ℂ) (a : G) (χ : PontryaginDual G) :
    fourierTransform μ (mtranslate a f) χ = conj (χ a : ℂ) * fourierTransform μ f χ := by
  calc fourierTransform μ (mtranslate a f) χ
      = ∫ x, f (a⁻¹ * (a * x)) * conj (χ (a * x) : ℂ) ∂μ :=
        (integral_mul_left_eq_self (fun x => f (a⁻¹ * x) * conj (χ x : ℂ)) a).symm
    _ = ∫ x, conj (χ a : ℂ) * (f x * conj (χ x : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [inv_mul_cancel_left, _root_.map_mul, Circle.coe_mul]
        ring
    _ = conj (χ a : ℂ) * fourierTransform μ f χ := integral_const_mul _ _

theorem fourierTransform_mul_char (f : G → ℂ) (η χ : PontryaginDual G) :
    fourierTransform μ (fun x => f x * (η x : ℂ)) χ = fourierTransform μ f (χ / η) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f x * (η x : ℂ) * conj (χ x : ℂ) = f x * conj ((χ / η) x : ℂ)
  have hkey : conj (((χ / η) x : Circle) : ℂ) = conj (χ x : ℂ) * (η x : ℂ) := by
    have hdiv : (χ / η) x = χ x / η x := rfl
    rw [hdiv, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    congr 1
    rw [inv_div, div_eq_mul_inv, mul_comm]
  rw [hkey]
  ring

theorem fourierTransform_mconv (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) (χ : PontryaginDual G) :
    fourierTransform μ (mconv μ f g) χ = fourierTransform μ f χ * fourierTransform μ g χ := by
  have hχcont : Continuous fun x : G => conj (χ x : ℂ) :=
    Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ))
  have hkc : Continuous (uncurry fun x y : G => f y * g (y⁻¹ * x) * conj (χ x : ℂ)) :=
    (mconv_kernel_continuous hf hg).mul (hχcont.comp continuous_fst)
  have hks : HasCompactSupport (uncurry fun x y : G => f y * g (y⁻¹ * x) * conj (χ x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf'.isCompact.mul hg'.isCompact).prod hf'.isCompact) fun p hp => ?_
    have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
    exact mconv_kernel_support_subset hp'
  calc fourierTransform μ (mconv μ f g) χ
      = ∫ x, ∫ y, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ x, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hkc hks
    _ = ∫ y, f y * conj (χ y : ℂ) * fourierTransform μ g χ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        calc ∫ x, f y * g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ
            = ∫ x, f y * (g (y⁻¹ * x) * conj (χ x : ℂ)) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              ring
          _ = f y * ∫ x, g (y⁻¹ * x) * conj (χ x : ℂ) ∂μ := integral_const_mul _ _
          _ = f y * fourierTransform μ (mtranslate y g) χ := rfl
          _ = f y * (conj (χ y : ℂ) * fourierTransform μ g χ) := by
              rw [fourierTransform_mtranslate μ g y χ]
          _ = f y * conj (χ y : ℂ) * fourierTransform μ g χ := by ring
    _ = (∫ y, f y * conj (χ y : ℂ) ∂μ) * fourierTransform μ g χ := integral_mul_const _ _
    _ = fourierTransform μ f χ * fourierTransform μ g χ := rfl

theorem continuous_fourierTransform (hf : Integrable f μ) :
    Continuous (fourierTransform μ f) := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  have key : Tendsto (fourierTransform μ f) (nhds χ₀)
      (nhds (fourierTransform μ f χ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨v, hvc, hvs, hvi, hvclose⟩ :=
      exists_hasCompactSupport_integral_norm_sub_le hf
        (show (0 : ℝ) < ε / 4 by linarith)
    set I : ℝ := ∫ x, ‖v x‖ ∂μ with hIdef
    have hI0 : (0 : ℝ) ≤ I := integral_nonneg fun x => norm_nonneg _
    have hden : (0 : ℝ) < 4 * (I + 1) := by linarith
    set r : ℝ := min π (ε / (4 * (I + 1))) with hrdef
    have hrpos : 0 < r := lt_min Real.pi_pos (div_pos hε hden)
    have hrπ : r ≤ π := min_le_left _ _
    have hdiv : Tendsto (fun χ : PontryaginDual G => χ / χ₀) (nhds χ₀) (nhds 1) := by
      have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
        continuous_id.div' continuous_const
      have h2 := hc.tendsto χ₀
      rwa [div_self'] at h2
    filter_upwards [hdiv.eventually
      (PontryaginDual.eventually_uniform_arc hvs.isCompact hrpos hrπ)] with χ hχ
    rw [dist_eq_norm]
    have h1 : ‖fourierTransform μ f χ - fourierTransform μ v χ‖ ≤ ε / 4 :=
      (norm_fourierTransform_sub_le μ hf hvi χ).trans hvclose
    have hvclose' : ∫ x, ‖v x - f x‖ ∂μ ≤ ε / 4 := by
      have heq : ∫ x, ‖v x - f x‖ ∂μ = ∫ x, ‖f x - v x‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)
      rw [heq]
      exact hvclose
    have h3 : ‖fourierTransform μ v χ₀ - fourierTransform μ f χ₀‖ ≤ ε / 4 :=
      (norm_fourierTransform_sub_le μ hvi hf χ₀).trans hvclose'
    have h2 : ‖fourierTransform μ v χ - fourierTransform μ v χ₀‖ ≤ r * I := by
      have hsub : ∫ x, v x * (conj (χ x : ℂ) - conj (χ₀ x : ℂ)) ∂μ
          = fourierTransform μ v χ - fourierTransform μ v χ₀ :=
        calc ∫ x, v x * (conj (χ x : ℂ) - conj (χ₀ x : ℂ)) ∂μ
            = ∫ x, (v x * conj (χ x : ℂ) - v x * conj (χ₀ x : ℂ)) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              ring
          _ = fourierTransform μ v χ - fourierTransform μ v χ₀ :=
              integral_sub (hvi.mul_conj_char μ χ) (hvi.mul_conj_char μ χ₀)
      have hIeq : r * I = ∫ x, r * ‖v x‖ ∂μ := (integral_const_mul _ _).symm
      rw [← hsub, hIeq]
      refine norm_integral_le_of_norm_le (hvi.norm.const_mul r)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : x ∈ tsupport v
      · have hb : ‖conj (χ x : ℂ) - conj (χ₀ x : ℂ)‖ ≤ r := by
          rw [← map_sub, RCLike.norm_conj, PontryaginDual.norm_coe_sub_coe]
          exact (hχ x hx).le
        calc ‖v x‖ * ‖conj (χ x : ℂ) - conj (χ₀ x : ℂ)‖
            ≤ ‖v x‖ * r := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = r * ‖v x‖ := mul_comm _ _
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    have hrI : r * I < ε / 4 := by
      have hr2 : r ≤ ε / (4 * (I + 1)) := min_le_right _ _
      have h4 : r * I ≤ ε / (4 * (I + 1)) * I := mul_le_mul_of_nonneg_right hr2 hI0
      have h5 : ε / (4 * (I + 1)) * I < ε / 4 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      linarith
    have hsplit : fourierTransform μ f χ - fourierTransform μ f χ₀
        = (fourierTransform μ f χ - fourierTransform μ v χ) +
          ((fourierTransform μ v χ - fourierTransform μ v χ₀) +
            (fourierTransform μ v χ₀ - fourierTransform μ f χ₀)) := by ring
    calc ‖fourierTransform μ f χ - fourierTransform μ f χ₀‖
        = ‖(fourierTransform μ f χ - fourierTransform μ v χ) +
            ((fourierTransform μ v χ - fourierTransform μ v χ₀) +
              (fourierTransform μ v χ₀ - fourierTransform μ f χ₀))‖ := by rw [hsplit]
      _ ≤ ‖fourierTransform μ f χ - fourierTransform μ v χ‖ +
            (‖fourierTransform μ v χ - fourierTransform μ v χ₀‖ +
              ‖fourierTransform μ v χ₀ - fourierTransform μ f χ₀‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ < ε := by linarith
  exact key

theorem tendsto_fourierTransform_cocompact (hf : Integrable f μ) :
    Tendsto (fourierTransform μ f) (cocompact (PontryaginDual G)) (nhds 0) := by
  refine (Filter.hasBasis_cocompact.tendsto_iff Metric.nhds_basis_closedBall).mpr
    fun ε hε => ?_
  have hδ₀pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  set F : Lp ℂ 1 μ := hf.toL1 f with hFdef
  have hcont : Continuous fun y : G => translateLp μ 1 y F :=
    continuous_translateLp μ 1 ENNReal.one_ne_top F
  set U : Set G := {y : G | ‖translateLp μ 1 y F - F‖ < ε * (Real.sqrt 2 / 2)} with hUdef
  have hUnhds : U ∈ nhds (1 : G) := by
    have h0 : Set.Iio (ε * (Real.sqrt 2 / 2))
        ∈ nhds ((fun y : G => ‖translateLp μ 1 y F - F‖) 1) := by
      have h1 : ‖translateLp μ 1 (1 : G) F - F‖ = 0 := by
        rw [translateLp_one, sub_self, norm_zero]
      simpa [h1] using Iio_mem_nhds (mul_pos hε hδ₀pos)
    exact ((hcont.sub continuous_const).norm.continuousAt).preimage_mem_nhds h0
  refine ⟨PontryaginDual.polar U, PontryaginDual.isCompact_polar hUnhds, fun χ hχ => ?_⟩
  rw [mem_closedBall_zero_iff]
  obtain ⟨y, hyU, hyarc⟩ : ∃ y ∈ U, χ y ∉ closure (Circle.centeredArc (π / 4)) := by
    by_contra hcon
    push Not at hcon
    exact hχ fun y hy => hcon y hy
  have harg : π / 4 ≤ |Complex.arg (χ y : ℂ)| := by
    by_contra hcon
    push Not at hcon
    exact hyarc ((Circle.mem_closure_centeredArc (by positivity)
      (by linarith [Real.pi_pos])).mpr hcon.le)
  have hchord : Real.sqrt 2 / 2 ≤ ‖(χ y : ℂ) - 1‖ :=
    Circle.sqrt_two_div_two_le_norm_coe_sub_one harg
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hft : Integrable (mtranslate y f) μ :=
    memLp_one_iff_integrable.mp (MemLp.mtranslate μ hf1 y)
  have hbridge : ∫ x, ‖mtranslate y f x - f x‖ ∂μ = ‖translateLp μ 1 y F - F‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hc : ⇑F =ᵐ[μ] f := hf.coeFn_toL1
    have hd : mtranslate y ⇑F =ᵐ[μ] mtranslate y f :=
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp hc
    filter_upwards [Lp.coeFn_sub (translateLp μ 1 y F) F, coeFn_translateLp μ 1 y F,
      hd, hc] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
  have hyU' : ‖translateLp μ 1 y F - F‖ < ε * (Real.sqrt 2 / 2) := hyU
  have hlt : ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖
      < ε * (Real.sqrt 2 / 2) :=
    calc ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖
        ≤ ∫ x, ‖mtranslate y f x - f x‖ ∂μ := norm_fourierTransform_sub_le μ hft hf χ
      _ = ‖translateLp μ 1 y F - F‖ := hbridge
      _ < ε * (Real.sqrt 2 / 2) := hyU'
  have hconj : ‖conj ((χ y : Circle) : ℂ) - 1‖ = ‖(χ y : ℂ) - 1‖ := by
    rw [show conj ((χ y : Circle) : ℂ) - 1 = conj ((χ y : ℂ) - 1) by rw [map_sub, _root_.map_one],
      RCLike.norm_conj]
  have hmul : Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖ < ε * (Real.sqrt 2 / 2) :=
    calc Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖
        ≤ ‖(χ y : ℂ) - 1‖ * ‖fourierTransform μ f χ‖ :=
          mul_le_mul_of_nonneg_right hchord (norm_nonneg _)
      _ = ‖(conj ((χ y : Circle) : ℂ) - 1) * fourierTransform μ f χ‖ := by
          rw [norm_mul, hconj]
      _ = ‖fourierTransform μ (mtranslate y f) χ - fourierTransform μ f χ‖ := by
          rw [fourierTransform_mtranslate μ f y χ]
          congr 1
          ring
      _ < ε * (Real.sqrt 2 / 2) := hlt
  have hfinal : ‖fourierTransform μ f χ‖ < ε := by
    have h2 : Real.sqrt 2 / 2 * ‖fourierTransform μ f χ‖ < Real.sqrt 2 / 2 * ε := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hδ₀pos.le
  exact hfinal.le

private theorem exists_nhds_forall_norm_sub_one_le {K : Set (PontryaginDual G)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ χ ∈ K, ∀ x ∈ U, ‖(χ x : ℂ) - 1‖ ≤ ε := by
  obtain ⟨C, hCcomp, hCnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hrpos : 0 < min (ε / 2) π := lt_min (by linarith) Real.pi_pos
  set N : Set (PontryaginDual G) :=
    {ψ | ∀ x ∈ C, ‖(ψ x : ℂ) - 1‖ < min (ε / 2) π} with hNdef
  have hN : N ∈ nhds (1 : PontryaginDual G) :=
    PontryaginDual.eventually_uniform_arc hCcomp hrpos (min_le_right _ _)
  have hUχ : ∀ χ₀ : PontryaginDual G,
      (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N ∈ nhds χ₀ := by
    intro χ₀
    have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
      continuous_id.div' continuous_const
    have h1 : N ∈ nhds ((fun χ : PontryaginDual G => χ / χ₀) χ₀) := by
      simpa [div_self'] using hN
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨t, -, hcover⟩ :=
    hK.elim_nhds_subcover (fun χ₀ => (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N)
      fun χ₀ _ => hUχ χ₀
  have hVmem : ∀ χ₀ : PontryaginDual G,
      {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2} ∈ nhds (1 : G) := by
    intro χ₀
    have hc : Continuous fun x : G => ‖(χ₀ x : ℂ) - 1‖ :=
      ((continuous_induced_dom.comp (map_continuous χ₀)).sub continuous_const).norm
    have h1 : Set.Iio (ε / 2) ∈ nhds ((fun x : G => ‖(χ₀ x : ℂ) - 1‖) 1) := by
      have h2 : ((χ₀ (1 : G) : Circle) : ℂ) = 1 := by rw [_root_.map_one, Circle.coe_one]
      simpa [h2] using Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)
    exact hc.continuousAt.preimage_mem_nhds h1
  refine ⟨C ∩ ⋂ χ₀ ∈ t, {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2},
    Filter.inter_mem hCnhds ((Filter.biInter_finset_mem t).mpr fun χ₀ _ => hVmem χ₀),
    fun χ hχK x hx => ?_⟩
  obtain ⟨hxC, hxV⟩ := hx
  obtain ⟨χ₀, hχ₀t, hχdiv⟩ : ∃ χ₀ ∈ t, χ / χ₀ ∈ N := by
    have h := hcover hχK
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using h
  have h1 : ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ ≤ ε / 2 := by
    rw [PontryaginDual.norm_coe_sub_coe]
    exact ((hχdiv x hxC).trans_le (min_le_left _ _)).le
  have h2 : ‖(χ₀ x : ℂ) - 1‖ ≤ ε / 2 := (Set.mem_iInter₂.mp hxV χ₀ hχ₀t).le
  calc ‖(χ x : ℂ) - 1‖
      = ‖((χ x : ℂ) - (χ₀ x : ℂ)) + ((χ₀ x : ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ + ‖(χ₀ x : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ ε := by linarith

theorem exists_nhds_forall_bump_fourierTransform_close {K : Set (PontryaginDual G)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ h : G → ℝ, Continuous h → HasCompactSupport h →
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ∀ χ ∈ K, ‖fourierTransform μ (fun x => (h x : ℂ)) χ - 1‖ ≤ ε := by
  obtain ⟨U, hU, hUsmall⟩ := exists_nhds_forall_norm_sub_one_le hK hε
  refine ⟨U, hU, fun h hhc hhs hhpos hhsupp hhone χ hχK => ?_⟩
  have hhC : Continuous fun x : G => (h x : ℂ) := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport fun x : G => (h x : ℂ) :=
    hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hhCint : Integrable (fun x : G => (h x : ℂ)) μ :=
    hhC.integrable_of_hasCompactSupport hhCs
  have hhint : Integrable h μ := hhc.integrable_of_hasCompactSupport hhs
  have honeC : ∫ x, (h x : ℂ) ∂μ = 1 := by
    have hcast : ∫ x, (h x : ℂ) ∂μ = ((∫ x, h x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hcast, hhone, Complex.ofReal_one]
  have hsub : ∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ
      = fourierTransform μ (fun x => (h x : ℂ)) χ - 1 := by
    calc ∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ
        = ∫ x, ((h x : ℂ) * conj (χ x : ℂ) - (h x : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          ring
      _ = (∫ x, (h x : ℂ) * conj (χ x : ℂ) ∂μ) - ∫ x, (h x : ℂ) ∂μ :=
          integral_sub (hhCint.mul_conj_char μ χ) hhCint
      _ = fourierTransform μ (fun x => (h x : ℂ)) χ - 1 := by
          rw [honeC]
          rfl
  rw [← hsub]
  have hpt : ∀ x, ‖(h x : ℂ) * (conj (χ x : ℂ) - 1)‖ ≤ ε * h x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hhpos x)]
    by_cases hx : x ∈ tsupport h
    · have hb : ‖conj (χ x : ℂ) - 1‖ ≤ ε := by
        rw [show conj ((χ x : Circle) : ℂ) - 1 = conj ((χ x : ℂ) - 1) by
          rw [map_sub, _root_.map_one], RCLike.norm_conj]
        exact hUsmall χ hχK x (hhsupp hx)
      calc h x * ‖conj (χ x : ℂ) - 1‖
          ≤ h x * ε := mul_le_mul_of_nonneg_left hb (hhpos x)
        _ = ε * h x := mul_comm _ _
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  calc ‖∫ x, (h x : ℂ) * (conj (χ x : ℂ) - 1) ∂μ‖
      ≤ ∫ x, ε * h x ∂μ :=
        norm_integral_le_of_norm_le (hhint.const_mul ε) (Eventually.of_forall hpt)
    _ = ε := by rw [integral_const_mul, hhone, mul_one]

end Haar

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set Topology WeakDual WeakDual.CharacterSpace PontryaginDual
open scoped ComplexConjugate ENNReal ZeroAtInfty

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section FourierLp

theorem fourierTransform_coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    fourierTransform μ ⇑(toLpCc μ f hfc hfs) = fourierTransform μ f :=
  fourierTransform_congr_ae (coeFn_toLpCc μ f hfc hfs)

theorem norm_fourierTransform_coeFn_sub_le (F K : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    ‖fourierTransform μ ⇑F χ - fourierTransform μ ⇑K χ‖ ≤ ‖F - K‖ :=
  (norm_fourierTransform_sub_le μ (L1.integrable_coeFn F) (L1.integrable_coeFn K) χ).trans
    (le_of_eq (norm_sub_eq_integral μ F K).symm)

theorem continuous_fourierTransform_coeFn (χ : PontryaginDual G) :
    Continuous fun F : Lp ℂ 1 μ => fourierTransform μ ⇑F χ :=
  (LipschitzWith.of_dist_le_mul fun F K => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_fourierTransform_coeFn_sub_le μ F K χ).continuous

namespace L1G

def fourier (F : L1G μ) : PontryaginDual G → ℂ :=
  fourierTransform μ ⇑(toLp μ F)

theorem fourier_def (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ F χ = ∫ x, (toLp μ F : Lp ℂ 1 μ) x * conj (χ x : ℂ) ∂μ := rfl

theorem fourier_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    fourier μ (ofLp μ (toLpCc μ f hfc hfs)) = fourierTransform μ f :=
  fourierTransform_coeFn_toLpCc μ f hfc hfs

theorem norm_fourier_apply_le (F : L1G μ) (χ : PontryaginDual G) :
    ‖fourier μ F χ‖ ≤ ‖F‖ :=
  (norm_fourierTransform_le μ _ χ).trans
    (le_of_eq ((L1.norm_eq_integral_norm (toLp μ F)).symm.trans (norm_toLp μ F)))

theorem fourier_add (F K : L1G μ) (χ : PontryaginDual G) :
    fourier μ (F + K) χ = fourier μ F χ + fourier μ K χ := by
  show fourierTransform μ ⇑(toLp μ F + toLp μ K) χ = _
  rw [fourierTransform_congr_ae (Lp.coeFn_add (toLp μ F) (toLp μ K)),
    fourierTransform_add μ (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  rfl

theorem fourier_smul (c : ℂ) (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ (c • F) χ = c * fourier μ F χ := by
  show fourierTransform μ ⇑(c • toLp μ F) χ = _
  rw [fourierTransform_congr_ae (Lp.coeFn_smul c (toLp μ F)), fourierTransform_smul μ c]
  rfl

theorem fourier_zero (χ : PontryaginDual G) : fourier μ (0 : L1G μ) χ = 0 := by
  show fourierTransform μ ⇑(0 : Lp ℂ 1 μ) χ = 0
  rw [fourierTransform_congr_ae (Lp.coeFn_zero ℂ 1 μ), fourierTransform_apply]
  simp

theorem fourier_mul (F K : L1G μ) (χ : PontryaginDual G) :
    fourier μ (F * K) χ = fourier μ F χ * fourier μ K χ := by
  have key : ∀ Fp Kp : Lp ℂ 1 μ,
      fourierTransform μ ⇑(mulCLM μ Fp Kp) χ
        = fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑Kp χ := by
    have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
        (Fp : Lp ℂ 1 μ),
        fourierTransform μ ⇑(mulCLM μ Fp (toLpCc μ g hgc hgs)) χ
          = fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑(toLpCc μ g hgc hgs) χ := by
      intro g hgc hgs
      refine funext_of_dense μ
        (fun Fp => fourierTransform μ ⇑(mulCLM μ Fp (toLpCc μ g hgc hgs)) χ)
        (fun Fp => fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑(toLpCc μ g hgc hgs) χ)
        ((continuous_fourierTransform_coeFn μ χ).comp
          ((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
        ((continuous_fourierTransform_coeFn μ χ).mul continuous_const) ?_
      intro f hfc hfs
      rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs,
        fourierTransform_coeFn_toLpCc μ (mconv μ f g) _ _,
        fourierTransform_coeFn_toLpCc μ f hfc hfs,
        fourierTransform_coeFn_toLpCc μ g hgc hgs,
        fourierTransform_mconv μ hfc hfs hgc hgs χ]
    intro Fp Kp
    refine funext_of_dense μ
      (fun Kp => fourierTransform μ ⇑(mulCLM μ Fp Kp) χ)
      (fun Kp => fourierTransform μ ⇑Fp χ * fourierTransform μ ⇑Kp χ)
      ((continuous_fourierTransform_coeFn μ χ).comp (mulCLM μ Fp).continuous)
      (continuous_const.mul (continuous_fourierTransform_coeFn μ χ)) ?_ Kp
    intro g hgc hgs
    exact step1 g hgc hgs Fp
  exact key (toLp μ F) (toLp μ K)

theorem fourier_star (F : L1G μ) (χ : PontryaginDual G) :
    fourier μ (star F) χ = conj (fourier μ F χ) := by
  show fourierTransform μ ⇑(L1star μ (toLp μ F)) χ = _
  rw [fourierTransform_congr_ae (coeFn_L1star μ (toLp μ F)),
    fourierTransform_mstar μ ⇑(toLp μ F) χ]
  rfl

theorem fourier_continuous (F : L1G μ) : Continuous (fourier μ F) :=
  continuous_fourierTransform μ (L1.integrable_coeFn (toLp μ F))

theorem fourier_zeroAtInfty (F : L1G μ) :
    Tendsto (fourier μ F) (cocompact (PontryaginDual G)) (nhds 0) :=
  tendsto_fourierTransform_cocompact μ (L1.integrable_coeFn (toLp μ F))

def fourierC0 (F : L1G μ) : C₀(PontryaginDual G, ℂ) where
  toFun := fourier μ F
  continuous_toFun := fourier_continuous μ F
  zero_at_infty' := fourier_zeroAtInfty μ F

@[simp]
theorem coe_fourierC0 (F : L1G μ) : ⇑(fourierC0 μ F) = fourier μ F := rfl

theorem norm_fourierC0_le (F : L1G μ) : ‖fourierC0 μ F‖ ≤ ‖F‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
    fun χ => norm_fourier_apply_le μ F χ

def fourierHom : L1G μ →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ) where
  toFun := fourierC0 μ
  map_smul' c F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.smul_apply]
    exact fourier_smul μ c F χ
  map_zero' := by
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    exact fourier_zero μ χ
  map_add' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.add_apply]
    exact fourier_add μ F K χ
  map_mul' F K := by
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply]
    exact fourier_mul μ F K χ
  map_star' F := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact fourier_star μ F χ

@[simp]
theorem fourierHom_apply (F : L1G μ) : fourierHom μ F = fourierC0 μ F := rfl

end L1G

end FourierLp

section TranslateL1

theorem translateLp_toLpCc (a : G) (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    translateLp μ 1 a (toLpCc μ f hfc hfs)
      = toLpCc μ (mtranslate a f) (hfc.mtranslate a) (hfs.mtranslate a) := by
  refine Lp.ext ?_
  have h2 : mtranslate a ⇑(toLpCc μ f hfc hfs) =ᵐ[μ] mtranslate a f :=
    (measurePreserving_mul_left μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_toLpCc μ f hfc hfs)
  exact ((coeFn_translateLp μ 1 a _).trans h2).trans (coeFn_toLpCc μ _ _ _).symm

theorem translateLp_mulCLM (a : G) (F K : Lp ℂ 1 μ) :
    translateLp μ 1 a (mulCLM μ F K) = mulCLM μ (translateLp μ 1 a F) K := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      translateLp μ 1 a (mulCLM μ F (toLpCc μ g hgc hgs))
        = mulCLM μ (translateLp μ 1 a F) (toLpCc μ g hgc hgs) := by
    intro g hgc hgs
    refine funext_of_dense μ
      (fun F => translateLp μ 1 a (mulCLM μ F (toLpCc μ g hgc hgs)))
      (fun F => mulCLM μ (translateLp μ 1 a F) (toLpCc μ g hgc hgs))
      ((translateLp μ 1 a).continuous.comp
        ((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
      (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous.comp
        (translateLp μ 1 a).continuous) ?_
    intro f hfc hfs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs,
      translateLp_toLpCc μ a (mconv μ f g) _ _, translateLp_toLpCc μ a f hfc hfs,
      mulCLM_toLpCc μ (mtranslate a f) g _ _ hgc hgs]
    exact toLpCc_congr μ _ _ _ _ (mtranslate_mconv μ a f g)
  refine funext_of_dense μ
    (fun K => translateLp μ 1 a (mulCLM μ F K))
    (fun K => mulCLM μ (translateLp μ 1 a F) K)
    ((translateLp μ 1 a).continuous.comp (mulCLM μ F).continuous)
    ((mulCLM μ (translateLp μ 1 a F)).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

namespace L1G

def translate (a : G) (F : L1G μ) : L1G μ :=
  ofLp μ (translateLp μ 1 a (toLp μ F))

@[simp]
theorem toLp_translate (a : G) (F : L1G μ) :
    toLp μ (translate μ a F) = translateLp μ 1 a (toLp μ F) := rfl

@[simp]
theorem norm_translate (a : G) (F : L1G μ) : ‖translate μ a F‖ = ‖F‖ :=
  norm_translateLp μ 1 a (toLp μ F)

@[simp]
theorem translate_one (F : L1G μ) : translate μ 1 F = F :=
  congrArg (ofLp μ) (translateLp_one μ 1 (toLp μ F))

theorem translate_translate (a b : G) (F : L1G μ) :
    translate μ a (translate μ b F) = translate μ (a * b) F :=
  (congrArg (ofLp μ) (translateLp_mul μ 1 a b (toLp μ F))).symm

theorem continuous_translate (F : L1G μ) : Continuous fun a : G => translate μ a F :=
  continuous_translateLp μ 1 ENNReal.one_ne_top (toLp μ F)

theorem translate_mul (a : G) (F K : L1G μ) :
    translate μ a (F * K) = translate μ a F * K :=
  congrArg (ofLp μ) (translateLp_mulCLM μ a (toLp μ F) (toLp μ K))

end L1G

end TranslateL1

section VectorConvolution

theorem integrable_smul_translateLp (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (K : Lp ℂ 1 μ) :
    Integrable (fun a => f a • translateLp μ 1 a K) μ := by
  have hc : Continuous fun a => f a • translateLp μ 1 a K :=
    hfc.smul (continuous_translateLp μ 1 ENNReal.one_ne_top K)
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact hfs
    fun a ha => subset_tsupport f ?_
  simp only [mem_support] at ha ⊢
  intro hfa
  exact ha (by rw [hfa, zero_smul])

theorem integrable_coeFn_mul_of_cc (u : Lp ℂ 1 μ) {h : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) : Integrable (fun x => u x * h x) μ := by
  obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
  exact (L1.integrable_coeFn u).mul_bdd hhc.aestronglyMeasurable (Eventually.of_forall hC)

def pairCLM (h : G → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h) :
    Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u : Lp ℂ 1 μ => ∫ x, u x * h x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (integrable_coeFn_mul_of_cc μ u hhc hhs)
          (integrable_coeFn_mul_of_cc μ v hhc hhs)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (by
      obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
      refine ⟨C, fun u => ?_⟩
      calc ‖∫ x, u x * h x ∂μ‖
          ≤ ∫ x, ‖u x‖ * C ∂μ := by
            refine norm_integral_le_of_norm_le
              (((L1.integrable_coeFn u).norm).mul_const C)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
        _ = C * ‖u‖ := by
            rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm])

@[simp]
theorem pairCLM_apply (h : G → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h)
    (u : Lp ℂ 1 μ) : pairCLM μ h hhc hhs u = ∫ x, u x * h x ∂μ := rfl

theorem toLpCc_mconv_eq_integral (f g : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
      = ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ := by
  have hΦi : Integrable (fun a => f a • translateLp μ 1 a (toLpCc μ g hgc hgs)) μ :=
    integrable_smul_translateLp μ f hfc hfs _

  have hΦcoe : ∀ a : G,
      ⇑(f a • translateLp μ 1 a (toLpCc μ g hgc hgs)) =ᵐ[μ] fun x => f a * g (a⁻¹ * x) := by
    intro a
    rw [translateLp_toLpCc μ a g hgc hgs]
    filter_upwards [Lp.coeFn_smul (f a)
        (toLpCc μ (mtranslate a g) (hgc.mtranslate a) (hgs.mtranslate a)),
      coeFn_toLpCc μ (mtranslate a g) (hgc.mtranslate a) (hgs.mtranslate a)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    simp [mtranslate_apply, smul_eq_mul]
  rw [← sub_eq_zero]

  have htest : ∀ h : G → ℂ, Continuous h → HasCompactSupport h →
      ∫ x, (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
        - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) x * h x ∂μ = 0 := by
    intro h hhc hhs
    have hDpair : ∫ x, (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
          - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) x * h x ∂μ
        = pairCLM μ h hhc hhs
            (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs))
          - pairCLM μ h hhc hhs (∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ) := by
      rw [← map_sub]
      rfl

    have hL : pairCLM μ h hhc hhs
        (toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs))
        = ∫ x, mconv μ f g x * h x ∂μ := by
      rw [pairCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs)
        (hfs.mconv μ hgs)] with x hx
      rw [hx]

    have hR : pairCLM μ h hhc hhs (∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ)
        = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ := by
      rw [← ContinuousLinearMap.integral_comp_comm (pairCLM μ h hhc hhs) hΦi]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      show pairCLM μ h hhc hhs (f a • translateLp μ 1 a (toLpCc μ g hgc hgs))
          = ∫ x, f a * g (a⁻¹ * x) * h x ∂μ
      rw [pairCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [hΦcoe a] with x hx
      rw [hx]

    have hkc : Continuous (uncurry fun x a : G => f a * g (a⁻¹ * x) * h x) :=
      (mconv_kernel_continuous hfc hgc).mul (hhc.comp continuous_fst)
    have hks : HasCompactSupport (uncurry fun x a : G => f a * g (a⁻¹ * x) * h x) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((hfs.isCompact.mul hgs.isCompact).prod hfs.isCompact) fun p hp => ?_
      have hp' : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
      exact mconv_kernel_support_subset hp'
    have hswap : ∫ x, mconv μ f g x * h x ∂μ
        = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ :=
      calc ∫ x, mconv μ f g x * h x ∂μ
          = ∫ x, ∫ a, f a * g (a⁻¹ * x) * h x ∂μ ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            exact (integral_mul_const _ _).symm
        _ = ∫ a, ∫ x, f a * g (a⁻¹ * x) * h x ∂μ ∂μ :=
            integral_integral_swap_of_hasCompactSupport hkc hks
    rw [hDpair, hL, hR, hswap, sub_self]
  have hae : ⇑(toLpCc μ (mconv μ f g) (hfc.mconv μ hfs hgc hgs) (hfs.mconv μ hgs)
      - ∫ a, f a • translateLp μ 1 a (toLpCc μ g hgc hgs) ∂μ : Lp ℂ 1 μ) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero (L1.integrable_coeFn _) htest
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 1 μ).symm)

end VectorConvolution

section Separation

theorem _root_.PontryaginDual.fourierTransform_separates {χ χ' : PontryaginDual G} (hne : χ ≠ χ') :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      fourierTransform μ f χ ≠ fourierTransform μ f χ' := by

  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, χ x₀ ≠ χ' x₀ := by
    by_contra hcon
    push Not at hcon
    exact hne (PontryaginDual.ext hcon)
  have hucont : Continuous fun x : G => conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ) :=
    (Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ))).sub
      (Complex.continuous_conj.comp (continuous_induced_dom.comp (map_continuous χ')))
  have hu0 : conj (χ x₀ : ℂ) - conj ((χ' x₀ : Circle) : ℂ) ≠ 0 := by
    refine sub_ne_zero.mpr fun heq => hx₀ (Circle.coe_injective ?_)
    have h1 := congrArg (starRingEnd ℂ) heq
    simpa using h1
  set u : G → ℂ := fun x => conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ) with hu
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hu0

  have hV : {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => ‖u x - u x₀‖ := (hucont.sub continuous_const).norm
    have h0 : Set.Iio (‖u x₀‖ / 2) ∈ nhds ((fun x => ‖u x - u x₀‖) x₀) := by
      simpa using Iio_mem_nhds (half_pos hpos)
    exact hc.continuousAt.preimage_mem_nhds h0

  have hU : (fun y : G => x₀ * y) ⁻¹' {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2}
      ∈ nhds (1 : G) := by
    refine ((continuous_const.mul continuous_id).continuousAt
      (x := (1 : G))).preimage_mem_nhds ?_
    simpa using hV
  obtain ⟨h₀, hh₀c, hh₀s, hh₀0, hh₀supp, hh₀int⟩ := exists_normalized_bump μ _ hU
  have hψc : Continuous (mtranslate x₀ h₀) := hh₀c.mtranslate x₀
  have hψs : HasCompactSupport (mtranslate x₀ h₀) := hh₀s.mtranslate x₀
  have hψ0 : ∀ x, 0 ≤ mtranslate x₀ h₀ x := fun x => hh₀0 _
  have hψint : ∫ x, mtranslate x₀ h₀ x ∂μ = 1 := by
    rw [integral_mtranslate μ x₀ h₀]
    exact hh₀int
  have hψsupp : tsupport (mtranslate x₀ h₀) ⊆ {x : G | ‖u x - u x₀‖ < ‖u x₀‖ / 2} := by
    rw [tsupport_mtranslate x₀ h₀]
    rintro z ⟨y, hy, rfl⟩
    simpa [smul_eq_mul] using hh₀supp hy

  have hψcc : Continuous fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hψc
  have hψcs : HasCompactSupport fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) :=
    hψs.comp_left Complex.ofReal_zero
  have hψci : Integrable (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) μ :=
    hψcc.integrable_of_hasCompactSupport hψcs
  have hψcint : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) ∂μ = 1 := by
    rw [show ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) ∂μ
        = ((∫ x, mtranslate x₀ h₀ x ∂μ : ℝ) : ℂ) from integral_ofReal, hψint,
      Complex.ofReal_one]
  refine ⟨fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ), hψcc, hψcs, ?_⟩

  have hdiff : fourierTransform μ (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) χ
      - fourierTransform μ (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ)) χ'
      = ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ := by
    rw [fourierTransform_apply, fourierTransform_apply,
      ← integral_sub (hψci.mul_conj_char μ χ) (hψci.mul_conj_char μ χ')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [hu]
    ring

  have hubdd : ∀ x, ‖u x‖ ≤ 2 := fun x => by
    rw [hu]
    calc ‖conj (χ x : ℂ) - conj ((χ' x : Circle) : ℂ)‖
        ≤ ‖conj (χ x : ℂ)‖ + ‖conj ((χ' x : Circle) : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          rw [RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe]
          norm_num
  have hψui : Integrable (fun x => ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x) μ :=
    hψci.mul_bdd hucont.aestronglyMeasurable (Eventually.of_forall hubdd)
  have hconst : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀ ∂μ = u x₀ := by
    rw [integral_mul_const, hψcint, one_mul]
  have hsub : (∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ) - u x₀
      = ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x
          - ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀ ∂μ := by
    rw [integral_sub hψui (hψci.mul_const (u x₀)), hconst]
  have hclose : ‖(∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ) - u x₀‖ ≤ ‖u x₀‖ / 2 := by
    rw [hsub]
    have hpt : ∀ x, ‖((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x
        - ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x₀‖ ≤ mtranslate x₀ h₀ x * (‖u x₀‖ / 2) := by
      intro x
      rw [← mul_sub, norm_mul]
      have hn : ‖((mtranslate x₀ h₀ x : ℝ) : ℂ)‖ = mtranslate x₀ h₀ x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]
      rw [hn]
      by_cases hx : x ∈ tsupport (mtranslate x₀ h₀)
      · exact mul_le_mul_of_nonneg_left (hψsupp hx).le (hψ0 x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    refine (norm_integral_le_of_norm_le
      ((hψc.integrable_of_hasCompactSupport hψs).mul_const _)
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_mul_const, hψint, one_mul]

  intro heq
  have hzero : ∫ x, ((mtranslate x₀ h₀ x : ℝ) : ℂ) * u x ∂μ = 0 := by
    rw [← hdiff, heq, sub_self]
  rw [hzero, zero_sub, norm_neg] at hclose
  linarith

theorem _root_.PontryaginDual.exists_fourierTransform_eq_one (χ : PontryaginDual G) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ fourierTransform μ f χ = 1 := by
  obtain ⟨h₀, hc, hs, h0, -, hint⟩ := exists_normalized_bump μ Set.univ Filter.univ_mem
  refine ⟨fun x => ((h₀ x : ℝ) : ℂ) * (χ x : ℂ),
    (Complex.continuous_ofReal.comp hc).mul
      (continuous_induced_dom.comp (map_continuous χ)),
    (hs.comp_left Complex.ofReal_zero).mul_right, ?_⟩
  rw [fourierTransform_apply]
  calc ∫ x, ((h₀ x : ℝ) : ℂ) * (χ x : ℂ) * conj (χ x : ℂ) ∂μ
      = ∫ x, ((h₀ x : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ((h₀ x : ℝ) : ℂ) * (χ x : ℂ) * conj (χ x : ℂ) = ((h₀ x : ℝ) : ℂ)
        rw [mul_assoc, Complex.mul_conj, Circle.normSq_coe]
        simp
    _ = 1 := by
        rw [show ∫ x, ((h₀ x : ℝ) : ℂ) ∂μ = ((∫ x, h₀ x ∂μ : ℝ) : ℂ) from integral_ofReal,
          hint, Complex.ofReal_one]

end Separation

section CharacterSpace

namespace L1G

theorem characterSpace_exists_char (φ : characterSpace ℂ (L1G μ)) :
    ∃! χ : PontryaginDual G, ∀ F : L1G μ, φ F = fourier μ F χ := by
  have hφcont : Continuous (⇑φ : L1G μ → ℂ) := map_continuous φ

  obtain ⟨g₀, hg₀c, hg₀s, hG₀⟩ :
      ∃ (g₀ : G → ℂ) (hc : Continuous g₀) (hs : HasCompactSupport g₀),
        φ (ofLp μ (toLpCc μ g₀ hc hs)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine φ.prop.1 (DFunLike.ext _ _ fun F => ?_)
    have h1 := funext_of_dense μ (fun Fp => φ (ofLp μ Fp)) (fun _ => 0)
      hφcont continuous_const (fun f hfc hfs => hcon f hfc hfs) (toLp μ F)
    exact h1
  set G₀ : L1G μ := ofLp μ (toLpCc μ g₀ hg₀c hg₀s) with hG₀def

  set q : G → ℂ := fun a => φ (translate μ a G₀) / φ G₀ with hq
  have hkey : ∀ (a : G) (F : L1G μ), φ (translate μ a F) = q a * φ F := by
    intro a F
    have h1 : φ (translate μ a (F * G₀)) = φ (translate μ a F) * φ G₀ := by
      rw [translate_mul μ a F G₀, _root_.map_mul φ]
    have h2 : φ (translate μ a (F * G₀)) = φ (translate μ a G₀) * φ F := by
      rw [mul_comm F G₀, translate_mul μ a G₀ F, _root_.map_mul φ]
    have h3 : φ (translate μ a F) * φ G₀ = φ (translate μ a G₀) * φ F := h1.symm.trans h2
    simp only [hq]
    field_simp
    linear_combination h3
  have hq1 : q 1 = 1 := by
    simp only [hq]
    rw [translate_one μ G₀, div_self hG₀]
  have hqmul : ∀ a b : G, q (a * b) = q a * q b := by
    intro a b
    have h2 : φ (translate μ (a * b) G₀) = q a * q b * φ G₀ := by
      rw [← translate_translate μ a b G₀, hkey a (translate μ b G₀), hkey b G₀]
      ring
    have h3 : q (a * b) * φ G₀ = q a * q b * φ G₀ := by
      rw [← hkey (a * b) G₀, h2]
    exact mul_right_cancel₀ hG₀ h3
  have hqcont : Continuous q := by
    simp only [hq]
    exact (hφcont.comp (continuous_translate μ G₀)).div_const _

  have hqbdd : ∀ a : G, ‖q a‖ ≤ ‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖ := by
    intro a
    have h1 : ‖φ (translate μ a G₀)‖ ≤ ‖toCLM φ‖ * ‖G₀‖ := by
      have h2 := (toCLM φ).le_opNorm (translate μ a G₀)
      rwa [coe_toCLM, norm_translate] at h2
    simp only [hq]
    rw [norm_div]
    gcongr
  have hqpow : ∀ (a : G) (n : ℕ), q (a ^ n) = q a ^ n := by
    intro a n
    induction n with
    | zero => simpa using hq1
    | succ n ih => rw [pow_succ, pow_succ, ← ih, ← hqmul]
  have hqle : ∀ a : G, ‖q a‖ ≤ 1 := by
    intro a
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖) hlt
    have h1 : ‖q (a ^ n)‖ ≤ ‖toCLM φ‖ * ‖G₀‖ / ‖φ G₀‖ := hqbdd (a ^ n)
    rw [hqpow a n, norm_pow] at h1
    exact absurd h1 (not_le.mpr hn)
  have hqinv : ∀ a : G, q a * q a⁻¹ = 1 := by
    intro a
    rw [← hqmul, mul_inv_cancel]
    exact hq1
  have hqnorm : ∀ a : G, ‖q a‖ = 1 := by
    intro a
    refine le_antisymm (hqle a) ?_
    have h1 : ‖q a‖ * ‖q a⁻¹‖ = 1 := by rw [← norm_mul, hqinv a, norm_one]
    nlinarith [hqle a⁻¹, norm_nonneg (q a), norm_nonneg (q a⁻¹)]

  set χ : PontryaginDual G :=
    { toFun := fun x => ⟨conj (q x), mem_sphere_zero_iff_norm.mpr
        (by rw [RCLike.norm_conj]; exact hqnorm x)⟩
      map_one' := Circle.ext (show conj (q 1) = 1 by rw [hq1, _root_.map_one])
      map_mul' := fun x y => Circle.ext
        (show conj (q (x * y)) = conj (q x) * conj (q y) by rw [hqmul, _root_.map_mul])
      continuous_toFun := Continuous.subtype_mk
        (Complex.continuous_conj.comp hqcont) _ } with hχ
  have hχconj : ∀ x : G, conj ((χ x : Circle) : ℂ) = q x := fun x => by
    simp only [hχ]
    exact Complex.conj_conj (q x)

  have hrep : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      φ (ofLp μ (toLpCc μ f hfc hfs)) = fourierTransform μ f χ := by
    intro f hfc hfs
    have hΦi : Integrable (fun a => f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s)) μ :=
      integrable_smul_translateLp μ f hfc hfs _
    have hkey2 := congrArg (⇑(toCLM φ))
      (toLpCc_mconv_eq_integral μ f g₀ hfc hfs hg₀c hg₀s)

    have h1 : ofLp μ (toLpCc μ (mconv μ f g₀) (hfc.mconv μ hfs hg₀c hg₀s)
        (hfs.mconv μ hg₀s)) = ofLp μ (toLpCc μ f hfc hfs) * G₀ :=
      (congrArg (ofLp μ) (mulCLM_toLpCc μ f g₀ hfc hfs hg₀c hg₀s)).symm
    have hL : toCLM φ (toLpCc μ (mconv μ f g₀) (hfc.mconv μ hfs hg₀c hg₀s)
        (hfs.mconv μ hg₀s)) = φ (ofLp μ (toLpCc μ f hfc hfs)) * φ G₀ := by
      show φ (ofLp μ (toLpCc μ (mconv μ f g₀) _ _)) = _
      rw [h1, _root_.map_mul φ]

    have hpt : ∀ a : G, toCLM φ (f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s))
        = f a * q a * φ G₀ := by
      intro a
      have h4 : toCLM φ (f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s))
          = φ (f a • translate μ a G₀) := rfl
      rw [h4, map_smul φ, hkey a G₀, smul_eq_mul]
      ring
    have hR : toCLM φ (∫ a, f a • translateLp μ 1 a (toLpCc μ g₀ hg₀c hg₀s) ∂μ)
        = (∫ a, f a * q a ∂μ) * φ G₀ := by
      rw [← ContinuousLinearMap.integral_comp_comm (toCLM φ) hΦi,
        integral_congr_ae (Eventually.of_forall hpt), integral_mul_const]
    have hEq : φ (ofLp μ (toLpCc μ f hfc hfs)) * φ G₀ = (∫ a, f a * q a ∂μ) * φ G₀ := by
      rw [← hL, ← hR]
      exact hkey2
    have hφf : φ (ofLp μ (toLpCc μ f hfc hfs)) = ∫ a, f a * q a ∂μ :=
      mul_right_cancel₀ hG₀ hEq
    rw [hφf, fourierTransform_apply]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    show f a * q a = f a * conj ((χ a : Circle) : ℂ)
    rw [hχconj a]

  have hall : ∀ F : L1G μ, φ F = fourier μ F χ := fun F =>
    funext_of_dense μ (fun Fp => φ (ofLp μ Fp)) (fun Fp => fourierTransform μ ⇑Fp χ)
      hφcont (continuous_fourierTransform_coeFn μ χ)
      (fun f hfc hfs => by
        rw [fourierTransform_coeFn_toLpCc μ f hfc hfs]
        exact hrep f hfc hfs) (toLp μ F)

  refine ⟨χ, hall, ?_⟩
  intro χ' hχ'
  by_contra hne
  obtain ⟨f, hfc, hfs, hsep⟩ := fourierTransform_separates μ hne
  have h1 : fourierTransform μ f χ' = fourierTransform μ f χ := by
    have e1 := (hχ' (ofLp μ (toLpCc μ f hfc hfs))).symm.trans
      (hall (ofLp μ (toLpCc μ f hfc hfs)))
    rwa [fourier_ofLp_toLpCc μ f hfc hfs] at e1
  exact hsep h1

end L1G

end CharacterSpace

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set Topology WeakDual WeakDual.CharacterSpace
open scoped ComplexConjugate ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

namespace L1G

noncomputable instance : NormedCommRing (WithLp 1 (Unitization ℂ (L1G μ))) :=
  { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ (L1G μ)))) with
    mul_comm := fun x y => by
      rw [WithLp.ext_iff, WithLp.unitization_mul, WithLp.unitization_mul]
      exact mul_comm _ _ }

def unitizationInrCLM : L1G μ →L[ℂ] WithLp 1 (Unitization ℂ (L1G μ)) :=
  LinearMap.mkContinuous
    ((WithLp.linearEquiv 1 ℂ (Unitization ℂ (L1G μ))).symm.toLinearMap.comp
      (Unitization.inrHom ℂ ℂ (L1G μ)))
    1
    (fun x => by
      rw [one_mul]
      exact le_of_eq (WithLp.unitization_norm_inr x))

@[simp]
theorem unitizationInrCLM_apply (x : L1G μ) :
    unitizationInrCLM μ x = WithLp.toLp 1 (x : Unitization ℂ (L1G μ)) := rfl

theorem toLp_inr_mul (x y : L1G μ) :
    WithLp.toLp 1 ((x : Unitization ℂ (L1G μ))) * WithLp.toLp 1 ((y : Unitization ℂ (L1G μ)))
      = WithLp.toLp 1 (((x * y : L1G μ) : Unitization ℂ (L1G μ))) := by
  rw [WithLp.ext_iff, WithLp.unitization_mul]
  exact (Unitization.inr_mul ℂ x y).symm

def npow (F : L1G μ) : ℕ → L1G μ
  | 0 => F
  | n + 1 => F * npow F n

@[simp]
theorem npow_zero (F : L1G μ) : npow μ F 0 = F := rfl

@[simp]
theorem npow_succ (F : L1G μ) (n : ℕ) : npow μ F (n + 1) = F * npow μ F n := rfl

theorem toLp_inr_npow (F : L1G μ) (n : ℕ) :
    WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ))
      = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    calc WithLp.toLp 1 ((npow μ F (n + 1) : L1G μ) : Unitization ℂ (L1G μ))
        = WithLp.toLp 1 (((F * npow μ F n : L1G μ) : Unitization ℂ (L1G μ))) := rfl
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((npow μ F n : L1G μ) : Unitization ℂ (L1G μ)) :=
          (toLp_inr_mul μ F (npow μ F n)).symm
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))
            * WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1) := by rw [ih]
      _ = WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1 + 1) :=
          (pow_succ' _ _).symm

theorem spectrum_unitization_subset (F : L1G μ) :
    spectrum ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ⊆ insert (0 : ℂ) (Set.range (fourier μ F)) := by
  intro z hz
  obtain ⟨Φ, hΦ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  by_cases hψ0 : ∀ x : L1G μ, Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) = 0
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    rw [← hΦ]
    exact hψ0 F
  · push Not at hψ0
    obtain ⟨x₀, hx₀⟩ := hψ0

    set ψ : L1G μ →L[ℂ] ℂ := (toCLM Φ).comp (unitizationInrCLM μ) with hψdef
    have hψapply : ∀ x : L1G μ,
        ψ x = Φ (WithLp.toLp 1 ((x : Unitization ℂ (L1G μ)))) := fun x => rfl
    have hψne : ψ ≠ 0 := fun h => hx₀ (by rw [← hψapply x₀, h]; simp)
    have hψmul : ∀ x y : L1G μ, ψ (x * y) = ψ x * ψ y := by
      intro x y
      rw [hψapply, hψapply, hψapply, ← toLp_inr_mul μ x y]
      exact map_mul Φ _ _
    obtain ⟨χ, hχ, -⟩ := characterSpace_exists_char μ
      (⟨ψ, hψne, hψmul⟩ : characterSpace ℂ (L1G μ))
    refine Set.mem_insert_iff.mpr (Or.inr ⟨χ, ?_⟩)
    rw [← hΦ, ← hψapply F]
    exact (hχ F).symm

theorem spectralRadius_unitization_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) :
    spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))) ≤ ENNReal.ofReal C := by
  show (⨆ z ∈ spectrum ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ)))), (‖z‖₊ : ℝ≥0∞))
      ≤ ENNReal.ofReal C
  refine iSup₂_le fun z hz => ?_
  rcases Set.mem_insert_iff.mp (spectrum_unitization_subset μ F hz) with rfl | ⟨χ, rfl⟩
  · simp
  · have h1 : ‖fourier μ F χ‖₊ ≤ C.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC]
      exact h χ
    calc (‖fourier μ F χ‖₊ : ℝ≥0∞) ≤ (C.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
      _ = ENNReal.ofReal C := rfl

theorem exists_norm_npow_rpow_le (F : L1G μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ χ : PontryaginDual G, ‖fourier μ F χ‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ‖npow μ F n‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C + ε := by
  have hsr : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      ≤ ENNReal.ofReal C := spectralRadius_unitization_le μ F hC h
  have hlt : spectralRadius ℂ (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
      < ENNReal.ofReal (C + ε) :=
    lt_of_le_of_lt hsr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_add_of_pos_right C hε))
  have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius
    (WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))))
  have hev := hg.eventually_lt_const hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (‖WithLp.toLp 1 ((F : Unitization ℂ (L1G μ))) ^ (n + 1)‖₊ : ℝ≥0∞)
      ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ ENNReal.ofReal (C + ε) :=
    (hN (n + 1) (le_trans hn (Nat.le_succ n))).le
  rw [← toLp_inr_npow μ F n, WithLp.unitization_nnnorm_inr] at h1
  have hexp : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.coe_rpow_of_nonneg _ hexp,
    show ENNReal.ofReal (C + ε) = (((C + ε).toNNReal : ℝ≥0) : ℝ≥0∞) from rfl,
    ENNReal.coe_le_coe] at h1
  have h2 := NNReal.coe_le_coe.mpr h1
  rw [NNReal.coe_rpow, coe_nnnorm, Real.coe_toNNReal _ (by positivity)] at h2
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  exact h2

end L1G

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Topology OnePoint

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section OnePointExtension

variable {X : Type*} [TopologicalSpace X] [R1Space X]

section Zero

variable {β : Type*} [TopologicalSpace β] [Zero β]

def toContinuousMapOnePoint (f : C₀(X, β)) : C(OnePoint X, β) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    rw [coclosedCompact_eq_cocompact]
    exact zero_at_infty f

@[simp]
theorem toContinuousMapOnePoint_apply_coe (f : C₀(X, β)) (x : X) :
    toContinuousMapOnePoint f (x : OnePoint X) = f x :=
  rfl

@[simp]
theorem toContinuousMapOnePoint_apply_infty (f : C₀(X, β)) :
    toContinuousMapOnePoint f ∞ = 0 :=
  rfl

end Zero

theorem isometry_toContinuousMapOnePoint {β : Type*} [PseudoMetricSpace β] [Zero β] :
    Isometry (toContinuousMapOnePoint : C₀(X, β) → C(OnePoint X, β)) := by
  refine Isometry.of_dist_eq fun f g =>
    le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr fun p => ?_) ?_
  · induction p using OnePoint.rec with
    | infty => simp
    | coe x =>
      calc dist (toContinuousMapOnePoint f x) (toContinuousMapOnePoint g x)
          = dist (f.toBCF x) (g.toBCF x) := rfl
        _ ≤ dist f.toBCF g.toBCF := BoundedContinuousFunction.dist_coe_le_dist x
        _ = dist f g := dist_toBCF_eq_dist
  · rw [← dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
    calc dist (f.toBCF x) (g.toBCF x)
        = dist (toContinuousMapOnePoint f (x : OnePoint X))
            (toContinuousMapOnePoint g (x : OnePoint X)) := rfl
      _ ≤ dist (toContinuousMapOnePoint f) (toContinuousMapOnePoint g) :=
          ContinuousMap.dist_apply_le_dist _

variable (𝕜 : Type*) [RCLike 𝕜]

def toContinuousMapOnePointHom : C₀(X, 𝕜) →⋆ₙₐ[𝕜] C(OnePoint X, 𝕜) where
  toFun := toContinuousMapOnePoint
  map_smul' r f := by ext p; induction p using OnePoint.rec <;> simp
  map_zero' := by ext p; induction p using OnePoint.rec <;> simp
  map_add' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_mul' f g := by ext p; induction p using OnePoint.rec <;> simp
  map_star' f := by ext p; induction p using OnePoint.rec <;> simp

@[simp]
theorem coe_toContinuousMapOnePointHom :
    ⇑(toContinuousMapOnePointHom 𝕜 : C₀(X, 𝕜) →⋆ₙₐ[𝕜] C(OnePoint X, 𝕜)) =
      toContinuousMapOnePoint :=
  rfl

end OnePointExtension

section StoneWeierstrass

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
variable {𝕜 : Type*} [RCLike 𝕜]

theorem nonUnitalStarSubalgebra_dense_of_separatesPoints
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hnz : ∀ x : X, ∃ f ∈ A, f x ≠ 0) :
    Dense (A : Set C₀(X, 𝕜)) := by

  set M : NonUnitalStarSubalgebra 𝕜 C(OnePoint X, 𝕜) := A.map (toContinuousMapOnePointHom 𝕜)
    with hM
  set B : StarSubalgebra 𝕜 C(OnePoint X, 𝕜) := StarAlgebra.adjoin 𝕜 (M : Set C(OnePoint X, 𝕜))
    with hB
  set φ : C(OnePoint X, 𝕜) →⋆ₐ[𝕜] 𝕜 := ContinuousMap.evalStarAlgHom 𝕜 𝕜 (∞ : OnePoint X)
    with hφ

  have hM0 : ∀ g ∈ M, g ∞ = 0 := by
    intro g hg
    obtain ⟨f, -, rfl⟩ := NonUnitalStarSubalgebra.mem_map.mp hg
    simp
  have hMB : (M : Set C(OnePoint X, 𝕜)) ⊆ B := StarAlgebra.subset_adjoin 𝕜 _
  have hΦA : ∀ f ∈ A, toContinuousMapOnePoint f ∈ M := fun f hf =>
    NonUnitalStarSubalgebra.mem_map.mpr ⟨f, hf, rfl⟩

  have hBsep : B.SeparatesPoints := by
    intro p q hpq
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hpq
      | coe y =>
        obtain ⟨f, hfA, hfy⟩ := hnz y
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using Ne.symm hfy⟩
    | coe x =>
      induction q using OnePoint.rec with
      | infty =>
        obtain ⟨f, hfA, hfx⟩ := hnz x
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using hfx⟩
      | coe y =>
        obtain ⟨f, hfA, hfxy⟩ := hsep x y (by simpa using hpq)
        exact ⟨_, ⟨_, hMB (hΦA f hfA), rfl⟩, by simpa using hfxy⟩

  have hBdense : closure (B : Set C(OnePoint X, 𝕜)) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hBsep,
      StarSubalgebra.coe_top]

  have hBM : (B : Set C(OnePoint X, 𝕜)) ∩ RingHom.ker φ = (M : Set C(OnePoint X, 𝕜)) := by
    ext g
    constructor
    · rintro ⟨hgB, hgφ⟩
      rw [SetLike.mem_coe, ← StarSubalgebra.mem_toSubalgebra, ← Subalgebra.mem_toSubmodule,
        hB, StarAlgebra.adjoin_nonUnitalStarSubalgebra_eq_span, Submodule.mem_sup] at hgB
      obtain ⟨u, hu, m, hm, rfl⟩ := hgB
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ] at hgφ
      rw [NonUnitalSubalgebra.mem_toSubmodule] at hm
      have hc : c = 0 := by simpa [hM0 m hm] using hgφ
      simpa [hc] using hm
    · intro hg
      refine ⟨hMB hg, ?_⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ]
      simpa using hM0 g hg

  have hMker : closure (M : Set C(OnePoint X, 𝕜)) = (RingHom.ker φ : Set C(OnePoint X, 𝕜)) := by
    rw [← hBM, ContinuousMap.AlgHom.closure_ker_inter φ (continuous_eval_const _) B,
      hBdense, Set.univ_inter]

  have hemb : IsEmbedding (toContinuousMapOnePoint : C₀(X, 𝕜) → C(OnePoint X, 𝕜)) :=
    isometry_toContinuousMapOnePoint.isEmbedding
  rw [dense_iff_closure_eq, hemb.closure_eq_preimage_closure_image]
  have himage : toContinuousMapOnePoint '' (A : Set C₀(X, 𝕜)) = (M : Set C(OnePoint X, 𝕜)) := by
    rw [hM, NonUnitalStarSubalgebra.coe_map, coe_toContinuousMapOnePointHom]
  rw [himage, hMker]
  exact Set.eq_univ_of_forall fun f => by
    simp [RingHom.mem_ker, hφ]

theorem nonUnitalStarSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (A : NonUnitalStarSubalgebra 𝕜 C₀(X, 𝕜))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hnz : ∀ x : X, ∃ f ∈ A, f x ≠ 0) :
    A.topologicalClosure = ⊤ :=
  SetLike.ext' <|
    (nonUnitalStarSubalgebra_dense_of_separatesPoints A hsep hnz).closure_eq

end StoneWeierstrass

end ZeroAtInftyContinuousMap

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {μ σ : Measure X} {ν : Measure Y} {F : X → Y → E}

theorem continuous_integral_right_of_forall_compl_eq_zero
    [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {K : Set Y} (hK : IsCompact K)
    (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    Continuous fun x ↦ ∫ y, F x y ∂ν := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hK hF.continuousOn
    fun x y _ hy ↦ hsupp x y hy

theorem continuous_integral_left_of_forall_compl_eq_zero
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hF : Continuous (uncurry F)) {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ x y, x ∉ K → F x y = 0) :
    Continuous fun y ↦ ∫ x, F x y ∂μ := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (f := fun y x ↦ F x y) hK
    (hF.comp continuous_swap).continuousOn fun y x _ hx ↦ hsupp x y hx

theorem integral_integral_swap_of_finite_of_compactSupport
    [T2Space X] [LocallyCompactSpace X] [R1Space Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop] [IsFiniteMeasureOnCompacts ν]
    (hF : Continuous (uncurry F)) {C : ℝ} (hC : ∀ x y, ‖F x y‖ ≤ C)
    {K : Set Y} (hK : IsCompact K) (hsupp : ∀ x y, y ∉ K → F x y = 0) :
    ∫ x, ∫ y, F x y ∂ν ∂σ = ∫ y, ∫ x, F x y ∂σ ∂ν := by

  have hcpt : ∀ n : ℕ, ∃ L, L ⊆ univ ∧ IsCompact L ∧ σ univ < σ L + (n : ℝ≥0∞)⁻¹ := fun n ↦
    MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top σ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose L hLsub hLcomp hLlt using hcpt
  set Ks : ℕ → Set X := fun n ↦ ⋃ m ∈ Finset.range (n + 1), L m with hKs
  have hKscomp : ∀ n, IsCompact (Ks n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun m _ ↦ hLcomp m
  have hKsmono : Monotone Ks := fun a b hab x hx ↦ by
    simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, by omega, hxm⟩
  have hKscompl : ∀ n, σ (Ks n)ᶜ ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hLK : L n ⊆ Ks n := fun x hx ↦ by
      simp only [hKs, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨n, by omega, hx⟩
    refine (measure_mono (compl_subset_compl.2 hLK)).trans ?_
    rw [measure_compl (hLcomp n).isClosed.measurableSet (measure_ne_top σ _)]
    exact tsub_le_iff_left.2 (hLlt n).le

  choose φ hφ1 hφ0 hφsupp hφ01 using fun n ↦
    exists_continuous_one_zero_of_isCompact (hKscomp n) isClosed_empty (disjoint_empty _)
  have hφnorm : ∀ n x, ‖φ n x‖ ≤ 1 := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 n x).1]
    exact (hφ01 n x).2

  have hae : ∀ᵐ x ∂σ, ∀ᶠ n in atTop, φ n x = 1 := by
    have h0 : σ (⋃ n, Ks n)ᶜ = 0 := by
      rw [compl_iUnion]
      by_contra h
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
      exact absurd ((measure_mono (iInter_subset _ n)).trans (hKscompl n)) (not_le.2 hn)
    have hmem : ∀ᵐ x ∂σ, x ∈ ⋃ n, Ks n := by
      rw [ae_iff]
      exact h0
    filter_upwards [hmem] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact eventually_atTop.2 ⟨n, fun m hm ↦ hφ1 m (hKsmono hm hn)⟩

  have hFncont : ∀ n, Continuous (uncurry fun x y ↦ φ n x • F x y) := fun n ↦
    ((φ n).continuous.comp continuous_fst).smul hF
  have hFnsupp : ∀ n, HasCompactSupport (uncurry fun x y ↦ φ n x • F x y) := by
    intro n
    apply HasCompactSupport.intro' ((hφsupp n).isCompact.prod hK.closure)
      ((isClosed_tsupport _).prod isClosed_closure)
    rintro ⟨x, y⟩ hxy
    rw [uncurry_apply_pair]
    by_cases hx : x ∈ tsupport (φ n)
    · have hy : y ∉ K := fun hyK ↦ hxy (mk_mem_prod hx (subset_closure hyK))
      rw [hsupp x y hy, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hswap : ∀ n : ℕ, ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ = ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν :=
    fun n ↦ integral_integral_swap_of_hasCompactSupport (hFncont n) (hFnsupp n)

  have hg : Continuous fun x ↦ ∫ y, F x y ∂ν :=
    continuous_integral_right_of_forall_compl_eq_zero hF hK hsupp
  have hg_bound : ∀ x, ‖∫ y, F x y ∂ν‖ ≤ C * ν.real K := fun x ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hsupp x y hy]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y _ ↦ hC x y

  have hLHS : Tendsto (fun n ↦ ∫ x, ∫ y, φ n x • F x y ∂ν ∂σ) atTop
      (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
    have hmain : Tendsto (fun n ↦ ∫ x, φ n x • ∫ y, F x y ∂ν ∂σ) atTop
        (𝓝 (∫ x, ∫ y, F x y ∂ν ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ν.real K)
        (fun n ↦ (((φ n).continuous.smul hg).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hg_bound x)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]
    refine hmain.congr fun n ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (integral_smul (φ n x) (F x)).symm

  have hGncont : ∀ n, Continuous fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    continuous_integral_left_of_forall_compl_eq_zero (hFncont n) (hφsupp n).isCompact
      fun x y hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hGnsupp : ∀ n, HasCompactSupport fun y ↦ ∫ x, φ n x • F x y ∂σ := fun n ↦
    HasCompactSupport.intro' hK.closure isClosed_closure fun y hy ↦ by
      have h : ∀ x, φ n x • F x y = 0 := fun x ↦ by
        rw [hsupp x y fun hyK ↦ hy (subset_closure hyK), smul_zero]
      simp [h]
  have hRHS : Tendsto (fun n ↦ ∫ y, ∫ x, φ n x • F x y ∂σ ∂ν) atTop
      (𝓝 (∫ y, ∫ x, F x y ∂σ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closure K).indicator fun _ ↦ C * σ.real univ)
      (fun n ↦ ((hGncont n).integrable_of_hasCompactSupport
        (hGnsupp n)).aestronglyMeasurable) ?_
      (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · rw [integrable_indicator_iff isClosed_closure.measurableSet]
      exact integrableOn_const hK.closure.measure_ne_top
    · by_cases hy : y ∈ closure K
      · rw [indicator_of_mem hy]
        refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · have hy' : ∀ x, φ n x • F x y = 0 := fun x ↦ by
          rw [hsupp x y fun h ↦ hy (subset_closure h), smul_zero]
        simp [hy', indicator_of_notMem hy]
    ·
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (((φ n).continuous.smul (hF.uncurry_right y)).integrable_of_hasCompactSupport
          (hφsupp n).smul_right).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφnorm n x)).trans (hC x y)
      · filter_upwards [hae] with x hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hx] with n hn
        rw [hn, one_smul]

  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hswap n).symm)

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal ZeroAtInfty CompactlySupported

namespace PontryaginDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section CcFourierC0

def ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    C₀(PontryaginDual G, ℂ) where
  toFun := fourierTransform μ f
  continuous_toFun := continuous_fourierTransform μ (hfc.integrable_of_hasCompactSupport hfs)
  zero_at_infty' :=
    tendsto_fourierTransform_cocompact μ (hfc.integrable_of_hasCompactSupport hfs)

@[simp]
theorem coe_ccFourierC0 (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(ccFourierC0 μ f hfc hfs) = fourierTransform μ f :=
  rfl

theorem ccFourierC0_apply (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (χ : PontryaginDual G) : ccFourierC0 μ f hfc hfs χ = fourierTransform μ f χ :=
  rfl

end CcFourierC0

section Subalgebra

def ccFourierSubalgebra : NonUnitalStarSubalgebra ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨f + g, hfc.add hgc, hfs.add hgs, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.add_apply]
    exact (congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
      (hgc.integrable_of_hasCompactSupport hgs)) χ).symm
  zero_mem' := by
    refine ⟨0, continuous_const, HasCompactSupport.zero, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    show (0 : ℂ) = fourierTransform μ (0 : G → ℂ) χ
    rw [fourierTransform_apply]
    simp
  mul_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    refine ⟨mconv μ f g, hfc.mconv μ hfs hgc hgs, hfs.mconv μ hgs, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply]
    exact (fourierTransform_mconv μ hfc hfs hgc hgs χ).symm
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    refine ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f), ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.smul_apply]
    exact (congrFun (fourierTransform_smul μ c f) χ).symm
  star_mem' := by
    rintro u ⟨f, hfc, hfs, rfl⟩
    refine ⟨mstar f, hfc.mstar, hfs.mstar, ?_⟩
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    exact (fourierTransform_mstar μ f χ).symm

theorem mem_ccFourierSubalgebra_iff {u : C₀(PontryaginDual G, ℂ)} :
    u ∈ ccFourierSubalgebra μ ↔
      ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
        u = ccFourierC0 μ f hfc hfs :=
  Iff.rfl

theorem ccFourierC0_mem_ccFourierSubalgebra (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : ccFourierC0 μ f hfc hfs ∈ ccFourierSubalgebra μ :=
  ⟨f, hfc, hfs, rfl⟩

theorem dense_ccFourierSubalgebra :
    Dense (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
  refine ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_dense_of_separatesPoints
    (ccFourierSubalgebra μ) (fun χ χ' hne => ?_) (fun χ => ?_)
  · obtain ⟨f, hfc, hfs, hsep⟩ := fourierTransform_separates μ hne
    exact ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, hsep⟩
  · obtain ⟨f, hfc, hfs, hone⟩ := exists_fourierTransform_eq_one μ χ
    refine ⟨ccFourierC0 μ f hfc hfs,
      ccFourierC0_mem_ccFourierSubalgebra μ f hfc hfs, ?_⟩
    show fourierTransform μ f χ ≠ 0
    rw [hone]
    exact one_ne_zero

theorem exists_cc_fourier_close (u : C₀(PontryaginDual G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      ‖ccFourierC0 μ f hfc hfs - u‖ ≤ ε := by
  obtain ⟨v, hvA, hvu⟩ := Metric.mem_closure_iff.mp (dense_ccFourierSubalgebra μ u) ε hε
  obtain ⟨f, hfc, hfs, rfl⟩ := hvA
  refine ⟨f, hfc, hfs, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hvu.le

end Subalgebra

section C0Integration

variable {Y : Type*} [TopologicalSpace Y]

theorem _root_.ZeroAtInftyContinuousMap.norm_apply_le (v : C₀(Y, ℂ)) (p : Y) : ‖v p‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm v.toBCF p

variable {mY : MeasurableSpace Y} [OpensMeasurableSpace Y]
  (σ : Measure Y) [IsFiniteMeasure σ]

theorem _root_.ZeroAtInftyContinuousMap.integrable (v : C₀(Y, ℂ)) : Integrable (⇑v) σ :=
  (integrable_const ‖v‖).mono' (map_continuous v).aestronglyMeasurable
    (Eventually.of_forall fun p => v.norm_apply_le p)

theorem _root_.MeasureTheory.continuous_integral_zeroAtInfty :
    Continuous fun v : C₀(Y, ℂ) => ∫ p, v p ∂σ := by
  refine (LipschitzWith.of_dist_le_mul (K := (σ Set.univ).toNNReal) fun v w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖(∫ p, v p ∂σ) - ∫ p, w p ∂σ‖
      = ‖∫ p, (v p - w p) ∂σ‖ := by
        rw [integral_sub (v.integrable σ) (w.integrable σ)]
    _ ≤ ∫ _, ‖v - w‖ ∂σ := by
        refine norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun p => ?_)
        rw [← ZeroAtInftyContinuousMap.sub_apply]
        exact (v - w).norm_apply_le p
    _ = σ.real Set.univ * ‖v - w‖ := by rw [integral_const, smul_eq_mul]
    _ = ((σ Set.univ).toNNReal : ℝ) * ‖v - w‖ := rfl

end C0Integration

section Testing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem _root_.Continuous.eq_zero_of_forall_integral_cc_eq_zero {u : X → ℂ} (hu : Continuous u)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x • u x ∂ν = 0) :
    ∀ x, u x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < ‖u x₀‖ := norm_pos_iff.mpr hne

  have hVnhds : {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => ‖u x - u x₀‖ := (hu.sub continuous_const).norm
    have h0 : Set.Iio (‖u x₀‖ / 2) ∈ nhds ((fun x => ‖u x - u x₀‖) x₀) := by
      simpa using Iio_mem_nhds (half_pos hpos)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨V, hVsub, hVopen, hVx₀⟩ := mem_nhds_iff.mp hVnhds

  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hVx₀)
  obtain ⟨g, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
  have hgsupp : tsupport ⇑g ⊆ {x : X | ‖u x - u x₀‖ < ‖u x₀‖ / 2} := by
    have h1 : support ⇑g ⊆ interior L := fun x hx => by
      by_contra hxL
      exact hx (hg0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVsub)
  have hgint : Integrable (⇑g) ν := g.continuous.integrable_of_hasCompactSupport hgs
  have hgpos : 0 < ∫ x, g x ∂ν :=
    integral_pos_of_integrable_nonneg_nonzero (x := x₀) g.continuous hgint
      (fun x => (hg01 x).1) (by rw [hg1 rfl]; exact one_ne_zero)

  have hint1 : Integrable (fun x => g x • (u x - u x₀)) ν :=
    (g.continuous.smul (hu.sub continuous_const)).integrable_of_hasCompactSupport
      hgs.smul_right
  have hint2 : Integrable (fun x => g x • u x₀) ν := hgint.smul_const (u x₀)
  have hsplit : ∫ x, g x • u x ∂ν
      = (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ := by
    rw [← integral_smul_const, ← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show g x • u x = g x • (u x - u x₀) + g x • u x₀
    rw [smul_sub, sub_add_cancel]
  have hzero : ∫ x, g x • u x ∂ν = 0 := h ⇑g g.continuous hgs hgnonneg
  have hsum : (∫ x, g x • (u x - u x₀) ∂ν) + (∫ x, g x ∂ν) • u x₀ = 0 := by
    rw [← hsplit]
    exact hzero
  have hneg : (∫ x, g x ∂ν) • u x₀ = -(∫ x, g x • (u x - u x₀) ∂ν) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)

  have hbound : ‖∫ x, g x • (u x - u x₀) ∂ν‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := by
    have hpt : ∀ x, ‖g x • (u x - u x₀)‖ ≤ g x * (‖u x₀‖ / 2) := by
      intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgnonneg x)]
      by_cases hx : x ∈ tsupport ⇑g
      · exact mul_le_mul_of_nonneg_left (hgsupp hx).le (hgnonneg x)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    refine (norm_integral_le_of_norm_le (hgint.mul_const _)
      (Eventually.of_forall hpt)).trans_eq ?_
    exact integral_mul_const _ _

  have hfinal : (∫ x, g x ∂ν) * ‖u x₀‖ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) :=
    calc (∫ x, g x ∂ν) * ‖u x₀‖
        = ‖(∫ x, g x ∂ν) • u x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgpos.le]
      _ = ‖∫ x, g x • (u x - u x₀) ∂ν‖ := by rw [hneg, norm_neg]
      _ ≤ (∫ x, g x ∂ν) * (‖u x₀‖ / 2) := hbound
  have hcontra : ‖u x₀‖ ≤ ‖u x₀‖ / 2 := le_of_mul_le_mul_left hfinal hgpos
  linarith

end Testing

section FourierStieltjes

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

theorem integral_fourierTransform_cc (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ χ, fourierTransform μ f χ ∂σ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hfs

  have heval : Continuous fun p : PontryaginDual G × G => ((p.1 p.2 : Circle) : ℂ) := by
    change Continuous fun p : (G →ₜ* Circle) × G => ((p.1 p.2 : Circle) : ℂ)
    exact continuous_induced_dom.comp continuous_eval
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (x : G) =>
      f x * conj (χ x : ℂ)) :=
    (hfc.comp continuous_snd).mul (Complex.continuous_conj.comp heval)
  have hFb : ∀ (χ : PontryaginDual G) (x : G), ‖f x * conj (χ x : ℂ)‖ ≤ C := by
    intro χ x
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact hC x
  have hFsupp : ∀ (χ : PontryaginDual G) (x : G), x ∉ tsupport f →
      f x * conj (χ x : ℂ) = 0 := fun χ x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  calc ∫ χ, fourierTransform μ f χ ∂σ
      = ∫ χ, ∫ x, f x * conj (χ x : ℂ) ∂μ ∂σ := rfl
    _ = ∫ x, ∫ χ, f x * conj (χ x : ℂ) ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hfs hFsupp
    _ = ∫ x, f x * conj (∫ χ, (χ x : ℂ) ∂σ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        calc ∫ χ, f x * conj (χ x : ℂ) ∂σ
            = f x * ∫ χ, conj (χ x : ℂ) ∂σ := integral_const_mul _ _
          _ = f x * conj (∫ χ, (χ x : ℂ) ∂σ) := by rw [integral_conj]

include μ in

theorem measure_ext_of_forall_integral_char_eq
    {σ₁ σ₂ : Measure (PontryaginDual G)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [σ₁.Regular] [σ₂.Regular]
    (h : ∀ x : G, ∫ χ, (χ x : ℂ) ∂σ₁ = ∫ χ, (χ x : ℂ) ∂σ₂) : σ₁ = σ₂ := by

  have hEqOn : Set.EqOn (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂)
      (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
    intro v hv
    obtain ⟨f, hfc, hfs, rfl⟩ := hv
    show ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₁ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₂
    simp only [ccFourierC0_apply]
    rw [integral_fourierTransform_cc μ σ₁ hfc hfs, integral_fourierTransform_cc μ σ₂ hfc hfs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f x * conj (∫ χ, (χ x : ℂ) ∂σ₁) = f x * conj (∫ χ, (χ x : ℂ) ∂σ₂)
    rw [h x]

  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₁)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂σ₂ :=
    Continuous.ext_on (dense_ccFourierSubalgebra μ)
      (continuous_integral_zeroAtInfty σ₁) (continuous_integral_zeroAtInfty σ₂) hEqOn

  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun γ => ?_
  have hγc : Continuous fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (map_continuous γ)
  have hγs : HasCompactSupport fun χ : PontryaginDual G => ((γ χ : ℝ) : ℂ) :=
    γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h2 : ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ :=
    congrFun hfun
      { toFun := fun χ => ((γ χ : ℝ) : ℂ)
        continuous_toFun := hγc
        zero_at_infty' := hγs.is_zero_at_infty }
  rw [show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₁ = ((∫ χ, γ χ ∂σ₁ : ℝ) : ℂ) from integral_ofReal,
    show ∫ χ, ((γ χ : ℝ) : ℂ) ∂σ₂ = ((∫ χ, γ χ ∂σ₂ : ℝ) : ℂ) from integral_ofReal] at h2
  exact_mod_cast h2

end FourierStieltjes

end PontryaginDual

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported

namespace MeasureTheory

section C0Density

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem _root_.ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le (u : C₀(X, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(X, ℂ), HasCompactSupport ⇑w ∧ ‖w - u‖ ≤ ε := by

  have hsmall : {x : X | ‖u x‖ < ε} ∈ Filter.cocompact X := by
    have h1 : Tendsto ⇑u (Filter.cocompact X) (nhds 0) := u.zero_at_infty'
    have h2 := h1 (Metric.ball_mem_nhds (0 : ℂ) hε)
    refine Filter.mem_of_superset h2 fun x hx => ?_
    simpa [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨K₀, hK₀comp, hK₀sub⟩ := Filter.mem_cocompact.mp hsmall

  obtain ⟨ψ, hψ1, -, hψs, hψ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK₀comp isClosed_empty (Set.disjoint_empty K₀)
  have hwc : Continuous fun x => ((ψ x : ℝ) : ℂ) * u x :=
    (Complex.continuous_ofReal.comp ψ.continuous).mul (map_continuous u)
  have hws : HasCompactSupport fun x => ((ψ x : ℝ) : ℂ) * u x := by
    refine hψs.mono fun x hx => ?_
    simp only [mem_support] at hx ⊢
    intro h0
    exact hx (by rw [h0, Complex.ofReal_zero, zero_mul])
  refine ⟨⟨⟨fun x => ((ψ x : ℝ) : ℂ) * u x, hwc⟩, hws.is_zero_at_infty⟩, hws, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hε.le).mpr fun x => ?_
  show ‖((ψ x : ℝ) : ℂ) * u x - u x‖ ≤ ε
  by_cases hx : x ∈ K₀
  · have h1 : ψ x = 1 := hψ1 hx
    rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact hε.le
  · have hxs : ‖u x‖ < ε := hK₀sub hx
    have hb : ‖((ψ x : ℝ) : ℂ) * u x - u x‖ = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := by
      rw [← norm_mul]
      congr 1
      push_cast
      ring
    have h01 := hψ01 x
    have hle1 : ‖((ψ x - 1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h01.1, h01.2], by linarith [h01.1, h01.2]⟩
    calc ‖((ψ x : ℝ) : ℂ) * u x - u x‖
        = ‖((ψ x - 1 : ℝ) : ℂ)‖ * ‖u x‖ := hb
      _ ≤ 1 * ε := mul_le_mul hle1 hxs.le (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

end C0Density

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section Equicontinuity

theorem _root_.IsCompact.exists_nhds_one_forall_norm_char_sub_one_le
    {Q : Set (PontryaginDual G)} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ nhds (1 : G), ∀ χ ∈ Q, ∀ x ∈ W, ‖(χ x : ℂ) - 1‖ ≤ ε := by
  obtain ⟨C, hCcomp, hCnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hrpos : 0 < min (ε / 2) Real.pi := lt_min (by linarith) Real.pi_pos
  set N : Set (PontryaginDual G) :=
    {ψ | ∀ x ∈ C, ‖(ψ x : ℂ) - 1‖ < min (ε / 2) Real.pi} with hNdef
  have hN : N ∈ nhds (1 : PontryaginDual G) :=
    PontryaginDual.eventually_uniform_arc hCcomp hrpos (min_le_right _ _)
  have hUχ : ∀ χ₀ : PontryaginDual G,
      (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N ∈ nhds χ₀ := by
    intro χ₀
    have hc : Continuous fun χ : PontryaginDual G => χ / χ₀ :=
      continuous_id.div' continuous_const
    have h1 : N ∈ nhds ((fun χ : PontryaginDual G => χ / χ₀) χ₀) := by
      simpa [div_self'] using hN
    exact hc.continuousAt.preimage_mem_nhds h1
  obtain ⟨t, -, hcover⟩ :=
    hQ.elim_nhds_subcover (fun χ₀ => (fun χ : PontryaginDual G => χ / χ₀) ⁻¹' N)
      fun χ₀ _ => hUχ χ₀
  have hVmem : ∀ χ₀ : PontryaginDual G,
      {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2} ∈ nhds (1 : G) := by
    intro χ₀
    have hc : Continuous fun x : G => ‖(χ₀ x : ℂ) - 1‖ :=
      ((continuous_induced_dom.comp (map_continuous χ₀)).sub continuous_const).norm
    have h1 : Set.Iio (ε / 2) ∈ nhds ((fun x : G => ‖(χ₀ x : ℂ) - 1‖) 1) := by
      have h2 : ((χ₀ (1 : G) : Circle) : ℂ) = 1 := by rw [_root_.map_one, Circle.coe_one]
      simpa [h2] using Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)
    exact hc.continuousAt.preimage_mem_nhds h1
  refine ⟨C ∩ ⋂ χ₀ ∈ t, {x : G | ‖(χ₀ x : ℂ) - 1‖ < ε / 2},
    Filter.inter_mem hCnhds ((Filter.biInter_finset_mem t).mpr fun χ₀ _ => hVmem χ₀),
    fun χ hχQ x hx => ?_⟩
  obtain ⟨hxC, hxV⟩ := hx
  obtain ⟨χ₀, hχ₀t, hχdiv⟩ : ∃ χ₀ ∈ t, χ / χ₀ ∈ N := by
    have h := hcover hχQ
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using h
  have h1 : ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ ≤ ε / 2 := by
    rw [PontryaginDual.norm_coe_sub_coe]
    exact ((hχdiv x hxC).trans_le (min_le_left _ _)).le
  have h2 : ‖(χ₀ x : ℂ) - 1‖ ≤ ε / 2 := (Set.mem_iInter₂.mp hxV χ₀ hχ₀t).le
  calc ‖(χ x : ℂ) - 1‖
      = ‖((χ x : ℂ) - (χ₀ x : ℂ)) + ((χ₀ x : ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ + ‖(χ₀ x : ℂ) - 1‖ := norm_add_le _ _
    _ ≤ ε := by linarith

end Equicontinuity

section PosPairing

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

private theorem integrable_coeFn_mul_posType (F : Lp ℂ 1 μ) :
    Integrable (fun x => F x * φ x) μ :=
  (L1.integrable_coeFn F).mul_bdd hφc.aestronglyMeasurable
    (Eventually.of_forall fun x => hφ.norm_apply_le x)

def posPairing : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F : Lp ℂ 1 μ => ∫ x, F x * φ x ∂μ
      map_add' := fun F K => by
        rw [← integral_add (integrable_coeFn_mul_posType μ hφ hφc F)
          (integrable_coeFn_mul_posType μ hφ hφc K)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add F K] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c F] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ⟨(φ 1).re, fun F => by
      calc ‖∫ x, F x * φ x ∂μ‖
          ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
            refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
        _ = (φ 1).re * ‖F‖ := by
            rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]⟩

@[simp]
theorem posPairing_apply (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc F = ∫ x, F x * φ x ∂μ := rfl

theorem norm_posPairing_apply_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖F‖ := by
  rw [posPairing_apply]
  calc ‖∫ x, F x * φ x ∂μ‖
      ≤ ∫ x, ‖F x‖ * (φ 1).re ∂μ := by
        refine norm_integral_le_of_norm_le (((L1.integrable_coeFn F).norm).mul_const _)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ.norm_apply_le x) (norm_nonneg _)
    _ = (φ 1).re * ‖F‖ := by
        rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_comm]

theorem posPairing_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  rw [posPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

theorem posPairing_L1star (F : Lp ℂ 1 μ) :
    posPairing μ hφ hφc (L1star μ F) = conj (posPairing μ hφ hφc F) := by
  have h1 : posPairing μ hφ hφc (L1star μ F) = ∫ x, conj (F x⁻¹) * φ x ∂μ := by
    rw [posPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_L1star μ F] with x hx
    rw [hx, mstar_apply]
  rw [h1]
  calc ∫ x, conj (F x⁻¹) * φ x ∂μ
      = ∫ x, conj (F x⁻¹) * φ x⁻¹⁻¹ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x⁻¹) * φ x = conj (F x⁻¹) * φ x⁻¹⁻¹
        rw [inv_inv]
    _ = ∫ x, conj (F x) * φ x⁻¹ ∂μ :=
        integral_inv_eq_self (fun x => conj (F x) * φ x⁻¹) μ
    _ = ∫ x, conj (F x * φ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show conj (F x) * φ x⁻¹ = conj (F x * φ x)
        rw [hφ.apply_inv x, ← _root_.map_mul]
    _ = conj (∫ x, F x * φ x ∂μ) := integral_conj
    _ = conj (posPairing μ hφ hφc F) := by rw [posPairing_apply]

theorem posPairing_star_mul_self_nonneg (F : Lp ℂ 1 μ) :
    0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ F) F) := by
  have hcont : Continuous fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K) := by
    apply (posPairing μ hφ hφc).continuous.comp
    exact (mulCLM μ).continuous₂.comp ((continuous_L1star μ).prodMk continuous_id)
  have hclosed : IsClosed ((fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z}) :=
    (isClosed_Ici (a := (0 : ℂ))).preimage hcont
  have hsub : (ccSubmodule μ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    intro K hK
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hK
    have hrw : K = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    show 0 ≤ posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)
    rw [hrw, L1star_toLpCc μ f hfc hfs,
      mulCLM_toLpCc μ (mstar f) f hfc.mstar hfs.mstar hfc hfs,
      posPairing_toLpCc μ hφ hφc _ _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  have huniv : (Set.univ : Set (Lp ℂ 1 μ)) ⊆ (fun K : Lp ℂ 1 μ =>
      posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)) ⁻¹' {z : ℂ | 0 ≤ z} := by
    rw [← (dense_ccSubmodule μ).closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ F)

end PosPairing

section CauchySchwarz

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_mul_sq_le (F K : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) K)‖ ^ 2
      ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re
        * (posPairing μ hφ hφc (mulCLM μ (L1star μ K) K)).re := by
  set B : Lp ℂ 1 μ → Lp ℂ 1 μ → ℂ :=
    fun X Y => posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y) with hBdef
  show ‖B F K‖ ^ 2 ≤ (B F F).re * (B K K).re
  have hBpos : ∀ X, 0 ≤ B X X := fun X => posPairing_star_mul_self_nonneg μ hφ hφc X
  have hBconj : ∀ X Y, conj (B X Y) = B Y X := by
    intro X Y
    calc conj (B X Y) = posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y)) :=
          (posPairing_L1star μ hφ hφc _).symm
      _ = B Y X := by
          show posPairing μ hφ hφc (L1star μ (mulCLM μ (L1star μ X) Y))
            = posPairing μ hφ hφc (mulCLM μ (L1star μ Y) X)
          rw [L1star_mulCLM μ, L1star_L1star μ, mulCLM_comm μ]
  have hBsmul_left : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B (c • X) Y = conj c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (c • X)) Y)
      = conj c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [L1star_smul μ, map_smul, smul_apply, map_smul, smul_eq_mul]
  have hBsmul_right : ∀ (c : ℂ) (X Y : Lp ℂ 1 μ), B X (c • Y) = c * B X Y := by
    intro c X Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (c • Y))
      = c * posPairing μ hφ hφc (mulCLM μ (L1star μ X) Y)
    rw [map_smul, map_smul, smul_eq_mul]
  have hBadd_left : ∀ X X' Y : Lp ℂ 1 μ, B (X + X') Y = B X Y + B X' Y := by
    intro X X' Y
    show posPairing μ hφ hφc (mulCLM μ (L1star μ (X + X')) Y) = _
    rw [L1star_add μ, map_add, add_apply, map_add]
  have hBadd_right : ∀ X Y Y' : Lp ℂ 1 μ, B X (Y + Y') = B X Y + B X Y' := by
    intro X Y Y'
    show posPairing μ hφ hφc (mulCLM μ (L1star μ X) (Y + Y')) = _
    rw [map_add, map_add]
  have hFF : 0 ≤ (B F F).re := (Complex.nonneg_iff.mp (hBpos F)).1
  have hKK : 0 ≤ (B K K).re := (Complex.nonneg_iff.mp (hBpos K)).1
  rcases eq_or_ne (B F K) 0 with hz | hz
  · rw [hz, norm_zero]
    simpa using mul_nonneg hFF hKK
  · have hznorm : 0 < ‖B F K‖ := norm_pos_iff.mpr hz
    set z : ℂ := B F K with hzdef
    set u : ℂ := conj z / ((‖z‖ : ℝ) : ℂ) with hudef
    have hu_norm : ‖u‖ = 1 := by
      rw [hudef, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z), div_self hznorm.ne']
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [hudef, div_mul_eq_mul_div]
      rw [show conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) * ((‖z‖ : ℝ) : ℂ) by
        push_cast; ring]
      rw [mul_div_assoc, div_self (by exact_mod_cast hznorm.ne'), mul_one]
    have huu : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      norm_num
    set W : Lp ℂ 1 μ := u • K with hWdef
    have hBFW : B F W = ((‖z‖ : ℝ) : ℂ) := by
      rw [hWdef, hBsmul_right, ← hzdef]
      exact huz
    have hBWF : B W F = ((‖z‖ : ℝ) : ℂ) := by
      rw [← hBconj F W, hBFW, Complex.conj_ofReal]
    have hBWW : B W W = B K K := by
      rw [hWdef, hBsmul_left, hBsmul_right, ← mul_assoc, huu, one_mul]

    have hquad : ∀ t : ℝ,
        0 ≤ (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
      intro t
      have h0 := hBpos ((t : ℂ) • W + F)
      have hexp : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
          = (t : ℂ) * ((t : ℂ) * B K K)
            + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F)) := by
        have e1 : B ((t : ℂ) • W + F) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W + F) + B F ((t : ℂ) • W + F) :=
          hBadd_left _ _ _
        have e2 : B ((t : ℂ) • W) ((t : ℂ) • W + F)
            = B ((t : ℂ) • W) ((t : ℂ) • W) + B ((t : ℂ) • W) F := hBadd_right _ _ _
        have e3 : B F ((t : ℂ) • W + F) = B F ((t : ℂ) • W) + B F F := hBadd_right _ _ _
        have e4 : B ((t : ℂ) • W) ((t : ℂ) • W) = conj (t : ℂ) * ((t : ℂ) * B W W) := by
          rw [hBsmul_left, hBsmul_right]
        have e5 : B ((t : ℂ) • W) F = conj (t : ℂ) * B W F := hBsmul_left _ _ _
        have e6 : B F ((t : ℂ) • W) = (t : ℂ) * B F W := hBsmul_right _ _ _
        rw [e1, e2, e3, e4, e5, e6, Complex.conj_ofReal, hBWW, hBWF, hBFW]
        ring
      rw [hexp] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      have hcompute : ((t : ℂ) * ((t : ℂ) * B K K)
          + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + ((t : ℂ) * ((‖z‖ : ℝ) : ℂ) + B F F))).re
          = (B K K).re * (t * t) + 2 * ‖z‖ * t + (B F F).re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        ring
      rw [hcompute] at hre
      exact hre
    have hd := discrim_le_zero hquad
    rw [discrim] at hd
    show ‖z‖ ^ 2 ≤ (B F F).re * (B K K).re
    nlinarith [hd]

end CauchySchwarz

section FirstBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_sq_le (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  have hFF0 : 0 ≤ (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
    (Complex.nonneg_iff.mp (posPairing_star_mul_self_nonneg μ hφ hφc F)).1
  set R : ℝ :=
    Real.sqrt ((φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re) with hRdef

  have key : ∀ ε : ℝ, 0 < ε → ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ε + R := by
    intro ε hε
    obtain ⟨U, hU, hUprop⟩ := L1G.exists_bump_mul_close μ (L1G.ofLp μ F) hε
    have hU' : U ∩ U⁻¹ ∈ nhds (1 : G) := Filter.inter_mem hU (inv_mem_nhds_one G hU)
    obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ (U ∩ U⁻¹) hU'

    have hh'c : Continuous fun x : G => h x⁻¹ := hhc.comp continuous_inv
    have hsupp' : tsupport (fun x : G => h x⁻¹) = (tsupport h)⁻¹ := by
      have hs : support (fun x : G => h x⁻¹) = (support h)⁻¹ := by
        ext x
        simp only [mem_support, Set.mem_inv]
      unfold tsupport
      rw [hs, ← inv_closure]
    have hh's : HasCompactSupport fun x : G => h x⁻¹ := by
      have hcomp := IsCompact.inv (hhs : IsCompact (tsupport h))
      rwa [← hsupp'] at hcomp
    have hh'0 : ∀ x : G, 0 ≤ h x⁻¹ := fun x => hh0 x⁻¹
    have hh'supp : tsupport (fun x : G => h x⁻¹) ⊆ U := by
      rw [hsupp']
      intro x hx
      have h1 : x⁻¹ ∈ U ∩ U⁻¹ := hhsupp (Set.mem_inv.mp hx)
      have h2 : x⁻¹ ∈ U⁻¹ := h1.2
      rwa [Set.mem_inv, inv_inv] at h2
    have hh'int : ∫ x, h x⁻¹ ∂μ = 1 := (integral_inv_eq_self h μ).trans hhint

    set H : Lp ℂ 1 μ := toLpCc μ (fun x => ((h x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hhc) (hhs.comp_left Complex.ofReal_zero) with hHdef
    have hHnorm : ‖H‖ = 1 := L1G.norm_bump μ h hhc hhs hh0 hhint
    have hstarH : L1star μ H = toLpCc μ (fun x => ((h x⁻¹ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hh'c) (hh's.comp_left Complex.ofReal_zero) := by
      rw [hHdef, L1star_toLpCc]
      refine toLpCc_congr μ _ _ _ _ ?_
      funext x
      show conj ((h x⁻¹ : ℝ) : ℂ) = ((h x⁻¹ : ℝ) : ℂ)
      exact Complex.conj_ofReal _

    have hclose : ‖mulCLM μ (L1star μ H) F - F‖ ≤ ε := by
      have hb := hUprop (fun x => h x⁻¹) hh'c hh's hh'0 hh'supp hh'int
      have heq : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's) = L1star μ H :=
        Eq.trans rfl hstarH.symm
      have he2 : L1G.toLp μ (L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F)
          = mulCLM μ (L1star μ H) F := by
        rw [L1G.toLp_mul, heq, L1G.toLp_ofLp]
      calc ‖mulCLM μ (L1star μ H) F - F‖
          = ‖L1G.bump μ (fun x => h x⁻¹) hh'c hh's * L1G.ofLp μ F - L1G.ofLp μ F‖ := by
            rw [← he2]
            rfl
        _ ≤ ε := hb

    have hsplit : posPairing μ hφ hφc F
        = posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
          + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F) := by
      rw [← map_add]
      congr 1
      abel
    have h1 : ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖ ≤ (φ 1).re * ε := by
      refine (norm_posPairing_apply_le μ hφ hφc _).trans ?_
      have h2 : ‖F - mulCLM μ (L1star μ H) F‖ ≤ ε := by
        rw [norm_sub_rev]
        exact hclose
      exact mul_le_mul_of_nonneg_left h2 hCφ0
    have h2 : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ≤ R := by
      have hcs := norm_posPairing_mul_sq_le μ hφ hφc H F
      have hHH : (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re ≤ (φ 1).re := by
        calc (posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)).re
            ≤ ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) H)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ (φ 1).re * ‖mulCLM μ (L1star μ H) H‖ := norm_posPairing_apply_le μ hφ hφc _
          _ ≤ (φ 1).re * (‖L1star μ H‖ * ‖H‖) :=
              mul_le_mul_of_nonneg_left (norm_mulCLM_apply_le μ _ _) hCφ0
          _ = (φ 1).re := by rw [norm_L1star μ, hHnorm, one_mul, mul_one]
      have hsq : ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ ^ 2
          ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        hcs.trans (mul_le_mul_of_nonneg_right hHH hFF0)
      rw [hRdef]
      exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hCφ0 hFF0)).mpr hsq
    calc ‖posPairing μ hφ hφc F‖
        = ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)
            + posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := by rw [← hsplit]
      _ ≤ ‖posPairing μ hφ hφc (F - mulCLM μ (L1star μ H) F)‖
            + ‖posPairing μ hφ hφc (mulCLM μ (L1star μ H) F)‖ := norm_add_le _ _
      _ ≤ (φ 1).re * ε + R := add_le_add h1 h2

  have hle : ‖posPairing μ hφ hφc F‖ ≤ R := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (key _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    linarith

  calc ‖posPairing μ hφ hφc F‖ ^ 2
      ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re :=
        Real.sq_sqrt (mul_nonneg hCφ0 hFF0)

end FirstBound

section NpowHelpers

theorem L1G.npow_mul_npow (Q : L1G μ) (a b : ℕ) :
    L1G.npow μ Q a * L1G.npow μ Q b = L1G.npow μ Q (a + b + 1) := by
  induction a with
  | zero =>
    rw [L1G.npow_zero, Nat.zero_add, ← L1G.npow_succ]
  | succ a ih =>
    calc L1G.npow μ Q (a + 1) * L1G.npow μ Q b
        = Q * L1G.npow μ Q a * L1G.npow μ Q b := by rw [L1G.npow_succ]
      _ = Q * (L1G.npow μ Q a * L1G.npow μ Q b) := mul_assoc _ _ _
      _ = Q * L1G.npow μ Q (a + b + 1) := by rw [ih]
      _ = L1G.npow μ Q (a + b + 1 + 1) := (L1G.npow_succ μ Q (a + b + 1)).symm
      _ = L1G.npow μ Q (a + 1 + b + 1) := by
          congr 1
          omega

theorem L1G.star_npow (Q : L1G μ) (n : ℕ) :
    star (L1G.npow μ Q n) = L1G.npow μ (star Q) n := by
  induction n with
  | zero => rw [L1G.npow_zero, L1G.npow_zero]
  | succ n ih =>
    rw [L1G.npow_succ, star_mul, ih, mul_comm, L1G.npow_succ]

end NpowHelpers

section FourierBound

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

theorem norm_posPairing_le_fourier (F : Lp ℂ 1 μ) :
    ‖posPairing μ hφ hφc F‖ ≤ (φ 1).re * ‖L1G.fourierC0 μ (L1G.ofLp μ F)‖ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  set F' : L1G μ := L1G.ofLp μ F with hF'def
  set P' : L1G μ := star F' * F' with hP'def
  set C0 : ℝ := ‖L1G.fourierC0 μ F'‖ with hC0def
  have hC00 : 0 ≤ C0 := norm_nonneg _

  set a : ℕ → ℝ :=
    fun k => ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))‖ with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => norm_nonneg _

  have hPstar : star P' = P' := by
    rw [hP'def, star_mul, star_star]
  have hXstar : ∀ m : ℕ, star (L1G.npow μ P' m) = L1G.npow μ P' m := fun m => by
    rw [L1G.star_npow, hPstar]

  have hstep : ∀ k, a k ^ 2 ≤ (φ 1).re * a (k + 1) := by
    intro k
    have h5 := norm_posPairing_sq_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    have hL1s : L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)) := by
      have hst := congrArg (L1G.toLp μ) (hXstar (2 ^ k - 1))
      rwa [L1G.star_def, L1G.toLp_ofLp] at hst
    have hidx : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    have hmul : mulCLM μ (L1star μ (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1))))
        (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
        = L1G.toLp μ (L1G.npow μ P' (2 ^ (k + 1) - 1)) := by
      rw [hL1s, ← L1G.toLp_mul, L1G.npow_mul_npow, hidx]
    rw [hmul] at h5
    refine h5.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCφ0
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

  have hiter : ∀ k, a 0 ^ (2 ^ k) ≤ (φ 1).re ^ (2 ^ k - 1) * a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2 : (a 0 ^ (2 ^ k)) ^ 2 ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (ha0 0) _) ih 2
      have h3 : ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2
          = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := by
        rw [mul_pow, ← pow_mul]
      have h4 : (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2
          ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) :=
        mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hCφ0 _)
      have h5 : (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1))
          = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := by
        rw [pow_succ]
        ring
      have h6 : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      calc a 0 ^ (2 ^ (k + 1)) = (a 0 ^ (2 ^ k)) ^ 2 := h1
        _ ≤ ((φ 1).re ^ (2 ^ k - 1) * a k) ^ 2 := h2
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2) * a k ^ 2 := h3
        _ ≤ (φ 1).re ^ ((2 ^ k - 1) * 2) * ((φ 1).re * a (k + 1)) := h4
        _ = (φ 1).re ^ ((2 ^ k - 1) * 2 + 1) * a (k + 1) := h5
        _ = (φ 1).re ^ (2 ^ (k + 1) - 1) * a (k + 1) := by rw [h6]

  have hbound : ∀ k, a k ≤ (φ 1).re * ‖L1G.npow μ P' (2 ^ k - 1)‖ := by
    intro k
    have h1 := norm_posPairing_apply_le μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ k - 1)))
    rwa [L1G.norm_toLp] at h1

  have hfourier : ∀ χ : PontryaginDual G, ‖L1G.fourier μ P' χ‖ ≤ C0 ^ 2 := by
    intro χ
    rw [hP'def, L1G.fourier_mul, L1G.fourier_star, norm_mul, RCLike.norm_conj]
    have h1 : ‖L1G.fourier μ F' χ‖ ≤ C0 := by
      have h2 := ZeroAtInftyContinuousMap.norm_apply_le (L1G.fourierC0 μ F') χ
      rwa [L1G.coe_fourierC0] at h2
    calc ‖L1G.fourier μ F' χ‖ * ‖L1G.fourier μ F' χ‖
        ≤ C0 * C0 := mul_le_mul h1 h1 (norm_nonneg _) hC00
      _ = C0 ^ 2 := (pow_two C0).symm

  have hkey : ∀ ε : ℝ, 0 < ε → a 0 ≤ (φ 1).re * (C0 ^ 2 + ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := L1G.exists_norm_npow_rpow_le μ P' (sq_nonneg C0) hfourier hε
    have hkN : 2 ^ N - 1 ≥ N := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    have h6 := hN (2 ^ N - 1) hkN
    have hone : (1 : ℕ) ≤ 2 ^ N := Nat.two_pow_pos N
    have hcast : ((2 ^ N - 1 : ℕ) : ℝ) + 1 = ((2 ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hone, Nat.cast_one]
      ring
    rw [hcast] at h6
    have hM0 : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos N

    have hyM : ‖L1G.npow μ P' (2 ^ N - 1)‖ ≤ (C0 ^ 2 + ε) ^ (2 ^ N : ℕ) := by
      have h7 : (‖L1G.npow μ P' (2 ^ N - 1)‖ ^ ((1 : ℝ) / ((2 ^ N : ℕ) : ℝ)))
            ^ (((2 ^ N : ℕ) : ℝ)) ≤ (C0 ^ 2 + ε) ^ (((2 ^ N : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h6 hM0.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hM0.ne', Real.rpow_one,
        Real.rpow_natCast] at h7
      exact h7
    have hchain : a 0 ^ (2 ^ N) ≤ ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := by
      calc a 0 ^ (2 ^ N)
          ≤ (φ 1).re ^ (2 ^ N - 1) * a N := hiter N
        _ ≤ (φ 1).re ^ (2 ^ N - 1) * ((φ 1).re * ‖L1G.npow μ P' (2 ^ N - 1)‖) :=
            mul_le_mul_of_nonneg_left (hbound N) (pow_nonneg hCφ0 _)
        _ = (φ 1).re ^ (2 ^ N - 1 + 1) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [pow_succ]
            ring
        _ = (φ 1).re ^ (2 ^ N) * ‖L1G.npow μ P' (2 ^ N - 1)‖ := by
            rw [Nat.sub_add_cancel hone]
        _ ≤ (φ 1).re ^ (2 ^ N) * (C0 ^ 2 + ε) ^ (2 ^ N) :=
            mul_le_mul_of_nonneg_left hyM (pow_nonneg hCφ0 _)
        _ = ((φ 1).re * (C0 ^ 2 + ε)) ^ (2 ^ N) := (mul_pow _ _ _).symm
    exact le_of_pow_le_pow_left₀ (Nat.two_pow_pos N).ne'
      (mul_nonneg hCφ0 (add_nonneg (sq_nonneg C0) hε.le)) hchain

  have ha0C : a 0 ≤ (φ 1).re * C0 ^ 2 := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have hεp : 0 < ε' / ((φ 1).re + 1) := by positivity
    refine (hkey _ hεp).trans ?_
    have h3 : (φ 1).re / ((φ 1).re + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (φ 1).re * (ε' / ((φ 1).re + 1)) ≤ ε' := by
      calc (φ 1).re * (ε' / ((φ 1).re + 1))
          = ((φ 1).re / ((φ 1).re + 1)) * ε' := by ring
        _ ≤ 1 * ε' := mul_le_mul_of_nonneg_right h3 hε'.le
        _ = ε' := one_mul ε'
    calc (φ 1).re * (C0 ^ 2 + ε' / ((φ 1).re + 1))
        = (φ 1).re * C0 ^ 2 + (φ 1).re * (ε' / ((φ 1).re + 1)) := by ring
      _ ≤ (φ 1).re * C0 ^ 2 + ε' := by linarith

  have hA0 : a 0 = ‖posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)‖ := by
    have h1 : (2 ^ 0 - 1 : ℕ) = 0 := by norm_num
    have h2 : L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)) = mulCLM μ (L1star μ F) F := by
      rw [h1, L1G.npow_zero, hP'def, L1G.toLp_mul, L1G.star_def, L1G.toLp_ofLp, hF'def,
        L1G.toLp_ofLp]
    show ‖posPairing μ hφ hφc (L1G.toLp μ (L1G.npow μ P' (2 ^ 0 - 1)))‖ = _
    rw [h2]
  have hsq := norm_posPairing_sq_le μ hφ hφc F
  have hre_le : (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re ≤ a 0 := by
    rw [hA0]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hfinal : ‖posPairing μ hφ hφc F‖ ^ 2 ≤ ((φ 1).re * C0) ^ 2 := by
    calc ‖posPairing μ hφ hφc F‖ ^ 2
        ≤ (φ 1).re * (posPairing μ hφ hφc (mulCLM μ (L1star μ F) F)).re := hsq
      _ ≤ (φ 1).re * a 0 := mul_le_mul_of_nonneg_left hre_le hCφ0
      _ ≤ (φ 1).re * ((φ 1).re * C0 ^ 2) := mul_le_mul_of_nonneg_left ha0C hCφ0
      _ = ((φ 1).re * C0) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hCφ0 hC00) hfinal

end FourierBound

section CcAlgebra

theorem _root_.PontryaginDual.ccFourierC0_add {f g : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ccFourierC0 μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = ccFourierC0 μ f hfc hfs + ccFourierC0 μ g hgc hgs := by
  ext χ
  rw [ZeroAtInftyContinuousMap.add_apply]
  exact congrFun (fourierTransform_add μ (hfc.integrable_of_hasCompactSupport hfs)
    (hgc.integrable_of_hasCompactSupport hgs)) χ

theorem _root_.PontryaginDual.ccFourierC0_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    ccFourierC0 μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • ccFourierC0 μ f hfc hfs := by
  ext χ
  rw [ZeroAtInftyContinuousMap.smul_apply]
  exact congrFun (fourierTransform_smul μ c f) χ

theorem _root_.PontryaginDual.ccFourierC0_zero :
    ccFourierC0 μ (0 : G → ℂ) continuous_const HasCompactSupport.zero = 0 := by
  ext χ
  rw [ZeroAtInftyContinuousMap.zero_apply]
  show fourierTransform μ (0 : G → ℂ) χ = 0
  rw [fourierTransform_apply]
  simp

theorem _root_.PontryaginDual.ccFourierC0_star {f : G → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    star (ccFourierC0 μ f hfc hfs) = ccFourierC0 μ (mstar f) hfc.mstar hfs.mstar := by
  ext χ
  rw [ZeroAtInftyContinuousMap.star_apply]
  show star (fourierTransform μ f χ) = fourierTransform μ (mstar f) χ
  rw [fourierTransform_mstar μ f χ]
  rfl

theorem toLpCc_add {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs)
      = toLpCc μ f hfc hfs + toLpCc μ g hgc hgs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (f + g) (hfc.add hgc) (hfs.add hgs),
    Lp.coeFn_add (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
    coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]

theorem toLpCc_smul (c : ℂ) {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    toLpCc μ (c • f) (hfc.const_smul c) (hfs.mono (support_const_smul_subset c f))
      = c • toLpCc μ f hfc hfs := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpCc μ (c • f) (hfc.const_smul c)
      (hfs.mono (support_const_smul_subset c f)),
    Lp.coeFn_smul c (toLpCc μ f hfc hfs), coeFn_toLpCc μ f hfc hfs] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

theorem fourierC0_ofLp_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) = ccFourierC0 μ f hfc hfs := by
  ext χ
  show L1G.fourier μ (L1G.ofLp μ (toLpCc μ f hfc hfs)) χ = fourierTransform μ f χ
  rw [L1G.fourier_ofLp_toLpCc μ f hfc hfs]

end CcAlgebra

section BochnerCLM

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

include hφ hφc

private theorem posPairing_toLpCc_congr {f g : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (h : ccFourierC0 μ f hfc hfs = ccFourierC0 μ g hgc hgs) :
    posPairing μ hφ hφc (toLpCc μ f hfc hfs) = posPairing μ hφ hφc (toLpCc μ g hgc hgs) := by
  have hfg : fourierTransform μ f = fourierTransform μ g := by
    have h2 := congrArg (fun v : C₀(PontryaginDual G, ℂ) => ⇑v) h
    simpa only [coe_ccFourierC0] using h2
  have hDae : ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) =ᵐ[μ] f - g := by
    filter_upwards [Lp.coeFn_sub (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs),
      coeFn_toLpCc μ f hfc hfs, coeFn_toLpCc μ g hgc hgs] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hzero : L1G.fourierC0 μ (L1G.ofLp μ (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)) = 0 := by
    ext χ
    rw [ZeroAtInftyContinuousMap.zero_apply]
    show fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ = 0
    calc fourierTransform μ ⇑(toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) χ
        = fourierTransform μ (f - g) χ := by rw [fourierTransform_congr_ae hDae]
      _ = (fourierTransform μ f - fourierTransform μ g) χ := by
          rw [fourierTransform_sub μ (hfc.integrable_of_hasCompactSupport hfs)
            (hgc.integrable_of_hasCompactSupport hgs)]
      _ = fourierTransform μ f χ - fourierTransform μ g χ := rfl
      _ = 0 := by rw [hfg, sub_self]
  have hD : posPairing μ hφ hφc (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs) = 0 := by
    have h1 := norm_posPairing_le_fourier μ hφ hφc
      (toLpCc μ f hfc hfs - toLpCc μ g hgc hgs)
    rw [hzero, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  rw [map_sub] at hD
  exact sub_eq_zero.mp hD

omit hφ hφc in

private def ccFourierSubmodule : Submodule ℂ C₀(PontryaginDual G, ℂ) where
  carrier := {u | ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
    u = ccFourierC0 μ f hfc hfs}
  add_mem' := by
    rintro u v ⟨f, hfc, hfs, rfl⟩ ⟨g, hgc, hgs, rfl⟩
    exact ⟨f + g, hfc.add hgc, hfs.add hgs, (ccFourierC0_add μ hfc hfs hgc hgs).symm⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, (ccFourierC0_zero μ).symm⟩
  smul_mem' := by
    rintro c u ⟨f, hfc, hfs, rfl⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (ccFourierC0_smul μ c hfc hfs).symm⟩

omit hφ hφc in
private theorem coe_ccFourierSubmodule :
    (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ))
      = (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := rfl

omit hφ hφc in
private theorem dense_ccFourierSubmodule :
    Dense (ccFourierSubmodule μ : Set C₀(PontryaginDual G, ℂ)) := by
  rw [coe_ccFourierSubmodule]
  exact dense_ccFourierSubalgebra μ

omit hφ hφc in
private theorem denseRange_ccFourierSubtypeL :
    DenseRange ⇑(ccFourierSubmodule μ).subtypeL :=
  (dense_ccFourierSubmodule μ).denseRange_val

omit hφ hφc in
private theorem isUniformInducing_ccFourierSubtypeL :
    IsUniformInducing ⇑(ccFourierSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

omit hφ hφc in
private theorem ccFourierSubmodule_mem_def (u : ccFourierSubmodule μ) :
    ∃ f : G → ℂ, ∃ (hfc : Continuous f) (hfs : HasCompactSupport f),
      (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs := u.2

omit hφ hφc in

private def bochnerRep (u : ccFourierSubmodule μ) : G → ℂ :=
  (ccFourierSubmodule_mem_def μ u).choose

omit hφ hφc in
private theorem bochnerRep_continuous (u : ccFourierSubmodule μ) : Continuous (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose

omit hφ hφc in
private theorem bochnerRep_hasCompactSupport (u : ccFourierSubmodule μ) :
    HasCompactSupport (bochnerRep μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose

omit hφ hφc in
private theorem ccFourierC0_bochnerRep (u : ccFourierSubmodule μ) :
    (u : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u) (bochnerRep_continuous μ u)
          (bochnerRep_hasCompactSupport μ u) :=
  (ccFourierSubmodule_mem_def μ u).choose_spec.choose_spec.choose_spec

private def bochnerVal (u : ccFourierSubmodule μ) : ℂ :=
  posPairing μ hφ hφc (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u))

private theorem bochnerVal_eq (u : ccFourierSubmodule μ) {f : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (h : (u : C₀(PontryaginDual G, ℂ)) = ccFourierC0 μ f hfc hfs) :
    bochnerVal μ hφ hφc u = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
  posPairing_toLpCc_congr μ hφ hφc (bochnerRep_continuous μ u)
    (bochnerRep_hasCompactSupport μ u) hfc hfs
    ((ccFourierC0_bochnerRep μ u).symm.trans h)

private theorem bochnerVal_add (u v : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (u + v) = bochnerVal μ hφ hφc u + bochnerVal μ hφ hφc v := by
  have hsum : ((u + v : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (bochnerRep μ u + bochnerRep μ v)
        ((bochnerRep_continuous μ u).add (bochnerRep_continuous μ v))
        ((bochnerRep_hasCompactSupport μ u).add (bochnerRep_hasCompactSupport μ v)) := by
    rw [Submodule.coe_add, ccFourierC0_bochnerRep μ u, ccFourierC0_bochnerRep μ v,
      ← ccFourierC0_add]
  rw [bochnerVal_eq μ hφ hφc (u + v) _ _ hsum, toLpCc_add, map_add]
  rfl

private theorem bochnerVal_smul (c : ℂ) (u : ccFourierSubmodule μ) :
    bochnerVal μ hφ hφc (c • u) = c * bochnerVal μ hφ hφc u := by
  have hcu : ((c • u : ccFourierSubmodule μ) : C₀(PontryaginDual G, ℂ))
      = ccFourierC0 μ (c • bochnerRep μ u)
        ((bochnerRep_continuous μ u).const_smul c)
        ((bochnerRep_hasCompactSupport μ u).mono
          (support_const_smul_subset c (bochnerRep μ u))) := by
    rw [Submodule.coe_smul, ccFourierC0_bochnerRep μ u, ← ccFourierC0_smul]
  rw [bochnerVal_eq μ hφ hφc (c • u) _ _ hcu, toLpCc_smul, map_smul]
  rfl

private theorem norm_bochnerVal_le (u : ccFourierSubmodule μ) :
    ‖bochnerVal μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  have h1 := norm_posPairing_le_fourier μ hφ hφc
    (toLpCc μ (bochnerRep μ u) (bochnerRep_continuous μ u)
      (bochnerRep_hasCompactSupport μ u))
  rw [fourierC0_ofLp_toLpCc, ← ccFourierC0_bochnerRep μ u, ← Submodule.coe_norm] at h1
  exact h1

local instance ccFourierNormedAddCommGroup :
    NormedAddCommGroup (ccFourierSubmodule μ) := (ccFourierSubmodule μ).normedAddCommGroup

local instance ccFourierComplexNormedSpace :
    NormedSpace ℂ (ccFourierSubmodule μ) := (ccFourierSubmodule μ).normedSpace

set_option maxHeartbeats 1000000 in

private def bochnerSubCLM : ccFourierSubmodule μ →L[ℂ] ℂ := by
  let linear : ccFourierSubmodule μ →ₗ[ℂ] ℂ :=
    { toFun := bochnerVal μ hφ hφc
      map_add' := bochnerVal_add μ hφ hφc
      map_smul' := fun c u => by
        rw [RingHom.id_apply, smul_eq_mul]
        exact bochnerVal_smul μ hφ hφc c u }
  apply LinearMap.mkContinuous linear ((φ 1).re)
  intro x
  change ‖bochnerVal μ hφ hφc x‖ ≤ (φ 1).re * ‖x‖
  exact norm_bochnerVal_le μ hφ hφc x

def bochnerCLM : C₀(PontryaginDual G, ℂ) →L[ℂ] ℂ :=
  (bochnerSubCLM μ hφ hφc).extend (ccFourierSubmodule μ).subtypeL

private theorem bochnerCLM_coe (u : ccFourierSubmodule μ) :
    bochnerCLM μ hφ hφc (u : C₀(PontryaginDual G, ℂ)) = bochnerVal μ hφ hφc u := by
  have h := (bochnerSubCLM μ hφ hφc).extend_eq (denseRange_ccFourierSubtypeL μ)
    (isUniformInducing_ccFourierSubtypeL μ) u
  rw [Submodule.subtypeL_apply] at h
  exact h

theorem bochnerCLM_ccFourierC0 (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) = ∫ x, f x * φ x ∂μ := by
  have hmem : ccFourierC0 μ f hfc hfs ∈ ccFourierSubmodule μ := ⟨f, hfc, hfs, rfl⟩
  have h := bochnerCLM_coe μ hφ hφc ⟨ccFourierC0 μ f hfc hfs, hmem⟩
  rw [bochnerVal_eq μ hφ hφc _ hfc hfs rfl, posPairing_toLpCc μ hφ hφc f hfc hfs] at h
  exact h

theorem norm_bochnerCLM_apply_le (u : C₀(PontryaginDual G, ℂ)) :
    ‖bochnerCLM μ hφ hφc u‖ ≤ (φ 1).re * ‖u‖ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  have hnorm : ‖bochnerCLM μ hφ hφc‖ ≤ (φ 1).re := by
    have he : ∀ x : ccFourierSubmodule μ,
        ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(ccFourierSubmodule μ).subtypeL x‖ := by
      intro x
      rw [NNReal.coe_one, one_mul, Submodule.subtypeL_apply, Submodule.coe_norm]
    have h1 := (bochnerSubCLM μ hφ hφc).opNorm_extend_le (N := 1)
      (denseRange_ccFourierSubtypeL μ) he
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans (LinearMap.mkContinuous_norm_le _ hCφ0
      (fun x => norm_bochnerVal_le μ hφ hφc x))
  calc ‖bochnerCLM μ hφ hφc u‖
      ≤ ‖bochnerCLM μ hφ hφc‖ * ‖u‖ := (bochnerCLM μ hφ hφc).le_opNorm u
    _ ≤ (φ 1).re * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)

theorem bochnerCLM_star (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc (star u) = conj (bochnerCLM μ hφ hφc u) := by
  have heq : (fun u : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc (star u))
      = fun u => conj (bochnerCLM μ hφ hφc u) := by
    refine Continuous.ext_on (dense_ccFourierSubalgebra μ)
      ((bochnerCLM μ hφ hφc).continuous.comp continuous_star)
      (Complex.continuous_conj.comp (bochnerCLM μ hφ hφc).continuous) ?_
    rintro u ⟨f, hfc, hfs, rfl⟩
    show bochnerCLM μ hφ hφc (star (ccFourierC0 μ f hfc hfs))
      = conj (bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs))
    rw [ccFourierC0_star μ hfc hfs, bochnerCLM_ccFourierC0 μ hφ hφc (mstar f) hfc.mstar
      hfs.mstar, bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs]
    calc ∫ x, mstar f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ (mstar f) hfc.mstar hfs.mstar) :=
          (posPairing_toLpCc μ hφ hφc (mstar f) hfc.mstar hfs.mstar).symm
      _ = posPairing μ hφ hφc (L1star μ (toLpCc μ f hfc hfs)) := by
          rw [L1star_toLpCc]
      _ = conj (posPairing μ hφ hφc (toLpCc μ f hfc hfs)) :=
          posPairing_L1star μ hφ hφc _
      _ = conj (∫ x, f x * φ x ∂μ) := by rw [posPairing_toLpCc μ hφ hφc f hfc hfs]
  exact congrFun heq u

theorem bochnerCLM_nonneg {γ : C₀(PontryaginDual G, ℂ)} (hγ : ∀ χ, 0 ≤ γ χ) :
    0 ≤ bochnerCLM μ hφ hφc γ := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1

  have hwc : Continuous fun χ : PontryaginDual G => Real.sqrt ((γ χ).re) :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp (map_continuous γ))
  have hwz : Tendsto (fun χ : PontryaginDual G => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ))
      (cocompact (PontryaginDual G)) (nhds 0) := by
    have h1 : Tendsto ⇑γ (cocompact (PontryaginDual G)) (nhds 0) := γ.zero_at_infty'
    have h2 : Tendsto (fun χ : PontryaginDual G => (γ χ).re)
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h1
    have h3 : Tendsto (fun χ : PontryaginDual G => Real.sqrt ((γ χ).re))
        (cocompact (PontryaginDual G)) (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h3
  set W : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => ((Real.sqrt ((γ χ).re) : ℝ) : ℂ), Complex.continuous_ofReal.comp hwc⟩,
      hwz⟩ with hWdef
  have hγW : γ = star W * W := by
    ext χ
    rw [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
    show γ χ = star ((Real.sqrt ((γ χ).re) : ℝ) : ℂ) * ((Real.sqrt ((γ χ).re) : ℝ) : ℂ)
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp (hγ χ)
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, ← h2])

  suffices key : ∀ ε : ℝ, 0 < ε →
      ∃ w : ℂ, 0 ≤ w ∧ ‖bochnerCLM μ hφ hφc γ - w‖ ≤ ε by
    have hz : bochnerCLM μ hφ hφc γ ∈ closure (Set.Ici (0 : ℂ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw0, hwd⟩ := key (ε / 2) (half_pos hε)
      exact ⟨w, hw0, lt_of_le_of_lt (by rwa [dist_eq_norm]) (half_lt_self hε)⟩
    simpa using isClosed_Ici.closure_subset hz
  intro ε hε
  have hMW1 : (0 : ℝ) < 2 * ‖W‖ + 1 := by positivity
  have hden : (0 : ℝ) < ((φ 1).re + 1) * (2 * ‖W‖ + 1) := by positivity
  set δ : ℝ := min 1 (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε hden)
  obtain ⟨f, hfc, hfs, hfd⟩ := exists_cc_fourier_close μ W hδpos
  set u : C₀(PontryaginDual G, ℂ) := ccFourierC0 μ f hfc hfs with hudef

  have huW : ‖u - W‖ ≤ δ := hfd
  have hu_norm : ‖u‖ ≤ ‖W‖ + δ := by
    calc ‖u‖ = ‖(u - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - W‖ + ‖W‖ := norm_add_le _ _
      _ ≤ ‖W‖ + δ := by linarith
  have hclose : ‖star u * u - γ‖ ≤ δ * (2 * ‖W‖ + 1) := by
    rw [hγW]
    have hdecomp : star u * u - star W * W
        = star u * (u - W) + (star u - star W) * W := by
      rw [mul_sub, sub_mul]
      abel
    calc ‖star u * u - star W * W‖
        = ‖star u * (u - W) + (star u - star W) * W‖ := by rw [hdecomp]
      _ ≤ ‖star u * (u - W)‖ + ‖(star u - star W) * W‖ := norm_add_le _ _
      _ ≤ ‖star u‖ * ‖u - W‖ + ‖star u - star W‖ * ‖W‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖u‖ * ‖u - W‖ + ‖u - W‖ * ‖W‖ := by
          have huStar : ‖star u‖ = ‖u‖ := norm_star u
          have hSubStar : ‖star (u - W)‖ = ‖u - W‖ := norm_star (u - W)
          have hStarSub : star (u - W) = star u - star W := star_sub u W
          rw [huStar, ← hStarSub, hSubStar]
      _ ≤ (‖W‖ + δ) * δ + δ * ‖W‖ := by
          have h1 : ‖u‖ * ‖u - W‖ ≤ (‖W‖ + δ) * δ :=
            mul_le_mul hu_norm huW (norm_nonneg _) (by positivity)
          have h2 : ‖u - W‖ * ‖W‖ ≤ δ * ‖W‖ :=
            mul_le_mul_of_nonneg_right huW (norm_nonneg _)
          linarith
      _ ≤ δ * (2 * ‖W‖ + 1) := by
          have hδ1 : δ ≤ 1 := min_le_left _ _
          nlinarith [hδpos.le, norm_nonneg W]

  refine ⟨bochnerCLM μ hφ hφc (star u * u), ?_, ?_⟩
  · have hmul : star u * u = ccFourierC0 μ (mconv μ (mstar f) f)
        ((hfc.mstar).mconv μ hfs.mstar hfc hfs) (hfs.mstar.mconv μ hfs) := by
      ext χ
      rw [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
      show star (fourierTransform μ f χ) * fourierTransform μ f χ
        = fourierTransform μ (mconv μ (mstar f) f) χ
      rw [fourierTransform_mconv μ hfc.mstar hfs.mstar hfc hfs χ,
        fourierTransform_mstar μ f χ]
      rfl
    rw [hmul, bochnerCLM_ccFourierC0 μ hφ hφc (mconv μ (mstar f) f) _ _]
    exact hφ.integral_mconv_mstar_mul_nonneg μ hφc hfc hfs
  · rw [← map_sub]
    refine (norm_bochnerCLM_apply_le μ hφ hφc _).trans ?_
    have h1 : ‖γ - star u * u‖ ≤ δ * (2 * ‖W‖ + 1) := by
      rw [norm_sub_rev]
      exact hclose
    have hδle : δ ≤ ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1)) := min_le_right _ _
    calc (φ 1).re * ‖γ - star u * u‖
        ≤ (φ 1).re * (δ * (2 * ‖W‖ + 1)) := mul_le_mul_of_nonneg_left h1 hCφ0
      _ ≤ ((φ 1).re + 1) * (δ * (2 * ‖W‖ + 1)) := by
          have := mul_nonneg hδpos.le hMW1.le
          nlinarith
      _ = (((φ 1).re + 1) * (2 * ‖W‖ + 1)) * δ := by ring
      _ ≤ (((φ 1).re + 1) * (2 * ‖W‖ + 1))
            * (ε / (((φ 1).re + 1) * (2 * ‖W‖ + 1))) :=
          mul_le_mul_of_nonneg_left hδle hden.le
      _ = ε := mul_div_cancel₀ ε hden.ne'

end BochnerCLM

section DualMeasure

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

theorem continuous_integral_char (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ]
    [σ.InnerRegularCompactLTTop] :
    Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ := by
  have hcont : ∀ z : G, Continuous fun χ : PontryaginDual G => (χ z : ℂ) := fun z => by
    refine continuous_subtype_val.comp ?_
    change Continuous fun χ : G →ₜ* Circle => χ z
    exact continuous_eval_const z
  have hint : ∀ z : G, Integrable (fun χ : PontryaginDual G => (χ z : ℂ)) σ := fun z =>
    (integrable_const (1 : ℝ)).mono' (hcont z).aestronglyMeasurable
      (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ z)))
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  set M : ℝ := σ.real Set.univ with hMdef
  have hM0 : 0 ≤ M := measureReal_nonneg

  obtain ⟨Q, -, hQcomp, hQlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (μ := σ) (measure_ne_top σ _) (by positivity : ENNReal.ofReal (ε / 8) ≠ 0)
  have hQc : σ Qᶜ ≤ ENNReal.ofReal (ε / 8) := by
    rw [measure_compl hQcomp.measurableSet (measure_ne_top σ Q)]
    rw [tsub_le_iff_right, add_comm]
    exact hQlt.le
  have hQcreal : σ.real Qᶜ ≤ ε / 8 := ENNReal.toReal_le_of_le_ofReal (by positivity) hQc

  obtain ⟨W, hW, hWsmall⟩ := hQcomp.exists_nhds_one_forall_norm_char_sub_one_le
    (ε := ε / (4 * (M + 1))) (by positivity)

  have hnhds : {x : G | x * x₀⁻¹ ∈ W} ∈ nhds x₀ := by
    have hc : Continuous fun x : G => x * x₀⁻¹ := continuous_id.mul continuous_const
    have h1 : W ∈ nhds ((fun x : G => x * x₀⁻¹) x₀) := by
      rwa [show (fun x : G => x * x₀⁻¹) x₀ = 1 from mul_inv_cancel x₀]
    exact hc.continuousAt.preimage_mem_nhds h1
  filter_upwards [hnhds] with x hx
  rw [dist_eq_norm]
  show ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖ < ε
  have hsub : (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ
      = ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_sub (hint x) (hint x₀)).symm
  have hsplit : ∫ χ : PontryaginDual G, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ
      = (∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
        + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ :=
    (integral_add_compl hQcomp.measurableSet ((hint x).sub (hint x₀))).symm

  have hptQ : ∀ χ ∈ Q, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ ε / (4 * (M + 1)) := by
    intro χ hχ
    have h1 : (χ x : ℂ) = (χ (x * x₀⁻¹) : ℂ) * (χ x₀ : ℂ) := by
      rw [← Circle.coe_mul, ← _root_.map_mul, inv_mul_cancel_right]
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        = ‖((χ (x * x₀⁻¹) : ℂ) - 1) * (χ x₀ : ℂ)‖ := by
          rw [h1, sub_mul, one_mul]
      _ = ‖(χ (x * x₀⁻¹) : ℂ) - 1‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      _ ≤ ε / (4 * (M + 1)) := hWsmall χ hχ _ hx
  have hQbound : ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ ε / (4 * (M + 1)) * σ.real Q :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Q) hptQ

  have hptQc : ∀ χ ∈ Qᶜ, ‖(χ x : ℂ) - (χ x₀ : ℂ)‖ ≤ 2 := by
    intro χ _
    calc ‖(χ x : ℂ) - (χ x₀ : ℂ)‖
        ≤ ‖(χ x : ℂ)‖ + ‖(χ x₀ : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Circle.norm_coe, Circle.norm_coe]; norm_num
  have hQcbound : ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ ≤ 2 * σ.real Qᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top σ Qᶜ) hptQc

  have hQreal : σ.real Q ≤ M := measureReal_mono (Set.subset_univ Q) (measure_ne_top σ _)
  have hfrac : ε / (4 * (M + 1)) * σ.real Q ≤ ε / 4 := by
    have h1 : ε / (4 * (M + 1)) * σ.real Q ≤ ε / (4 * (M + 1)) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ε / (4 * (M + 1)) * σ.real Q
        ≤ ε / (4 * (M + 1)) * (M + 1) := h1
      _ = ε / 4 := by field_simp
  calc ‖(∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ) - ∫ χ : PontryaginDual G, (χ x₀ : ℂ) ∂σ‖
      = ‖(∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ)
          + ∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := by rw [hsub, hsplit]
    _ ≤ ‖∫ χ in Q, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖
          + ‖∫ χ in Qᶜ, ((χ x : ℂ) - (χ x₀ : ℂ)) ∂σ‖ := norm_add_le _ _
    _ ≤ ε / (4 * (M + 1)) * σ.real Q + 2 * σ.real Qᶜ := add_le_add hQbound hQcbound
    _ ≤ ε / 4 + 2 * (ε / 8) := by
        refine add_le_add hfrac ?_
        linarith
    _ < ε := by linarith

def bochnerRealC0 (γ : C_c(PontryaginDual G, ℝ)) : C₀(PontryaginDual G, ℂ) where
  toFun := fun χ => ((γ χ : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (map_continuous γ)
  zero_at_infty' :=
    (γ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).is_zero_at_infty

@[simp]
theorem bochnerRealC0_apply (γ : C_c(PontryaginDual G, ℝ)) (χ : PontryaginDual G) :
    bochnerRealC0 γ χ = ((γ χ : ℝ) : ℂ) := rfl

theorem bochnerRealC0_add (γ δ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (γ + δ) = bochnerRealC0 γ + bochnerRealC0 δ := by
  ext χ
  rw [ZeroAtInftyContinuousMap.add_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    bochnerRealC0_apply, CompactlySupportedContinuousMap.add_apply]
  push_cast
  ring

theorem bochnerRealC0_smul (c : ℝ) (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerRealC0 (c • γ) = (c : ℂ) • bochnerRealC0 γ := by
  ext χ
  rw [ZeroAtInftyContinuousMap.smul_apply, bochnerRealC0_apply, bochnerRealC0_apply,
    CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

variable {φ : G → ℂ} (hφ : IsPositiveType φ) (hφc : Continuous φ)

def bochnerLambda : C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun := fun γ => (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
  map_add' := fun γ δ => by
    rw [bochnerRealC0_add, map_add, Complex.add_re]
  map_smul' := fun c γ => by
    rw [bochnerRealC0_smul, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul]
  monotone' := fun γ δ hγδ => by
    have hpt : ∀ χ, 0 ≤ (bochnerRealC0 δ - bochnerRealC0 γ) χ := by
      intro χ
      rw [ZeroAtInftyContinuousMap.sub_apply, bochnerRealC0_apply, bochnerRealC0_apply,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr (hγδ χ)
    have h0 := bochnerCLM_nonneg μ hφ hφc hpt
    rw [map_sub] at h0
    have h1 := (Complex.nonneg_iff.mp h0).1
    rw [Complex.sub_re] at h1
    show (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re ≤ (bochnerCLM μ hφ hφc (bochnerRealC0 δ)).re
    linarith

def bochnerMeasure0 : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (bochnerLambda μ hφ hφc)

theorem bochnerMeasure0_regular : (bochnerMeasure0 μ hφ hφc).Regular :=
  RealRMK.regular_rieszMeasure _

theorem bochnerMeasure0_isFiniteMeasure : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) := by
  have hCφ0 : 0 ≤ (φ 1).re := (Complex.nonneg_iff.mp hφ.apply_one_nonneg).1
  haveI hreg : (bochnerMeasure0 μ hφ hφc).Regular := bochnerMeasure0_regular μ hφ hφc

  have key : ∀ K : Set (PontryaginDual G), IsCompact K →
      bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (φ 1).re := by
    intro K hK
    obtain ⟨g, hg1, -, hgs, hg01⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
    set gc : C_c(PontryaginDual G, ℝ) := ⟨(g : C(PontryaginDual G, ℝ)), hgs⟩ with hgcdef
    have h1 : bochnerMeasure0 μ hφ hφc K ≤ ENNReal.ofReal (bochnerLambda μ hφ hφc gc) :=
      RealRMK.rieszMeasure_le_of_eq_one _ (fun χ => (hg01 χ).1) hK fun χ hχ => hg1 hχ
    have h2 : bochnerLambda μ hφ hφc gc ≤ (φ 1).re := by
      have h3 : ‖bochnerRealC0 gc‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun χ => ?_
        show ‖((g χ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg01 χ).1], (hg01 χ).2⟩
      calc bochnerLambda μ hφ hφc gc
          = (bochnerCLM μ hφ hφc (bochnerRealC0 gc)).re := rfl
        _ ≤ ‖bochnerCLM μ hφ hφc (bochnerRealC0 gc)‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ (φ 1).re * ‖bochnerRealC0 gc‖ := norm_bochnerCLM_apply_le μ hφ hφc _
        _ ≤ (φ 1).re * 1 := mul_le_mul_of_nonneg_left h3 hCφ0
        _ = (φ 1).re := mul_one _
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)

  have huniv : bochnerMeasure0 μ hφ hφc Set.univ ≤ ENNReal.ofReal (φ 1).re := by
    by_contra hcon
    push Not at hcon
    obtain ⟨K, -, hKcomp, hKlt⟩ := isOpen_univ.exists_lt_isCompact hcon
    exact absurd (key K hKcomp) (not_le.mpr hKlt)
  exact ⟨lt_of_le_of_lt huniv ENNReal.ofReal_lt_top⟩

private theorem bochnerCLM_realCc (γ : C_c(PontryaginDual G, ℝ)) :
    bochnerCLM μ hφ hφc (bochnerRealC0 γ)
      = ((∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) := by
  have hstar : star (bochnerRealC0 γ) = bochnerRealC0 γ := by
    ext χ
    rw [ZeroAtInftyContinuousMap.star_apply]
    show star ((γ χ : ℝ) : ℂ) = ((γ χ : ℝ) : ℂ)
    rw [RCLike.star_def]
    exact Complex.conj_ofReal _
  have hconj := bochnerCLM_star μ hφ hφc (bochnerRealC0 γ)
  rw [hstar] at hconj
  have him : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj.symm
  have hre : (bochnerCLM μ hφ hφc (bochnerRealC0 γ)).re
      = ∫ χ, γ χ ∂(bochnerMeasure0 μ hφ hφc) :=
    (RealRMK.integral_rieszMeasure (bochnerLambda μ hφ hφc) γ).symm
  refine Complex.ext ?_ ?_
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

theorem bochnerCLM_eq_integral (u : C₀(PontryaginDual G, ℂ)) :
    bochnerCLM μ hφ hφc u = ∫ χ, u χ ∂(bochnerMeasure0 μ hφ hφc) := by
  haveI hfin : IsFiniteMeasure (bochnerMeasure0 μ hφ hφc) :=
    bochnerMeasure0_isFiniteMeasure μ hφ hφc

  have hdense : Dense {v : C₀(PontryaginDual G, ℂ) | HasCompactSupport ⇑v} := by
    rw [Metric.dense_iff]
    intro v r hr
    obtain ⟨w, hws, hwd⟩ :=
      ZeroAtInftyContinuousMap.exists_hasCompactSupport_norm_sub_le v (half_pos hr)
    refine ⟨w, Metric.mem_ball.mpr ?_, hws⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hwd (half_lt_self hr)
  have hfun : (fun v : C₀(PontryaginDual G, ℂ) => bochnerCLM μ hφ hφc v)
      = fun v : C₀(PontryaginDual G, ℂ) => ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc) := by
    refine Continuous.ext_on hdense (bochnerCLM μ hφ hφc).continuous
      (continuous_integral_zeroAtInfty (bochnerMeasure0 μ hφ hφc)) ?_
    intro v hv
    show bochnerCLM μ hφ hφc v = ∫ χ, v χ ∂(bochnerMeasure0 μ hφ hφc)

    set γre : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).re, Complex.continuous_re.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.re) Complex.zero_re⟩ with hγredef
    set γim : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ => (v χ).im, Complex.continuous_im.comp (map_continuous v)⟩,
        hv.comp_left (g := Complex.im) Complex.zero_im⟩ with hγimdef
    have hsplit : v = bochnerRealC0 γre + Complex.I • bochnerRealC0 γim := by
      ext χ
      rw [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
        bochnerRealC0_apply, bochnerRealC0_apply]
      show v χ = (((v χ).re : ℝ) : ℂ) + Complex.I • (((v χ).im : ℝ) : ℂ)
      rw [smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (v χ)).symm
    have hint1 : Integrable (⇑(bochnerRealC0 γre)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γre).integrable _
    have hint2 : Integrable (⇑(bochnerRealC0 γim)) (bochnerMeasure0 μ hφ hφc) :=
      (bochnerRealC0 γim).integrable _
    have hR : ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
          ∂(bochnerMeasure0 μ hφ hφc)
        = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
          + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
      calc ∫ χ, (bochnerRealC0 γre + Complex.I • bochnerRealC0 γim) χ
            ∂(bochnerMeasure0 μ hφ hφc)
          = ∫ χ, (bochnerRealC0 γre χ + Complex.I * bochnerRealC0 γim χ)
              ∂(bochnerMeasure0 μ hφ hφc) := by
            refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
            rw [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
              smul_eq_mul]
        _ = (∫ χ, bochnerRealC0 γre χ ∂(bochnerMeasure0 μ hφ hφc))
              + ∫ χ, Complex.I * bochnerRealC0 γim χ ∂(bochnerMeasure0 μ hφ hφc) :=
            integral_add hint1 (hint2.const_mul _)
        _ = (∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc))
              + Complex.I * ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc) := by
            rw [integral_const_mul]
            rfl
    rw [hsplit, map_add, map_smul, bochnerCLM_realCc μ hφ hφc γre,
      bochnerCLM_realCc μ hφ hφc γim, hR,
      show ∫ χ, ((γre χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γre χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      show ∫ χ, ((γim χ : ℝ) : ℂ) ∂(bochnerMeasure0 μ hφ hφc)
        = ((∫ χ, γim χ ∂(bochnerMeasure0 μ hφ hφc) : ℝ) : ℂ) from integral_ofReal,
      smul_eq_mul]
  exact congrFun hfun u

end DualMeasure

section MainTheorem

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]
variable {φ : G → ℂ}

include μ in

theorem _root_.IsPositiveType.exists_bochner_measure (hφ : IsPositiveType φ) (hφc : Continuous φ) :
    ∃ σ : Measure (PontryaginDual G), IsFiniteMeasure σ ∧ σ.Regular ∧
      ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ := by
  set σ₀ : Measure (PontryaginDual G) := bochnerMeasure0 μ hφ hφc with hσ₀def
  haveI : IsFiniteMeasure σ₀ := bochnerMeasure0_isFiniteMeasure μ hφ hφc
  haveI : σ₀.Regular := bochnerMeasure0_regular μ hφ hφc
  have hψc : Continuous fun x : G => ∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀ :=
    continuous_integral_char σ₀

  have hkey : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      ∫ x, f x * φ x ∂μ
        = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ := by
    intro f hfc hfs
    calc ∫ x, f x * φ x ∂μ
        = posPairing μ hφ hφc (toLpCc μ f hfc hfs) :=
          (posPairing_toLpCc μ hφ hφc f hfc hfs).symm
      _ = bochnerCLM μ hφ hφc (ccFourierC0 μ f hfc hfs) := by
          rw [bochnerCLM_ccFourierC0 μ hφ hφc f hfc hfs,
            posPairing_toLpCc μ hφ hφc f hfc hfs]
      _ = ∫ χ, ccFourierC0 μ f hfc hfs χ ∂σ₀ := bochnerCLM_eq_integral μ hφ hφc _
      _ = ∫ χ, fourierTransform μ f χ ∂σ₀ := rfl
      _ = ∫ x, f x * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_fourierTransform_cc μ σ₀ hfc hfs

  have huc : Continuous fun x : G =>
      φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) :=
    hφc.sub (Complex.continuous_conj.comp hψc)
  have hvanish := huc.eq_zero_of_forall_integral_cc_eq_zero μ ?_
  swap
  · intro f hfc hfs hf0
    have hfcℂ : Continuous fun x : G => ((f x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hfc
    have hfsℂ : HasCompactSupport fun x : G => ((f x : ℝ) : ℂ) :=
      hfs.comp_left Complex.ofReal_zero
    have h1 := hkey (fun x => ((f x : ℝ) : ℂ)) hfcℂ hfsℂ
    have hint1 : Integrable (fun x => ((f x : ℝ) : ℂ) * φ x) μ :=
      (hfcℂ.mul hφc).integrable_of_hasCompactSupport hfsℂ.mul_right
    have hint2 : Integrable (fun x => ((f x : ℝ) : ℂ)
        * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) μ :=
      (hfcℂ.mul (Complex.continuous_conj.comp hψc)).integrable_of_hasCompactSupport
        hfsℂ.mul_right
    calc ∫ x, f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ
        = ∫ x, (((f x : ℝ) : ℂ) * φ x
            - ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show f x • (φ x - conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)) = _
          rw [Complex.real_smul, mul_sub]
      _ = (∫ x, ((f x : ℝ) : ℂ) * φ x ∂μ)
            - ∫ x, ((f x : ℝ) : ℂ) * conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) ∂μ :=
          integral_sub hint1 hint2
      _ = 0 := by rw [h1, sub_self]
  have hrep0 : ∀ x : G, φ x = conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀) := fun x =>
    sub_eq_zero.mp (hvanish x)

  set e : PontryaginDual G ≃ᵐ PontryaginDual G :=
    (Homeomorph.inv (PontryaginDual G)).toMeasurableEquiv with hedef
  refine ⟨σ₀.map e, Measure.isFiniteMeasure_map σ₀ e, ?_, ?_⟩
  ·
    have hcoe : (⇑e : PontryaginDual G → PontryaginDual G)
        = ⇑(Homeomorph.inv (PontryaginDual G)) :=
      Homeomorph.toMeasurableEquiv_coe _
    rw [show σ₀.map ⇑e = σ₀.map ⇑(Homeomorph.inv (PontryaginDual G)) by rw [hcoe]]
    exact Measure.Regular.map (Homeomorph.inv (PontryaginDual G))
  · intro x
    rw [hrep0 x]
    calc conj (∫ χ : PontryaginDual G, (χ x : ℂ) ∂σ₀)
        = ∫ χ : PontryaginDual G, conj ((χ x : Circle) : ℂ) ∂σ₀ := integral_conj.symm
      _ = ∫ χ : PontryaginDual G, ((e χ) x : ℂ) ∂σ₀ := by
          refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
          show conj ((χ x : Circle) : ℂ) = (((e χ) x : Circle) : ℂ)
          rw [← Circle.coe_inv_eq_conj]
          rfl
      _ = ∫ χ, (χ x : ℂ) ∂(σ₀.map e) :=
          (MeasureTheory.integral_map_equiv e fun χ : PontryaginDual G =>
            ((χ x : Circle) : ℂ)).symm

include μ in

theorem _root_.IsPositiveType.bochner_measure_unique (hφ : IsPositiveType φ)
    {σ σ' : Measure (PontryaginDual G)} [IsFiniteMeasure σ] [IsFiniteMeasure σ']
    [σ.Regular] [σ'.Regular]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) (h' : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ') :
    σ = σ' :=
  measure_ext_of_forall_integral_char_eq μ fun x => (h x).symm.trans (h' x)

theorem _root_.IsPositiveType.bochner_measure_mass (hφ : IsPositiveType φ)
    {σ : Measure (PontryaginDual G)} [IsFiniteMeasure σ]
    (h : ∀ x : G, φ x = ∫ χ, (χ x : ℂ) ∂σ) :
    φ 1 = ((σ.real Set.univ : ℝ) : ℂ) := by
  rw [h 1]
  calc ∫ χ : PontryaginDual G, ((χ (1 : G) : Circle) : ℂ) ∂σ
      = ∫ _χ : PontryaginDual G, (1 : ℂ) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show ((χ (1 : G) : Circle) : ℂ) = 1
        rw [_root_.map_one, Circle.coe_one]
    _ = ((σ.real Set.univ : ℝ) : ℂ) := by
        rw [integral_const, Complex.real_smul, mul_one]

end MainTheorem

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Set Topology PontryaginDual
open scoped ComplexConjugate ComplexOrder ENNReal NNReal ZeroAtInfty CompactlySupported
  Pointwise

namespace MeasureTheory

section QuotientContinuity

variable {X : Type*} [TopologicalSpace X] {𝕜 : Type*} [NormedField 𝕜]

theorem _root_.Continuous.div_of_tsupport_ne_zero {γ u : X → 𝕜} (hγ : Continuous γ)
    (hu : Continuous u) (h : ∀ x ∈ tsupport γ, u x ≠ 0) :
    Continuous fun x => γ x / u x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx : u x₀ = 0
  · have hx₀ : x₀ ∉ tsupport γ := fun hmem => h x₀ hmem hx
    have hev : (fun x => γ x / u x) =ᶠ[nhds x₀] fun _ => (0 : 𝕜) := by
      filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds hx₀] with x hxmem
      rw [image_eq_zero_of_notMem_tsupport hxmem, zero_div]
    exact ContinuousAt.congr continuousAt_const hev.symm
  · exact hγ.continuousAt.div hu.continuousAt hx

end QuotientContinuity

section Testing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem _root_.Continuous.nonneg_of_forall_integral_cc_nonneg {u : X → ℝ} (hu : Continuous u)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ g : X → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      0 ≤ ∫ x, g x * u x ∂ν) :
    ∀ x, 0 ≤ u x := by
  intro x₀
  by_contra hneg
  push Not at hneg

  have hVnhds : {x : X | u x < u x₀ / 2} ∈ nhds x₀ := by
    have hc : Continuous fun x => u x := hu
    have h0 : Set.Iio (u x₀ / 2) ∈ nhds (u x₀) := Iio_mem_nhds (by linarith)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨V, hVsub, hVopen, hVx₀⟩ := mem_nhds_iff.mp hVnhds
  obtain ⟨L, hLcomp, hL1, hLV⟩ :=
    exists_compact_between isCompact_singleton hVopen (singleton_subset_iff.mpr hVx₀)
  obtain ⟨g, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hL1)
  have hgnonneg : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
  have hgsupp : tsupport ⇑g ⊆ {x : X | u x < u x₀ / 2} := by
    have h1 : support ⇑g ⊆ interior L := fun x hx => by
      by_contra hxL
      exact hx (hg0 hxL)
    exact ((closure_mono h1).trans
      (closure_minimal interior_subset hLcomp.isClosed)).trans (hLV.trans hVsub)
  have hgint : Integrable (⇑g) ν := g.continuous.integrable_of_hasCompactSupport hgs
  have hgpos : 0 < ∫ x, g x ∂ν :=
    integral_pos_of_integrable_nonneg_nonzero (x := x₀) g.continuous hgint
      (fun x => (hg01 x).1) (by rw [hg1 rfl]; exact one_ne_zero)

  have hint : Integrable (fun x => g x * u x) ν :=
    (g.continuous.mul hu).integrable_of_hasCompactSupport hgs.mul_right
  have hbound : ∫ x, g x * u x ∂ν ≤ ∫ x, g x * (u x₀ / 2) ∂ν := by
    refine integral_mono hint (hgint.mul_const _) fun x => ?_
    by_cases hx : x ∈ tsupport ⇑g
    · exact mul_le_mul_of_nonneg_left (hgsupp hx).le (hgnonneg x)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hlt : ∫ x, g x * (u x₀ / 2) ∂ν < 0 := by
    rw [integral_mul_const]
    exact mul_neg_of_pos_of_neg hgpos (by linarith)
  have h0 := h ⇑g g.continuous hgs hgnonneg
  linarith

end Testing

section CharHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

theorem _root_.PontryaginDual.continuous_char_apply (x : G) :
    Continuous fun χ : PontryaginDual G => ((χ x : Circle) : ℂ) := by
  refine continuous_subtype_val.comp ?_
  change Continuous fun χ : G →ₜ* Circle => χ x
  exact continuous_eval_const x

theorem _root_.PontryaginDual.conj_char_apply (χ : PontryaginDual G) (y : G) :
    conj ((χ y : Circle) : ℂ) = ((χ y⁻¹ : Circle) : ℂ) := by
  rw [map_inv, Circle.coe_inv_eq_conj]

theorem _root_.PontryaginDual.char_mul_conj_char (χ : PontryaginDual G) (x y : G) :
    ((χ x : Circle) : ℂ) * conj ((χ y : Circle) : ℂ) = ((χ (y⁻¹ * x) : Circle) : ℂ) := by
  rw [conj_char_apply, ← Circle.coe_mul, ← _root_.map_mul, mul_comm x y⁻¹]

variable {mΓ : MeasurableSpace (PontryaginDual G)} [OpensMeasurableSpace (PontryaginDual G)]

theorem _root_.PontryaginDual.integrable_char (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] (x : G) :
    Integrable (fun χ : PontryaginDual G => ((χ x : Circle) : ℂ)) σ :=
  (integrable_const (1 : ℝ)).mono' (continuous_char_apply x).aestronglyMeasurable
    (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ x)))

theorem _root_.PontryaginDual.norm_integral_char_le (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] (x : G) :
    ‖∫ χ : PontryaginDual G, ((χ x : Circle) : ℂ) ∂σ‖ ≤ σ.real Set.univ := by
  calc ‖∫ χ : PontryaginDual G, ((χ x : Circle) : ℂ) ∂σ‖
      ≤ ∫ _χ : PontryaginDual G, (1 : ℝ) ∂σ :=
        norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun χ => le_of_eq (Circle.norm_coe (χ x)))
    _ = σ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]

end CharHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

section Bridge

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

private theorem continuous_char_eval :
    Continuous fun p : PontryaginDual G × G => ((p.1 p.2 : Circle) : ℂ) := by
  change Continuous fun p : (G →ₜ* Circle) × G => ((p.1 p.2 : Circle) : ℂ)
  exact continuous_induced_dom.comp continuous_eval

private theorem integral_char_mul_fourierTransform_cc
    (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {g : G → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g) (x : G) :
    ∫ χ, (χ x : ℂ) * fourierTransform μ g χ ∂σ
      = mconv μ g (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hgs
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (y : G) =>
      (χ x : ℂ) * (g y * conj (χ y : ℂ))) :=
    (((continuous_char_apply x).comp continuous_fst)).mul
      ((hgc.comp continuous_snd).mul (Complex.continuous_conj.comp continuous_char_eval))
  have hFb : ∀ (χ : PontryaginDual G) (y : G),
      ‖(χ x : ℂ) * (g y * conj (χ y : ℂ))‖ ≤ C := by
    intro χ y
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe,
      mul_one]
    exact hC y
  have hFsupp : ∀ (χ : PontryaginDual G) (y : G), y ∉ tsupport g →
      (χ x : ℂ) * (g y * conj (χ y : ℂ)) = 0 := fun χ y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  calc ∫ χ, (χ x : ℂ) * fourierTransform μ g χ ∂σ
      = ∫ χ, ∫ y, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂μ ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show (χ x : ℂ) * fourierTransform μ g χ = _
        rw [fourierTransform_apply, ← integral_const_mul]
    _ = ∫ y, ∫ χ, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hgs hFsupp
    _ = mconv μ g (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ∫ χ, (χ x : ℂ) * (g y * conj (χ y : ℂ)) ∂σ
          = g y * ∫ χ, (χ (y⁻¹ * x) : ℂ) ∂σ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show (χ x : ℂ) * (g y * conj (χ y : ℂ)) = g y * (χ (y⁻¹ * x) : ℂ)
        rw [← char_mul_conj_char χ x y]
        ring

theorem integral_char_mul_fourierTransform
    (σ : Measure (PontryaginDual G)) [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {f : G → ℂ} (hfi : Integrable f μ) (x : G) :
    ∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ
      = mconv μ f (fun y => ∫ χ, (χ y : ℂ) ∂σ) x := by
  set φσ : G → ℂ := fun y => ∫ χ, (χ y : ℂ) ∂σ with hφσdef
  have hφσc : Continuous φσ := continuous_integral_char σ
  set M : ℝ := σ.real Set.univ with hMdef
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hφσb : ∀ y, ‖φσ y‖ ≤ M := fun y => norm_integral_char_le σ y
  have hshiftm : AEStronglyMeasurable (fun y => φσ (y⁻¹ * x)) μ :=
    (hφσc.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable
  have hIchar : ∀ {u : G → ℂ}, Integrable u μ →
      Integrable (fun χ => (χ x : ℂ) * fourierTransform μ u χ) σ := by
    intro u hui
    refine (integrable_const (∫ z, ‖u z‖ ∂μ)).mono'
      (((continuous_char_apply x).mul
        (continuous_fourierTransform μ hui)).aestronglyMeasurable)
      (Eventually.of_forall fun χ => ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_fourierTransform_le μ u χ
  have key : ∀ δ : ℝ, 0 < δ →
      ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖ ≤ δ * (2 * M) := by
    intro δ hδ
    obtain ⟨v, hvc, hvs, hvi, hvclose⟩ := exists_hasCompactSupport_integral_norm_sub_le hfi hδ
    have hbase := integral_char_mul_fourierTransform_cc μ σ hvc hvs x

    have h1 : ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
        - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ‖ ≤ δ * M := by
      rw [← integral_sub (hIchar hfi) (hIchar hvi)]
      calc ‖∫ χ, ((χ x : ℂ) * fourierTransform μ f χ
              - (χ x : ℂ) * fourierTransform μ v χ) ∂σ‖
          ≤ ∫ _χ, δ ∂σ := by
            refine norm_integral_le_of_norm_le (integrable_const _)
              (Eventually.of_forall fun χ => ?_)
            rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
            exact (norm_fourierTransform_sub_le μ hfi hvi χ).trans hvclose
        _ = δ * M := by rw [integral_const, smul_eq_mul, mul_comm]

    have hIf : Integrable (fun y => f y * φσ (y⁻¹ * x)) μ :=
      hfi.mul_bdd hshiftm (Eventually.of_forall fun y => hφσb _)
    have hIv : Integrable (fun y => v y * φσ (y⁻¹ * x)) μ :=
      hvi.mul_bdd hshiftm (Eventually.of_forall fun y => hφσb _)
    have h2 : ‖mconv μ v φσ x - mconv μ f φσ x‖ ≤ δ * M := by
      have hsub : mconv μ v φσ x - mconv μ f φσ x
          = ∫ y, (v y - f y) * φσ (y⁻¹ * x) ∂μ := by
        rw [mconv_apply, mconv_apply, ← integral_sub hIv hIf]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring
      rw [hsub]
      calc ‖∫ y, (v y - f y) * φσ (y⁻¹ * x) ∂μ‖
          ≤ ∫ y, ‖v y - f y‖ * M ∂μ := by
            refine norm_integral_le_of_norm_le ((hvi.sub hfi).norm.mul_const M)
              (Eventually.of_forall fun y => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hφσb _) (norm_nonneg _)
        _ = (∫ y, ‖v y - f y‖ ∂μ) * M := integral_mul_const _ _
        _ ≤ δ * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            calc ∫ y, ‖v y - f y‖ ∂μ
                = ∫ y, ‖f y - v y‖ ∂μ :=
                  integral_congr_ae (Eventually.of_forall fun y => norm_sub_rev _ _)
              _ ≤ δ := hvclose
    calc ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖
        = ‖((∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
              - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ)
            + (mconv μ v φσ x - mconv μ f φσ x)‖ := by
          rw [← hbase]
          congr 1
          ring
      _ ≤ ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ)
              - ∫ χ, (χ x : ℂ) * fourierTransform μ v χ ∂σ‖
            + ‖mconv μ v φσ x - mconv μ f φσ x‖ := norm_add_le _ _
      _ ≤ δ * M + δ * M := add_le_add h1 h2
      _ = δ * (2 * M) := by ring
  have h0 : ‖(∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂σ) - mconv μ f φσ x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (2 * M + 1) := by positivity
    refine (key _ hδ).trans ?_
    have h3 : ε / (2 * M + 1) * (2 * M) ≤ ε / (2 * M + 1) * (2 * M + 1) := by
      refine mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [div_mul_cancel₀ ε (by positivity : (2 * M + 1 : ℝ) ≠ 0)] at h3
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Bridge

section DensityUniqueness

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

private theorem continuous_integral_c0_mul (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] {u : PontryaginDual G → ℂ} (huc : Continuous u) {C : ℝ}
    (hub : ∀ χ, ‖u χ‖ ≤ C) :
    Continuous fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u χ ∂σ := by
  set C' : ℝ := max C 0 with hC'def
  have hub' : ∀ χ, ‖u χ‖ ≤ C' := fun χ => (hub χ).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hint : ∀ a : C₀(PontryaginDual G, ℂ), Integrable (fun χ => a χ * u χ) σ := fun a =>
    (integrable_const (‖a‖ * C')).mono' ((map_continuous a).mul huc).aestronglyMeasurable
      (Eventually.of_forall fun χ => by
        rw [norm_mul]
        exact mul_le_mul (a.norm_apply_le χ) (hub' χ) (norm_nonneg _) (norm_nonneg a))
  refine (LipschitzWith.of_dist_le_mul
    (K := (C' * σ.real Set.univ).toNNReal) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (∫ χ, a χ * u χ ∂σ) - ∫ χ, b χ * u χ ∂σ = ∫ χ, (a - b) χ * u χ ∂σ := by
    rw [← integral_sub (hint a) (hint b)]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show a χ * u χ - b χ * u χ = (a - b) χ * u χ
    rw [ZeroAtInftyContinuousMap.sub_apply]
    ring
  rw [hsub]
  calc ‖∫ χ, (a - b) χ * u χ ∂σ‖
      ≤ ∫ _χ, ‖a - b‖ * C' ∂σ := by
        refine norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun χ => ?_)
        rw [norm_mul]
        exact mul_le_mul ((a - b).norm_apply_le χ) (hub' χ) (norm_nonneg _) (norm_nonneg _)
    _ = C' * σ.real Set.univ * ‖a - b‖ := by
        rw [integral_const, smul_eq_mul]
        ring
    _ ≤ ((C' * σ.real Set.univ).toNNReal : ℝ) * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

private theorem integral_fourier_mul_density (σ : Measure (PontryaginDual G))
    [IsFiniteMeasure σ] [σ.InnerRegularCompactLTTop]
    {u : PontryaginDual G → ℂ} (huc : Continuous u) {C : ℝ} (hub : ∀ χ, ‖u χ‖ ≤ C)
    {g : G → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∫ χ, fourierTransform μ g χ * u χ ∂σ
      = ∫ y, g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ ∂μ := by
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgs
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (u 1)) (hub 1)
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg (g 1)) (hCg 1)
  have hFc : Continuous (uncurry fun (χ : PontryaginDual G) (y : G) =>
      g y * conj (χ y : ℂ) * u χ) :=
    ((hgc.comp continuous_snd).mul
      (Complex.continuous_conj.comp continuous_char_eval)).mul (huc.comp continuous_fst)
  have hFb : ∀ (χ : PontryaginDual G) (y : G), ‖g y * conj (χ y : ℂ) * u χ‖ ≤ Cg * C := by
    intro χ y
    rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact mul_le_mul (hCg y) (hub χ) (norm_nonneg _) hCg0
  have hFsupp : ∀ (χ : PontryaginDual G) (y : G), y ∉ tsupport g →
      g y * conj (χ y : ℂ) * u χ = 0 := fun χ y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  calc ∫ χ, fourierTransform μ g χ * u χ ∂σ
      = ∫ χ, ∫ y, g y * conj (χ y : ℂ) * u χ ∂μ ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show fourierTransform μ g χ * u χ = _
        rw [fourierTransform_apply, ← integral_mul_const]
    _ = ∫ y, ∫ χ, g y * conj (χ y : ℂ) * u χ ∂σ ∂μ :=
        integral_integral_swap_of_finite_of_compactSupport hFc hFb hgs hFsupp
    _ = ∫ y, g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ∫ χ, g y * conj (χ y : ℂ) * u χ ∂σ = g y * ∫ χ, (χ y⁻¹ : ℂ) * u χ ∂σ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show g y * conj (χ y : ℂ) * u χ = g y * ((χ y⁻¹ : ℂ) * u χ)
        rw [← conj_char_apply]
        ring

include μ in

theorem integral_c0_mul_eq_of_forall_integral_char_mul_eq
    {σ₁ σ₂ : Measure (PontryaginDual G)} [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [σ₁.InnerRegularCompactLTTop] [σ₂.InnerRegularCompactLTTop]
    {u₁ u₂ : PontryaginDual G → ℂ} (hu₁c : Continuous u₁) (hu₂c : Continuous u₂)
    {C₁ C₂ : ℝ} (hu₁b : ∀ χ, ‖u₁ χ‖ ≤ C₁) (hu₂b : ∀ χ, ‖u₂ χ‖ ≤ C₂)
    (h : ∀ x : G, ∫ χ, (χ x : ℂ) * u₁ χ ∂σ₁ = ∫ χ, (χ x : ℂ) * u₂ χ ∂σ₂)
    (a : C₀(PontryaginDual G, ℂ)) :
    ∫ χ, a χ * u₁ χ ∂σ₁ = ∫ χ, a χ * u₂ χ ∂σ₂ := by
  have hEqOn : Set.EqOn (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₁ χ ∂σ₁)
      (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₂ χ ∂σ₂)
      (ccFourierSubalgebra μ : Set C₀(PontryaginDual G, ℂ)) := by
    rintro _ ⟨g, hgc, hgs, rfl⟩
    show ∫ χ, fourierTransform μ g χ * u₁ χ ∂σ₁ = ∫ χ, fourierTransform μ g χ * u₂ χ ∂σ₂
    rw [integral_fourier_mul_density μ σ₁ hu₁c hu₁b hgc hgs,
      integral_fourier_mul_density μ σ₂ hu₂c hu₂b hgc hgs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show g y * ∫ χ, (χ y⁻¹ : ℂ) * u₁ χ ∂σ₁ = g y * ∫ χ, (χ y⁻¹ : ℂ) * u₂ χ ∂σ₂
    rw [h y⁻¹]
  have hfun : (fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₁ χ ∂σ₁)
      = fun a : C₀(PontryaginDual G, ℂ) => ∫ χ, a χ * u₂ χ ∂σ₂ :=
    Continuous.ext_on (dense_ccFourierSubalgebra μ)
      (continuous_integral_c0_mul σ₁ hu₁c hu₁b)
      (continuous_integral_c0_mul σ₂ hu₂c hu₂b) hEqOn
  exact congrFun hfun a

theorem integral_c0_mul_fourierTransform_symm
    {e : G → ℂ} (hec : Continuous e) (hes : HasCompactSupport e)
    (σe : Measure (PontryaginDual G)) [IsFiniteMeasure σe] [σe.InnerRegularCompactLTTop]
    (hrepe : ∀ x : G, e x = ∫ χ, (χ x : ℂ) ∂σe)
    {f : G → ℂ} (hfi : Integrable f μ)
    (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf] [σf.InnerRegularCompactLTTop]
    (hrepf : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    (a : C₀(PontryaginDual G, ℂ)) :
    ∫ χ, a χ * fourierTransform μ f χ ∂σe = ∫ χ, a χ * fourierTransform μ e χ ∂σf := by
  have hei : Integrable e μ := hec.integrable_of_hasCompactSupport hes
  refine integral_c0_mul_eq_of_forall_integral_char_mul_eq μ
    (continuous_fourierTransform μ hfi) (continuous_fourierTransform μ hei)
    (fun χ => norm_fourierTransform_le μ f χ) (fun χ => norm_fourierTransform_le μ e χ)
    (fun x => ?_) a
  rw [integral_char_mul_fourierTransform μ σe hfi x,
    integral_char_mul_fourierTransform μ σf hei x,
    show (fun y => ∫ χ, (χ y : ℂ) ∂σe) = e from funext fun y => (hrepe y).symm,
    show (fun y => ∫ χ, (χ y : ℂ) ∂σf) = f from funext fun y => (hrepf y).symm,
    mconv_comm μ f e]

end DensityUniqueness

section ConvolutionSquare

variable {mΓ : MeasurableSpace (PontryaginDual G)} [BorelSpace (PontryaginDual G)]

theorem _root_.PontryaginDual.fourierTransform_mconv_mstar {g : G → ℂ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) (χ : PontryaginDual G) :
    fourierTransform μ (mconv μ g (mstar g)) χ
      = ((‖fourierTransform μ g χ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourierTransform_mconv μ hgc hgs hgc.mstar hgs.mstar χ, fourierTransform_mstar μ g χ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

end ConvolutionSquare

section AdmissibleSquares

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

structure AdmissibleSquare (K : Set (PontryaginDual G)) where

  e : G → ℂ
  cont : Continuous e
  supp : HasCompactSupport e
  transform_im : ∀ χ, (fourierTransform μ e χ).im = 0
  transform_nonneg : ∀ χ, 0 ≤ (fourierTransform μ e χ).re
  lower : ∀ χ ∈ K, (4 : ℝ)⁻¹ ≤ (fourierTransform μ e χ).re

  σ : Measure (PontryaginDual G)
  finite : IsFiniteMeasure σ
  regular : σ.Regular
  ne_zero : σ ≠ 0
  rep : ∀ x : G, e x = ∫ χ, (χ x : ℂ) ∂σ

namespace AdmissibleSquare

variable {K K' : Set (PontryaginDual G)}

theorem integrable (E : AdmissibleSquare μ K) : Integrable E.e μ :=
  E.cont.integrable_of_hasCompactSupport E.supp

theorem continuous_transform (E : AdmissibleSquare μ K) :
    Continuous (fourierTransform μ E.e) :=
  continuous_fourierTransform μ (E.integrable μ)

theorem transform_eq (E : AdmissibleSquare μ K) (χ : PontryaginDual G) :
    fourierTransform μ E.e χ = (((fourierTransform μ E.e χ).re : ℝ) : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, E.transform_im χ])

theorem transform_ne_zero (E : AdmissibleSquare μ K) {χ : PontryaginDual G} (hχ : χ ∈ K) :
    fourierTransform μ E.e χ ≠ 0 := by
  intro h0
  have h := E.lower χ hχ
  rw [h0, Complex.zero_re] at h
  norm_num at h

theorem re_transform_ne_zero (E : AdmissibleSquare μ K) {χ : PontryaginDual G}
    (hχ : χ ∈ K) : (fourierTransform μ E.e χ).re ≠ 0 := by
  have h := E.lower χ hχ
  intro h0
  rw [h0] at h
  norm_num at h

end AdmissibleSquare

theorem exists_admissibleSquare {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    Nonempty (AdmissibleSquare μ K) := by
  obtain ⟨U, hU, hUprop⟩ :=
    exists_nhds_forall_bump_fourierTransform_close μ hK (ε := 2⁻¹) (by norm_num)
  obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ U hU
  set hC : G → ℂ := fun x => ((h x : ℝ) : ℂ) with hhCdef
  have hhCc : Continuous hC := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport hC := hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hec : Continuous (mconv μ hC (mstar hC)) := hhCc.mconv μ hhCs hhCc.mstar hhCs.mstar
  have hes : HasCompactSupport (mconv μ hC (mstar hC)) := hhCs.mconv μ hhCs.mstar
  have hpt : IsPositiveType (mconv μ hC (mstar hC)) := isPositiveType_mconv_mstar μ hhCc hhCs
  have htrans : ∀ χ, fourierTransform μ (mconv μ hC (mstar hC)) χ
      = ((‖fourierTransform μ hC χ‖ ^ 2 : ℝ) : ℂ) := fun χ =>
    fourierTransform_mconv_mstar μ hhCc hhCs χ
  obtain ⟨σ, hfin, hreg, hrep⟩ := hpt.exists_bochner_measure μ hec
  haveI := hfin

  have hlow : ∀ χ ∈ K, (4 : ℝ)⁻¹ ≤ (fourierTransform μ (mconv μ hC (mstar hC)) χ).re := by
    intro χ hχ
    have hclose := hUprop h hhc hhs hh0 hhsupp hhint χ hχ
    have hge : (2 : ℝ)⁻¹ ≤ ‖fourierTransform μ hC χ‖ := by
      have h1 : (1 : ℝ) - ‖fourierTransform μ hC χ‖ ≤ 2⁻¹ := by
        calc (1 : ℝ) - ‖fourierTransform μ hC χ‖
            = ‖(1 : ℂ)‖ - ‖fourierTransform μ hC χ‖ := by rw [norm_one]
          _ ≤ ‖(1 : ℂ) - fourierTransform μ hC χ‖ := norm_sub_norm_le _ _
          _ = ‖fourierTransform μ hC χ - 1‖ := norm_sub_rev _ _
          _ ≤ 2⁻¹ := hclose
      linarith
    rw [htrans χ, Complex.ofReal_re]
    calc (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 := by norm_num
      _ ≤ ‖fourierTransform μ hC χ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2

  have hr : 0 < ∫ y, ‖hC y‖ ^ 2 ∂μ := by
    have hsqeq : (fun y => ‖hC y‖ ^ 2) = fun y => h y ^ 2 := funext fun y => by
      show ‖((h y : ℝ) : ℂ)‖ ^ 2 = h y ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsqeq]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show h = fun _ => (0 : ℝ) from funext hcon] at hhint
      simp at hhint
    have hsqc : Continuous fun y => h y ^ 2 := by fun_prop
    have hsqs : HasCompactSupport fun y => h y ^ 2 := by
      refine hhs.mono fun y hy => ?_
      simp only [mem_support] at hy ⊢
      exact fun h0 => hy (by rw [h0]; ring)
    exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) hsqc
      (hsqc.integrable_of_hasCompactSupport hsqs) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx₀)
  refine ⟨⟨mconv μ hC (mstar hC), hec, hes,
    (fun χ => by rw [htrans χ]; exact Complex.ofReal_im _),
    (fun χ => by rw [htrans χ, Complex.ofReal_re]; exact sq_nonneg _),
    hlow, σ, hfin, hreg, ?_, hrep⟩⟩

  intro h0
  have hmass := hpt.bochner_measure_mass hrep
  rw [mconv_mstar_self_one μ hC, h0] at hmass
  have : (∫ y, ‖hC y‖ ^ 2 ∂μ) = (0 : Measure (PontryaginDual G)).real Set.univ := by
    exact_mod_cast hmass
  rw [show (0 : Measure (PontryaginDual G)).real Set.univ = 0 by
    simp [measureReal_def]] at this
  exact hr.ne' this

namespace AdmissibleSquare

variable {K : Set (PontryaginDual G)}

def mulChar (E : AdmissibleSquare μ K) (η : PontryaginDual G) :
    AdmissibleSquare μ ((η * ·) '' K) where
  e := fun x => E.e x * ((η x : Circle) : ℂ)
  cont := (E.cont).mul (continuous_induced_dom.comp (map_continuous η))
  supp := (E.supp).mono fun x hx => by
    simp only [mem_support] at hx ⊢
    exact fun h0 => hx (by rw [h0, zero_mul])
  transform_im := fun χ => by
    rw [fourierTransform_mul_char μ E.e η χ]
    exact E.transform_im (χ / η)
  transform_nonneg := fun χ => by
    rw [fourierTransform_mul_char μ E.e η χ]
    exact E.transform_nonneg (χ / η)
  lower := by
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [fourierTransform_mul_char μ E.e η (η * ψ), mul_div_cancel_left]
    exact E.lower ψ hψ
  σ := E.σ.map (Homeomorph.mulLeft η).toMeasurableEquiv
  finite := by
    haveI := E.finite
    exact Measure.isFiniteMeasure_map (E.σ) _
  regular := by
    haveI := E.regular
    rw [show (E.σ).map ⇑(Homeomorph.mulLeft η).toMeasurableEquiv
        = (E.σ).map ⇑(Homeomorph.mulLeft η) by
      rw [Homeomorph.toMeasurableEquiv_coe]]
    exact Measure.Regular.map (Homeomorph.mulLeft η)
  ne_zero := by
    intro h0
    refine E.ne_zero (Measure.measure_univ_eq_zero.mp ?_)
    have h1 : ((E.σ).map ⇑(Homeomorph.mulLeft η).toMeasurableEquiv) Set.univ
        = (E.σ) Set.univ := by
      rw [Measure.map_apply (Homeomorph.mulLeft η).toMeasurableEquiv.measurable
        MeasurableSet.univ, Set.preimage_univ]
    rw [h0] at h1
    simpa using h1.symm
  rep := fun x => by
    haveI := E.finite
    have h1 : ∫ χ, (χ x : ℂ) ∂((E.σ).map (Homeomorph.mulLeft η).toMeasurableEquiv)
        = ∫ χ, (((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : ℂ) ∂(E.σ) :=
      MeasureTheory.integral_map_equiv _ _
    have h2 : ∀ χ : PontryaginDual G,
        ((((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : Circle) : ℂ)
          = ((η x : Circle) : ℂ) * ((χ x : Circle) : ℂ) := fun χ => by
      show (((η * χ) x : Circle) : ℂ) = _
      rw [show (η * χ) x = η x * χ x from rfl, Circle.coe_mul]
    rw [h1]
    refine Eq.symm ?_
    calc ∫ χ, (((Homeomorph.mulLeft η).toMeasurableEquiv χ) x : ℂ) ∂(E.σ)
        = ∫ χ, ((η x : Circle) : ℂ) * ((χ x : Circle) : ℂ) ∂(E.σ) :=
          integral_congr_ae (Eventually.of_forall fun χ => h2 χ)
      _ = ((η x : Circle) : ℂ) * ∫ χ, (χ x : ℂ) ∂(E.σ) := integral_const_mul _ _
      _ = E.e x * ((η x : Circle) : ℂ) := by rw [← E.rep x]; ring

theorem mulChar_transform (E : AdmissibleSquare μ K) (η χ : PontryaginDual G) :
    fourierTransform μ (E.mulChar μ η).e χ = fourierTransform μ E.e (χ / η) :=
  fourierTransform_mul_char μ E.e η χ

theorem mulChar_σ (E : AdmissibleSquare μ K) (η : PontryaginDual G) :
    (E.mulChar μ η).σ = (E.σ).map (Homeomorph.mulLeft η).toMeasurableEquiv := rfl

end AdmissibleSquare

namespace AdmissibleSquare

variable {K K' : Set (PontryaginDual G)}

def pairing (E : AdmissibleSquare μ K) (γ : PontryaginDual G → ℝ) : ℝ :=
  ∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂(E.σ)

theorem continuous_div_re (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ}
    (hγc : Continuous γ) (hγK : tsupport γ ⊆ K) :
    Continuous fun χ => γ χ / (fourierTransform μ E.e χ).re :=
  hγc.div_of_tsupport_ne_zero (Complex.continuous_re.comp (E.continuous_transform μ))
    fun _χ hχ => E.re_transform_ne_zero μ (hγK hχ)

theorem integrable_div_re (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ}
    (hγc : Continuous γ) (hγs : HasCompactSupport γ) (hγK : tsupport γ ⊆ K) :
    Integrable (fun χ => γ χ / (fourierTransform μ E.e χ).re) (E.σ) := by
  haveI := E.finite
  exact (E.continuous_div_re μ hγc hγK).integrable_of_hasCompactSupport
    (hγs.mono (by rw [support_div]; exact Set.inter_subset_left))

theorem pairing_congr (E : AdmissibleSquare μ K) (E' : AdmissibleSquare μ K')
    {γ : PontryaginDual G → ℝ} (hγc : Continuous γ) (hγs : HasCompactSupport γ)
    (hγK : tsupport γ ⊆ K) (hγK' : tsupport γ ⊆ K') :
    E.pairing μ γ = E'.pairing μ γ := by
  haveI := E.finite
  haveI := E.regular
  haveI := E'.finite
  haveI := E'.regular
  set u : PontryaginDual G → ℂ := fourierTransform μ E.e with hudef
  set u' : PontryaginDual G → ℂ := fourierTransform μ E'.e with hu'def
  have huc : Continuous u := E.continuous_transform μ
  have hu'c : Continuous u' := E'.continuous_transform μ
  set γC : PontryaginDual G → ℂ := fun χ => ((γ χ : ℝ) : ℂ) with hγCdef
  have hγCc : Continuous γC := Complex.continuous_ofReal.comp hγc
  have hγCs : HasCompactSupport γC := hγs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hγCsupp : tsupport γC = tsupport γ := by
    unfold tsupport
    congr 1
    ext χ
    simp only [mem_support, hγCdef, ne_eq, Complex.ofReal_eq_zero]

  have hden : ∀ χ ∈ tsupport γC, u χ * u' χ ≠ 0 := fun χ hχ => by
    rw [hγCsupp] at hχ
    exact mul_ne_zero (E.transform_ne_zero μ (hγK hχ)) (E'.transform_ne_zero μ (hγK' hχ))
  have hbc : Continuous fun χ => γC χ / (u χ * u' χ) :=
    hγCc.div_of_tsupport_ne_zero (huc.mul hu'c) hden
  have hbs : HasCompactSupport fun χ => γC χ / (u χ * u' χ) :=
    hγCs.mono (by rw [support_div]; exact Set.inter_subset_left)
  set B : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => γC χ / (u χ * u' χ), hbc⟩, hbs.is_zero_at_infty⟩ with hBdef

  have hsymm := integral_c0_mul_fourierTransform_symm μ (E.cont) (E.supp) (E.σ)
    (E.rep) (E'.integrable μ) (E'.σ) (E'.rep) B

  have hL : ∫ χ, B χ * fourierTransform μ E'.e χ ∂(E.σ) = ∫ χ, γC χ / u χ ∂(E.σ) := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show γC χ / (u χ * u' χ) * u' χ = γC χ / u χ
    by_cases hχ : χ ∈ tsupport γ
    · have hu0 : u χ ≠ 0 := E.transform_ne_zero μ (hγK hχ)
      have hu'0 : u' χ ≠ 0 := E'.transform_ne_zero μ (hγK' hχ)
      field_simp
    · rw [show γC χ = 0 by
        rw [hγCdef]
        simp [image_eq_zero_of_notMem_tsupport hχ], zero_div, zero_div, zero_mul]
  have hR : ∫ χ, B χ * fourierTransform μ E.e χ ∂(E'.σ)
      = ∫ χ, γC χ / u' χ ∂(E'.σ) := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show γC χ / (u χ * u' χ) * u χ = γC χ / u' χ
    by_cases hχ : χ ∈ tsupport γ
    · have hu0 : u χ ≠ 0 := E.transform_ne_zero μ (hγK hχ)
      have hu'0 : u' χ ≠ 0 := E'.transform_ne_zero μ (hγK' hχ)
      field_simp
    · rw [show γC χ = 0 by
        rw [hγCdef]
        simp [image_eq_zero_of_notMem_tsupport hχ], zero_div, zero_div, zero_mul]

  have hside : ∀ {K₀ : Set (PontryaginDual G)} (F : AdmissibleSquare μ K₀),
      ∫ χ, γC χ / fourierTransform μ F.e χ ∂(F.σ)
        = ((∫ χ, γ χ / (fourierTransform μ F.e χ).re ∂(F.σ) : ℝ) : ℂ) := by
    intro K₀ F
    rw [show (fun χ => γC χ / fourierTransform μ F.e χ)
        = fun χ => ((γ χ / (fourierTransform μ F.e χ).re : ℝ) : ℂ) from funext fun χ => by
      rw [Complex.ofReal_div, ← F.transform_eq μ χ]]
    exact integral_ofReal
  have hfin : ((E.pairing μ γ : ℝ) : ℂ) = ((E'.pairing μ γ : ℝ) : ℂ) := by
    calc ((E.pairing μ γ : ℝ) : ℂ)
        = ∫ χ, γC χ / u χ ∂(E.σ) := (hside E).symm
      _ = ∫ χ, B χ * fourierTransform μ E'.e χ ∂(E.σ) := hL.symm
      _ = ∫ χ, B χ * fourierTransform μ E.e χ ∂(E'.σ) := hsymm
      _ = ∫ χ, γC χ / u' χ ∂(E'.σ) := hR
      _ = ((E'.pairing μ γ : ℝ) : ℂ) := hside E'
  exact_mod_cast hfin

end AdmissibleSquare

end AdmissibleSquares

section DualHaar

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

private noncomputable def dualSquare (γ : C_c(PontryaginDual G, ℝ)) :
    AdmissibleSquare μ (tsupport ⇑γ) :=
  (exists_admissibleSquare μ γ.hasCompactSupport).some

private theorem dualSquare_pairing_eq {K : Set (PontryaginDual G)} (E : AdmissibleSquare μ K)
    (γ : C_c(PontryaginDual G, ℝ)) (hγK : tsupport ⇑γ ⊆ K) :
    (dualSquare μ γ).pairing μ ⇑γ = E.pairing μ ⇑γ :=
  (dualSquare μ γ).pairing_congr μ E (map_continuous γ) γ.hasCompactSupport subset_rfl hγK

private def dualLambda : C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun := fun γ => (dualSquare μ γ).pairing μ ⇑γ
  map_add' := fun γ δ => by
    have hK : IsCompact (tsupport ⇑γ ∪ tsupport ⇑δ) :=
      γ.hasCompactSupport.union δ.hasCompactSupport
    obtain ⟨E⟩ := exists_admissibleSquare μ hK
    have hγ : tsupport ⇑γ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_left
    have hδ : tsupport ⇑δ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_right
    have hγδ : tsupport ⇑(γ + δ) ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := by
      refine subset_trans ?_ (tsupport_add ⇑γ ⇑δ)
      exact closure_mono fun χ hχ => by
        simp only [mem_support] at hχ ⊢
        exact hχ
    rw [dualSquare_pairing_eq μ E (γ + δ) hγδ, dualSquare_pairing_eq μ E γ hγ,
      dualSquare_pairing_eq μ E δ hδ]
    show ∫ χ, (γ + δ) χ / (fourierTransform μ E.e χ).re ∂E.σ
      = (∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂E.σ)
        + ∫ χ, δ χ / (fourierTransform μ E.e χ).re ∂E.σ
    rw [← integral_add (E.integrable_div_re μ (map_continuous γ) γ.hasCompactSupport hγ)
      (E.integrable_div_re μ (map_continuous δ) δ.hasCompactSupport hδ)]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (γ + δ) χ / (fourierTransform μ E.e χ).re
      = γ χ / (fourierTransform μ E.e χ).re + δ χ / (fourierTransform μ E.e χ).re
    rw [CompactlySupportedContinuousMap.add_apply, add_div]
  map_smul' := fun c γ => by
    have hsub : tsupport ⇑(c • γ) ⊆ tsupport ⇑γ := by
      refine closure_mono fun χ hχ => ?_
      simp only [mem_support, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] at hχ ⊢
      exact fun h0 => hχ (by rw [h0, mul_zero])
    rw [RingHom.id_apply]
    rw [show (dualSquare μ (c • γ)).pairing μ ⇑(c • γ)
      = (dualSquare μ γ).pairing μ ⇑(c • γ) from
      (dualSquare μ (c • γ)).pairing_congr μ (dualSquare μ γ) (map_continuous _)
        (c • γ).hasCompactSupport subset_rfl hsub]
    show ∫ χ, (c • γ) χ / (fourierTransform μ (dualSquare μ γ).e χ).re
        ∂(dualSquare μ γ).σ
      = c • ∫ χ, γ χ / (fourierTransform μ (dualSquare μ γ).e χ).re ∂(dualSquare μ γ).σ
    rw [smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (c • γ) χ / (fourierTransform μ (dualSquare μ γ).e χ).re
      = c * (γ χ / (fourierTransform μ (dualSquare μ γ).e χ).re)
    rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, mul_div_assoc]
  monotone' := fun γ δ hγδ => by
    have hK : IsCompact (tsupport ⇑γ ∪ tsupport ⇑δ) :=
      γ.hasCompactSupport.union δ.hasCompactSupport
    obtain ⟨E⟩ := exists_admissibleSquare μ hK
    have hγ : tsupport ⇑γ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_left
    have hδ : tsupport ⇑δ ⊆ tsupport ⇑γ ∪ tsupport ⇑δ := subset_union_right
    show (dualSquare μ γ).pairing μ ⇑γ ≤ (dualSquare μ δ).pairing μ ⇑δ
    rw [dualSquare_pairing_eq μ E γ hγ, dualSquare_pairing_eq μ E δ hδ]
    refine integral_mono
      (E.integrable_div_re μ (map_continuous γ) γ.hasCompactSupport hγ)
      (E.integrable_div_re μ (map_continuous δ) δ.hasCompactSupport hδ) fun χ => ?_
    show γ χ / (fourierTransform μ E.e χ).re ≤ δ χ / (fourierTransform μ E.e χ).re
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hγδ χ) (inv_nonneg.mpr (E.transform_nonneg χ))

@[simp]
private theorem dualLambda_apply (γ : C_c(PontryaginDual G, ℝ)) :
    dualLambda μ γ = (dualSquare μ γ).pairing μ ⇑γ := rfl

def dualHaar : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (dualLambda μ)

instance dualHaar_regular : (dualHaar μ).Regular :=
  RealRMK.regular_rieszMeasure _

private theorem integral_cc_dualHaar (γ : C_c(PontryaginDual G, ℝ)) :
    ∫ χ, γ χ ∂(dualHaar μ) = dualLambda μ γ :=
  RealRMK.integral_rieszMeasure _ γ

theorem integral_dualHaar_eq_pairing {K : Set (PontryaginDual G)}
    (E : AdmissibleSquare μ K) {γ : PontryaginDual G → ℝ} (hγc : Continuous γ)
    (hγs : HasCompactSupport γ) (hγK : tsupport γ ⊆ K) :
    ∫ χ, γ χ ∂(dualHaar μ)
      = ∫ χ, γ χ / (fourierTransform μ E.e χ).re ∂E.σ := by
  set γcc : C_c(PontryaginDual G, ℝ) := ⟨⟨γ, hγc⟩, hγs⟩ with hγccdef
  have h1 : ∫ χ, γ χ ∂(dualHaar μ) = dualLambda μ γcc := integral_cc_dualHaar μ γcc
  rw [h1, dualLambda_apply]
  exact (dualSquare μ γcc).pairing_congr μ E hγc hγs subset_rfl hγK

theorem AdmissibleSquare.integral_dualHaar_eq_div {K : Set (PontryaginDual G)}
    (E : AdmissibleSquare μ K) {w : PontryaginDual G → ℂ} (hwc : Continuous w)
    (hws : HasCompactSupport w) (hwK : tsupport w ⊆ K) :
    ∫ χ, w χ ∂(dualHaar μ) = ∫ χ, w χ / fourierTransform μ E.e χ ∂E.σ := by
  haveI := E.finite
  set u : PontryaginDual G → ℂ := fourierTransform μ E.e with hudef
  have huc : Continuous u := E.continuous_transform μ
  have hune : ∀ χ ∈ tsupport w, u χ ≠ 0 := fun χ hχ => E.transform_ne_zero μ (hwK hχ)

  have hwrec : Continuous fun χ => (w χ).re := Complex.continuous_re.comp hwc
  have hwimc : Continuous fun χ => (w χ).im := Complex.continuous_im.comp hwc
  have hwres : HasCompactSupport fun χ => (w χ).re :=
    hws.comp_left (g := Complex.re) Complex.zero_re
  have hwims : HasCompactSupport fun χ => (w χ).im :=
    hws.comp_left (g := Complex.im) Complex.zero_im
  have hwreK : tsupport (fun χ => (w χ).re) ⊆ K := by
    refine subset_trans (closure_mono fun χ hχ => ?_) hwK
    simp only [mem_support] at hχ ⊢
    exact fun h0 => hχ (by rw [h0, Complex.zero_re])
  have hwimK : tsupport (fun χ => (w χ).im) ⊆ K := by
    refine subset_trans (closure_mono fun χ hχ => ?_) hwK
    simp only [mem_support] at hχ ⊢
    exact fun h0 => hχ (by rw [h0, Complex.zero_im])

  have hwint : Integrable w (dualHaar μ) := hwc.integrable_of_hasCompactSupport hws
  have hdivc : Continuous fun χ => w χ / u χ := hwc.div_of_tsupport_ne_zero huc hune
  have hdivs : HasCompactSupport fun χ => w χ / u χ :=
    hws.mono (by rw [support_div]; exact Set.inter_subset_left)
  have hdivint : Integrable (fun χ => w χ / u χ) E.σ :=
    hdivc.integrable_of_hasCompactSupport hdivs

  have hueq : ∀ χ, u χ = (((u χ).re : ℝ) : ℂ) := fun χ => E.transform_eq μ χ
  have hptre : ∀ χ, (w χ / u χ).re = (w χ).re / (u χ).re := fun χ => by
    conv_lhs => rw [hueq χ]
    exact Complex.div_ofReal_re _ _
  have hptim : ∀ χ, (w χ / u χ).im = (w χ).im / (u χ).re := fun χ => by
    conv_lhs => rw [hueq χ]
    exact Complex.div_ofReal_im _ _
  refine Complex.ext ?_ ?_
  · calc (∫ χ, w χ ∂(dualHaar μ)).re
        = ∫ χ, (w χ).re ∂(dualHaar μ) := by
          simp_rw [← RCLike.re_to_complex]
          exact (integral_re hwint).symm
      _ = ∫ χ, (w χ).re / (u χ).re ∂E.σ :=
          integral_dualHaar_eq_pairing μ E hwrec hwres hwreK
      _ = ∫ χ, (w χ / u χ).re ∂E.σ :=
          integral_congr_ae (Eventually.of_forall fun χ => (hptre χ).symm)
      _ = (∫ χ, w χ / u χ ∂E.σ).re := by
          simp_rw [← RCLike.re_to_complex]
          exact integral_re hdivint
  · calc (∫ χ, w χ ∂(dualHaar μ)).im
        = ∫ χ, (w χ).im ∂(dualHaar μ) := by
          simp_rw [← RCLike.im_to_complex]
          exact (integral_im hwint).symm
      _ = ∫ χ, (w χ).im / (u χ).re ∂E.σ :=
          integral_dualHaar_eq_pairing μ E hwimc hwims hwimK
      _ = ∫ χ, (w χ / u χ).im ∂E.σ :=
          integral_congr_ae (Eventually.of_forall fun χ => (hptim χ).symm)
      _ = (∫ χ, w χ / u χ ∂E.σ).im := by
          simp_rw [← RCLike.im_to_complex]
          exact integral_im hdivint

theorem integral_comp_mulLeft_dualHaar {γ : PontryaginDual G → ℝ} (hγc : Continuous γ)
    (hγs : HasCompactSupport γ) (η : PontryaginDual G) :
    ∫ χ, γ (η * χ) ∂(dualHaar μ) = ∫ χ, γ χ ∂(dualHaar μ) := by
  have hγηc : Continuous fun χ : PontryaginDual G => γ (η * χ) :=
    hγc.comp (continuous_const.mul continuous_id)
  have hsupp : tsupport (fun χ : PontryaginDual G => γ (η * χ))
      = ⇑(Homeomorph.mulLeft η) ⁻¹' tsupport γ := by
    rw [show (fun χ : PontryaginDual G => γ (η * χ)) = γ ∘ ⇑(Homeomorph.mulLeft η) from rfl]
    exact tsupport_comp_eq_preimage γ (Homeomorph.mulLeft η)
  have hγηs : HasCompactSupport fun χ : PontryaginDual G => γ (η * χ) := by
    show IsCompact (tsupport fun χ : PontryaginDual G => γ (η * χ))
    rw [hsupp]
    exact (Homeomorph.mulLeft η).isCompact_preimage.mpr hγs
  obtain ⟨E⟩ := exists_admissibleSquare μ
    (hγηs : IsCompact (tsupport fun χ : PontryaginDual G => γ (η * χ)))
  haveI := E.finite

  have himg : tsupport γ ⊆ (η * ·) '' (tsupport fun χ : PontryaginDual G => γ (η * χ)) := by
    intro χ hχ
    refine ⟨η⁻¹ * χ, ?_, by show η * (η⁻¹ * χ) = χ; rw [mul_inv_cancel_left]⟩
    rw [hsupp]
    show (Homeomorph.mulLeft η) (η⁻¹ * χ) ∈ tsupport γ
    rw [show (Homeomorph.mulLeft η) (η⁻¹ * χ) = η * (η⁻¹ * χ) from rfl, mul_inv_cancel_left]
    exact hχ
  rw [integral_dualHaar_eq_pairing μ (E.mulChar μ η) hγc hγs himg,
    integral_dualHaar_eq_pairing μ E hγηc hγηs subset_rfl]
  show ∫ χ, γ (η * χ) / (fourierTransform μ E.e χ).re ∂E.σ
    = ∫ χ, γ χ / (fourierTransform μ (E.mulChar μ η).e χ).re ∂(E.mulChar μ η).σ
  have h1 : ∫ χ, γ χ / (fourierTransform μ (E.mulChar μ η).e χ).re ∂(E.mulChar μ η).σ
      = ∫ ψ, γ ((Homeomorph.mulLeft η).toMeasurableEquiv ψ)
          / (fourierTransform μ (E.mulChar μ η).e
              ((Homeomorph.mulLeft η).toMeasurableEquiv ψ)).re ∂E.σ :=
    MeasureTheory.integral_map_equiv _ _
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun ψ => ?_)
  show γ (η * ψ) / (fourierTransform μ E.e ψ).re
    = γ (η * ψ) / (fourierTransform μ (E.mulChar μ η).e (η * ψ)).re
  rw [E.mulChar_transform μ η (η * ψ), mul_div_cancel_left]

instance dualHaar_isMulLeftInvariant : (dualHaar μ).IsMulLeftInvariant := by
  refine ⟨fun η => ?_⟩
  have hcoe : ((η * ·) : PontryaginDual G → PontryaginDual G)
      = ⇑(Homeomorph.mulLeft η).toMeasurableEquiv := by
    rw [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft]
  haveI : (Measure.map (η * ·) (dualHaar μ)).Regular := by
    rw [show Measure.map (η * ·) (dualHaar μ)
        = Measure.map (⇑(Homeomorph.mulLeft η)) (dualHaar μ) by
      rw [Homeomorph.coe_mulLeft]]
    exact Measure.Regular.map (Homeomorph.mulLeft η)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun γ => ?_
  have h1 : ∫ χ, γ χ ∂(Measure.map (η * ·) (dualHaar μ))
      = ∫ χ, γ (η * χ) ∂(dualHaar μ) := by
    rw [hcoe]
    exact MeasureTheory.integral_map_equiv _ _
  rw [h1]
  exact integral_comp_mulLeft_dualHaar μ (map_continuous γ) γ.hasCompactSupport η

end DualHaar

section DensityIdentity

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

theorem integral_cc_mul_fourierTransform_dualHaar
    (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf] [σf.InnerRegularCompactLTTop]
    {f : G → ℂ} (hfi : Integrable f μ) (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {a : PontryaginDual G → ℂ} (hac : Continuous a) (has : HasCompactSupport a) :
    ∫ χ, a χ * fourierTransform μ f χ ∂(dualHaar μ) = ∫ χ, a χ ∂σf := by
  obtain ⟨E⟩ := exists_admissibleSquare μ (has : IsCompact (tsupport a))
  haveI := E.finite
  haveI := E.regular
  have huc : Continuous (fourierTransform μ E.e) := E.continuous_transform μ
  have hune : ∀ χ ∈ tsupport a, fourierTransform μ E.e χ ≠ 0 := fun χ hχ =>
    E.transform_ne_zero μ hχ
  have hfour_c : Continuous (fourierTransform μ f) := continuous_fourierTransform μ hfi

  have hbc : Continuous fun χ => a χ / fourierTransform μ E.e χ :=
    hac.div_of_tsupport_ne_zero huc hune
  have hbs : HasCompactSupport fun χ => a χ / fourierTransform μ E.e χ :=
    has.mono (by rw [support_div]; exact Set.inter_subset_left)
  set B : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun χ => a χ / fourierTransform μ E.e χ, hbc⟩, hbs.is_zero_at_infty⟩ with hBdef

  have h1 : ∫ χ, a χ * fourierTransform μ f χ ∂(dualHaar μ)
      = ∫ χ, (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ ∂E.σ := by
    refine E.integral_dualHaar_eq_div μ (hac.mul hfour_c) has.mul_right ?_
    exact tsupport_mul_subset_left

  have h2 : ∫ χ, (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ ∂E.σ
      = ∫ χ, B χ * fourierTransform μ f χ ∂E.σ := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show (a χ * fourierTransform μ f χ) / fourierTransform μ E.e χ
      = a χ / fourierTransform μ E.e χ * fourierTransform μ f χ
    rw [mul_div_right_comm]

  have h3 : ∫ χ, B χ * fourierTransform μ f χ ∂E.σ
      = ∫ χ, B χ * fourierTransform μ E.e χ ∂σf :=
    integral_c0_mul_fourierTransform_symm μ E.cont E.supp E.σ E.rep hfi σf hrep B

  have h4 : ∫ χ, B χ * fourierTransform μ E.e χ ∂σf = ∫ χ, a χ ∂σf := by
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    show a χ / fourierTransform μ E.e χ * fourierTransform μ E.e χ = a χ
    by_cases hχ : fourierTransform μ E.e χ = 0
    · have ha0 : a χ = 0 := by
        by_contra hane
        exact hune χ (subset_tsupport a (mem_support.mpr hane)) hχ
      rw [ha0, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ hχ]
  rw [h1, h2, h3, h4]

end DensityIdentity

section HaarInstances

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

instance dualHaar_neZero : NeZero (dualHaar μ) := by
  constructor
  intro h0

  obtain ⟨E⟩ := exists_admissibleSquare μ
    (isCompact_singleton : IsCompact ({1} : Set (PontryaginDual G)))
  haveI := E.finite
  haveI := E.regular

  obtain ⟨Q, hQcomp, hQne⟩ := MeasureTheory.Measure.Regular.exists_isCompact_not_null.mpr
    E.ne_zero
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQcomp isClosed_empty (Set.disjoint_empty Q)
  have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp a.continuous
  have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    has.comp_left (g := Complex.ofReal) Complex.ofReal_zero

  have h6 := integral_cc_mul_fourierTransform_dualHaar μ E.σ (E.integrable μ) E.rep haC haCs
  rw [h0] at h6
  simp only [integral_zero_measure] at h6

  have haint : Integrable (⇑a) E.σ := a.continuous.integrable_of_hasCompactSupport has
  have hge : E.σ.real Q ≤ ∫ χ, a χ ∂E.σ := by
    calc E.σ.real Q = ∫ _χ in Q, (1 : ℝ) ∂E.σ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ χ in Q, a χ ∂E.σ := by
          refine (setIntegral_congr_fun hQcomp.measurableSet fun χ hχ => ?_).symm
          exact ha1 hχ
      _ ≤ ∫ χ, a χ ∂E.σ :=
          setIntegral_le_integral haint (Eventually.of_forall fun χ => (ha01 χ).1)
  have hQpos : 0 < E.σ.real Q :=
    ENNReal.toReal_pos hQne (measure_ne_top E.σ Q)
  have hcast : ((∫ χ, a χ ∂E.σ : ℝ) : ℂ) = 0 := by
    rw [← h6.symm]
    exact (show ∫ χ, ((a χ : ℝ) : ℂ) ∂E.σ = ((∫ χ, a χ ∂E.σ : ℝ) : ℂ) from
      integral_ofReal).symm
  have : (∫ χ, a χ ∂E.σ : ℝ) = 0 := by exact_mod_cast hcast
  linarith

instance dualHaar_isOpenPosMeasure : (dualHaar μ).IsOpenPosMeasure :=
  isOpenPosMeasure_of_mulLeftInvariant_of_regular

instance dualHaar_isHaarMeasure : (dualHaar μ).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _K hK => hK.measure_lt_top
    toIsMulLeftInvariant := dualHaar_isMulLeftInvariant μ
    toIsOpenPosMeasure := dualHaar_isOpenPosMeasure μ }

end HaarInstances

section TransformReal

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

theorem _root_.IsPositiveType.mstar_eq {f : G → ℂ} (hf : IsPositiveType f) : mstar f = f :=
  funext fun x => by rw [mstar_apply, hf.apply_inv x, Complex.conj_conj]

theorem _root_.IsPositiveType.fourierTransform_im {f : G → ℂ} (hf : IsPositiveType f)
    (χ : PontryaginDual G) : (fourierTransform μ f χ).im = 0 := by
  have h := fourierTransform_mstar μ f χ
  rw [hf.mstar_eq] at h
  exact Complex.conj_eq_iff_im.mp h.symm

variable (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf]
  [σf.InnerRegularCompactLTTop] {f : G → ℂ}

theorem integral_cc_mul_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {a : PontryaginDual G → ℝ} (hac : Continuous a) (has : HasCompactSupport a) :
    ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ) = ∫ χ, a χ ∂σf := by
  have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hac
  have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
    has.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h6 := integral_cc_mul_fourierTransform_dualHaar μ σf hfi hrep haC haCs
  have hint : Integrable (fun χ => ((a χ : ℝ) : ℂ) * fourierTransform μ f χ) (dualHaar μ) :=
    (haC.mul (continuous_fourierTransform μ hfi)).integrable_of_hasCompactSupport
      haCs.mul_right
  calc ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
      = ∫ χ, (((a χ : ℝ) : ℂ) * fourierTransform μ f χ).re ∂(dualHaar μ) := by
        refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
        show a χ * (fourierTransform μ f χ).re = (((a χ : ℝ) : ℂ) * fourierTransform μ f χ).re
        rw [Complex.re_ofReal_mul]
    _ = (∫ χ, ((a χ : ℝ) : ℂ) * fourierTransform μ f χ ∂(dualHaar μ)).re := by
        simp_rw [← RCLike.re_to_complex]
        exact integral_re hint
    _ = (∫ χ, ((a χ : ℝ) : ℂ) ∂σf).re := by rw [h6]
    _ = ∫ χ, a χ ∂σf := by
        rw [show ∫ χ, ((a χ : ℝ) : ℂ) ∂σf = ((∫ χ, a χ ∂σf : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]

theorem _root_.PontryaginDual.fourierTransform_re_nonneg (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) (χ : PontryaginDual G) :
    0 ≤ (fourierTransform μ f χ).re := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  refine hFc.nonneg_of_forall_integral_cc_nonneg (dualHaar μ) (fun a hac has ha0 => ?_) χ
  rw [integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has]
  exact integral_nonneg ha0

theorem _root_.PontryaginDual.fourierTransform_eq_ofReal_re
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) (χ : PontryaginDual G) :
    fourierTransform μ f χ = (((fourierTransform μ f χ).re : ℝ) : ℂ) := by
  have hpt : IsPositiveType f := by
    rw [show f = fun x => ∫ χ, (χ x : ℂ) ∂σf from funext hrep]
    exact isPositiveType_integral_char σf
  exact Complex.ext (Complex.ofReal_re _).symm
    (by rw [Complex.ofReal_im, hpt.fourierTransform_im μ χ])

theorem exists_cutoff_integral_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ a : PontryaginDual G → ℝ, Continuous a ∧ HasCompactSupport a ∧
      (∀ χ, 0 ≤ a χ ∧ a χ ≤ 1) ∧ σf.real Set.univ - ε ≤ ∫ χ, a χ ∂σf := by
  obtain ⟨Q, -, hQcomp, hQlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (μ := σf) (measure_ne_top σf _) (by positivity : ENNReal.ofReal ε ≠ 0)
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQcomp isClosed_empty (Set.disjoint_empty Q)
  have haint : Integrable (⇑a) σf := a.continuous.integrable_of_hasCompactSupport has
  refine ⟨⇑a, a.continuous, has, ha01, ?_⟩
  have h1 : σf.real Q ≤ ∫ χ, a χ ∂σf := by
    calc σf.real Q = ∫ _χ in Q, (1 : ℝ) ∂σf := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ χ in Q, a χ ∂σf := by
          refine (setIntegral_congr_fun hQcomp.measurableSet fun χ hχ => ?_).symm
          exact ha1 hχ
      _ ≤ ∫ χ, a χ ∂σf :=
          setIntegral_le_integral haint (Eventually.of_forall fun χ => (ha01 χ).1)
  have h2 : σf.real Set.univ - ε ≤ σf.real Q := by
    have h3 : σf Set.univ ≤ σf Q + ENNReal.ofReal ε := hQlt.le
    have h4 : σf.real Set.univ ≤ σf.real Q + ε := by
      calc σf.real Set.univ ≤ (σf Q + ENNReal.ofReal ε).toReal :=
            ENNReal.toReal_mono (by finiteness) h3
        _ = σf.real Q + ε := by
            rw [ENNReal.toReal_add (measure_ne_top σf Q) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hε.le]
            rfl
    linarith
  linarith

end TransformReal

section TransformIntegrable

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
variable (σf : Measure (PontryaginDual G)) [IsFiniteMeasure σf]
  [σf.InnerRegularCompactLTTop] {f : G → ℂ}

private theorem setLIntegral_re_fourierTransform_compact_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {Q : Set (PontryaginDual G)}
    (hQ : IsCompact Q) :
    ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ENNReal.ofReal (σf.real Set.univ) := by
  obtain ⟨a, ha1, -, has, ha01⟩ :=
    exists_continuous_one_zero_of_isCompact hQ isClosed_empty (Set.disjoint_empty Q)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
    (a.continuous.mul hFc).integrable_of_hasCompactSupport has.mul_right
  calc ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ∫⁻ χ, ENNReal.ofReal (a χ * (fourierTransform μ f χ).re) ∂(dualHaar μ) := by
        rw [← lintegral_indicator hQ.measurableSet]
        refine lintegral_mono fun χ => ?_
        by_cases hχ : χ ∈ Q
        · rw [Set.indicator_of_mem hχ, show a χ = 1 from ha1 hχ, one_mul]
        · rw [Set.indicator_of_notMem hχ]
          exact zero_le
    _ = ENNReal.ofReal (∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)) :=
        (ofReal_integral_eq_lintegral_ofReal haF_int
          (Eventually.of_forall fun χ => mul_nonneg (ha01 χ).1 (hF0 χ))).symm
    _ ≤ ENNReal.ofReal (σf.real Set.univ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep a.continuous has]
        calc ∫ χ, a χ ∂σf
            ≤ ∫ _χ, (1 : ℝ) ∂σf :=
              integral_mono (a.continuous.integrable_of_hasCompactSupport has)
                (integrable_const 1) fun χ => (ha01 χ).2
          _ = σf.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]

private theorem measure_lt_re_fourierTransform_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {t : ℝ} (ht : 0 < t) :
    (dualHaar μ) {χ | t < (fourierTransform μ f χ).re}
      ≤ ENNReal.ofReal (σf.real Set.univ) / ENNReal.ofReal t := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hopen : IsOpen {χ : PontryaginDual G | t < (fourierTransform μ f χ).re} :=
    isOpen_lt continuous_const hFc
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQsub, hQcomp, hQlt⟩ := hopen.exists_lt_isCompact hcon
  have h1 : ENNReal.ofReal t * (dualHaar μ) Q ≤ ENNReal.ofReal (σf.real Set.univ) := by
    calc ENNReal.ofReal t * (dualHaar μ) Q
        = ∫⁻ _χ in Q, ENNReal.ofReal t ∂(dualHaar μ) := (setLIntegral_const Q _).symm
      _ ≤ ∫⁻ χ in Q, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ) :=
          setLIntegral_mono' hQcomp.measurableSet fun χ hχ =>
            ENNReal.ofReal_le_ofReal (hQsub hχ).le
      _ ≤ ENNReal.ofReal (σf.real Set.univ) :=
          setLIntegral_re_fourierTransform_compact_le μ σf hfi hrep hQcomp
  have h2 : (dualHaar μ) Q ≤ ENNReal.ofReal (σf.real Set.univ) / ENNReal.ofReal t := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    rwa [mul_comm] at h1
  exact absurd h2 (not_le.mpr hQlt)

theorem lintegral_ofReal_re_fourierTransform_dualHaar_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫⁻ χ, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)
      ≤ ENNReal.ofReal (σf.real Set.univ) := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  set C : ℝ := ∫ x, ‖f x‖ ∂μ with hCdef
  have hFC : ∀ χ, (fourierTransform μ f χ).re ≤ C := fun χ =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_fourierTransform_le μ f χ)
  set g : PontryaginDual G → ℝ≥0∞ := fun χ => ENNReal.ofReal ((fourierTransform μ f χ).re)
    with hgdef
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hFc.measurable
  set U : ℕ → Set (PontryaginDual G) :=
    fun n => {χ | ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re} with hUdef
  have hUopen : ∀ n, IsOpen (U n) := fun n => isOpen_lt continuous_const hFc
  have hUmono : Monotone U := by
    intro a b hab χ hχ
    have h1 : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ := by
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hab1 : ((a : ℝ) + 1) ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
        linarith
      exact inv_anti₀ ha1 hab1
    exact lt_of_le_of_lt h1 hχ
  have hUfin : ∀ n, (dualHaar μ) (U n) ≠ ∞ := by
    intro n
    have hbound := measure_lt_re_fourierTransform_le μ σf hfi hrep
      (t := ((n : ℝ) + 1)⁻¹) (by positivity)
    exact ne_top_of_le_ne_top
      (ENNReal.div_lt_top ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)).ne').ne hbound

  have hsup : ∀ χ, g χ = ⨆ n, (U n).indicator g χ := by
    intro χ
    rcases eq_or_lt_of_le (hF0 χ) with h0 | hpos
    · have hg0 : g χ = 0 := by
        rw [hgdef]
        simp [← h0]
      have hnot : ∀ n, χ ∉ U n := fun n hn => by
        rw [hUdef] at hn
        have : ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re := hn
        rw [← h0] at this
        have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      simp [Set.indicator_of_notMem (hnot _), hg0]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hmem : χ ∈ U n := by
        rw [hUdef]
        show ((n : ℝ) + 1)⁻¹ < (fourierTransform μ f χ).re
        rw [← one_div]
        exact hn
      refine le_antisymm ?_ ?_
      · exact le_iSup_of_le n (le_of_eq (Set.indicator_of_mem hmem g).symm)
      · refine iSup_le fun m => ?_
        by_cases hm : χ ∈ U m
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]
          exact zero_le
  have hmeas' : ∀ n, Measurable ((U n).indicator g) := fun n =>
    hgm.indicator (hUopen n).measurableSet
  have hmono' : Monotone fun n => (U n).indicator g := by
    intro a b hab χ
    show (U a).indicator g χ ≤ (U b).indicator g χ
    by_cases hχ : χ ∈ U a
    · rw [Set.indicator_of_mem hχ, Set.indicator_of_mem (hUmono hab hχ)]
    · rw [Set.indicator_of_notMem hχ]
      exact zero_le

  have hUn_le : ∀ n, ∫⁻ χ in U n, g χ ∂(dualHaar μ) ≤ ENNReal.ofReal (σf.real Set.univ) := by
    intro n
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _hlt => ?_
    set ε' : ℝ≥0∞ := (ε : ℝ≥0∞) / (ENNReal.ofReal C + 1) with hε'def
    have hden0 : (ENNReal.ofReal C + 1 : ℝ≥0∞) ≠ 0 := by simp
    have hdent : (ENNReal.ofReal C + 1 : ℝ≥0∞) ≠ ∞ := by
      simp [ENNReal.ofReal_ne_top]
    have hε'0 : ε' ≠ 0 := by
      rw [hε'def]
      simp only [ne_eq, ENNReal.div_eq_zero_iff, not_or]
      exact ⟨by exact_mod_cast hε.ne', hdent⟩
    obtain ⟨Q, hQsub, hQcomp, hQlt⟩ :=
      (hUopen n).measurableSet.exists_isCompact_lt_add (hUfin n) hε'0
    have hdiff : (dualHaar μ) (U n \ Q) < ε' :=
      measure_sdiff_lt_of_lt_add hQcomp.measurableSet.nullMeasurableSet hQsub
        (ne_top_of_le_ne_top (hUfin n) (measure_mono hQsub)) hQlt
    calc ∫⁻ χ in U n, g χ ∂(dualHaar μ)
        = ∫⁻ χ in Q ∪ (U n \ Q), g χ ∂(dualHaar μ) := by
          rw [Set.union_sdiff_cancel hQsub]
      _ = ∫⁻ χ in Q, g χ ∂(dualHaar μ) + ∫⁻ χ in U n \ Q, g χ ∂(dualHaar μ) :=
          lintegral_union ((hUopen n).measurableSet.diff hQcomp.measurableSet)
            Set.disjoint_sdiff_right
      _ ≤ ENNReal.ofReal (σf.real Set.univ) + ENNReal.ofReal C * ε' := by
          refine add_le_add
            (setLIntegral_re_fourierTransform_compact_le μ σf hfi hrep hQcomp) ?_
          calc ∫⁻ χ in U n \ Q, g χ ∂(dualHaar μ)
              ≤ ∫⁻ _χ in U n \ Q, ENNReal.ofReal C ∂(dualHaar μ) :=
                setLIntegral_mono' ((hUopen n).measurableSet.diff hQcomp.measurableSet)
                  fun χ _ => ENNReal.ofReal_le_ofReal (hFC χ)
            _ = ENNReal.ofReal C * (dualHaar μ) (U n \ Q) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal C * ε' := mul_le_mul_right hdiff.le _
      _ ≤ ENNReal.ofReal (σf.real Set.univ) + (ε : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal C * ε'
              ≤ (ENNReal.ofReal C + 1) * ε' := mul_le_mul_left le_self_add _
            _ = (ε : ℝ≥0∞) := by
                rw [hε'def]
                exact ENNReal.mul_div_cancel hden0 hdent
  calc ∫⁻ χ, g χ ∂(dualHaar μ)
      = ∫⁻ χ, ⨆ n, (U n).indicator g χ ∂(dualHaar μ) := lintegral_congr hsup
    _ = ⨆ n, ∫⁻ χ, (U n).indicator g χ ∂(dualHaar μ) := lintegral_iSup hmeas' hmono'
    _ = ⨆ n, ∫⁻ χ in U n, g χ ∂(dualHaar μ) := by
        refine iSup_congr fun n => ?_
        exact lintegral_indicator (hUopen n).measurableSet g
    _ ≤ ENNReal.ofReal (σf.real Set.univ) := iSup_le hUn_le

theorem integrable_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    Integrable (fun χ => (fourierTransform μ f χ).re) (dualHaar μ) := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  refine ⟨hFc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
  exact lt_of_le_of_lt (lintegral_ofReal_re_fourierTransform_dualHaar_le μ σf hfi hrep)
    ENNReal.ofReal_lt_top

theorem integrable_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    Integrable (fourierTransform μ f) (dualHaar μ) := by
  rw [show fourierTransform μ f = fun χ => (((fourierTransform μ f χ).re : ℝ) : ℂ) from
    funext (fourierTransform_eq_ofReal_re μ σf hrep)]
  exact (integrable_re_fourierTransform_dualHaar μ σf hfi hrep).ofReal

theorem integral_re_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) = σf.real Set.univ := by
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hS0 : 0 ≤ σf.real Set.univ := measureReal_nonneg
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  refine le_antisymm ?_ ?_
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0)
      hFc.aestronglyMeasurable]
    calc (∫⁻ χ, ENNReal.ofReal ((fourierTransform μ f χ).re) ∂(dualHaar μ)).toReal
        ≤ (ENNReal.ofReal (σf.real Set.univ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (lintegral_ofReal_re_fourierTransform_dualHaar_le μ σf hfi hrep)
      _ = σf.real Set.univ := ENNReal.toReal_ofReal hS0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
    have hclaimA := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
    have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
      (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
    have hle : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
        ≤ ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) := by
      refine integral_mono haF_int hFint fun χ => ?_
      calc a χ * (fourierTransform μ f χ).re
          ≤ 1 * (fourierTransform μ f χ).re :=
            mul_le_mul_of_nonneg_right (ha01 χ).2 (hF0 χ)
        _ = (fourierTransform μ f χ).re := one_mul _
    linarith [hclaimA ▸ hle, hage]

theorem integral_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) :
    ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) = ((σf.real Set.univ : ℝ) : ℂ) := by
  calc ∫ χ, fourierTransform μ f χ ∂(dualHaar μ)
      = ∫ χ, (((fourierTransform μ f χ).re : ℝ) : ℂ) ∂(dualHaar μ) :=
        integral_congr_ae (Eventually.of_forall fun χ =>
          fourierTransform_eq_ofReal_re μ σf hrep χ)
    _ = ((∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) : ℝ) : ℂ) := integral_ofReal
    _ = ((σf.real Set.univ : ℝ) : ℂ) := by
        rw [integral_re_fourierTransform_dualHaar μ σf hfi hrep]

theorem exists_isCompact_setIntegral_re_fourierTransform_compl_le (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set (PontryaginDual G), IsCompact Q ∧
      ∫ χ in Qᶜ, (fourierTransform μ f χ).re ∂(dualHaar μ) ≤ ε := by
  obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
  refine ⟨tsupport a, has, ?_⟩
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
    (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
  have hQmeas : MeasurableSet (tsupport a) := (isClosed_tsupport a).measurableSet
  have hsplit : (∫ χ in tsupport a, (fourierTransform μ f χ).re ∂(dualHaar μ))
      + ∫ χ in (tsupport a)ᶜ, (fourierTransform μ f χ).re ∂(dualHaar μ)
      = ∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ) :=
    integral_add_compl hQmeas hFint
  have h1 : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
      ≤ ∫ χ in tsupport a, (fourierTransform μ f χ).re ∂(dualHaar μ) := by
    have heq : ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)
        = ∫ χ in tsupport a, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun χ hχ => by rw [image_eq_zero_of_notMem_tsupport hχ, zero_mul])).symm
    rw [heq]
    refine setIntegral_mono_on haF_int.integrableOn hFint.integrableOn hQmeas
      fun χ _ => ?_
    calc a χ * (fourierTransform μ f χ).re
        ≤ 1 * (fourierTransform μ f χ).re :=
          mul_le_mul_of_nonneg_right (ha01 χ).2 (hF0 χ)
      _ = (fourierTransform μ f χ).re := one_mul _
  have h2 := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
  have h3 := integral_re_fourierTransform_dualHaar μ σf hfi hrep
  linarith [h2 ▸ h1, hage, hsplit, h3]

theorem integral_bddContinuous_mul_fourierTransform_dualHaar (hfi : Integrable f μ)
    (hrep : ∀ x : G, f x = ∫ χ, (χ x : ℂ) ∂σf)
    {v : PontryaginDual G → ℂ} (hvc : Continuous v) {Cv : ℝ} (hvb : ∀ χ, ‖v χ‖ ≤ Cv) :
    ∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ) = ∫ χ, v χ ∂σf := by
  have hCv0 : 0 ≤ Cv := (norm_nonneg (v 1)).trans (hvb 1)
  have hFc : Continuous fun χ => (fourierTransform μ f χ).re :=
    Complex.continuous_re.comp (continuous_fourierTransform μ hfi)
  have hF0 : ∀ χ, 0 ≤ (fourierTransform μ f χ).re :=
    fourierTransform_re_nonneg μ σf hfi hrep
  have hFnorm : ∀ χ, ‖fourierTransform μ f χ‖ = (fourierTransform μ f χ).re := fun χ => by
    conv_lhs => rw [fourierTransform_eq_ofReal_re μ σf hrep χ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF0 χ)]
  have hFint := integrable_re_fourierTransform_dualHaar μ σf hfi hrep
  have hI1 : Integrable (fun χ => v χ * fourierTransform μ f χ) (dualHaar μ) :=
    (integrable_fourierTransform_dualHaar μ σf hfi hrep).bdd_mul
      hvc.aestronglyMeasurable (Eventually.of_forall hvb)
  have hI3 : Integrable v σf :=
    (integrable_const Cv).mono' hvc.aestronglyMeasurable (Eventually.of_forall hvb)
  have hS := integral_re_fourierTransform_dualHaar μ σf hfi hrep
  have key : ∀ ε : ℝ, 0 < ε →
      ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖
        ≤ ε * (2 * Cv) := by
    intro ε hε
    obtain ⟨a, hac, has, ha01, hage⟩ := exists_cutoff_integral_ge σf hε
    have hclaimA := integral_cc_mul_re_fourierTransform_dualHaar μ σf hfi hrep hac has
    have haC : Continuous fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hac
    have haCs : HasCompactSupport fun χ : PontryaginDual G => ((a χ : ℝ) : ℂ) :=
      has.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have haF_int : Integrable (fun χ => a χ * (fourierTransform μ f χ).re) (dualHaar μ) :=
      (hac.mul hFc).integrable_of_hasCompactSupport has.mul_right
    have haint : Integrable a σf := hac.integrable_of_hasCompactSupport has

    have hmid := integral_cc_mul_fourierTransform_dualHaar μ σf hfi hrep
      (a := fun χ => ((a χ : ℝ) : ℂ) * v χ) (haC.mul hvc) haCs.mul_right
    have hI2 : Integrable (fun χ => ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ)
        (dualHaar μ) :=
      ((haC.mul hvc).mul (continuous_fourierTransform μ hfi)).integrable_of_hasCompactSupport
        haCs.mul_right.mul_right
    have hI4 : Integrable (fun χ => ((a χ : ℝ) : ℂ) * v χ) σf := by
      refine (integrable_const Cv).mono' ((haC.mul hvc).aestronglyMeasurable)
        (Eventually.of_forall fun χ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha01 χ).1]
      calc a χ * ‖v χ‖ ≤ 1 * Cv :=
            mul_le_mul (ha01 χ).2 (hvb χ) (norm_nonneg _) zero_le_one
        _ = Cv := one_mul _

    have htail1 : ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
        - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ)‖
        ≤ Cv * ε := by
      rw [← integral_sub hI1 hI2]
      have hdom : Integrable
          (fun χ => Cv * ((fourierTransform μ f χ).re
            - a χ * (fourierTransform μ f χ).re)) (dualHaar μ) :=
        (hFint.sub haF_int).const_mul Cv
      calc ‖∫ χ, (v χ * fourierTransform μ f χ
              - ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ) ∂(dualHaar μ)‖
          ≤ ∫ χ, Cv * ((fourierTransform μ f χ).re
              - a χ * (fourierTransform μ f χ).re) ∂(dualHaar μ) := by
            refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun χ => ?_)
            have hfactor : v χ * fourierTransform μ f χ
                - ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ
                = (1 - ((a χ : ℝ) : ℂ)) * (v χ * fourierTransform μ f χ) := by ring
            rw [hfactor, norm_mul, norm_mul, hFnorm χ]
            have h1a : ‖(1 : ℂ) - ((a χ : ℝ) : ℂ)‖ = 1 - a χ := by
              rw [show (1 : ℂ) - ((a χ : ℝ) : ℂ) = ((1 - a χ : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ha01 χ).2])]
            rw [h1a]
            calc (1 - a χ) * (‖v χ‖ * (fourierTransform μ f χ).re)
                ≤ (1 - a χ) * (Cv * (fourierTransform μ f χ).re) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by linarith [(ha01 χ).2])
                  exact mul_le_mul_of_nonneg_right (hvb χ) (hF0 χ)
              _ = Cv * ((fourierTransform μ f χ).re - a χ * (fourierTransform μ f χ).re) := by
                  ring
        _ = Cv * ((∫ χ, (fourierTransform μ f χ).re ∂(dualHaar μ))
              - ∫ χ, a χ * (fourierTransform μ f χ).re ∂(dualHaar μ)) := by
            rw [← integral_sub hFint haF_int, ← integral_const_mul]
        _ ≤ Cv * ε := by
            refine mul_le_mul_of_nonneg_left ?_ hCv0
            rw [hS, hclaimA]
            linarith

    have htail2 : ‖(∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf‖ ≤ Cv * ε := by
      rw [← integral_sub hI4 hI3]
      have hdom : Integrable (fun χ => Cv * (1 - a χ)) σf :=
        ((integrable_const (1 : ℝ)).sub haint).const_mul Cv
      calc ‖∫ χ, (((a χ : ℝ) : ℂ) * v χ - v χ) ∂σf‖
          ≤ ∫ χ, Cv * (1 - a χ) ∂σf := by
            refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun χ => ?_)
            have hfactor : ((a χ : ℝ) : ℂ) * v χ - v χ
                = -((1 - ((a χ : ℝ) : ℂ)) * v χ) := by ring
            rw [hfactor, norm_neg, norm_mul]
            have h1a : ‖(1 : ℂ) - ((a χ : ℝ) : ℂ)‖ = 1 - a χ := by
              rw [show (1 : ℂ) - ((a χ : ℝ) : ℂ) = ((1 - a χ : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ha01 χ).2])]
            rw [h1a, mul_comm]
            exact mul_le_mul_of_nonneg_right (hvb χ) (by linarith [(ha01 χ).2])
        _ = Cv * ((σf.real Set.univ) - ∫ χ, a χ ∂σf) := by
            have h5 : ∫ χ, Cv * (1 - a χ) ∂σf = Cv * ∫ χ, (1 - a χ) ∂σf :=
              integral_const_mul _ _
            have h6 : ∫ χ, (1 - a χ) ∂σf = (σf.real Set.univ) - ∫ χ, a χ ∂σf := by
              rw [integral_sub (integrable_const 1) haint, integral_const, smul_eq_mul,
                mul_one]
            rw [h5, h6]
        _ ≤ Cv * ε := by
            refine mul_le_mul_of_nonneg_left ?_ hCv0
            linarith
    calc ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖
        = ‖((∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
              - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ))
            + ((∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf)‖ := by
          rw [← hmid]
          congr 1
          ring
      _ ≤ ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ))
              - ∫ χ, ((a χ : ℝ) : ℂ) * v χ * fourierTransform μ f χ ∂(dualHaar μ)‖
            + ‖(∫ χ, ((a χ : ℝ) : ℂ) * v χ ∂σf) - ∫ χ, v χ ∂σf‖ := norm_add_le _ _
      _ ≤ Cv * ε + Cv * ε := add_le_add htail1 htail2
      _ = ε * (2 * Cv) := by ring
  have h0 : ‖(∫ χ, v χ * fourierTransform μ f χ ∂(dualHaar μ)) - ∫ χ, v χ ∂σf‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (2 * Cv + 1) := by positivity
    refine (key _ hδ).trans ?_
    have h3 : ε / (2 * Cv + 1) * (2 * Cv) ≤ ε / (2 * Cv + 1) * (2 * Cv + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    rw [div_mul_cancel₀ ε (by positivity : (2 * Cv + 1 : ℝ) ≠ 0)] at h3
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end TransformIntegrable

section Inversion

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

theorem _root_.IsPositiveType.fourier_inversion {f : G → ℂ} (hf : IsPositiveType f)
    (hfc : Continuous f) (hfi : Integrable f μ) (x : G) :
    f x = ∫ χ, (χ x : ℂ) * fourierTransform μ f χ ∂(dualHaar μ) := by
  obtain ⟨σf, hfin, hreg, hrep⟩ := hf.exists_bochner_measure μ hfc
  haveI := hfin
  haveI := hreg
  have h := integral_bddContinuous_mul_fourierTransform_dualHaar μ σf hfi hrep
    (v := fun χ : PontryaginDual G => ((χ x : Circle) : ℂ)) (continuous_char_apply x)
    (Cv := 1) (fun χ => by rw [Circle.norm_coe])
  rw [h]
  exact hrep x

theorem _root_.IsPositiveType.fourier_inversion_one {f : G → ℂ} (hf : IsPositiveType f)
    (hfc : Continuous f) (hfi : Integrable f μ) :
    f 1 = ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) := by
  rw [hf.fourier_inversion μ hfc hfi 1]
  refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
  show ((χ (1 : G) : Circle) : ℂ) * fourierTransform μ f χ = fourierTransform μ f χ
  rw [_root_.map_one, Circle.coe_one, one_mul]

end Inversion

section Exports

variable [mΓ : MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

include μ in

theorem exists_positiveType_cc_eq_one (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ f : G → ℂ, IsPositiveType f ∧ Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ f 1 = 1 := by

  obtain ⟨V, hVopen, hV1, hVsub⟩ := exists_open_nhds_one_mul_subset hU
  set V' : Set G := V ∩ V⁻¹ with hV'def
  have hV'nhds : V' ∈ nhds (1 : G) :=
    Filter.inter_mem (hVopen.mem_nhds hV1)
      (inv_mem_nhds_one G (hVopen.mem_nhds hV1))
  obtain ⟨h, hhc, hhs, hh0, hhsupp, hhint⟩ := exists_normalized_bump μ V' hV'nhds
  set hC : G → ℂ := fun x => ((h x : ℝ) : ℂ) with hhCdef
  have hhCc : Continuous hC := Complex.continuous_ofReal.comp hhc
  have hhCs : HasCompactSupport hC := hhs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hhCsupp : tsupport hC ⊆ V' := by
    refine subset_trans (closure_mono fun x hx => ?_) hhsupp
    simp only [mem_support] at hx ⊢
    exact fun h0 => hx (by rw [hhCdef]; simp [h0])
  set e : G → ℂ := mconv μ hC (mstar hC) with hedef
  have hec : Continuous e := hhCc.mconv μ hhCs hhCc.mstar hhCs.mstar
  have hes : HasCompactSupport e := hhCs.mconv μ hhCs.mstar
  have hpt : IsPositiveType e := isPositiveType_mconv_mstar μ hhCc hhCs

  have hesupp : tsupport e ⊆ U := by
    calc tsupport e ⊆ tsupport hC * tsupport (mstar hC) :=
          tsupport_mconv_subset μ hhCs hhCs.mstar
      _ = tsupport hC * (tsupport hC)⁻¹ := by rw [tsupport_mstar]
      _ ⊆ V' * V'⁻¹ := Set.mul_subset_mul hhCsupp (Set.inv_subset_inv.mpr hhCsupp)
      _ ⊆ V * V := by
          refine Set.mul_subset_mul (Set.inter_subset_left) ?_
          rw [hV'def, Set.inter_inv, inv_inv]
          exact Set.inter_subset_right
      _ ⊆ U := hVsub

  have he1 : e 1 = ((∫ y, ‖hC y‖ ^ 2 ∂μ : ℝ) : ℂ) := mconv_mstar_self_one μ hC
  have hr : 0 < ∫ y, ‖hC y‖ ^ 2 ∂μ := by
    have hsqeq : (fun y => ‖hC y‖ ^ 2) = fun y => h y ^ 2 := funext fun y => by
      show ‖((h y : ℝ) : ℂ)‖ ^ 2 = h y ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsqeq]
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, h x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show h = fun _ => (0 : ℝ) from funext hcon] at hhint
      simp at hhint
    have hsqc : Continuous fun y => h y ^ 2 := by fun_prop
    have hsqs : HasCompactSupport fun y => h y ^ 2 := by
      refine hhs.mono fun y hy => ?_
      simp only [mem_support] at hy ⊢
      exact fun h0 => hy (by rw [h0]; ring)
    exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) hsqc
      (hsqc.integrable_of_hasCompactSupport hsqs) (fun y => sq_nonneg _)
      (pow_ne_zero 2 hx₀)
  set r : ℝ := ∫ y, ‖hC y‖ ^ 2 ∂μ with hrdef
  refine ⟨r⁻¹ • e, hpt.smul_of_nonneg (inv_nonneg.mpr hr.le), hec.const_smul r⁻¹,
    hes.mono (support_const_smul_subset r⁻¹ e), ?_, ?_⟩
  · exact subset_trans (closure_mono (support_const_smul_subset r⁻¹ e)) hesupp
  · show r⁻¹ • e 1 = 1
    rw [he1, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one]

end Exports

end MeasureTheory

end

noncomputable section

/-
Copyright (c) 2026 The pontryagin contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The pontryagin contributors
-/

open Filter Function MeasureTheory Real Set Topology

namespace PontryaginDual

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

section HaarHelpers

variable {G}
variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

include μ in

private theorem eq_one_of_forall_char_eq_one {z : G}
    (hχz : ∀ χ : PontryaginDual G, χ z = 1) : z = 1 := by
  by_contra hz1
  have hU : ({z}ᶜ : Set G) ∈ nhds (1 : G) := compl_singleton_mem_nhds (Ne.symm hz1)
  obtain ⟨f, hpt, hfc, hfs, hfsupp, hf1⟩ := exists_positiveType_cc_eq_one μ {z}ᶜ hU
  have hfi : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs

  have hfz : f z = 1 := by
    calc f z
        = ∫ χ, ((χ z : Circle) : ℂ) * fourierTransform μ f χ ∂(dualHaar μ) :=
          hpt.fourier_inversion μ hfc hfi z
      _ = ∫ χ, fourierTransform μ f χ ∂(dualHaar μ) := by
          refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
          show ((χ z : Circle) : ℂ) * fourierTransform μ f χ = fourierTransform μ f χ
          rw [hχz χ, Circle.coe_one, one_mul]
      _ = f 1 := (hpt.fourier_inversion_one μ hfc hfi).symm
      _ = 1 := hf1
  have hz_mem : z ∈ tsupport f :=
    subset_closure (mem_support.mpr (by rw [hfz]; exact one_ne_zero))
  exact hfsupp hz_mem rfl

end HaarHelpers

theorem eval_injective_aux :
    Injective (eval : G → PontryaginDual (PontryaginDual G)) := by
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  haveI : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  refine (injective_iff_map_eq_one (eval (A := G))).mpr fun z hz => ?_
  refine eq_one_of_forall_char_eq_one (Measure.haarMeasure K₀) fun χ => ?_
  have h := DFunLike.congr_fun hz χ
  simpa using h

end PontryaginDual

end
/-
Apache License, Version 2.0. See the accompanying LICENSE file.
-/
end
/-!
# Brouwer's invariance of dimension (`Hilbert5.hilbert_fifth_problem.R1.H2.R1.H3`)

If a nonempty Hausdorff space modelled on `ℝⁿ` has an open partial homeomorphism to `ℝᵈ` with
nonempty source, then `d = n`.

Source of the proof: W. Kulpa, *Poincaré and domain invariance theorem*, Acta Univ. Carolin.
Math. Phys. 39 (1998), 127-136 (open access: https://dml.cz/handle/10338.dmlcz/702050), in the
form given by T. Tao, *Brouwer's fixed point and invariance of domain theorems, and Hilbert's
fifth problem* (2011), Theorem 1 (Brouwer fixed point), Theorem 2 with Lemma 4 (the stable zero
argument) and Corollary 3 (invariance of dimension):
https://terrytao.wordpress.com/2011/06/13/brouwers-fixed-point-and-invariance-of-domain-theorems-and-hilberts-fifth-problem/

Outline (specialised to the dimension statement, where the image lies in a proper subspace):
1. `brouwer_fixed_point` (Tao, Theorem 1): taken from harfe/fixed-point-theorems-lean4 (MIT),
   as already merged in `proofs/mo-309804.lean`.
2. `OMAH5Dim.exists_left_inverse`: a continuous injection `f` of the closed unit ball has a
   continuous left inverse `g` on its (compact) image.
3. `OMAH5Dim.stable_zero` (Tao, Lemma 4, first half): every continuous map within distance 1 of
   `g` on the image has a zero there (Brouwer applied to `x ↦ x - G (f x)`).
4. `OMAH5Dim.approx_contDiff` (Stone-Weierstrass) and `OMAH5Dim.exists_small_not_mem_image`
   (a C¹ map through a singular linear map has null image): if the image of `f` lies in the
   fixed set of a singular linear map `π`, then `g` has a perturbation `Q ∘ π - c` without
   zeros (Tao, Lemma 4, second half; the null-set step replaces his polynomial perturbation).
5. `OMAH5Dim.no_inj_into_singular`, `OMAH5Dim.no_homeo_lt` (Tao, Corollary 3) and
   `OMAH5Dim.invariance_of_dimension` assemble these.
-/

/-
Brouwer and Kakutani fixed-point theorems, adapted from harfe/fixed-point-theorems-lean4,
commit 0684d5803ab318f7c02b0878928bc0cd0d655d9d.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

section

open Classical

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}

def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q

lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}

section simplex_properties

lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties

lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}

section simplex_child

def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}

lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child

section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}

noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}

lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}

lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}

lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}

lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}

lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}

lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}

lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical

section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}

lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}

lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}

lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}

lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}

lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness

section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake

lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}

section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}

def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }

end induction_step

lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}

theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section

lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}

theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}

lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end

namespace OMAH5Dim

def c1Subalg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Subalgebra ℝ C(K, ℝ) where
  carrier := {h | ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 q ∧ ∀ y : K, h y = q y}
  mul_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun y => p y * q y, hp.mul hq, fun y => by simp [hpa, hqb]⟩
  add_mem' := by
    rintro a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    exact ⟨fun y => p y + q y, hp.add hq, fun y => by simp [hpa, hqb]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨fun _ => r, contDiff_const, fun y => by simp⟩

lemma c1Subalg_sep {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    (c1Subalg K).SeparatesPoints := by
  intro x y hxy
  have hne : (x : EuclideanSpace ℝ (Fin n)) ≠ y := Subtype.coe_ne_coe.mpr hxy
  obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ (Fin n)) i ≠ (y : EuclideanSpace ℝ (Fin n)) i := by
    by_contra h
    exact hne (PiLp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  let f : C(K, ℝ) := ⟨fun z => (z : EuclideanSpace ℝ (Fin n)) i,
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val⟩
  refine ⟨f, ⟨f, ⟨fun z : EuclideanSpace ℝ (Fin n) => z i, ?_, fun z => rfl⟩, rfl⟩, hi⟩
  exact contDiff_piLp_apply 2

lemma approx_contDiff {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContinuousOn g K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 Q ∧ ∀ y ∈ K, ‖Q y - g y‖ ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set δ : ℝ := ε / (n + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have key : ∀ i : Fin n, ∃ q : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 q ∧
      ∀ y ∈ K, |q y - g y i| < δ := by
    intro i
    have hc : Continuous (fun z : K => g z i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hg.domRestrict
    obtain ⟨h, hh⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (c1Subalg K) (c1Subalg_sep K) _ hc δ hδpos
    obtain ⟨q, hq, hqh⟩ := h.2
    refine ⟨q, hq, fun y hy => ?_⟩
    have := hh ⟨y, hy⟩
    rw [Real.norm_eq_abs] at this
    rwa [hqh ⟨y, hy⟩] at this
  choose q hq hqK using key
  refine ⟨fun y => WithLp.toLp 2 (fun i => q i y), ?_, ?_⟩
  · rw [contDiff_piLp 2]
    intro i
    exact hq i
  · intro y hy
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := hqK i y hy
      have : ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ = |q i y - g y i| := by
        simp [Real.norm_eq_abs]
      rw [this]
      have h0 : 0 ≤ |q i y - g y i| := abs_nonneg _
      nlinarith
    have hfin : ∑ _i : Fin n, δ ^ 2 ≤ ε ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have heq : ε = δ * (n + 1) := by
        rw [hδ]; field_simp
      rw [heq]
      nlinarith [sq_nonneg δ, mul_nonneg hn (sq_nonneg δ)]
    calc √(∑ i : Fin n, ‖((fun y => WithLp.toLp 2 (fun i => q i y)) y - g y) i‖ ^ 2)
        ≤ √(ε ^ 2) := Real.sqrt_le_sqrt (hsum.trans hfin)
      _ = ε := Real.sqrt_sq hε.le

lemma exists_small_not_mem_image {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hQ : ContDiff ℝ 1 Q)
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : (π : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ ε ∧ ∀ y, Q (π y) ≠ c := by
  classical
  have hF : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivWithinAt (fun y => Q (π y)) ((fderiv ℝ Q (π y)).comp π) Set.univ y := by
    intro y _
    exact (((hQ.differentiable (by norm_num)) (π y)).hasFDerivAt.comp y
      π.hasFDerivAt).hasFDerivWithinAt
  have hD : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ((fderiv ℝ Q (π y)).comp π).det = 0 := by
    intro y _
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdet,
      mul_zero]
  have h0 : MeasureTheory.volume ((fun y => Q (π y)) '' Set.univ) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      MeasureTheory.volume hF hD
  by_contra hcon
  push Not at hcon
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      (fun y => Q (π y)) '' Set.univ := by
    intro c hc
    obtain ⟨y, hy⟩ := hcon c (mem_closedBall_zero_iff.mp hc)
    exact ⟨y, Set.mem_univ y, hy⟩
  have hpos := Metric.measure_closedBall_pos MeasureTheory.volume
    (0 : EuclideanSpace ℝ (Fin n)) hε
  have := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [h0] at this
  exact (lt_irrefl _ (lt_of_lt_of_le hpos this))

lemma stable_zero {n : ℕ}
    (f Gt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hG : ContinuousOn Gt (f '' Metric.closedBall 0 1))
    (hclose : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Gt (f x) - x‖ ≤ 1) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, Gt (f x) = 0 := by
  have hcont : ContinuousOn (fun x => x - Gt (f x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    continuousOn_id.sub (hG.comp hf (Set.mapsTo_image f _))
  have hmaps : Set.MapsTo (fun x => x - Gt (f x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
    exact hclose x hx
  let h : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨hmaps.restrict _ _ _, hcont.mapsToRestrict hmaps⟩
  obtain ⟨⟨x, hx⟩, hfix⟩ := brouwer_fixed_point _ (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ h
  refine ⟨x, hx, ?_⟩
  have := congrArg Subtype.val hfix
  simpa [h, Set.MapsTo.restrict, Subtype.map] using this

lemma exists_left_inverse {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hinj : Set.InjOn f (Metric.closedBall 0 1)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (f '' Metric.closedBall 0 1) ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (f x) = x := by
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hB
  refine ⟨Function.invFunOn f B, ?_, fun x hx => hinj.leftInvOn_invFunOn hx⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ B), ?_, ?_⟩
  · exact ((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
      (hf.mono Set.inter_subset_right) |>.isClosed
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hx] at hy
      exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
      refine ⟨?_, ⟨x, hx, rfl⟩⟩
      rw [hinj.leftInvOn_invFunOn hx]
      exact hxt

lemma no_inj_into_singular {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hinj : Set.InjOn f (Metric.closedBall 0 1))
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : (π : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = 0)
    (hπ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, π (f x) = f x) : False := by
  obtain ⟨g, hgc, hg⟩ := exists_left_inverse f hf hinj
  have hK : IsCompact (f '' Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hf
  obtain ⟨Q, hQ, hQg⟩ := approx_contDiff _ hK g hgc (1 / 2) (by norm_num)
  obtain ⟨c, hc, hcne⟩ := exists_small_not_mem_image Q hQ π hdet (1 / 2) (by norm_num)
  obtain ⟨x, hx, hzero⟩ := stable_zero f (fun y => Q y - c) hf
    ((hQ.continuous.sub continuous_const).continuousOn) (by
      intro x hx
      have h1 := hQg (f x) ⟨x, hx, rfl⟩
      rw [hg x hx] at h1
      have h2 : Q (f x) - c - x = (Q (f x) - x) - c := by abel
      show ‖Q (f x) - c - x‖ ≤ 1
      rw [h2]
      calc ‖(Q (f x) - x) - c‖ ≤ ‖Q (f x) - x‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 hc
        _ = 1 := by norm_num)
  refine hcne (f x) ?_
  rw [hπ x hx]
  exact sub_eq_zero.mp hzero

def padL (m k : ℕ) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun y := WithLp.toLp 2 (fun i => if h : (i : ℕ) < m then y ⟨i, h⟩ else 0)
  map_add' a b := by
    ext i
    by_cases h : (i : ℕ) < m <;> simp [h]
  map_smul' c a := by
    ext i
    by_cases h : (i : ℕ) < m <;> simp [h]

def truncL {m k : ℕ} (hmk : m ≤ k) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun j => x (Fin.castLE hmk j))
  map_add' a b := by
    ext j
    simp
  map_smul' c a := by
    ext j
    simp

lemma trunc_pad {m k : ℕ} (hmk : m ≤ k) (y : EuclideanSpace ℝ (Fin m)) :
    truncL hmk (padL m k y) = y := by
  ext j
  simp [truncL, padL]

end OMAH5Dim

/-! ## Characters and one-parameter subgroups -/

noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

section Character
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

def wave (b : PontryaginDual G →* Circle) (χ : PontryaginDual G) : C(Bool × G, ℂ) where
  toFun p := ((if p.1 then b χ else 1 : Circle) : ℂ) * (χ p.2 : ℂ)
  continuous_toFun := by
    have h : Continuous (fun i : Bool => ((if i then b χ else 1 : Circle) : ℂ)) :=
      continuous_of_discreteTopology
    exact (h.comp continuous_fst).mul ((continuous_subtype_val.comp χ.continuous).comp continuous_snd)

lemma wave_mul (b : PontryaginDual G →* Circle) (χ ψ : PontryaginDual G) :
    wave b (χ * ψ) = wave b χ * wave b ψ := by
  ext1 p
  rcases p with ⟨i,x⟩
  have he : (χ * ψ) x = χ x * ψ x := rfl
  cases i <;> simp [wave, he, Circle.coe_mul] <;> ring

def waves (b : PontryaginDual G →* Circle) : StarSubalgebra ℂ C(Bool × G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (wave b))
  star_mem' := by
    change Algebra.adjoin ℂ (range (wave b)) ≤ star (Algebra.adjoin ℂ (range (wave b)))
    refine Algebra.adjoin_le ?_
    rintro - ⟨χ,rfl⟩
    refine Algebra.subset_adjoin ⟨χ⁻¹, ?_⟩
    ext1 ⟨i,x⟩
    have he : (χ⁻¹) x = (χ x)⁻¹ := rfl
    have hc (z : Circle) : (↑z : ℂ)⁻¹ = (starRingEnd ℂ) (↑z) := by
      simpa only [Circle.coe_inv] using Circle.coe_inv_eq_conj z
    cases i <;> simp [wave, he, hc]

lemma waves_span (b : PontryaginDual G →* Circle) :
    (waves b).toSubalgebra.toSubmodule = Submodule.span ℂ (range (wave b)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨1, ?_⟩ ?_ hx
  · ext1 ⟨i,x⟩
    cases i <;> simp [wave]
  · rintro - - - - ⟨χ,rfl⟩ ⟨ψ,rfl⟩
    exact ⟨χ * ψ, wave_mul b χ ψ⟩

lemma waves_sep (b : PontryaginDual G →* Circle)
    (hn : ¬ ∃ x : G, ∀ χ : PontryaginDual G, χ x = b χ) :
    (waves b).SeparatesPoints := by
  intro p q hpq
  suffices ∃ χ, wave b χ p ≠ wave b χ q by
    obtain ⟨χ,hχ⟩ := this
    exact ⟨_, ⟨wave b χ, Algebra.subset_adjoin ⟨χ,rfl⟩, rfl⟩, hχ⟩
  by_contra! he
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  have hh : ∀ χ : PontryaginDual G,
      (if i then b χ else 1) * χ x = (if j then b χ else 1) * χ y := by
    intro χ
    apply Subtype.ext
    simpa only [wave, ContinuousMap.coe_mk, Circle.coe_mul] using he χ
  cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, mul_right_inj] at hh
  · exact hpq (congrArg (Prod.mk false) (PontryaginDual.eval_injective_aux G (PontryaginDual.ext hh)))
  · exact hn ⟨x/y, fun χ => by rw [map_div, div_eq_iff_eq_mul]; exact hh χ⟩
  · exact hn ⟨y/x, fun χ => by rw [map_div, div_eq_iff_eq_mul]; exact (hh χ).symm⟩
  · exact hpq (congrArg (Prod.mk true) (PontryaginDual.eval_injective_aux G (PontryaginDual.ext hh)))


variable [MeasurableSpace G] [BorelSpace G]

def avg (μ : Measure G) [IsFiniteMeasure μ] (i : Bool) : C(Bool × G, ℂ) →L[ℂ] ℂ :=
  let L : C(Bool × G, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f (i,x) ∂μ
      map_add' := by
        intro f g
        exact integral_add
          ((f.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := by intro c f; exact integral_const_mul c (fun x => f (i,x)) }
  L.mkContinuous (μ.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm (i,x))

lemma avg_wave (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (b : PontryaginDual G →* Circle) (χ : PontryaginDual G) :
    avg μ true (wave b χ) = avg μ false (wave b χ) := by
  change (∫ x, (b χ : ℂ) * (χ x : ℂ) ∂μ) = ∫ x, (↑(1 : Circle) : ℂ) * (χ x : ℂ) ∂μ
  rw [integral_const_mul, integral_const_mul, Circle.coe_one, one_mul]
  by_cases h : χ = 1
  · rw [h, map_one, Circle.coe_one, one_mul]
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 1 := not_forall.mp (fun h' => h (PontryaginDual.ext h'))
  have hi := integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) a
  simp only [map_mul, Circle.coe_mul, integral_const_mul] at hi
  have hn : (χ a : ℂ) ≠ 1 := fun eq => ha (Subtype.ext eq)
  have hz := (mul_eq_zero.mp (show ((χ a : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0 by
    rw [sub_mul, one_mul, hi, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  rw [hz, mul_zero]

omit [MeasurableSpace G] [BorelSpace G] in
lemma realize (b : PontryaginDual G →* Circle) : ∃ x : G, ∀ χ : PontryaginDual G, χ x = b χ := by
  classical
  by_contra hn
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hh : closure (waves b : Set C(Bool × G, ℂ)) ⊆ {f | avg μ true f = avg μ false f} := by
    apply closure_minimal _ (isClosed_eq (avg μ true).continuous (avg μ false).continuous)
    intro f hf
    change f ∈ (waves b).toSubalgebra.toSubmodule at hf
    rw [waves_span] at hf
    change avg μ true f = avg μ false f
    induction hf using Submodule.span_induction with
    | mem z hz => obtain ⟨χ,rfl⟩ := hz; exact avg_wave μ b χ
    | zero => simp
    | add f g _ _ hf hg => rw [map_add, map_add, hf, hg]
    | smul a f _ hf => rw [map_smul, map_smul, hf]
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (waves_sep b hn)] at hh
  let f : C(Bool × G, ℂ) :=
    ⟨fun p => if p.1 then 1 else 0,
     (continuous_of_discreteTopology (f := fun i : Bool => if i then (1 : ℂ) else 0)).comp continuous_fst⟩
  have h := hh (show f ∈ (⊤ : StarSubalgebra ℂ C(Bool × G, ℂ)) from trivial)
  change (∫ _ : G, (1 : ℂ) ∂μ) = ∫ _ : G, (0 : ℂ) ∂μ at h
  simp [μ] at h
  exact (measureReal_univ_pos (μ := Measure.haar (G := G))).ne' h

end Character

section Arc
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]

lemma infinite_char (χ : PontryaginDual G) (h : χ ≠ 1) : ¬ IsOfFinOrder χ := by
  rintro hf
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  let f : G → ℂ := fun x => χ x
  have hc : Continuous f := continuous_subtype_val.comp χ.continuous
  have hfin : (range f).Finite := by
    refine (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))).subset ?_
    rintro _ ⟨x,rfl⟩
    have hp : χ x ^ n = 1 := by
      change (PontryaginDual.eval x) χ ^ n = 1
      rw [← map_pow, he, map_one]
    simp [Polynomial.IsRoot.def, f, ← Circle.coe_pow, hp]
  letI : Finite (range f) := hfin.to_subtype
  letI : PreconnectedSpace (range f) := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range hc)
  letI : DiscreteTopology (range f) := inferInstance
  have hs : Subsingleton (range f) := ⟨fun a b => isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b)⟩
  apply h
  apply PontryaginDual.ext
  intro x
  have hx : f x = f 1 := congrArg (fun z : range f => z.val) (hs.elim (rangeFactorization f x) (rangeFactorization f 1))
  exact Subtype.ext (hx.trans (by simp [f]))

lemma arc [Nontrivial G] : ∃ X : ℝ → G, Continuous X ∧ (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 := by
  classical
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨χ,hχ⟩ : ∃ χ : PontryaginDual G, χ ≠ 1 := by
    by_contra! hs
    apply hg
    apply PontryaginDual.eval_injective_aux G
    exact PontryaginDual.ext (fun ψ => by rw [hs ψ, map_one, map_one])
  let i : ℤ →+ Additive (PontryaginDual G) := zmultiplesHom _ (Additive.ofMul χ)
  have hi : Injective i := by
    intro a b hab
    apply (injective_zpow_iff_not_isOfFinOrder.mpr (infinite_char χ hχ))
    exact congrArg Additive.toMul hab
  obtain ⟨l,hl⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom i hi
    (zmultiplesHom ℝ Real.pi)
  have hv : l (Additive.ofMul χ) = Real.pi := by
    have := DFunLike.congr_fun hl 1
    simpa [i] using this
  let b (s : ℝ) : PontryaginDual G →* Circle :=
    { toFun := fun ψ => Circle.exp (s * l (Additive.ofMul ψ))
      map_one' := by simp
      map_mul' := by intro ψ φ; simp [mul_add, Circle.exp_add] }
  choose X hX using fun s => realize (b s)
  have hw : ∀ s (ψ : PontryaginDual G), ψ (X s) = Circle.exp (s * l (Additive.ofMul ψ)) := hX
  refine ⟨X, ?_, ?_, ?_⟩
  · let e : G → PontryaginDual G → Circle := fun x ψ => ψ x
    have he : Continuous e := continuous_pi fun ψ => ψ.continuous
    have hi' : Injective e := fun _ _ h => PontryaginDual.eval_injective_aux G (PontryaginDual.ext (congrFun h))
    apply (he.isClosedEmbedding hi').isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro ψ
    change Continuous fun s => ψ (X s)
    simp_rw [hw]
    exact Circle.exp.continuous.comp (continuous_id.mul continuous_const)
  · intro s t
    apply PontryaginDual.eval_injective_aux G
    apply PontryaginDual.ext
    intro ψ
    rw [PontryaginDual.eval_apply, PontryaginDual.eval_apply, map_mul, hw, hw, hw, add_mul, Circle.exp_add]
  · intro h
    have he := hw 1 χ
    rw [h, map_one, hv, one_mul] at he
    exact Circle.exp_pi_ne_one he.symm

end Arc
end H2Proof
end

/-! ## Smoothing and finite trapping -/

noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

def heightF (S B : Set G) (n : ℕ) (x : G) : ℝ :=
  ∑ k ∈ Finset.range n, (S ^ k * B).indicator (fun _ => (1 : ℝ)) x

lemma height_bounds (S B : Set G) (n : ℕ) (x : G) :
    0 ≤ heightF S B n x ∧ heightF S B n x ≤ n := by
  unfold heightF
  constructor
  · exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) x
  · apply le_trans (b := ∑ _k ∈ Finset.range n, (1 : ℝ))
    · exact Finset.sum_le_sum fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _
    · simp

lemma height_step {S : Set G} (B : Set G) (n : ℕ) (x : G) {s : G} (hs : s ∈ S) :
    heightF S B n x ≤ 1 + heightF S B n (s*x) := by
  let a (k : ℕ) := (S ^ k * B).indicator (fun _ => (1 : ℝ)) (s*x)
  have h : heightF S B n x ≤ ∑ k ∈ Finset.range n, a (k+1) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hx : x ∈ S ^ k * B
    · have hm : s*x ∈ S ^ (k+1) * B := by
        rw [pow_succ', mul_assoc]
        exact Set.mul_mem_mul hs hx
      simp [a, hx, hm]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : a n ≤ 1 := by simp [a, indicator]; split <;> norm_num
  have h0 : 0 ≤ a 0 := indicator_nonneg (fun _ _ => zero_le_one) _
  change _ ≤ 1 + ∑ k ∈ Finset.range n, a k
  linarith [Finset.sum_range_succ' a n, Finset.sum_range_succ a n]

lemma height_vanish {S V B : Set G} {n : ℕ} (h1 : 1 ∈ S) (hn : S ^ n ⊆ V)
    {x : G} (hx : x ∉ V * B) : heightF S B n x = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact indicator_of_notMem (fun h => hx (Set.mul_subset_mul
    ((pow_subset_pow_right h1 (Finset.mem_range.mp hk).le).trans hn) (Subset.refl B) h)) _

lemma height_diff {S V B : Set G} {n : ℕ} (h1 : 1 ∈ S) (hn : S ^ n ⊆ V)
    {s : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S) (x : G) :
    |heightF S B n (s*x) - heightF S B n x| ≤ 1 ∧
    (x ∉ V * B → heightF S B n (s*x) - heightF S B n x = 0) := by
  constructor
  · have h := height_step B n (s*x) hi
    rw [inv_mul_cancel_left] at h
    exact abs_le.mpr ⟨by linarith [height_step B n x hs], by linarith⟩
  · intro hx
    rw [height_vanish h1 hn hx, sub_zero]
    apply Finset.sum_eq_zero
    intro k hk
    refine indicator_of_notMem (fun h => hx ?_) _
    have hm : s⁻¹ * (s*x) ∈ S ^ (k+1) * B := by
      rw [pow_succ', mul_assoc]
      exact Set.mul_mem_mul hi h
    rw [inv_mul_cancel_left] at hm
    exact Set.mul_subset_mul ((pow_subset_pow_right h1 (Finset.mem_range.mp hk)).trans hn)
      (Subset.refl B) hm

lemma tube_one {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : G → X → Prop} (ho : IsOpen {p : G × X | P p.1 p.2}) (h : ∀ x ∈ K, P 1 x) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x ∈ K, P g x := by
  obtain ⟨u,v,hu,_,hu1,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) hK ho (by
      rintro ⟨g,x⟩ ⟨hg,hx⟩
      change g = 1 at hg
      subst g
      exact h x hx)
  filter_upwards [hu.mem_nhds (hu1 (mem_singleton 1))] with g hg
  exact fun x hx => hsub (mk_mem_prod hg (hv hx))

lemma stable_step (F : G → ℝ) (hF : ∀ x, 0 ≤ F x) {s g : G} {δ : ℝ}
    (h : ∀ i : ℕ, F (s^(i+1)*g) - F (s^i*g) ≤ F (s*g) - F g + δ) :
    F g - δ ≤ F (s*g) := by
  by_contra! hf
  let r := F g - δ - F (s*g)
  obtain ⟨n,hn⟩ := exists_nat_gt (F g / r)
  have hb : ∀ i : ℕ, F (s^i*g) ≤ F g - i*r := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => push_cast; unfold r at *; linarith [h i]
  have hl := (div_lt_iff₀ (show 0 < r by unfold r; linarith)).mp hn
  linarith [hF (s^n*g), hb n]

section Smoothing
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {S V B : Set G} {n : ℕ} {f : G → ℝ}

def smooth (μ : Measure G) (S B : Set G) (n : ℕ) (f : G → ℝ) (g : G) :=
  ∫ x, heightF S B n x * f (g⁻¹*x) ∂μ

lemma height_int (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (s g : G) : Integrable (fun x => heightF S B n (s*x) * f (g⁻¹*x)) μ := by
  have hh : Measurable (heightF S B n) := by
    unfold heightF
    exact Finset.measurable_fun_sum _ (fun k _ =>
      measurable_const.indicator (hB.mul_left.measurableSet))
  have hg : Integrable (fun x => f (g⁻¹*x)) μ :=
    (hf.comp (Homeomorph.mulLeft g⁻¹).continuous).integrable_of_hasCompactSupport
      (hc.comp_homeomorph _)
  apply hg.bdd_mul (c := (n : ℝ)) (hh.comp (Homeomorph.mulLeft s).continuous.measurable).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖heightF S B n (s*x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (height_bounds _ _ _ _).1]
    exact (height_bounds _ _ _ _).2

lemma smooth_sub (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (s g : G) :
    smooth μ S B n f (s*g) - smooth μ S B n f g =
    ∫ x, (heightF S B n (s*x) - heightF S B n x) * f (g⁻¹*x) ∂μ := by
  unfold smooth
  rw [← integral_mul_left_eq_self (μ := μ) (fun x => heightF S B n x * f ((s*g)⁻¹*x)) s]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, sub_mul]
  exact (integral_sub (height_int hB hf hc s g) (by
    simpa using height_int (μ := μ) (S := S) (n := n) hB hf hc 1 g)).symm

lemma smooth_step (hB : IsOpen B) (hf : Continuous f) (hc : HasCompactSupport f)
    (hf0 : 0 ≤ f) (h1 : 1 ∈ S) (hn : S^n ⊆ V) (K : Set G)
    (hK : IsCompact K) (hsub : V * B ⊆ K) {s g : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S)
    {ε : ℝ} (he : ∀ i : ℕ, ∀ x ∈ K, |f ((s^i*g)⁻¹*x) - f (g⁻¹*x)| ≤ ε) :
    smooth μ S B n f g - ε * μ.real K ≤ smooth μ S B n f (s*g) := by
  apply stable_step
  · intro y
    exact integral_nonneg fun x => mul_nonneg (height_bounds _ _ _ _).1 (hf0 _)
  intro i
  rw [pow_succ', mul_assoc, smooth_sub hB hf hc, smooth_sub hB hf hc]
  let d (x : G) := heightF S B n (s*x) - heightF S B n x
  have hd (a : G) : Integrable (fun x => d x * f (a⁻¹*x)) μ := by
    simp only [d, sub_mul]
    exact (height_int hB hf hc s a).sub (by
      simpa using height_int (μ := μ) (S := S) (n := n) hB hf hc 1 a)
  apply sub_le_iff_le_add'.mp
  rw [← integral_sub (hd (s^i*g)) (hd g)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (by
    intro x hx
    have hz : d x = 0 := (height_diff h1 hn hs hi x).2 (fun h => hx (hsub h))
    simp only [hz, zero_mul, sub_self])]
  refine le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_)
  intro x hx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (height_diff h1 hn hs hi x).1).trans (he i x hx)
end Smoothing

variable [LocallyCompactSpace G]
lemma doubling {V O : Set G} (hV : IsCompact V) (hO : IsOpen O) (hVO : V ⊆ O) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (S : Set G), 1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ s ∈ S, ∀ i : ℕ, s^i ∈ W) → ∀ n : ℕ, S^n ⊆ V → S^(n+n) ⊆ O := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have ht : ∀ᶠ z in 𝓝 (1 : G), ∀ x ∈ V, x*z ∈ O :=
    tube_one hV (P := fun z x => x*z ∈ O) (hO.preimage (continuous_snd.mul continuous_fst))
      (by simpa using (show ∀ x ∈ V, x ∈ O from fun x hx => hVO hx))
  have hm : ∀ᶠ p : G × G in 𝓝 (1,1), ∀ x ∈ V, x*(p.1*p.2⁻¹) ∈ O := by
    have hh : Tendsto (fun p : G × G => p.1 * p.2⁻¹) (𝓝 (1,1)) (𝓝 1) := by
      have h : Continuous (fun p : G × G => p.1 * p.2⁻¹) := by fun_prop
      simpa only [inv_one, mul_one] using h.continuousAt (x := (1,1)) |>.tendsto
    exact hh.eventually ht
  rw [nhds_prod_eq] at hm
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hm
  obtain ⟨B,hB,hB1,hBV,hBc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hu hv)))
  have hBo : ∀ x ∈ V, ∀ a ∈ B, ∀ b ∈ B, x * (a*b⁻¹) ∈ O := by
    have hsub : B ⊆ u ∩ v := subset_closure.trans (hBV.trans interior_subset)
    exact fun x hx a ha b hb => huv (mk_mem_prod (hsub ha).1 (hsub hb).2) x hx
  obtain ⟨f,hf1,hfz,hfc,hfr⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hB.isClosed_compl (disjoint_compl_right.mono_left hB1)
  have hf0 : 0 ≤ (f : G → ℝ) := fun x => (hfr x).1
  let c := ∫ x, f x ∂μ
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero f.continuous
    (f.continuous.integrable_of_hasCompactSupport hfc) hf0
    (x := 1) (by rw [hf1 (mem_singleton 1)]; exact one_ne_zero)
  let K := V * closure B
  have hK : IsCompact K := hV.mul hBc
  let ε := c / (4 * (μ.real K + 1))
  have hp : 0 < ε := by unfold ε; positivity
  have he : 2 * (ε * μ.real K) < c := by
    have eq : ε * (4 * (μ.real K + 1)) = c := div_mul_cancel₀ _ (by positivity)
    linarith
  let P (s : G) (p : G × G) := |f ((s*p.1)⁻¹*p.2) - f (p.1⁻¹*p.2)| < ε
  have hP : ∀ᶠ s in 𝓝 (1 : G), ∀ p ∈ (V*V) ×ˢ K, P s p :=
    tube_one ((hV.mul hV).prod hK) (P := P)
      (isOpen_lt (by fun_prop) continuous_const) (by intro x _; simpa [P] using hp)
  refine ⟨_,hP,?_⟩
  intro S h1 hi hw n hn
  by_cases hz : n = 0
  · simpa [hz] using hn.trans hVO
  let F := smooth μ S B n f
  have hF : F 1 = n*c := by
    unfold F smooth c
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inv_one, one_mul]
    by_cases hx : x ∈ B
    · have hh (k : ℕ) : x ∈ S^k * B := by
        simpa using Set.mul_mem_mul (Set.one_mem_pow h1 (n := k)) hx
      simp [heightF, hh]
    · have : f x = 0 := hfz hx
      rw [this, mul_zero, mul_zero]
  have hstep : ∀ g ∈ V*V, ∀ s ∈ S, F g - ε * μ.real K ≤ F (s*g) := by
    intro g hg s hs
    apply smooth_step hB f.continuous hfc hf0 h1 hn K hK
      (Set.mul_subset_mul (Subset.refl _) subset_closure) hs (hi s hs)
    exact fun i x hx => (hw s hs i (g,x) (mk_mem_prod hg hx)).le
  have hl : ∀ k : ℕ, k ≤ n+n → ∀ g ∈ S^k, n*c - k*(ε * μ.real K) ≤ F g := by
    intro k
    induction k with
    | zero => intro _ g hg; simp at hg; simp [hg,hF]
    | succ k ih =>
      intro hk g hg
      rw [pow_succ'] at hg
      obtain ⟨s,hs,y,hy,rfl⟩ := hg
      have hy' := pow_subset_pow_right h1 (show k ≤ n+n by omega) hy
      rw [pow_add] at hy'
      have hh := hstep y (Set.mul_subset_mul hn hn hy') s hs
      push_cast
      linarith [ih (by omega) y hy]
  intro g hg
  have hpos : 0 < F g := by
    have hh := hl (n+n) le_rfl g hg
    push_cast at hh
    nlinarith [mul_lt_mul_of_pos_left he (show (0 : ℝ) < n by positivity)]
  by_contra hgo
  have hzero : F g = 0 := by
    unfold F smooth
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ V * B
    · obtain ⟨y,hy,a,ha,rfl⟩ := hx
      have hnb : g⁻¹ * (y*a) ∉ B := by
        intro hb
        apply hgo
        convert hBo y hy a ha _ hb using 1
        group
      have h : f (g⁻¹ * (y*a)) = 0 := hfz hnb
      simp [h]
    · simp [height_vanish h1 hn hx]
  exact hpos.ne' hzero

end H2Proof
end

/-! ## An escape function on a compact group -/

noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open InnerProductSpace
open scoped RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma spectrum_piece [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (R : G → E →ₗᵢ[ℝ] E) (ho : ∀ x, R 1 x = x)
    (hm : ∀ g h x, R (g*h) x = R g (R h x)) (hc : ∀ x, Continuous fun g => R g x)
    (a : G) (u : E) (hn : R a u ≠ u) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ (∀ g, ∀ x ∈ W, R g x ∈ W) ∧
      ∃ g, ∃ x ∈ W, R g x ≠ x := by
  let w := R a u - u
  let v (g : G) := R g w
  have hv : Continuous v := hc w
  let A := fun g => rankOne ℝ (v g) (v g)
  have hA : Continuous A := ((rankOne ℝ (E := E) (F := E)).continuous.comp hv).clm_apply hv
  have hi : Integrable A μ := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let T := ∫ g, A g ∂μ
  have ht : IsCompactOperator T := by
    let M := compactOperator (RingHom.id ℝ) E E
    have hclosed : IsClosed (M : Set (E →L[ℝ] E)) := isClosed_setOfPred_isCompactOperator
    change T ∈ M
    refine M.convex.integral_mem hclosed (Eventually.of_forall fun g => ?_) hi
    have h : IsCompactOperator (id : ℝ → ℝ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
    exact (h.comp_clm (innerSL ℝ (v g))).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (v g))
  have htapp (x : E) : T x = ∫ g, ⟪v g, x⟫ • v g ∂μ := by
    rw [ContinuousLinearMap.integral_apply hi]
    simp [A, rankOne_apply]
  have hint (x : E) : Integrable (fun g => ⟪v g, x⟫ • v g) μ :=
    ((hv.inner continuous_const).smul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (x y : E) : ⟪y, T x⟫ = ∫ g, ⟪v g, x⟫ * ⟪y, v g⟫ ∂μ := by
    rw [htapp, ← integral_inner (hint x)]
    simp only [real_inner_smul_right]
  have hs : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x,T y⟫
    rw [real_inner_comm, hp, hp]
    simp_rw [real_inner_comm (v _) x, real_inner_comm y (v _), mul_comm]
  have htne : T ≠ 0 := by
    intro h
    have hpos : 0 < ⟪w, T w⟫ := by
      rw [hp]
      simp_rw [real_inner_comm w (v _)]
      apply integral_pos_of_integrable_nonneg_nonzero (x := 1)
      · fun_prop
      · exact (show Continuous fun g => ⟪w, v g⟫ * ⟪w, v g⟫ by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact fun g => mul_self_nonneg _
      · simp [v,ho,show w ≠ 0 from sub_ne_zero.mpr hn]
    simp [h] at hpos
  obtain ⟨r,hr,hr0⟩ : ∃ r, Module.End.HasEigenvalue T.toLinearMap r ∧ r ≠ 0 := by
    by_contra! h
    exact htne ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ht hs).mp h)
  refine ⟨Module.End.eigenspace T.toLinearMap r,
    ContinuousLinearMap.finite_dimensional_eigenspace ht r hr0, ?_, ?_⟩
  · intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change T (R g x) = _
    change T x = _ at hx
    have he : R g (T x) = r • R g x := by rw [hx, map_smul]
    rw [← he, htapp, htapp]
    change _ = (R g).toContinuousLinearMap _
    rw [← (R g).toContinuousLinearMap.integral_comp_comm (hint x)]
    rw [← integral_mul_left_eq_self (μ := μ) (fun h => ⟪v h, R g x⟫ • v h) g]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    have hv' : v (g*h) = R g (v h) := hm g h w
    dsimp only
    rw [hv', LinearIsometry.inner_map_map, map_smul]
    rfl
  · obtain ⟨x,hx⟩ := hr.exists_hasEigenvector
    by_contra! hf
    have hfix : ∀ g, R g x = x := fun g => hf g x hx.1
    have hzero (g : G) : ⟪v g, x⟫ = 0 := by
      change ⟪R g w, x⟫ = 0
      conv_lhs => rhs; rw [← hfix g]
      rw [LinearIsometry.inner_map_map, show w = R a u - u from rfl, inner_sub_left]
      have h' := (R a).inner_map_map u x
      rw [hfix] at h'
      rw [h',sub_self]
    have htx : T x = 0 := by simp [htapp, hzero]
    have he : T x = r • x := hx.apply_eq_smul
    exact hx.2 ((smul_eq_zero.mp (he.symm.trans htx)).resolve_left hr0)

lemma escape_norm {A : Type} [NormedRing A] [NormedSpace ℝ A] (x : A) (hx : ‖x-1‖ ≤ 1/2) (hn : 0 < ‖x-1‖) :
    ‖x-1‖ < ‖x*x-1‖ := by
  have h := norm_sub_le (x*x-1) ((x-1)*(x-1))
  rw [show x*x-1-(x-1)*(x-1) = (2:ℕ) • (x-1) by noncomm_ring, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  push_cast at h
  nlinarith [norm_mul_le (x-1) (x-1)]

lemma detector_aux {A : Type} [NormedRing A] [NormedSpace ℝ A] (L : G → A)
    (hc : Continuous L) (h1 : L 1 = 1) (hm : ∀ b, L (b*b) = L b * L b) (g : G) (hg : L g ≠ 1) :
    ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ (∃ a, 0 < f a) ∧
    ∀ x, f x ≤ 1/2 → 0 < f x → f x < f (x*x) := by
  refine ⟨fun b => ‖L b - 1‖, (hc.sub continuous_const).norm, by simp [h1],
    ⟨g,norm_pos_iff.mpr (sub_ne_zero.mpr hg)⟩, ?_⟩
  intro b hb hp
  dsimp only
  rw [hm]
  exact escape_norm _ hb hp

lemma detector [Nontrivial G] : ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ (∃ a, 0 < f a) ∧
    ∀ x, f x ≤ 1/2 → 0 < f x → f x < f (x*x) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let R (g : G) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_left μ g⁻¹)
  have ho (x : Lp ℝ 2 μ) : R 1 x = x := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (1 : G)⁻¹) x = x
    simp only [inv_one,one_mul]; exact Lp.compMeasurePreserving_id_apply x
  have hm (g h : G) (x : Lp ℝ 2 μ) : R (g*h) x = R g (R h x) := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (g*h)⁻¹) x =
      Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹)
        (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ h⁻¹) x)
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [mul_inv_rev, Function.comp_def, mul_assoc]
  have hc (x : Lp ℝ 2 μ) : Continuous fun g => R g x := by
    let l (g : G) : C(G,G) := ⟨fun y => g⁻¹*y, by fun_prop⟩
    have hl : Continuous l := ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun p : G × G => p.1⁻¹ * p.2)
      fun_prop)
    exact (continuous_const (y := x)).compMeasurePreservingLp hl
      (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num)
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  obtain ⟨f,hf1,hfa,_,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := 1)) (isClosed_singleton (x := a)) (by simp [Ne.symm ha])
  let u := ContinuousMap.toLp 2 μ ℝ f
  have hn : R a u ≠ u := by
    intro he
    have he' : (fun x => f (a⁻¹*x)) =ᵐ[μ] f := by
      have hu : (u : G → ℝ) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
      have hl := measurePreserving_mul_left μ a⁻¹
      have hp : (R a u : G → ℝ) =ᵐ[μ] u ∘ (fun x => a⁻¹*x) :=
        Lp.coeFn_compMeasurePreserving u hl
      rw [he] at hp
      exact ((hl.quasiMeasurePreserving.ae_eq_comp hu).symm.trans hp.symm).trans hu
    have heq := ((show Continuous (fun x => f (a⁻¹*x)) by fun_prop).ae_eq_iff_eq (μ := μ) f.continuous).mp he'
    have he1 : f 1 = 1 := hf1 (mem_singleton _)
    have he0 : f a = 0 := hfa (mem_singleton _)
    simpa [he1,he0] using congrFun heq a
  obtain ⟨W,hW,hR,g,x,hx,hne⟩ := spectrum_piece μ R ho hm hc a u hn
  let L (b : G) : W →L[ℝ] W :=
    (((R b).toContinuousLinearMap).comp W.subtypeL).codRestrict W (fun z => hR b z z.2)
  have hL : Continuous L := continuous_clm_apply.mpr fun z =>
    (hc (z : Lp ℝ 2 μ)).subtype_mk _
  have h1 : L 1 = 1 := by apply ContinuousLinearMap.ext; intro z; exact Subtype.ext (ho z)
  have hmul (b : G) : L (b*b) = L b * L b := by
    apply ContinuousLinearMap.ext; intro z; exact Subtype.ext (hm b b z)
  apply detector_aux L hL h1 hmul g
  intro he
  exact hne (congrArg (fun l : W →L[ℝ] W => (l ⟨x,hx⟩).val) he)

end H2Proof
end

/-! ## Limits of word balls and subgroup trapping -/

noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

open scoped Pointwise
variable {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] {p : Ultrafilter I} {S : I → Set G}

def limits (p : Ultrafilter I) (A : I → Set G) : Set G :=
  {x | ∃ a : I → G, (∀ᶠ i in (p : Filter I), a i ∈ A i) ∧ Tendsto a p (𝓝 x)}

lemma limits_upper {A : I → Set G} {V O : Set G} (hV : IsCompact V)
    (hA : ∀ᶠ i in (p : Filter I), A i ⊆ V)
    (hO : IsOpen O) (hs : limits p A ⊆ O) : ∀ᶠ i in (p : Filter I), A i ⊆ O := by
  classical
  by_contra hn
  have he : ∀ᶠ i in (p : Filter I), ∃ x ∈ A i, x ∉ O :=
    (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)).mono
      fun _ h => not_subset.mp h
  let a (i : I) := if h : ∃ x ∈ A i, x ∉ O then h.choose else 1
  have ha : ∀ᶠ i in (p : Filter I), a i ∈ A i ∧ a i ∉ O := by
    filter_upwards [he] with i hi
    simpa only [a, dif_pos hi] using hi.choose_spec
  obtain ⟨x,hx,h⟩ := hV.ultrafilter_le_nhds (p.map a) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hA,ha] with i hi hi'
    exact hi hi'.1)
  rw [Ultrafilter.coe_map] at h
  have ht : Tendsto a p (𝓝 x) := h
  have hxO := hs (show x ∈ limits p A from ⟨a, ha.mono fun _ b => b.1, ht⟩)
  obtain ⟨i,hi,hi'⟩ := (ha.and (ht.eventually (hO.eventually_mem hxO))).exists
  exact hi.2 hi'

lemma inv_stable {A : Set G} (hi : ∀ x ∈ A, x⁻¹ ∈ A) (n : ℕ) :
    ∀ x ∈ A^n, x⁻¹ ∈ A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    rw [mul_inv_rev, pow_succ']
    exact Set.mul_mem_mul (hi b hb) (ih a ha)

structure Tiny (p : Ultrafilter I) (S : I → Set G) : Prop where
  one : ∀ i, 1 ∈ S i
  inv : ∀ i, ∀ s ∈ S i, s⁻¹ ∈ S i
  small : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ i in (p : Filter I), ∀ s ∈ S i, ∀ j : ℕ, s^j ∈ W

lemma limit_group (h : Tiny p S) {n : I → ℕ} {V : Set G} (hV : IsCompact V)
    (hb : ∀ᶠ i in (p : Filter I), S i ^ n i ⊆ V) :
    ∃ K : Subgroup G, (K : Set G) = closure (limits p (fun i => S i ^ n i)) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ V := by
  let A := fun i => S i ^ n i
  let L := limits p A
  have hs : closure L ⊆ V := by
    apply closure_minimal _ hV.isClosed
    rintro x ⟨a,ha,ht⟩
    exact hV.isClosed.mem_of_tendsto ht ((hb.and ha).mono fun _ b => b.1 b.2)
  have hk := hV.of_isClosed_subset isClosed_closure hs
  have hm : ∀ x ∈ L, ∀ y ∈ L, x*y ∈ closure L := by
    rintro x ⟨a,ha,hx⟩ y ⟨b,hb',hy⟩
    by_contra hn
    obtain ⟨O,ho,hlo,hOc,_⟩ := exists_open_between_and_isCompact_closure hk
      (isClosed_singleton (x := x*y)).isOpen_compl (by simpa using hn)
    obtain ⟨U,hu,hlu,hU,hcu⟩ := exists_open_between_and_isCompact_closure hk ho hlo
    obtain ⟨W,hw,hW⟩ := doubling hcu ho hU
    have hev := limits_upper hV hb hu (subset_closure.trans hlu)
    have hxy : x*y ∈ closure O := by
      apply isClosed_closure.mem_of_tendsto (hx.mul hy)
      filter_upwards [hev,h.small W hw,ha,hb'] with i hi hi' hai hbi
      apply subset_closure
      apply hW (S i) (h.one i) (h.inv i) hi' (n i) (hi.trans subset_closure)
      rw [pow_add]
      exact Set.mul_mem_mul hai hbi
    exact hOc hxy rfl
  have hone : (1 : G) ∈ L :=
    ⟨fun _ => 1, Eventually.of_forall (fun i => one_mem_pow (h.one i)), tendsto_const_nhds⟩
  have hinv : ∀ x ∈ L, x⁻¹ ∈ L := by
    rintro x ⟨a,ha,ht⟩
    exact ⟨fun i => (a i)⁻¹, ha.mono (fun i hi => inv_stable (h.inv i) (n i) _ hi), ht.inv⟩
  let K : Subgroup G :=
    { carrier := closure L
      one_mem' := subset_closure hone
      mul_mem' := fun {x y} hx hy => by
        simpa only [closure_closure] using map_mem_closure₂ (f := (· * ·)) continuous_mul hx hy hm
      inv_mem' := fun {x} hx => map_mem_closure continuous_inv hx (fun a b => hinv a b) }
  exact ⟨K,rfl,hk,hs⟩


lemma crossing (h : Tiny p S) {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U)
    (hc : IsCompact (closure U)) (he : ∀ i, ∃ k : ℕ, ¬ S i ^ k ⊆ U) :
    ∃ (n : I → ℕ) (K : Subgroup G), (K : Set G) = closure (limits p (fun i => S i ^ n i)) ∧
      IsCompact (K : Set G) ∧ (K : Set G) ⊆ closure U ∧ ¬ (K : Set G) ⊆ U ∧
      ∀ i, ¬ S i ^ (n i + 1) ⊆ U ∧ ∀ k : ℕ, (¬ S i ^ k ⊆ U) → n i < k := by
  classical
  let n (i : I) := Nat.find (he i) - 1
  have hz (i : I) : Nat.find (he i) ≠ 0 := by
    intro hi
    have hn := Nat.find_spec (he i)
    rw [hi] at hn
    exact hn (by simpa using h1)
  have hn (i : I) : ¬ S i ^ (n i + 1) ⊆ U ∧ ∀ k : ℕ, (¬ S i ^ k ⊆ U) → n i < k := by
    constructor
    · rw [show n i + 1 = Nat.find (he i) by unfold n; have := hz i; omega]
      exact Nat.find_spec (he i)
    · intro k hk
      have := Nat.find_min' (he i) hk
      have := hz i
      unfold n
      omega
  have hb : ∀ᶠ i in (p : Filter I), S i ^ n i ⊆ closure U := by
    refine Eventually.of_forall fun i => Subset.trans ?_ subset_closure
    by_contra hi
    exact lt_irrefl _ ((hn i).2 _ hi)
  obtain ⟨K,hK,hcK,hKU⟩ := limit_group h hc hb
  refine ⟨n,K,hK,hcK,hKU,?_,hn⟩
  intro hsub
  obtain ⟨B,hB,hKB,hBU,hBC⟩ := exists_open_between_and_isCompact_closure hcK hU hsub
  have hl : limits p (fun i => S i ^ n i) ⊆ B := subset_closure.trans (hK ▸ hKB)
  obtain ⟨W,hw,hW⟩ := doubling hBC hU hBU
  obtain ⟨i,hi,hW',hu⟩ := ((limits_upper hc hb hB hl).and
    ((h.small W hw).and (h.small U (hU.mem_nhds h1)))).exists
  apply (hn i).1
  by_cases hi0 : n i = 0
  · rw [hi0, zero_add, pow_one]
    exact fun s hs => by simpa using hu s hs 1
  exact (pow_subset_pow_right (h.one i) (show n i + 1 ≤ n i + n i by omega)).trans
    (hW _ (h.one i) (h.inv i) hW' (n i) (hi.trans subset_closure))

lemma impossible (h : Tiny p S) {O : Set G} (ho : IsOpen O) (ho1 : 1 ∈ O)
    (he : ∀ i, ∃ k : ℕ, ¬ S i ^ k ⊆ O) : False := by
  obtain ⟨U,hU,h1,hUO,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) ho (singleton_subset_iff.mpr ho1)
  obtain ⟨n,K,hK,hcK,hKU,hnK,hn⟩ := crossing h hU (h1 (mem_singleton 1)) hc
    (fun i => by obtain ⟨k,hk⟩ := he i; exact ⟨k,fun hh => hk (hh.trans (subset_closure.trans hUO))⟩)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcK
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hnK
  haveI : Nontrivial K := ⟨⟨⟨x,hx⟩,1,fun heq => hxu (by
    have : x = 1 := congrArg Subtype.val heq
    exact h1 this)⟩⟩
  obtain ⟨f,hf,hf1,⟨a,ha⟩,hg⟩ := detector (G := K)
  let D := Subtype.val '' {b : K | f b ≤ 0}
  let Z := Subtype.val '' {b : K | min (f a) (1/2) ≤ f b}
  have hD : IsCompact D := (isClosed_le hf continuous_const).isCompact.image continuous_subtype_val
  have hZ : IsCompact Z := (isClosed_le continuous_const hf).isCompact.image continuous_subtype_val
  have hDZ : D ⊆ Zᶜ := by
    rintro _ ⟨b,hb,rfl⟩ ⟨c,hc',heq⟩
    have : c = b := Subtype.ext heq
    subst c
    change f b ≤ 0 at hb
    change min (f a) (1/2) ≤ f b at hc'
    exact (lt_min ha (by norm_num : (0:ℝ) < 1/2)).not_ge (hc'.trans hb)
  obtain ⟨B,hB,hDB,hBZ,hBC⟩ := exists_open_between_and_isCompact_closure hD hZ.isClosed.isOpen_compl hDZ
  let W := B ∩ O
  have hw : IsOpen W := hB.inter ho
  have hw1 : (1 : G) ∈ W := ⟨hDB ⟨1,hf1.le,rfl⟩, ho1⟩
  have hwc : IsCompact (closure W) := hBC.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  obtain ⟨m,J,hJ,hcJ,hJW,hnJ,hm⟩ := crossing h hw hw1 hwc (fun i => by obtain ⟨k,hk⟩ := he i; exact ⟨k,fun hh => hk (hh.trans inter_subset_right)⟩)
  have hmn : ∀ᶠ i in (p : Filter I), m i ≤ n i := by
    by_contra hh
    have hl := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
    have hh' : (K : Set G) ⊆ closure B := by
      rw [hK]
      apply closure_minimal _ isClosed_closure
      rintro y ⟨t,ht,ht'⟩
      apply isClosed_closure.mem_of_tendsto ht'
      filter_upwards [hl,ht] with i hi hi'
      have hsi : S i ^ n i ⊆ W := by
        by_contra he'
        exact hi ((hm i).2 _ he').le
      exact subset_closure (hsi hi').1
    exact hBZ (hh' a.2) ⟨a,min_le_left (f a) (1/2),rfl⟩
  have hsub : (J : Set G) ⊆ K := by
    rw [hJ,hK]
    apply closure_mono
    rintro y ⟨b,hb,ht⟩
    refine ⟨b,?_,ht⟩
    filter_upwards [hb,hmn] with i hi hle
    exact pow_subset_pow_right (h.one i) hle hi
  have hJC : IsCompact {b : K | (b : G) ∈ J} :=
    (hcJ.isClosed.preimage (continuous_subtype_val (p := fun x => x ∈ K))).isCompact
  obtain ⟨b,hb,hmax⟩ := hJC.exists_isMaxOn ⟨1,J.one_mem⟩ hf.continuousOn
  have hb' : f b < 1/2 := lt_of_not_ge fun hge =>
    hBZ (closure_mono inter_subset_left (hJW hb)) ⟨b,(min_le_right _ _).trans hge,rfl⟩
  have hb0 : f b ≤ 0 := le_of_not_gt fun hp =>
    (hg b hb'.le hp).not_ge (hmax (show b*b ∈ {z : K | (z : G) ∈ J} from J.mul_mem hb hb))
  apply hnJ
  intro y hy
  have hdy : y ∈ D := ⟨⟨y,hsub hy⟩, (hmax (show (⟨y,hsub hy⟩ : K) ∈ {z : K | (z : G) ∈ J} from hy)).trans hb0, rfl⟩
  exact ⟨hDB hdy, hUO (hKU (hsub hy))⟩

lemma trapping {V : Set G} (hv : V ∈ 𝓝 (1 : G)) :
    ∃ (K : Subgroup G) (W : Set G), IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧
      W ∈ 𝓝 (1 : G) ∧ ∀ J : Subgroup G, (J : Set G) ⊆ W → J ≤ K := by
  classical
  obtain ⟨O,ho,ho1,hOV,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := (1 : G))) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hv))
  let D := {u : Set G // u ∈ 𝓝 (1 : G)}
  let F := comap (fun i : D => i.val) (𝓝 (1 : G)).smallSets
  haveI : F.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨u,hu,hut⟩ := eventually_smallSets.mp (show ∀ᶠ i in (𝓝 (1 : G)).smallSets, i ∈ t from ht)
    exact ⟨⟨u,hu⟩,hut u (Subset.refl _)⟩
  let q := Ultrafilter.of F
  let A (i : D) := {x : G | ∃ H : Subgroup G, (H : Set G) ⊆ i.val ∧ x ∈ H}
  have h : Tiny q A := by
    constructor
    · intro i
      exact ⟨⊥, by simpa using mem_of_mem_nhds i.property, Subgroup.one_mem _⟩
    · rintro i x ⟨H,hH,hx⟩
      exact ⟨H,hH,H.inv_mem hx⟩
    · intro W hw
      have ht : Tendsto (fun i : D => i.val) q (𝓝 (1 : G)).smallSets :=
        tendsto_comap.mono_left (Ultrafilter.of_le F)
      filter_upwards [ht.eventually (eventually_smallSets_subset.mpr hw)] with i hi
      rintro s ⟨H,hH,hs⟩ j
      exact hi (hH (H.pow_mem hs j))
  obtain ⟨i,hi⟩ : ∃ i, ∀ k : ℕ, A i ^ k ⊆ O := by
    by_contra! he
    exact impossible h ho (ho1 rfl) he
  let H : Subgroup G :=
    { carrier := {x | ∃ k : ℕ, x ∈ A i ^ k}
      one_mem' := ⟨1,one_mem_pow (h.one i)⟩
      inv_mem' := by rintro x ⟨k,hx⟩; exact ⟨k,inv_stable (h.inv i) k x hx⟩
      mul_mem' := by
        rintro x y ⟨k,hx⟩ ⟨l,hy⟩
        exact ⟨k+l,by rw [pow_add]; exact Set.mul_mem_mul hx hy⟩ }
  have hsub : (H.topologicalClosure : Set G) ⊆ closure O := by
    apply closure_mono
    rintro x ⟨k,hx⟩
    exact hi k hx
  refine ⟨H.topologicalClosure,i.val,hc.of_isClosed_subset H.isClosed_topologicalClosure hsub,
    hsub.trans (hOV.trans interior_subset),i.property,?_⟩
  intro J hj x hx
  apply H.le_topologicalClosure
  exact ⟨1,by rw [pow_one]; exact ⟨J,hj,hx⟩⟩

end H2Proof
end

/-! ## Independent directions in one chart -/

noncomputable section
namespace H2Proof
open Function Set Filter Topology MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma transversal {X : ℝ → G} (hc : Continuous X) (hm : ∀ s t, X (s+t) = X s * X t)
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (h : X 1 ∉ J) :
    ∃ t : ℝ → ℝ, Continuous t ∧ ∀ a b, (X (t b))⁻¹ * X (t a) ∈ J → a = b := by
  have hz : X 0 = 1 := by
    have hp := hm 0 0
    rw [add_zero] at hp
    exact mul_left_cancel (hp.symm.trans (mul_one (X 0)).symm)
  have hn (s : ℝ) : X (-s) = (X s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hm, neg_add_cancel, hz]
  let M : AddSubgroup ℝ :=
    { carrier := X ⁻¹' (J : Set G)
      zero_mem' := by show X 0 ∈ J; rw [hz]; exact J.one_mem
      add_mem' := fun {s t} hs ht => by show X (s+t) ∈ J; rw [hm]; exact J.mul_mem hs ht
      neg_mem' := fun {s} hs => by show X (-s) ∈ J; rw [hn]; exact J.inv_mem hs }
  have hd : IsDiscrete (M : Set ℝ) := by
    rcases M.dense_or_cyclic with hh | ⟨a,ha⟩
    · exact False.elim (h (closure_minimal (Subset.refl _) (hJ.preimage hc) (hh 1)))
    · rw [← AddSubgroup.zmultiples_eq_closure] at ha
      rw [ha, isDiscrete_iff_discreteTopology]
      exact inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples a))
  obtain ⟨U,hu,hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 0 M.zero_mem
  have h0 : (0 : ℝ) ∈ U := (show (0 : ℝ) ∈ U ∩ M by rw [hU]; rfl).1
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h0)
  let e := orderIsoIooNegOneOne ℝ
  let t := fun a => r / 2 * (e a : ℝ)
  refine ⟨t,continuous_const.mul (continuous_subtype_val.comp e.continuous),?_⟩
  intro a b hab
  have hmem : -t b + t a ∈ M := by
    change X _ ∈ J
    rw [hm,hn]
    exact hab
  have hb (x : ℝ) : -(r/2) < t x ∧ t x < r/2 := by
    obtain ⟨hl,hu'⟩ := (e x).property
    unfold t
    constructor <;> nlinarith
  have hm' : -t b + t a ∈ U ∩ M := by
    refine ⟨hball ?_, hmem⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hb a,hb b]
  rw [hU,mem_singleton_iff] at hm'
  have ht : t a = t b := by linarith
  exact e.injective (Subtype.ext (mul_left_cancel₀ (by positivity : r/2 ≠ 0) ht))

variable [LocallyCompactSpace G]

lemma cubes (h : ∀ U ∈ 𝓝 (1 : G), ∃ X : ℝ → G, Continuous X ∧
    (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 ∧ ∀ s, X s ∈ U) (n : ℕ) :
    ∀ V ∈ 𝓝 (1 : G), ∃ (K : Subgroup G) (Y : (Fin n → ℝ) → G),
    IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧ Continuous Y ∧ Injective Y ∧ ∀ a, Y a ∈ K := by
  induction n with
  | zero =>
    intro V hv
    exact ⟨⊥,fun _ => 1,by simpa using (isCompact_singleton (x := (1 : G))),
      by simpa using mem_of_mem_nhds hv, continuous_const,fun a b _ => Subsingleton.elim a b,
      fun _ => Subgroup.one_mem _⟩
  | succ n ih =>
    intro V hv
    obtain ⟨K,W,hK,hKV,hw,htrap⟩ := trapping hv
    obtain ⟨X,hc,hm,hne,hX⟩ := h W hw
    have hXK (s : ℝ) : X s ∈ K := by
      have hz : X 0 = 1 := by
        have hp := hm 0 0
        rw [add_zero] at hp
        exact mul_left_cancel (hp.symm.trans (mul_one (X 0)).symm)
      let H : Subgroup G :=
        { carrier := range X
          one_mem' := ⟨0,hz⟩
          mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,hm a b⟩
          inv_mem' := by
            rintro _ ⟨a,rfl⟩
            exact ⟨-a,eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel,hz])⟩ }
      exact htrap H (range_subset_iff.mpr hX) (mem_range_self s)
    obtain ⟨J,Y,hJ,hJW,hy,hi,hyj⟩ := ih (W ∩ {X 1}ᶜ)
      (inter_mem hw (compl_singleton_mem_nhds hne.symm))
    obtain ⟨t,ht,hsep⟩ := transversal hc hm J hJ.isClosed (fun hj => (hJW hj).2 rfl)
    let tail := fun a : Fin (n+1) → ℝ => fun i : Fin n => a i.succ
    refine ⟨K,fun a => X (t (a 0)) * Y (tail a),hK,hKV,?_,?_,?_⟩
    · exact (hc.comp (ht.comp (continuous_apply _))).mul
        (hy.comp (continuous_pi fun i => continuous_apply i.succ))
    · intro a b he
      dsimp only at he
      have h0 : a 0 = b 0 := by
        apply hsep
        have he' : (X (t (b 0)))⁻¹ * X (t (a 0)) = Y (tail b) * (Y (tail a))⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        rw [he']
        exact J.mul_mem (hyj _) (J.inv_mem (hyj _))
      rw [h0] at he
      have htail := hi (mul_left_cancel he)
      exact funext (Fin.cases h0 (fun i => congrFun htail i))
    · exact fun a => K.mul_mem (hXK _) (htrap J (hJW.trans inter_subset_left) (hyj _))


open OMAH5Dim
lemma dim_bound {k m : ℕ} (hmk : m < k) (f : (Fin k → ℝ) → EuclideanSpace ℝ (Fin m))
    (hc : Continuous f) (hi : Injective f) : False := by
  let πL : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    padL m k ∘ₗ truncL hmk.le
  have hdet : πL.det = 0 := by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    refine ⟨EuclideanSpace.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℝ), ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      have : truncL hmk.le (EuclideanSpace.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℝ)) = 0 := by
        ext j
        simp only [truncL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply]
        rw [if_neg]
        · rfl
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
      simp [πL, this]
    · intro h
      have := congrArg (fun v => v (⟨k - 1, by omega⟩ : Fin k)) h
      simp at this

  let e := EuclideanSpace.equiv (Fin k) ℝ
  refine no_inj_into_singular (n := k) (fun x => padL m k (f (e x))) ?_ ?_
    (LinearMap.toContinuousLinearMap πL) (by simpa using hdet) ?_
  · exact ((LinearMap.continuous_of_finiteDimensional (padL m k)).comp
      (hc.comp e.continuous)).continuousOn
  · intro x hx y hy he
    have h1 := congrArg (truncL hmk.le) he
    simp only [trunc_pad] at h1
    exact e.injective (hi h1)
  · intro x _
    simp [πL, trunc_pad]

end H2Proof
end

open Set Topology

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R2.H2 := by
  intro n H _ _ _ _ _ _
  letI : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  by_contra! bad
  have h : ∀ U ∈ 𝓝 (1 : H), ∃ X : ℝ → H, Continuous X ∧
      (∀ s t, X (s+t) = X s * X t) ∧ X 1 ≠ 1 ∧ ∀ s, X s ∈ U := by
    intro U hu
    obtain ⟨C,hc,hd,hm,hsub,hne⟩ := bad U hu
    letI : CommGroup C := { (inferInstance : Group C) with
      mul_comm := fun x y => Subtype.ext (hm x x.2 y y.2) }
    haveI : CompactSpace C := isCompact_iff_compactSpace.mp hc
    haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hd
    haveI : Nontrivial C := C.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨X,hX,hadd,hX1⟩ := H2Proof.arc (G := C)
    exact ⟨fun s => (X s : H),continuous_subtype_val.comp hX,
      fun s t => congrArg Subtype.val (hadd s t),
      fun he => hX1 (Subtype.ext he),fun s => hsub (X s).2⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : H)
  obtain ⟨K,Y,_,hK,hY,hi,hyk⟩ := H2Proof.cubes h (n+1) e.source
    (e.open_source.mem_nhds (mem_chart_source _ _))
  exact H2Proof.dim_bound (Nat.lt_succ_self n) (fun a => e (Y a))
    (e.continuousOn.comp_continuous hY (fun a => hK (hyk a)))
    (fun a b he => hi (e.injOn (hK (hyk a)) (hK (hyk b)) he))

