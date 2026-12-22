import OMAStatements.S_mo_377751
import Mathlib

-- Problem: Metric of negative holomorphic sectional curvature
-- Upstream: formal-conjectures statements/mo-377751.lean:0 (declaration OMA.S_mo_377751.main)
-- Credit: @magician-blue
-- Disproof. X is the quotient of {(z,w,t) : Im z > 0, |Im z * Im w| < 1} by Z[sqrt 2] x| Z.
-- It has a Kaehler metric and a Hermitian metric of negative holomorphic sectional curvature,
-- but no metric with both properties (maximum principle for a weighted area of discs).

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold

noncomputable section

abbrev E3 := Coordinates 3

/-- `z = p 0`, `w = p 1`, `t = p 2`. -/
def Om : TopologicalSpace.Opens E3 :=
  ⟨{p | 0 < (p 0).im ∧ |(p 0).im * (p 1).im| < 1}, by
    have h (i : Fin 3) : Continuous fun p : E3 => (p i).im :=
      Complex.continuous_im.comp (by fun_prop)
    exact (isOpen_lt continuous_const (h 0)).inter
      (isOpen_lt ((h 0).mul (h 1)).abs continuous_const)⟩

lemma mem_Om {p : E3} : p ∈ Om ↔ 0 < (p 0).im ∧ |(p 0).im * (p 1).im| < 1 := Iff.rfl

def dl : ℝ := √2 - 1
def cf (k : ℤ) : Fin 3 → ℝ := ![dl ^ (-4 * k), dl ^ (4 * k), dl ^ k]
def tr (m n : ℤ) : Fin 3 → ℝ := ![m + n * √2, m - n * √2, 0]
def act (k m n : ℤ) (p : E3) : E3 :=
  WithLp.toLp 2 fun i => (cf k i : ℂ) * p i + (tr m n i : ℂ)

@[simp] lemma act_apply (k m n : ℤ) (p : E3) (i : Fin 3) :
    act k m n p i = (cf k i : ℂ) * p i + (tr m n i : ℂ) := rfl

lemma dl_pos : 0 < dl := by
  unfold dl
  have : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt] <;> norm_num
  linarith

lemma cf_pos (k : ℤ) (i : Fin 3) : 0 < cf k i := by
  have := dl_pos
  fin_cases i <;> simp [cf] <;> positivity

lemma act_mem {k m n : ℤ} {p : E3} (hp : p ∈ Om) : act k m n p ∈ Om := by
  rw [mem_Om] at hp ⊢
  have h0 := cf_pos k 0
  have h01 : cf k 0 * cf k 1 = 1 := by
    simp only [cf, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← zpow_add₀ dl_pos.ne']; simp
  simp only [act_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  refine ⟨mul_pos h0 hp.1, ?_⟩
  have : cf k 0 * (p 0).im * (cf k 1 * (p 1).im) = (p 0).im * (p 1).im := by
    linear_combination (p 0).im * (p 1).im * h01
  rw [this]; exact hp.2

/-- An invariant smooth Hermitian metric on `Om`, as a matrix field. -/
structure Good (G : Coefficients 3) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => G p i j) Om
  herm : ∀ p ∈ Om, ∀ i j, G p j i = star (G p i j)
  pos : ∀ p ∈ Om, ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (∑ i, ∑ j, G p i j * v i * star (v j)).re
  inv : ∀ k m n, ∀ p ∈ Om, ∀ i j, (cf k i : ℂ) * cf k j * G (act k m n p) i j = G p i j

def KahlerOn (G : Coefficients 3) : Prop :=
  ∀ p ∈ Om, ∀ i j k : Fin 3,
    holomorphicDerivative i (fun y => G y j k) p = holomorphicDerivative j (fun y => G y i k) p

def HSCOn (G : Coefficients 3) : Prop :=
  ∀ p ∈ Om, ∀ v : E3, v ≠ 0 →
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      chernCurvature G p i j k l * v i * star (v j) * v k * star (v l)).re < 0

/-- What negative curvature in the direction `∂_t` gives. -/
def FttOn (G : Coefficients 3) : Prop :=
  ∀ p ∈ Om, 0 < (antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2)) p).re

end
end M377
end

section
theorem ContinuousLinearMap.contDiff_precomp_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) =>
      (ContinuousLinearMap.precomp ℝ p.2).comp (p.1.comp p.2)) := by
  have h : ContDiff ℝ n (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (E →L[ℝ] F) =>
      (ContinuousLinearMap.compL ℝ E F ℝ).flip p.2) :=
    (ContinuousLinearMap.contDiff _).comp contDiff_snd
  exact h.clm_comp (contDiff_fst.clm_comp contDiff_snd)

theorem IsLocalDiffeomorph.isInvertible_mfderiv' {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞} {f : M → N}
    (hf : IsLocalDiffeomorph I J n f) (hn : n ≠ 0) (x : M) : (mfderiv I J f x).IsInvertible :=
  ⟨hf.mfderivToContinuousLinearEquiv hn x, hf.mfderivToContinuousLinearEquiv_coe hn x⟩

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L165
noncomputable section
namespace Bundle
open Bundle Filter Set OpenPartialHomeomorph
open Function (id_def)
open scoped Manifold Topology ContDiff
variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] {EB : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} (E' : B → Type*) [∀ x, Zero (E' x)] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
variable [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

theorem contMDiffWithinAt_totalSpace_iff {f : M → TotalSpace F E} {s : Set M} {x₀ : M} :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n f s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x => (f x).proj) s x₀ ∧
      ContMDiffWithinAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) s x₀ := by
  simp +singlePass only [contMDiffWithinAt_iff_target]
  rw [and_and_and_comm, ← FiberBundle.continuousWithinAt_totalSpace, and_congr_right_iff]
  intro hf
  simp_rw +instances [modelWithCornersSelf_prod, FiberBundle.extChartAt, Function.comp_def,
    PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    extChartAt_self_apply, modelWithCornersSelf_coe, Function.id_def, ← chartedSpaceSelf_prod]
  refine (contMDiffWithinAt_prod_iff _).trans (and_congr ?_ Iff.rfl)
  have h1 : (fun x => (f x).proj) ⁻¹' (trivializationAt F E (f x₀).proj).baseSet ∈ 𝓝[s] x₀ :=
    ((FiberBundle.continuous_proj F E).continuousWithinAt.comp hf (mapsTo_image f s))
      ((Trivialization.open_baseSet _).mem_nhds (mem_baseSet_trivializationAt F E _))
  refine EventuallyEq.contMDiffWithinAt_iff (eventually_of_mem h1 fun x hx => ?_) ?_
  · simp_rw [Function.comp, OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
    rw [Trivialization.coe_fst']
    exact hx
  · simp only [mfld_simps]

end Bundle
end

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L189
noncomputable section
namespace Bundle
open Bundle Filter Set OpenPartialHomeomorph
open Function (id_def)
open scoped Manifold Topology ContDiff
variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] {EB : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} (E' : B → Type*) [∀ x, Zero (E' x)] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
variable [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

theorem contMDiffAt_totalSpace_iff {f : M → TotalSpace F E} {x₀ : M} :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n f x₀ ↔
      ContMDiffAt IM IB n (fun x ↦ (f x).proj) x₀ ∧
        ContMDiffAt IM 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) x₀ := by
  simp_rw [← contMDiffWithinAt_univ]; exact contMDiffWithinAt_totalSpace_iff

end Bundle
end

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L208
noncomputable section
namespace Bundle
open Bundle Filter Set OpenPartialHomeomorph
open Function (id_def)
open scoped Manifold Topology ContDiff
variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] {EB : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} (E' : B → Type*) [∀ x, Zero (E' x)] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
variable [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E]

theorem contMDiffAt_section_iff {s : ∀ x, E x} (x₀ : B) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContMDiffAt IB 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F E x₀ ⟨x, s x⟩).2) x₀ := by
  simp_rw [contMDiffAt_totalSpace_iff, and_iff_right_iff_imp]; intro; exact contMDiffAt_id

end Bundle
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Basic.lean#L158
noncomputable section
namespace Bundle
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

theorem contMDiffWithinAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P} {s : Set P}
    (hp₀ : p₀ ∈ s) (hg : ContinuousWithinAt g s p₀)
    (hb : ContMDiffWithinAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) s p₀)
    (hL : ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) s p₀) :
    ContMDiffWithinAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) s p₀ := by
  obtain ⟨hfn, hb'⟩ := contMDiffWithinAt_totalSpace_iff.1 hb
  let A := inTangentCoordinates I J g f L p₀
  let B (p : P) := (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
    (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p₀) ⟨f p, b p⟩).2
  let D (p : P) := (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
    ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2
  have hsmooth := ContinuousLinearMap.contDiff_precomp_comp.contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt p₀ (hb'.prodMk_space hL)
  have heq : D =ᶠ[𝓝[s] p₀]
      (fun p ↦ (ContinuousLinearMap.precomp ℝ (A p)).comp ((B p).comp (A p))) := by
    filter_upwards [hg
      ((trivializationAt E (TangentSpace I : M → Type _) (g p₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (g p₀))),
      hfn.continuousWithinAt
        ((trivializationAt F (TangentSpace J : N → Type _) (f p₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F (TangentSpace J : N → Type _) (f p₀)))] with y hy hfy
    dsimp only [D, A, B]
    have hyhom : g y ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (g p₀)).baseSet := by
      simpa using hy
    have hfyhom : f y ∈ (trivializationAt (F →L[ℝ] ℝ)
        (fun z : N ↦ TangentSpace J z →L[ℝ] ℝ) (f p₀)).baseSet := by
      simpa using hfy
    have hfy2 : f y ∈ (trivializationAt F (TangentSpace J : N → Type _) (f p₀)).baseSet := hfy
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
      Function.comp_apply, ContinuousLinearMap.coe_comp,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hyhom, hfyhom,
      ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Set.mem_univ,
      Trivial.trivialization_apply, Set.mem_preimage.1 hfy, ContinuousLinearMap.precomp_apply]
    simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hfy2,
      Trivialization.symmL_continuousLinearMapAt _ hfy2]
  exact hsmooth.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hp₀)

end Bundle
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Basic.lean#L216
noncomputable section
namespace Bundle
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

theorem contMDiffAt_trivializationAt_bilinearForm_pullback
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {g : P → M} {f : P → N}
    {b : ∀ p : P, TangentSpace J (f p) →L[ℝ] TangentSpace J (f p) →L[ℝ] ℝ}
    {L : ∀ p : P, TangentSpace I (g p) →L[ℝ] TangentSpace J (f p)} {p₀ : P}
    (hg : ContinuousAt g p₀)
    (hb : ContMDiffAt IP (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f p) (b p)) p₀)
    (hL : ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J g f L p₀) p₀) :
    ContMDiffAt IP 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun p ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (g p₀)
        ⟨g p, (ContinuousLinearMap.precomp ℝ (L p)).comp ((b p).comp (L p))⟩).2) p₀ :=
  contMDiffWithinAt_univ.mp <|
    contMDiffWithinAt_trivializationAt_bilinearForm_pullback (Set.mem_univ p₀)
      hg.continuousWithinAt hb.contMDiffWithinAt hL.contMDiffWithinAt

end Bundle
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Basic.lean#L239
noncomputable section
namespace Bundle
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

theorem contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates {f : M → N}
    {b : ∀ x : M, TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ}
    {L : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)} {x₀ : M}
    (hb : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (f x) (b x)) x₀)
    (hL : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n (inTangentCoordinates I J id f L x₀) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (L x)).comp ((b x).comp (L x)))) x₀ :=
  (contMDiffAt_section_iff x₀).2 <|
    contMDiffAt_trivializationAt_bilinearForm_pullback (g := id) continuousAt_id hb hL

end Bundle
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Basic.lean#L256
noncomputable section
namespace Bundle
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

theorem contMDiffAt_bilinearForm_pullback
    {b : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} {f : M → N} {x₀ : M}
    (hb : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) y (b y)) (f x₀))
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((b (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
    (hb.comp x₀ (hf.of_le le_self_add)) (hf.mfderiv_const le_rfl)




end Bundle
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Basic.lean#L363
noncomputable section
namespace Bundle.ContMDiffRiemannianMetric
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}

theorem contMDiffAt_pullback
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f : M → N} {x₀ : M}
    (hf : ContMDiffAt I J (n + 1) f x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((g.inner (f x)).comp (mfderiv I J f x)))) x₀ :=
  contMDiffAt_bilinearForm_pullback (g.contMDiff (f x₀)) hf

end Bundle.ContMDiffRiemannianMetric
end




-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Descent.lean#L104
noncomputable section
namespace Bundle.ContMDiffRiemannianMetric
open Bundle Manifold Function
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
variable [IsManifold I 1 M] [IsManifold J 1 N]
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {f : M → N}
  (hf : IsLocalDiffeomorph I J (n + 1) f) (hsurj : Surjective f)
  (hg : ∀ (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
    mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
    g.inner x v w = g.inner x' v' w')

def descend : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y) where
  inner y :=
    (ContinuousLinearMap.precomp ℝ (mfderiv I J f (surjInv hsurj y)).inverse).comp
      ((g.inner (surjInv hsurj y)).comp (mfderiv I J f (surjInv hsurj y)).inverse)
  symm y v w := g.symm (surjInv hsurj y) _ _
  pos y v hv := g.pos _ _ fun h0 ↦ hv <| by
    have h := (hf.isInvertible_mfderiv' (by simp) (surjInv hsurj y)).self_apply_inverse v
    -- `h0` states the vanishing of the same vector through the coercion to a linear map.
    have h0' : (mfderiv I J f (surjInv hsurj y)).inverse v = 0 := h0
    rw [h0', map_zero] at h
    exact h.symm
  isVonNBounded y := by
    set x := surjInv hsurj y
    have hinv := hf.isInvertible_mfderiv' (by simp) x
    refine ((g.isVonNBounded x).image (mfderiv I J f x)).subset ?_
    intro v hv
    exact ⟨(mfderiv I J f x).inverse v, hv, hinv.self_apply_inverse v⟩
  contMDiff y := by
    obtain ⟨x, rfl⟩ := hsurj y
    -- Near `f x`, the descended metric is the pullback of `g` along a local inverse of `f`.
    have hloc := hf x
    set s := hloc.localInverse
    refine (g.contMDiffAt_pullback hloc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
    have hzs : f (s z) = z := hloc.localInverse_right_inv hz
    -- The differential of the local inverse at `z` is a right inverse of that of `f` at `s z`.
    have hds (u : TangentSpace J z) : mfderiv I J f (s z) (mfderiv J I s z u) = u := by
      have hsd : MDifferentiableAt J I s z :=
        (hloc.localInverse_contMDiffOn.contMDiffAt (s.open_source.mem_nhds hz)).mdifferentiableAt
          (by simp)
      have hcomp : f ∘ s =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem
        (s.open_source.mem_nhds hz) hloc.localInverse_eqOn_right
      have h := mfderiv_comp z ((hf (s z)).mdifferentiableAt (by simp)) hsd
      rw [hcomp.mfderiv_eq, mfderiv_id] at h
      exact (DFunLike.congr_fun h u).symm
    have hinv := hf.isInvertible_mfderiv' (by simp) (surjInv hsurj z)
    congr 1
    ext v w
    exact hg _ _ _ _ _ _ ((surjInv_eq hsurj z).trans hzs.symm)
      ((hinv.self_apply_inverse v).trans (hds v).symm)
      ((hinv.self_apply_inverse w).trans (hds w).symm)

end Bundle.ContMDiffRiemannianMetric
end

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Manifold/Riemannian/Pullback/Descent.lean#L148
noncomputable section
namespace Bundle.ContMDiffRiemannianMetric
open Bundle Manifold Function
open scoped ContDiff Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
variable [IsManifold I 1 M] [IsManifold J 1 N]
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {f : M → N}
  (hf : IsLocalDiffeomorph I J (n + 1) f) (hsurj : Surjective f)
  (hg : ∀ (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
    mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
    g.inner x v w = g.inner x' v' w')

theorem descend_inner_mfderiv_of_eq {x : M} {y : N} (h : f x = y) (v w : TangentSpace I x) :
    (g.descend hf hsurj hg).inner y (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w := by
  have hinv := hf.isInvertible_mfderiv' (by simp) (surjInv hsurj y)
  exact hg _ _ _ _ _ _ ((surjInv_eq hsurj y).trans h.symm) (hinv.self_apply_inverse _)
    (hinv.self_apply_inverse _)

end Bundle.ContMDiffRiemannianMetric
end


-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/Instances/QuotientManifold.lean#L83
noncomputable section
namespace IsLocalHomeomorph
open scoped Manifold Topology ContDiff
open Set Filter
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {f : M → N}

theorem localInverse_contMDiffAtAt_comp (hf : IsLocalHomeomorph f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f)
    {x y : M} (hx : f x ∈ (hf.localInverseAt y).source) :
    ContMDiffAt I I n (hf.localInverseAt y ∘ f) x := by
  set e := hf.localInverseAt y with he
  obtain ⟨φ, hφ, hφx, hφf⟩ :=
    hdeck x (e (f x)) (hf.apply_localInverseAt_of_mem hx).symm
  refine hφ.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ w in 𝓝 x, φ w ∈ e.target :=
    hφ.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hφx ▸ e.map_source hx))
  filter_upwards [h1, hφf] with w hw1 hw2
  have hsymm : e.symm (φ w) = f w := by
    rw [he, hf.localInverseAt_symm]
    exact hw2
  simp only [Function.comp_apply]
  rw [← hsymm, e.right_inv hw1]

end IsLocalHomeomorph
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/Instances/QuotientManifold.lean#L107
noncomputable section
namespace IsLocalHomeomorph
open scoped Manifold Topology ContDiff
open Set Filter
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {f : M → N}

theorem isManifold_chartedSpaceOfRightInverse [IsManifold I n M] (hf : IsLocalHomeomorph f)
    {g : N → M} (hg : Function.RightInverse g f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsManifold I n N := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩ w hw
  set e := hf.localInverseAt (g q)
  set e' := hf.localInverseAt (g q')
  have hT : (I ∘ ((e.trans (chartAt H (g q))).symm.trans (e'.trans (chartAt H (g q')))) ∘
      I.symm : E → E) =
      extChartAt I (g q') ∘ (e' ∘ f) ∘ (extChartAt I (g q)).symm := by
    funext v
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, extChartAt_coe, extChartAt_coe_symm,
      e, hf.localInverseAt_symm]
  rw [hT]
  obtain ⟨hwT, hwr⟩ := hw
  simp only [mem_preimage, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_apply, mem_inter_iff] at hwT
  obtain ⟨⟨hw1, hw2⟩, hw3, hw4⟩ := hwT
  have hfe : ⇑e.symm = f := hf.localInverseAt_symm (g q)
  rw [hfe] at hw3 hw4
  have hwt : w ∈ (extChartAt I (g q)).target := by
    rw [extChartAt_target]
    exact ⟨hw1, hwr⟩
  have hS := localInverse_contMDiffAtAt_comp (n := n) hf hdeck hw3
  have hext : ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I (g q'))
      ((e' ∘ f) ((chartAt H (g q)).symm (I.symm w))) :=
    contMDiffAt_extChartAt' hw4
  have hcomp := (hext.comp _ hS).comp_contMDiffWithinAt w
    (contMDiffWithinAt_extChartAt_symm_range (n := n) (g q) hwt)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp).mono inter_subset_right

end IsLocalHomeomorph
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/Instances/QuotientManifold.lean#L146
noncomputable section
namespace IsLocalHomeomorph
open scoped Manifold Topology ContDiff
open Set Filter
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {f : M → N}

theorem contMDiff_of_chartedSpaceOfRightInverse (hf : IsLocalHomeomorph f)
    {g : N → M} (hg : Function.RightInverse g f) [IsManifold I n M]
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiff I I n f := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  intro z
  rw [contMDiffAt_iff_target]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  set x := g (f z)
  have hx : f x = f z := hg (f z)
  have hsrc : f z ∈ (hf.localInverseAt x).source := by
    rw [← hx]
    exact hf.apply_self_mem_localInverseAt_source
  have hval : hf.localInverseAt x (f z) = x := by
    rw [← hx]
    exact hf.localInverseAt_apply_self
  have hS := localInverse_contMDiffAtAt_comp (n := n) hf hdeck hsrc
  have hext : ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I x) ((hf.localInverseAt x ∘ f) z) :=
    contMDiffAt_extChartAt' (by simp only [Function.comp_apply, hval]; exact mem_chart_source H x)
  exact hext.comp z hS

end IsLocalHomeomorph
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/Instances/QuotientManifold.lean#L174
noncomputable section
namespace IsLocalHomeomorph
open scoped Manifold Topology ContDiff
open Set Filter
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] {f : M → N}

theorem isLocalDiffeomorph_chartedSpaceOfRightInverse [IsManifold I n M]
    (hf : IsLocalHomeomorph f) {g : N → M} (hg : Function.RightInverse g f)
    (hdeck : ∀ x y, f x = f y →
      ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[𝓝 x] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsLocalDiffeomorph I I n f := by
  let _ := hf.chartedSpaceOfRightInverse (H := H) hg
  have : IsManifold I n N := hf.isManifold_chartedSpaceOfRightInverse hg hdeck
  have hfs : ContMDiff I I n f := hf.contMDiff_of_chartedSpaceOfRightInverse hg hdeck
  intro x
  set e := hf.localInverseAt x with he
  have hfe : ⇑e.symm = f := hf.localInverseAt_symm x
  have hinv : ContMDiffOn I I n e e.source := by
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source H q)]
    set y := g q
    have hy : f y = q := hg q
    have hchart : (extChartAt I q).symm = f ∘ (extChartAt I y).symm := by
      funext v
      simp only [extChartAt_coe_symm, Function.comp_apply, y]
      change (hf.localInverseAt (g q)).symm _ = _
      rw [hf.localInverseAt_symm]
      rfl
    have hpt : extChartAt I q q = extChartAt I y y := by
      change I (chartAt H y (hf.localInverseAt y q)) = I (chartAt H y y)
      rw [← hy, hf.localInverseAt_apply_self]
    rw [hchart, hpt, ← Function.comp_assoc]
    have hS := localInverse_contMDiffAtAt_comp (n := n) (x := y) hf hdeck
      (by rw [hy]; exact hq)
    refine ContMDiffAt.comp_contMDiffWithinAt _ ?_
      (contMDiffWithinAt_extChartAt_symm_range (n := n) y (mem_extChartAt_target y))
    rw [extChartAt_to_inv]
    exact hS
  have htoFun : ContMDiffOn I I n e.symm e.target := by
    rw [hfe]
    exact hfs.contMDiffOn
  let Φ : PartialDiffeomorph I I M N n :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := htoFun
      contMDiffOn_invFun := hinv }
  have hΦ : (Φ : M → N) = f := hfe
  have h := PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := M) (N := N) (n := n)
    Φ (x := x) hf.self_mem_localInverseAt_target
  rwa [hΦ] at h

end IsLocalHomeomorph
end
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold Topology

noncomputable section

lemma dl_inv : dl⁻¹ = √2 + 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine DivisionMonoid.inv_eq_of_mul _ _ ?_
  unfold dl; linear_combination h2

/-- Units of norm one act on `ℤ[√2]`, compatibly with conjugation. -/
lemma unit_act (k m n : ℤ) : ∃ m' n' : ℤ,
    dl ^ (-4 * k) * ((m : ℝ) + n * √2) = m' + n' * √2 ∧
    dl ^ (4 * k) * ((m : ℝ) - n * √2) = m' - n' * √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd := dl_pos.ne'
  have h4 : dl ^ (4 : ℤ) = 17 - 12 * √2 := by
    have : dl ^ (4 : ℤ) = dl ^ (4 : ℕ) := by norm_cast
    rw [this]; unfold dl; ring_nf
    have : √2 ^ 4 = 4 := by nlinarith
    have : √2 ^ 3 = 2 * √2 := by nlinarith
    have : √2 ^ 2 = 2 := by nlinarith
    simp only [*]; ring
  have h4' : dl ^ (-4 : ℤ) = 17 + 12 * √2 := by
    rw [zpow_neg, h4]
    refine DivisionMonoid.inv_eq_of_mul _ _ ?_
    linear_combination -144 * h2
  induction k using Int.induction_on with
  | zero => exact ⟨m, n, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, h, h'⟩ := ih
    refine ⟨17 * a + 24 * b, 12 * a + 17 * b, ?_, ?_⟩
    · rw [show (-4 : ℤ) * (k + 1) = -4 + -4 * k by ring, zpow_add₀ hd, mul_assoc, h, h4']
      push_cast; linear_combination 12 * b * h2
    · rw [show (4 : ℤ) * (k + 1) = 4 + 4 * k by ring, zpow_add₀ hd, mul_assoc, h', h4]
      push_cast; linear_combination 12 * b * h2
  | pred k ih =>
    obtain ⟨a, b, h, h'⟩ := ih
    refine ⟨17 * a - 24 * b, 17 * b - 12 * a, ?_, ?_⟩
    · rw [show (-4 : ℤ) * (-k - 1) = 4 + -4 * (-k) by ring, zpow_add₀ hd, mul_assoc, h, h4]
      push_cast; linear_combination -12 * b * h2
    · rw [show (4 : ℤ) * (-k - 1) = -4 + 4 * (-k) by ring, zpow_add₀ hd, mul_assoc, h', h4']
      push_cast; linear_combination -12 * b * h2

lemma cf_add (k k' : ℤ) (i : Fin 3) : cf (k + k') i = cf k i * cf k' i := by
  have hd := dl_pos.ne'
  fin_cases i <;> simp [cf, mul_add, zpow_add₀ hd]

lemma act_comp (k m n k' m' n' : ℤ) : ∃ k₁ m₁ n₁ : ℤ, ∀ p : E3,
    act k m n (act k' m' n' p) = act k₁ m₁ n₁ p := by
  obtain ⟨a, b, h, h'⟩ := unit_act k m' n'
  refine ⟨k + k', a + m, b + n, fun p => ?_⟩
  ext i
  have h1 : cf k i * tr m' n' i + tr m n i = tr (a + m) (b + n) i := by
    fin_cases i
    · simp only [cf, tr, Fin.zero_eta, Matrix.cons_val_zero]; rw [h]; push_cast; ring
    · simp only [cf, tr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h']; push_cast; ring
    · simp [tr]
  simp only [act_apply, cf_add, ← h1]; push_cast; ring

lemma act_zero (p : E3) : act 0 0 0 p = p := by
  ext i; fin_cases i <;> simp [cf, tr]

lemma act_inv (k m n : ℤ) : ∃ k' m' n' : ℤ, ∀ p : E3, act k' m' n' (act k m n p) = p ∧
    act k m n (act k' m' n' p) = p := by
  obtain ⟨a, b, h, h'⟩ := unit_act (-k) (-m) (-n)
  have h1 (i) : cf (-k) i * tr m n i + tr a b i = 0 := by
    fin_cases i
    · simp only [cf, tr, Fin.zero_eta, Matrix.cons_val_zero]; rw [← h]; push_cast; ring
    · simp only [cf, tr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← h']; push_cast; ring
    · simp [tr]
  have h2 (i) : cf k i * cf (-k) i = 1 := by
    rw [← cf_add]; fin_cases i <;> simp [cf]
  have h1' (i) : (cf (-k) i : ℂ) * tr m n i + tr a b i = 0 := by exact_mod_cast h1 i
  have h2' (i) : (cf k i : ℂ) * cf (-k) i = 1 := by exact_mod_cast h2 i
  refine ⟨-k, a, b, fun p => ⟨?_, ?_⟩⟩ <;> ext i <;> simp only [act_apply]
  · linear_combination p i * h2' i + h1' i
  · linear_combination (p i - tr m n i) * h2' i + cf k i * h1' i

/-- The deck group. -/
def Gam : Subgroup (Equiv.Perm Om) where
  carrier := {g | ∃ k m n : ℤ, ∀ p : Om, (g p : E3) = act k m n p}
  one_mem' := ⟨0, 0, 0, fun p => by simp [act_zero]⟩
  mul_mem' := by
    rintro a b ⟨k, m, n, h⟩ ⟨k', m', n', h'⟩
    obtain ⟨k₁, m₁, n₁, h₁⟩ := act_comp k m n k' m' n'
    exact ⟨k₁, m₁, n₁, fun p => by rw [Equiv.Perm.mul_apply, h, h', h₁]⟩
  inv_mem' := by
    rintro a ⟨k, m, n, h⟩
    obtain ⟨k', m', n', h'⟩ := act_inv k m n
    refine ⟨k', m', n', fun p => ?_⟩
    have := h (a⁻¹ p)
    rw [show a (a⁻¹ p) = p from a.apply_symm_apply p] at this
    rw [this, (h' _).1]

lemma Gam_spec (g : Gam) : ∃ k m n : ℤ, ∀ p : Om, ((g • p : Om) : E3) = act k m n p := g.2

/-- Every `act` comes from the group. -/
lemma Gam_exists (k m n : ℤ) : ∃ g : Gam, ∀ p : Om, ((g • p : Om) : E3) = act k m n p := by
  obtain ⟨k', m', n', h⟩ := act_inv k m n
  exact ⟨⟨⟨fun p => ⟨act k m n p, act_mem p.2⟩, fun p => ⟨act k' m' n' p, act_mem p.2⟩,
    fun p => Subtype.ext (h p).1, fun p => Subtype.ext (h p).2⟩, k, m, n, fun p => rfl⟩,
    fun p => rfl⟩

lemma act_fix {k m n : ℤ} {p : E3} (hp : p ∈ Om) (h : act k m n p = p) :
    k = 0 ∧ m = 0 ∧ n = 0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hy := (mem_Om.1 hp).1
  have e0 := congrArg (fun q : E3 => q 0) h
  have e1 := congrArg (fun q : E3 => q 1) h
  simp only [act_apply] at e0 e1
  have i0 := congrArg Complex.im e0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at i0
  have c0 : cf k 0 = 1 := by
    have : (cf k 0 - 1) * (p 0).im = 0 := by linear_combination i0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hy.ne'
  have hlt : dl < 1 := by
    unfold dl
    have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hk : k = 0 := by
    simp only [cf, Matrix.cons_val_zero] at c0
    have := (zpow_eq_one_iff_right₀ dl_pos.le hlt.ne).1 c0
    omega
  subst hk
  have t0 := congrArg Complex.re e0
  have t1 := congrArg Complex.re e1
  simp [cf, tr] at t0 t1
  have hn : (n : ℝ) = 0 := by
    have : (n : ℝ) * √2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h h2.ne'
  have hm : (m : ℝ) = 0 := by rw [hn] at t0; linarith
  exact ⟨rfl, by exact_mod_cast hm, by exact_mod_cast hn⟩

lemma continuous_act (k m n : ℤ) : Continuous (act k m n) := by
  unfold act
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

instance : ContinuousConstSMul Gam Om where
  continuous_const_smul g := by
    obtain ⟨k, m, n, h⟩ := Gam_spec g
    refine Continuous.subtype_mk (f := fun p : Om => act k m n p) ?_ (fun p => act_mem p.2)
      |>.congr fun p => Subtype.ext (h p).symm
    exact (continuous_act k m n).comp continuous_subtype_val

instance : IsCancelSMul Gam Om where
  left_cancel' g p q h := smul_left_cancel g h
  right_cancel' g g' p h := by
    have h1 : (g'⁻¹ * g) • p = p := by rw [mul_smul, h, inv_smul_smul]
    obtain ⟨k, m, n, hs⟩ := Gam_spec (g'⁻¹ * g)
    obtain ⟨rfl, rfl, rfl⟩ := act_fix p.2 ((hs p).symm.trans (congrArg _ h1))
    have : g'⁻¹ * g = 1 := by
      apply Subtype.ext; ext1 q
      apply Subtype.ext
      exact (hs q).trans (act_zero _)
    exact (inv_mul_eq_one.1 this).symm

lemma abs_le_cf (k : ℤ) : |(k : ℝ)| ≤ cf k 0 + cf k 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 ≤ dl⁻¹ - 1 := by
    rw [dl_inv]
    have : (1:ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    linarith
  have hd := dl_pos
  have key (j : ℕ) : (j : ℝ) ≤ dl⁻¹ ^ (4 * j) := by
    have h := one_add_mul_le_pow (a := dl⁻¹ - 1) (by linarith) (4 * j)
    rw [add_sub_cancel] at h
    refine le_trans ?_ h
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have p0 := cf_pos k 0
  have p1 := cf_pos k 1
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · have h := key j
    have e : dl⁻¹ ^ (4 * j) = cf j 0 := by
      simp only [cf, Matrix.cons_val_zero, neg_mul, zpow_neg, inv_pow]; norm_cast
    rw [e] at h
    simp only [Int.cast_natCast, Nat.abs_cast]; linarith
  · have h := key j
    have e : dl⁻¹ ^ (4 * j) = cf (-j) 1 := by
      simp only [cf, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, zpow_neg, inv_pow]
      norm_cast
    rw [e] at h
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]; linarith

instance : ProperlyDiscontinuousSMul Gam Om where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have hC := hK.union hL
    have him (i : Fin 3) : Continuous fun p : Om => ((p : E3) i).im :=
      Complex.continuous_im.comp ((by fun_prop : Continuous fun q : E3 => q i).comp
        continuous_subtype_val)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ K ∪ L, ‖(p : E3)‖ ≤ M := by
      obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn
        (f := fun p : Om => (p : E3)) continuous_subtype_val.continuousOn
      exact ⟨M, hM⟩
    obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn
      (f := fun p : Om => (((p : E3) 0).im)⁻¹)
      ((him 0).inv₀ fun p => (mem_Om.1 p.2).1.ne').continuousOn
    have hco (p : Om) (hp : p ∈ K ∪ L) (i : Fin 3) : ‖(p : E3) i‖ ≤ M :=
      (PiLp.norm_apply_le (p : E3) i).trans (hM p hp)
    choose T hT using fun q : ℤ × ℤ × ℤ => Gam_exists q.1 q.2.1 q.2.2
    set N : ℤ := ⌈2 * (M + (M * A) * M) + 2 * (M * A)⌉
    refine ((((Set.finite_Icc (-N) N).prod ((Set.finite_Icc (-N) N).prod
      (Set.finite_Icc (-N) N))).image T)).subset ?_
    rintro g hg
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hg
    obtain ⟨k, m, n, h⟩ := Gam_spec g
    have hp' := hco p (Or.inl hp)
    have hq' := hco (g • p) (Or.inr hq)
    have hAp := hA p (Or.inl hp)
    have hAq := hA (g • p) (Or.inr hq)
    have yp := (mem_Om.1 p.2).1
    have yq := (mem_Om.1 (g • p).2).1
    simp only [norm_inv, Real.norm_of_nonneg yp.le, Real.norm_of_nonneg yq.le] at hAp hAq
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hp' 0)
    have A0 : 0 ≤ A := (inv_nonneg.2 yp.le).trans hAp
    have hy : ((g • p : Om) : E3).ofLp 0 = act k m n p 0 := by rw [h]
    have hy1 : ((g • p : Om) : E3).ofLp 1 = act k m n p 1 := by rw [h]
    simp only [act_apply] at hy hy1
    have hyi := congrArg Complex.im hy
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at hyi
    have c01 : cf k 0 * cf k 1 = 1 := by
      simp only [cf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← zpow_add₀ dl_pos.ne']; simp
    have c0 : cf k 0 ≤ M * A := by
      have e : cf k 0 = (((g • p : Om) : E3).ofLp 0).im * (((p : E3) 0).im)⁻¹ := by
        rw [hyi]; field_simp
      rw [e]
      exact mul_le_mul ((Complex.im_le_norm _).trans (hq' 0)) hAp (inv_nonneg.2 yp.le) M0
    have c1 : cf k 1 ≤ M * A := by
      have e : cf k 1 = ((p : E3) 0).im * ((((g • p : Om) : E3).ofLp 0).im)⁻¹ := by
        rw [hyi, ← div_eq_mul_inv, eq_div_iff (mul_pos (cf_pos k 0) yp).ne']
        linear_combination ((p : E3) 0).im * c01
      rw [e]
      exact mul_le_mul ((Complex.im_le_norm _).trans (hp' 0)) hAq (inv_nonneg.2 yq.le) M0
    have bd (i : Fin 3) (c1 : cf k i ≤ M * A)
        (hy : ((g • p : Om) : E3).ofLp i = (cf k i : ℂ) * (p : E3) i + (tr m n i : ℂ)) :
        |tr m n i| ≤ M + (M * A) * M := by
      have e : (tr m n i : ℂ) = ((g • p : Om) : E3).ofLp i - (cf k i : ℂ) * (p : E3) i := by
        rw [hy]; ring
      rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
      refine (norm_sub_le _ _).trans (add_le_add (hq' i) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cf_pos k i).le]
      exact mul_le_mul c1 (hp' i) (norm_nonneg _) (by positivity)
    have t0 := bd 0 c0 hy
    have t1 := bd 1 c1 hy1
    have hk := abs_le_cf k
    simp only [tr, Matrix.cons_val_zero, Matrix.cons_val_one] at t0 t1
    have hMA : 0 ≤ M * A := by positivity
    have hMAM : 0 ≤ M + M * A * M := by positivity
    have s1 : (1:ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have bk : |(k : ℝ)| ≤ 2 * (M + (M * A) * M) + 2 * (M * A) := by linarith
    have bm : |(m : ℝ)| ≤ 2 * (M + (M * A) * M) + 2 * (M * A) := by
      rw [abs_le] at t0 t1 ⊢; constructor <;> linarith
    have bn : |(n : ℝ)| ≤ 2 * (M + (M * A) * M) + 2 * (M * A) := by
      have h1 : |(n : ℝ) * √2| ≤ 2 * (M + (M * A) * M) + 2 * (M * A) := by
        rw [abs_le] at t0 t1 ⊢; constructor <;> linarith
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < √2)] at h1
      nlinarith [abs_nonneg (n : ℝ)]
    have toN (j : ℤ) (hj : |(j : ℝ)| ≤ 2 * (M + (M * A) * M) + 2 * (M * A)) :
        j ∈ Set.Icc (-N) N := by
      rw [Set.mem_Icc, ← abs_le]
      have := hj.trans (Int.le_ceil _)
      exact_mod_cast this
    refine ⟨(k, m, n), ⟨toN k bk, toN m bm, toN n bn⟩, ?_⟩
    apply Subtype.ext; ext1 q; apply Subtype.ext
    exact (hT (k, m, n) q).trans (h q).symm

end
end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Bilinear forms versus Hermitian matrices -/

def rl (i : Fin 3) : E3 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj i : E3 →L[ℂ] ℂ).restrictScalars ℝ)
def il (i : Fin 3) : E3 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj i : E3 →L[ℂ] ℂ).restrictScalars ℝ)

@[simp] lemma rl_apply (i : Fin 3) (u : E3) : rl i u = (u i).re := rfl
@[simp] lemma il_apply (i : Fin 3) (u : E3) : il i u = (u i).im := rfl

def bil (G : Coefficients 3) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((G z i j).re • ((rl i).smulRight (rl j) + (il i).smulRight (il j)) +
    (G z i j).im • ((rl i).smulRight (il j) - (il i).smulRight (rl j)))

lemma bil_apply (G : Coefficients 3) (z u v : E3) :
    bil G z u v = (∑ i, ∑ j, G z i j * u i * star (v j)).re := by
  simp only [bil, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, rl_apply, il_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma bil_contDiffAt {G : Coefficients 3} (hG : Good G) {z : E3} (hz : z ∈ Om) :
    ContDiffAt ℝ ∞ (bil G) z := by
  have h (i j) : ContDiffAt ℝ ∞ (fun p => G p i j) z :=
    (hG.smooth i j).contDiffAt (Om.isOpen.mem_nhds hz)
  unfold bil
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.add ?_ ?_
  · exact (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.comp z (h i j))
  · exact (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.contDiffAt.comp z
      (Complex.imCLM.contDiff.contDiffAt.comp z (h i j))

lemma bil_I (G : Coefficients 3) (z u v : E3) :
    bil G z (Complex.I • u) (Complex.I • v) = bil G z u v := by
  rw [bil_apply, bil_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
  linear_combination (-G z i j * u i * (starRingEnd ℂ) (v j)) * Complex.I_mul_I

lemma bil_symm {G : Coefficients 3} (hG : Good G) {z : E3} (hz : z ∈ Om) (u v : E3) :
    bil G z u v = bil G z v u := by
  rw [bil_apply, bil_apply, Finset.sum_comm, ← Complex.conj_re, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG.herm z hz i j]; simp; ring

lemma bil_pos {G : Coefficients 3} (hG : Good G) {z : E3} (hz : z ∈ Om) {u : E3} (hu : u ≠ 0) :
    0 < bil G z u u := by
  rw [bil_apply]
  exact hG.pos z hz (fun i => u i) fun h => hu (by ext i; exact congrFun h i)

/-- the linear part of `act`. -/
def Lc (k : ℤ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun p => WithLp.toLp 2 fun i => (cf k i : ℂ) * p i
    map_add' := fun p q => by ext i; simp [mul_add]
    map_smul' := fun c p => by ext i; simp; ring }

@[simp] lemma Lc_apply (k : ℤ) (p : E3) (i : Fin 3) : Lc k p i = (cf k i : ℂ) * p i := rfl

lemma act_hasFDerivAt (k m n : ℤ) (z : E3) : HasFDerivAt (act k m n) (Lc k) z := by
  have h : act k m n = fun p => Lc k p + WithLp.toLp 2 fun i => (tr m n i : ℂ) := by
    funext p; ext i; simp
  rw [h]
  exact (Lc k).hasFDerivAt.add_const _

lemma bil_act {G : Coefficients 3} (hG : Good G) (k m n : ℤ) {z : E3} (hz : z ∈ Om) (u v : E3) :
    bil G (act k m n z) (Lc k u) (Lc k v) = bil G z u v := by
  rw [bil_apply, bil_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hG.inv k m n z hz i j]
  simp
  ring

/-- The matrix of a bilinear form. -/
def coef (Q : E3 →L[ℝ] E3 →L[ℝ] ℝ) (i j : Fin 3) : ℂ :=
  (Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) : ℂ) -
    Complex.I * (Q (Complex.I • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) : ℂ)

lemma coef_bil (G : Coefficients 3) (z : E3) (i j : Fin 3) : coef (bil G z) i j = G z i j := by
  unfold coef
  rw [bil_apply, bil_apply]
  have h1 : (∑ a, ∑ b, G z a b * (EuclideanSpace.single i (1 : ℂ) : E3) a *
      star ((EuclideanSpace.single j (1 : ℂ) : E3) b)) = G z i j := by
    simp [PiLp.single_apply]
  have h2 : (∑ a, ∑ b, G z a b * (Complex.I • EuclideanSpace.single i (1 : ℂ) : E3) a *
      star ((EuclideanSpace.single j (1 : ℂ) : E3) b)) = G z i j * Complex.I := by
    simp [PiLp.single_apply]
  rw [h1, h2]
  apply Complex.ext <;> simp

section
variable {Q : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hI : ∀ u v, Q (Complex.I • u) (Complex.I • v) = Q u v)
include hI

lemma Q_I_right (u v : E3) : Q u (Complex.I • v) = -Q (Complex.I • u) v := by
  rw [← hI u, smul_smul, Complex.I_mul_I]; simp

lemma coef_expand (u v : E3) :
    (∑ i, ∑ j, coef Q i j * u i * star (v j)).re = Q u v := by
  have hd (u : E3) : u = ∑ i, ((u i).re • (EuclideanSpace.single i (1 : ℂ) : E3) +
      (u i).im • (Complex.I • (EuclideanSpace.single i (1 : ℂ) : E3))) := by
    ext a
    simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, PiLp.single_apply]
    fin_cases a <;> simp [Fin.sum_univ_three, Complex.re_add_im]
  conv_rhs => rw [hd u, hd v]
  simp only [map_sum, map_add, map_smul, _root_.sum_apply,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, Complex.re_sum,
    hI, Q_I_right hI]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  try rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [coef, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma coef_herm (hs : ∀ u v, Q u v = Q v u) (i j : Fin 3) : coef Q j i = star (coef Q i j) := by
  unfold coef
  rw [hs _ (EuclideanSpace.single i 1), hs _ (EuclideanSpace.single i 1), Q_I_right hI]
  simp
end

/-! ### Transport of derivatives by the deck group -/

lemma holoD_congr {f g : E3 → ℂ} {z : E3} (h : f =ᶠ[𝓝 z] g) (i : Fin 3) :
    holomorphicDerivative i f z = holomorphicDerivative i g z := by
  simp only [holomorphicDerivative, h.fderiv_eq]

lemma antiD_congr {f g : E3 → ℂ} {z : E3} (h : f =ᶠ[𝓝 z] g) (i : Fin 3) :
    antiholomorphicDerivative i f z = antiholomorphicDerivative i g z := by
  simp only [antiholomorphicDerivative, h.fderiv_eq]

lemma Lc_single (k : ℤ) (i : Fin 3) (c : ℂ) :
    Lc k (EuclideanSpace.single i c) = cf k i • (EuclideanSpace.single i c : E3) := by
  ext a
  simp only [Lc_apply, PiLp.single_apply, PiLp.smul_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma fderiv_act {h : E3 → ℂ} (c : ℂ) (k m n : ℤ) {z : E3}
    (hd : DifferentiableAt ℝ h (act k m n z)) (v : E3) :
    fderiv ℝ (fun y => c * h (act k m n y)) z v = c * fderiv ℝ h (act k m n z) (Lc k v) := by
  have := ((hd.hasFDerivAt.comp z (act_hasFDerivAt k m n z)).const_mul c).fderiv
  have e : fderiv ℝ (fun y => c * h (act k m n y)) z =
      c • (fderiv ℝ h (act k m n z)).comp (Lc k) := this
  rw [e]; rfl

lemma holoD_act {h : E3 → ℂ} (c : ℂ) (k m n : ℤ) {z : E3} (i : Fin 3)
    (hd : DifferentiableAt ℝ h (act k m n z)) :
    holomorphicDerivative i (fun y => c * h (act k m n y)) z =
      c * cf k i * holomorphicDerivative i h (act k m n z) := by
  simp only [holomorphicDerivative, fderiv_act c k m n hd, Lc_single, map_smul, Complex.real_smul]
  ring

lemma antiD_act {h : E3 → ℂ} (c : ℂ) (k m n : ℤ) {z : E3} (i : Fin 3)
    (hd : DifferentiableAt ℝ h (act k m n z)) :
    antiholomorphicDerivative i (fun y => c * h (act k m n y)) z =
      c * cf k i * antiholomorphicDerivative i h (act k m n z) := by
  simp only [antiholomorphicDerivative, fderiv_act c k m n hd, Lc_single, map_smul,
    Complex.real_smul]
  ring

lemma Good.diff {G : Coefficients 3} (hG : Good G) {z : E3} (hz : z ∈ Om) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun p => G p i j) z :=
  (hG.smooth i j).contDiffAt (Om.isOpen.mem_nhds hz)

lemma holoD_contDiffAt {f : E3 → ℂ} {z : E3} (hf : ContDiffAt ℝ ∞ f z) (i : Fin 3) :
    ContDiffAt ℝ ∞ (holomorphicDerivative i f) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  unfold holomorphicDerivative
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const _

lemma kahler_transport {G : Coefficients 3} (hG : Good G) (k m n : ℤ) {z : E3} (hz : z ∈ Om)
    (h : ∀ i j l : Fin 3, holomorphicDerivative i (fun y => G y j l) (act k m n z) =
      holomorphicDerivative j (fun y => G y i l) (act k m n z)) (i j l : Fin 3) :
    holomorphicDerivative i (fun y => G y j l) z = holomorphicDerivative j (fun y => G y i l) z := by
  have e (i j l : Fin 3) : holomorphicDerivative i (fun y => G y j l) z =
      (cf k j : ℂ) * cf k l * cf k i * holomorphicDerivative i (fun y => G y j l) (act k m n z) := by
    rw [← holoD_act (h := fun y => G y j l) _ k m n i
      ((hG.diff (act_mem hz) j l).differentiableAt (by simp))]
    refine holoD_congr ?_ i
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy
    exact (hG.inv k m n y hy j l).symm
  rw [e, e, h]; ring

lemma ftt_transport {G : Coefficients 3} (hG : Good G) (k m n : ℤ) {z : E3} (hz : z ∈ Om)
    (h : 0 < (antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2))
      (act k m n z)).re) :
    0 < (antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2)) z).re := by
  have e : antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2)) z =
      ((cf k 2 * cf k 2 * cf k 2 * cf k 2 : ℝ) : ℂ) *
      antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2)) (act k m n z) := by
    push_cast
    rw [← antiD_act (h := holomorphicDerivative 2 (fun y => G y 2 2)) _ k m n 2
      ((holoD_contDiffAt (hG.diff (act_mem hz) 2 2) 2).differentiableAt (by simp))]
    refine antiD_congr ?_ 2
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy
    rw [← holoD_act (h := fun y => G y 2 2) _ k m n 2
      ((hG.diff (act_mem hy) 2 2).differentiableAt (by simp))]
    refine holoD_congr ?_ 2
    filter_upwards [Om.isOpen.mem_nhds hy] with x hx
    exact (hG.inv k m n x hx 2 2).symm
  rw [e, Complex.re_ofReal_mul]
  have := cf_pos k 2
  positivity

/-! ### The curvature in one coordinate direction -/

lemma antiD_star {f g : E3 → ℂ} {z : E3} (hf : DifferentiableAt ℝ f z)
    (hg : g =ᶠ[𝓝 z] fun y => star (f y)) (i : Fin 3) :
    antiholomorphicDerivative i g z = star (holomorphicDerivative i f z) := by
  rw [antiD_congr hg]
  have h : fderiv ℝ (fun y => star (f y)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [antiholomorphicDerivative, holomorphicDerivative, h]
  simp

open scoped ComplexOrder in
lemma inv_nonneg' {A : Matrix (Fin 3) (Fin 3) ℂ} (hh : ∀ i j, A j i = star (A i j))
    (hp : ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (∑ i, ∑ j, A i j * v i * star (v j)).re)
    (d : Fin 3 → ℂ) : 0 ≤ (∑ q, ∑ p, d q * A⁻¹ q p * star (d p)).re := by
  have hH : A.IsHermitian := by ext i j; exact (hh j i).symm
  have hPD : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    have e : star x ⬝ᵥ A.mulVec x = ∑ i, ∑ j, A i j * star (x i) * star (star (x j)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 := hp (fun i => star (x i)) (fun h => hx (by
      funext i; simpa using congrFun h i))
    rw [← e] at h1
    exact Complex.pos_iff.2 ⟨h1, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  have h := hPD.inv.posSemidef.dotProduct_mulVec_nonneg (star d)
  have e : star (star d) ⬝ᵥ A⁻¹.mulVec (star d) = ∑ q, ∑ p, d q * A⁻¹ q p * star (d p) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e] at h
  exact (Complex.nonneg_iff.1 h).1

lemma ftt_of_hsc {G : Coefficients 3} (hG : Good G) {z : E3} (hz : z ∈ Om)
    (h : ∀ v : E3, v ≠ 0 →
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        chernCurvature G z i j k l * v i * star (v j) * v k * star (v l)).re < 0) :
    0 < (antiholomorphicDerivative 2 (holomorphicDerivative 2 (fun y => G y 2 2)) z).re := by
  have h1 := h (EuclideanSpace.single 2 1) (by
    intro h; have := congrArg (fun q : E3 => q 2) h; simp at this)
  have e : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      chernCurvature G z i j k l * (EuclideanSpace.single 2 (1 : ℂ) : E3) i *
        star ((EuclideanSpace.single 2 (1 : ℂ) : E3) j) *
        (EuclideanSpace.single 2 (1 : ℂ) : E3) k *
        star ((EuclideanSpace.single 2 (1 : ℂ) : E3) l)) = chernCurvature G z 2 2 2 2 := by
    simp [PiLp.single_apply]
  rw [e] at h1
  have h2 := inv_nonneg' (A := G z) (hG.herm z hz) (hG.pos z hz)
    (fun q => holomorphicDerivative 2 (fun y => G y 2 q) z)
  have h3 (p : Fin 3) : antiholomorphicDerivative 2 (fun y => G y p 2) z =
      star (holomorphicDerivative 2 (fun y => G y 2 p) z) := by
    refine antiD_star ((hG.diff hz 2 p).differentiableAt (by simp)) ?_ 2
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy
    exact hG.herm y hy 2 p
  simp only [← h3] at h2
  simp only [chernCurvature, Complex.add_re, Complex.neg_re] at h1
  linarith

/-- A positive definite form on a finite-dimensional space has bounded unit ball. -/
lemma bounded_unit {Q : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hQ : ∀ u, u ≠ 0 → 0 < Q u u) :
    Bornology.IsVonNBounded ℝ {v : E3 | Q v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff]
  have hc : Continuous fun v : E3 => Q v v := by fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn
    ⟨EuclideanSpace.single 0 1, by simp⟩ hc.continuousOn
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hm := hQ u hu0
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(1 / Q u u), fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff]
  apply Real.le_sqrt_of_sq_le
  rcases eq_or_ne v 0 with rfl | hv0
  · simp; exact hm.le
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : Q u u ≤ Q (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
    hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E3) 1 by
      simp [norm_smul, hn.ne'])
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
  have hv' : Q v v < 1 := hv
  rw [le_div_iff₀ hm]
  have : Q u u * ‖v‖ ^ 2 ≤ Q v v := by
    calc _ ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * Q v v)) * ‖v‖ ^ 2 := by gcongr
      _ = _ := by field_simp
  nlinarith

end
end M377
end

section
namespace M377
open OMA.S_mo_377751 Bundle Function
open scoped ContDiff Manifold Topology

noncomputable section
universe u

abbrev Bil := E3 →L[ℝ] E3 →L[ℝ] ℝ

/-- Smooth sections of the bundle of forms over the model space are smooth functions. -/
lemma section_iff {b : E3 → Bil} {z : E3} :
    ContMDiffAt (realModel 3) ((realModel 3).prod 𝓘(ℝ, Bil)) ∞
      (fun y ↦ TotalSpace.mk' Bil
        (E := fun y : E3 ↦ TangentSpace (realModel 3) y →L[ℝ] TangentSpace (realModel 3) y →L[ℝ] ℝ)
        y (b y)) z ↔ ContDiffAt ℝ ∞ b z := by
  have key : (fun x : E3 => (trivializationAt Bil
      (fun y : E3 ↦ TangentSpace (realModel 3) y →L[ℝ] TangentSpace (realModel 3) y →L[ℝ] ℝ) z
      (TotalSpace.mk' Bil x (b x))).2) = b := by
    funext x
    ext v w
    have hm : x ∈ (chartAt (Coordinates 3) z).source := Set.mem_univ x
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.linearMapAt_apply, hm]
    rfl
  have h := contMDiffAt_section_iff (IB := realModel 3) (F := Bil) (n := ∞)
    (E := fun y : E3 ↦ TangentSpace (realModel 3) y →L[ℝ] TangentSpace (realModel 3) y →L[ℝ] ℝ)
    (s := b) z
  have h2 : ContMDiffAt (realModel 3) 𝓘(ℝ, Bil) ∞ (fun x : E3 => (trivializationAt Bil
      (fun y : E3 ↦ TangentSpace (realModel 3) y →L[ℝ] TangentSpace (realModel 3) y →L[ℝ] ℝ) z
      (TotalSpace.mk' Bil x (b x))).2) z ↔ ContMDiffAt (realModel 3) 𝓘(ℝ, Bil) ∞ b z := by
    rw [key]
  exact h.trans (h2.trans contMDiffAt_iff_contDiffAt)

/-! ### The quotient -/

abbrev X0 := MulAction.orbitRel.Quotient Gam Om
abbrev X1 := ULift.{u} X0

def qm (p : Om) : X1.{u} := ULift.up (Quotient.mk _ p)

lemma qm_surj : Surjective qm.{u} := fun ⟨x⟩ => by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
  exact ⟨p, rfl⟩

instance : LocallyCompactSpace Om := Om.isOpen.locallyCompactSpace

lemma qm_lh : IsLocalHomeomorph qm.{u} :=
  (Homeomorph.ulift.symm.isLocalHomeomorph).comp
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Gam) (E := Om)
      |>.isCoveringMap.isLocalHomeomorph)

lemma qm_eq {p q : Om} : qm.{u} p = qm q ↔ ∃ k m n : ℤ, (q : E3) = act k m n p := by
  constructor
  · intro h
    have h' : Quotient.mk (MulAction.orbitRel Gam Om) q = Quotient.mk _ p :=
      (congrArg ULift.down h).symm
    obtain ⟨g, hg⟩ := Quotient.exact h'
    obtain ⟨k, m, n, hs⟩ := Gam_spec g
    refine ⟨k, m, n, ?_⟩
    rw [← hs]; exact congrArg _ hg.symm
  · rintro ⟨k, m, n, h⟩
    obtain ⟨g, hg⟩ := Gam_exists k m n
    refine congrArg ULift.up (Quotient.sound ?_).symm
    exact ⟨g, Subtype.ext ((hg p).trans h.symm)⟩

instance instCh : ChartedSpace E3 X1.{u} :=
  qm_lh.chartedSpaceOfRightInverse (H := E3) (g := surjInv qm_surj) (rightInverse_surjInv qm_surj)

/-- `act` on `Om`. -/
def actO (k m n : ℤ) (p : Om) : Om := ⟨act k m n p, act_mem p.2⟩

lemma act_contDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (k m n : ℤ) {r : WithTop ℕ∞} : ContDiff 𝕜 r (act k m n) := by
  unfold act
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
  refine (contDiff_const.mul ?_).add contDiff_const
  exact (contDiff_piLp_apply (𝕜 := 𝕜) (p := 2) (i := i))

lemma qm_deck {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {r : WithTop ℕ∞}
    (p q : Om) (h : qm.{u} p = qm q) :
    ∃ φ : Om → Om, ContMDiffAt 𝓘(𝕜, E3) 𝓘(𝕜, E3) r φ p ∧ φ p = q ∧ qm.{u} ∘ φ =ᶠ[𝓝 p] qm := by
  obtain ⟨k, m, n, h⟩ := qm_eq.1 h
  refine ⟨actO k m n, ?_, Subtype.ext h.symm, Filter.Eventually.of_forall fun x =>
    (qm_eq.2 ⟨k, m, n, rfl⟩).symm⟩
  have h1 : ContMDiff 𝓘(𝕜, E3) 𝓘(𝕜, E3) r (Subtype.val ∘ actO k m n) :=
    (act_contDiff k m n).contMDiff.comp contMDiff_subtype_val
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (h1 p)

instance : IsManifold (complexModel 3) ω X1.{u} :=
  qm_lh.isManifold_chartedSpaceOfRightInverse (I := complexModel 3) (n := ω) _ qm_deck

instance : IsManifold (realModel 3) ∞ X1.{u} :=
  qm_lh.isManifold_chartedSpaceOfRightInverse (I := realModel 3) (n := ∞) _ qm_deck

lemma qm_ld : IsLocalDiffeomorph (realModel 3) (realModel 3) (∞ + 1) qm.{u} :=
  qm_lh.isLocalDiffeomorph_chartedSpaceOfRightInverse (I := realModel 3) (n := ∞ + 1)
    (rightInverse_surjInv qm_surj) qm_deck

instance : T2Space X1.{u} := Homeomorph.ulift.symm.t2Space
instance : SecondCountableTopology X1.{u} :=
  haveI : SecondCountableTopology X0 := ContinuousConstSMul.secondCountableTopology
  Homeomorph.ulift.secondCountableTopology

end
end M377
end

section
namespace M377
open OMA.S_mo_377751 Bundle Function
open scoped ContDiff Manifold Topology

noncomputable section
universe u

abbrev R3 := realModel 3

def base : Om := ⟨WithLp.toLp 2 ![Complex.I, 0, 0], by rw [mem_Om]; simp⟩

open Classical in
def sg (z : E3) : Om := if h : z ∈ Om then ⟨z, h⟩ else base

lemma sg_val {z : E3} (hz : z ∈ Om) : (sg z : E3) = z := by simp [sg, hz]
lemma sg_coe (p : Om) : sg p = p := Subtype.ext (sg_val p.2)

lemma sg_smooth {z : E3} (hz : z ∈ Om) (r : WithTop ℕ∞) : ContMDiffAt R3 R3 r sg z := by
  have h1 : ContMDiffAt R3 R3 r (Subtype.val ∘ sg) z := by
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy using sg_val hy
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 h1

def dv (p : Om) : E3 →L[ℝ] E3 := mfderiv R3 R3 (Subtype.val : Om → E3) p
def ds (z : E3) : E3 →L[ℝ] E3 := mfderiv R3 R3 sg z

lemma dv_ds {z : E3} (hz : z ∈ Om) (u : E3) : dv (sg z) (ds z u) = u := by
  have h := mfderiv_comp z (I'' := R3) (g := (Subtype.val : Om → E3)) (f := sg) (I := R3)
    (I' := R3) ((contMDiff_subtype_val (n := 1)).mdifferentiable (by simp) _)
    ((sg_smooth hz 1).mdifferentiableAt (by simp))
  have e : (Subtype.val : Om → E3) ∘ sg =ᶠ[𝓝 z] id := by
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy using sg_val hy
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h u).symm

lemma ds_dv (p : Om) (u : E3) : ds p (dv p u) = u := by
  have h := mfderiv_comp p (I'' := R3) (f := (Subtype.val : Om → E3)) (g := sg) (I := R3)
    (I' := R3) ((sg_smooth p.2 1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiable (by simp) _)
  have e : sg ∘ (Subtype.val : Om → E3) = id := funext sg_coe
  rw [e, mfderiv_id] at h
  exact (DFunLike.congr_fun h u).symm

/-- The projection, as a map from the model space. -/
def q (z : E3) : X1.{u} := qm (sg z)

def dqm (p : Om) : E3 →L[ℝ] E3 := mfderiv R3 R3 qm.{u} p
def dq (z : E3) : E3 →L[ℝ] E3 := mfderiv R3 R3 q.{u} z

lemma q_smooth {z : E3} (hz : z ∈ Om) : ContMDiffAt R3 R3 (∞ + 1) q.{u} z :=
  (qm_ld.contMDiff _).comp z (sg_smooth hz _)

lemma dq_eq {z : E3} (hz : z ∈ Om) (u : E3) : dq.{u} z u = dqm.{u} (sg z) (ds z u) := by
  have h := mfderiv_comp z (I'' := R3) (f := sg) (g := qm.{u}) (I := R3)
    (I' := R3) (qm_ld.contMDiff.mdifferentiable (by simp) _)
    ((sg_smooth hz 1).mdifferentiableAt (by simp))
  exact DFunLike.congr_fun h u

lemma dqm_inj (p : Om) : Injective (dqm.{u} p) :=
  (qm_ld.{u}.isInvertible_mfderiv' (by simp) p).injective

lemma q_act (k m n : ℤ) {z : E3} (hz : z ∈ Om) : q.{u} (act k m n z) = q z :=
  (qm_eq.2 ⟨k, m, n, by rw [sg_val hz, sg_val (act_mem hz)]⟩).symm

lemma dq_act (k m n : ℤ) {z : E3} (hz : z ∈ Om) (u : E3) :
    dq.{u} (act k m n z) (Lc k u) = dq.{u} z u := by
  have ha : HasMFDerivAt R3 R3 (act k m n) z (Lc k) := (act_hasFDerivAt k m n z).hasMFDerivAt
  have h := mfderiv_comp z (I'' := R3) (f := act k m n) (g := q.{u}) (I := R3)
    (I' := R3) ((q_smooth (act_mem hz)).mdifferentiableAt (by simp)) ha.mdifferentiableAt
  have e : q.{u} ∘ act k m n =ᶠ[𝓝 z] q := by
    filter_upwards [Om.isOpen.mem_nhds hz] with y hy using q_act k m n hy
  rw [e.mfderiv_eq, ha.mfderiv] at h
  exact (DFunLike.congr_fun h u).symm

lemma chart_symm (p : X1.{u}) {z : E3} (hz : z ∈ (chartAt E3 p).target) :
    z ∈ Om ∧ (chartAt E3 p).symm z = q z := by
  obtain ⟨h1, -⟩ := hz
  set c := chartAt E3 (surjInv qm_surj p) with hc
  have hw : c (c.symm z) = z := c.right_inv h1
  have hv (w : Om) : c w = (w : E3) := rfl
  rw [hv] at hw
  have hz : z ∈ Om := by rw [← hw]; exact (c.symm z).2
  refine ⟨hz, ?_⟩
  have e : c.symm z = sg z := Subtype.ext (hw.trans (sg_val hz).symm)
  change (qm_lh.localInverseAt (surjInv qm_surj p)).symm (c.symm z) = _
  rw [e, qm_lh.localInverseAt_symm]
  rfl

/-- Every point of `Om` can be moved into the target of a chart. -/
lemma to_chart {z : E3} (hz : z ∈ Om) : ∃ (p : X1.{u}) (k m n : ℤ),
    act k m n z ∈ (chartAt E3 p).target := by
  have ht : chartAt E3 (q.{u} z) (q z) ∈ (chartAt E3 (q.{u} z)).target :=
    (chartAt E3 (q.{u} z)).map_source (mem_chart_source E3 _)
  obtain ⟨h1, h2⟩ := chart_symm _ ht
  rw [(chartAt E3 (q.{u} z)).left_inv (mem_chart_source E3 _)] at h2
  obtain ⟨k, m, n, h⟩ := qm_eq.1 h2
  rw [sg_val h1, sg_val hz] at h
  exact ⟨q z, k, m, n, h ▸ ht⟩

/-! ### The metric read on `Om` -/

def pull (g : SmoothMetric (n := 3) (X := X1.{u})) (z : E3) : Bil :=
  (ContinuousLinearMap.precomp ℝ (dq.{u} z)).comp
    ((show Bil from g.inner (q z)).comp (dq.{u} z))

lemma pull_apply (g : SmoothMetric (n := 3) (X := X1.{u})) (z a b : E3) :
    pull g z a b = (show Bil from g.inner (q z)) (dq.{u} z a) (dq.{u} z b) := rfl

lemma metricInChart_eq (g : SmoothMetric (n := 3) (X := X1.{u})) (p : X1.{u}) {z : E3}
    (hz : z ∈ (chartAt E3 p).target) (a b : E3) : metricInChart g p z a b = pull g z a b := by
  have e : ((chartAt E3 p).symm : E3 → X1.{u}) =ᶠ[𝓝 z] q := by
    filter_upwards [(chartAt E3 p).open_target.mem_nhds hz] with y hy using (chart_symm p hy).2
  have aux (x y : X1.{u}) (D D' : E3 →L[ℝ] E3) (h : x = y) (h' : D = D') :
      (show Bil from g.inner x) (D a) (D b) = (show Bil from g.inner y) (D' a) (D' b) := by
    subst h h'; rfl
  exact aux _ _ _ _ e.eq_of_nhds e.mfderiv_eq

lemma hc_eq (g : SmoothMetric (n := 3) (X := X1.{u})) (p : X1.{u}) {z : E3}
    (hz : z ∈ (chartAt E3 p).target) :
    hermitianCoefficients g p z = fun i j => coef (pull g z) i j := by
  funext i j
  simp only [hermitianCoefficients, metricInChart_eq g p hz, coef]

lemma pull_contDiffAt (g : SmoothMetric (n := 3) (X := X1.{u})) {z : E3} (hz : z ∈ Om) :
    ContDiffAt ℝ ∞ (pull g) z :=
  section_iff.1 (g.contMDiffAt_pullback (q_smooth hz))

lemma pull_act (g : SmoothMetric (n := 3) (X := X1.{u})) (k m n : ℤ) {z : E3} (hz : z ∈ Om)
    (a b : E3) : pull g (act k m n z) (Lc k a) (Lc k b) = pull g z a b := by
  rw [pull_apply, pull_apply, dq_act k m n hz, dq_act k m n hz, q_act k m n hz]

lemma pull_symm (g : SmoothMetric (n := 3) (X := X1.{u})) (z a b : E3) :
    pull g z a b = pull g z b a := g.symm _ _ _

lemma pull_pos (g : SmoothMetric (n := 3) (X := X1.{u})) {z : E3} (hz : z ∈ Om) {a : E3}
    (ha : a ≠ 0) : 0 < pull g z a a := by
  refine g.pos _ _ fun h => ha ?_
  have h' : dq.{u} z a = 0 := h
  rw [dq_eq hz, ← map_zero (dqm.{u} (sg z))] at h'
  have := dqm_inj _ h'
  rw [← dv_ds hz a, this, map_zero]

lemma Lc_I (k : ℤ) (a : E3) : Lc k (Complex.I • a) = Complex.I • Lc k a := by
  ext i; simp; ring

lemma pull_I (g : SmoothMetric (n := 3) (X := X1.{u})) (hg : IsHermitian g) {z : E3}
    (hz : z ∈ Om) (a b : E3) : pull g z (Complex.I • a) (Complex.I • b) = pull g z a b := by
  obtain ⟨p, k, m, n, ht⟩ := to_chart.{u} hz
  have := hg p _ ht (Lc k a) (Lc k b)
  rw [metricInChart_eq g p ht, metricInChart_eq g p ht, ← Lc_I, ← Lc_I, pull_act g k m n hz,
    pull_act g k m n hz] at this
  exact this

lemma chern_congr {G G' : Coefficients 3} {z : E3} (h : G =ᶠ[𝓝 z] G') :
    chernCurvature G z = chernCurvature G' z := by
  funext i j k l
  have h1 (a b : Fin 3) : (fun y => G y a b) =ᶠ[𝓝 z] fun y => G' y a b := by
    filter_upwards [h] with y hy; rw [hy]
  have h2 : holomorphicDerivative i (fun y => G y k l) =ᶠ[𝓝 z]
      holomorphicDerivative i (fun y => G' y k l) := by
    filter_upwards [(h1 k l).eventuallyEq_nhds] with y hy using holoD_congr hy i
  simp only [chernCurvature, antiD_congr h2, holoD_congr (h1 _ _), antiD_congr (h1 _ _),
    h.eq_of_nhds]

/-! ### From metrics to matrix fields -/

lemma good_of_metric (g : SmoothMetric (n := 3) (X := X1.{u})) (hg : IsHermitian g) :
    Good fun z => fun i j => coef (pull g z) i j where
  smooth i j z hz := by
    have h := pull_contDiffAt g hz
    have h' (a b : E3) : ContDiffAt ℝ ∞ (fun z => ((pull g z a b : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    exact ((h' _ _).sub (contDiffAt_const.mul (h' _ _))).contDiffWithinAt
  herm z hz i j := coef_herm (pull_I g hg hz) (pull_symm g z) i j
  pos z hz v hv := by
    have h := coef_expand (pull_I g hg hz) (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    simp only at h ⊢
    rw [h]
    exact pull_pos g hz fun h => hv (by funext i; exact congrArg (fun q : E3 => q i) h)
  inv k m n z hz i j := by
    simp only [coef]
    rw [← pull_act g k m n hz, ← pull_act g k m n hz, Lc_I]
    simp only [Lc_single]
    rw [smul_comm Complex.I]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-! ### From matrix fields to metrics -/

def upstairs (G : Coefficients 3) (hG : Good G) : SmoothMetric (n := 3) (X := Om) where
  inner p := (ContinuousLinearMap.precomp ℝ (dv p)).comp ((bil G p).comp (dv p))
  symm p a b := bil_symm hG p.2 _ _
  pos p a ha := bil_pos hG p.2 fun h => ha <| by
    have := ds_dv p a
    rw [show dv p a = 0 from h, map_zero] at this
    exact this.symm
  isVonNBounded p := by
    refine ((bounded_unit fun u hu => bil_pos hG p.2 hu).image (ds p)).subset ?_
    intro a ha
    exact ⟨dv p a, ha, ds_dv p a⟩
  contMDiff p := by
    exact contMDiffAt_bilinearForm_pullback (I := R3) (J := R3) (b := bil G)
      (f := (Subtype.val : Om → E3)) (section_iff.2 (bil_contDiffAt hG p.2))
      contMDiff_subtype_val.contMDiffAt

lemma upstairs_apply (G : Coefficients 3) (hG : Good G) (p : Om) (a b : E3) :
    (show Bil from (upstairs G hG).inner p) a b = bil G p (dv p a) (dv p b) := rfl

lemma upstairs_compat (G : Coefficients 3) (hG : Good G) (p p' : Om) (a b a' b' : E3)
    (h : qm.{u} p = qm p') (h1 : dqm.{u} p a = dqm.{u} p' a') (h2 : dqm.{u} p b = dqm.{u} p' b') :
    (show Bil from (upstairs G hG).inner p) a b =
      (show Bil from (upstairs G hG).inner p') a' b' := by
  obtain ⟨k, m, n, e⟩ := qm_eq.1 h
  have key (a a' : E3) (h : dqm.{u} p a = dqm.{u} p' a') : dv p' a' = Lc k (dv p a) := by
    have e1 : dq.{u} (p : E3) (dv p a) = dqm.{u} p a := by
      rw [dq_eq p.2, ds_dv, sg_coe]
    have e2 : dq.{u} (p' : E3) (dv p' a') = dqm.{u} p' a' := by
      rw [dq_eq p'.2, ds_dv, sg_coe]
    have e3 := dq_act.{u} k m n p.2 (dv p a)
    rw [e1, h, ← e2, ← e, dq_eq p'.2, dq_eq p'.2] at e3
    have := dqm_inj _ e3
    rw [← dv_ds p'.2 (dv p' a'), ← this, dv_ds p'.2]
  rw [upstairs_apply, upstairs_apply, key a a' h1, key b b' h2, e, bil_act hG k m n p.2]

def down (G : Coefficients 3) (hG : Good G) : SmoothMetric (n := 3) (X := X1.{u}) :=
  (upstairs G hG).descend qm_ld qm_surj fun p p' a b a' b' h h1 h2 =>
    upstairs_compat G hG p p' a b a' b' h h1 h2

lemma pull_down (G : Coefficients 3) (hG : Good G) {z : E3} (hz : z ∈ Om) (a b : E3) :
    pull (down.{u} G hG) z a b = bil G z a b := by
  rw [pull_apply, dq_eq hz, dq_eq hz]
  refine ((upstairs G hG).descend_inner_mfderiv_of_eq qm_ld qm_surj _ rfl (ds z a) (ds z b)).trans
    ?_
  refine (upstairs_apply G hG (sg z) _ _).trans ?_
  rw [dv_ds hz, dv_ds hz, sg_val hz]

lemma hc_down (G : Coefficients 3) (hG : Good G) (p : X1.{u}) {z : E3}
    (hz : z ∈ (chartAt E3 p).target) : hermitianCoefficients (down G hG) p z = G z := by
  rw [hc_eq _ p hz]
  funext i j
  rw [← coef_bil G z i j]
  simp only [coef, pull_down G hG (chart_symm p hz).1]

theorem transfer : ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : SecondCountableTopology X) (_ : ChartedSpace E3 X)
    (_ : IsManifold (complexModel 3) ω X) (_ : IsManifold (realModel 3) ∞ X),
    (∀ G, Good G → ∃ g : SmoothMetric (n := 3) (X := X), IsHermitian g ∧
      (KahlerOn G → IsKahler g) ∧ (HSCOn G → HasNegativeHolomorphicSectionalCurvature g)) ∧
    (∀ g : SmoothMetric (n := 3) (X := X), IsHermitian g → ∃ G, Good G ∧
      (IsKahler g → KahlerOn G) ∧ (HasNegativeHolomorphicSectionalCurvature g → FttOn G)) := by
  refine ⟨X1.{u}, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun G hG => ⟨down G hG, ?_, ?_, ?_⟩, fun g hg =>
    ⟨_, good_of_metric g hg, ?_, ?_⟩⟩
  · intro p z hz a b
    have := (chart_symm p hz).1
    rw [metricInChart_eq _ p hz, metricInChart_eq _ p hz, pull_down G hG this,
      pull_down G hG this, bil_I]
  · intro hK
    refine ⟨?_, ?_⟩
    · intro p z hz a b
      have := (chart_symm p hz).1
      rw [metricInChart_eq _ p hz, metricInChart_eq _ p hz, pull_down G hG this,
        pull_down G hG this, bil_I]
    · intro p z hz i j k
      have e (a b : Fin 3) : (fun y => hermitianCoefficients (down.{u} G hG) p y a b) =ᶠ[𝓝 z]
          fun y => G y a b := by
        filter_upwards [(chartAt E3 p).open_target.mem_nhds hz] with y hy
        rw [hc_down G hG p hy]
      rw [holoD_congr (e _ _), holoD_congr (e _ _)]
      exact hK z (chart_symm p hz).1 i j k
  · intro hH p z hz v hv
    have e : hermitianCoefficients (down.{u} G hG) p =ᶠ[𝓝 z] G := by
      filter_upwards [(chartAt E3 p).open_target.mem_nhds hz] with y hy using hc_down G hG p hy
    rw [chern_congr e]
    exact hH z (chart_symm p hz).1 v hv
  · intro hK z hz
    obtain ⟨p, k, m, n, ht⟩ := to_chart.{u} hz
    refine kahler_transport (good_of_metric g hg) k m n hz fun i j l => ?_
    have e (a b : Fin 3) : (fun y => hermitianCoefficients g p y a b) =ᶠ[𝓝 (act k m n z)]
        fun y => coef (pull g y) a b := by
      filter_upwards [(chartAt E3 p).open_target.mem_nhds ht] with y hy
      rw [hc_eq g p hy]
    have := hK.2 p _ ht i j l
    rw [holoD_congr (e _ _), holoD_congr (e _ _)] at this
    exact this
  · intro hH z hz
    obtain ⟨p, k, m, n, ht⟩ := to_chart.{u} hz
    refine ftt_transport (good_of_metric g hg) k m n hz
      (ftt_of_hsc (good_of_metric g hg) (act_mem hz) fun v hv => ?_)
    have e : hermitianCoefficients g p =ᶠ[𝓝 (act k m n z)]
        fun z => fun i j => coef (pull g z) i j := by
      filter_upwards [(chartAt E3 p).open_target.mem_nhds ht] with y hy using hc_eq g p hy
    rw [← chern_congr e]
    exact hH p _ ht v hv

end
end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold

noncomputable section
namespace K

/-- `D = 1 + |t|² √y`. -/
def D (y a b : ℝ) : ℝ := 1 + (a ^ 2 + b ^ 2) * √y

lemma D_pos (y a b : ℝ) : 0 < D y a b := by unfold D; positivity

def h00 (y v a b : ℝ) : ℝ :=
  3 / y ^ 2 + v ^ 2 / 2 + 3 / (16 * y ^ 2 * D y a b) - 1 / (16 * y ^ 2 * D y a b ^ 2)
def q (y a b : ℝ) : ℝ := 1 / (4 * √y * D y a b ^ 2)
def h22 (y a b : ℝ) : ℝ := √y / D y a b ^ 2

/-- Coefficients of `i∂∂̄(-C log y + y²v² + log(1+|t|²√y))`. -/
def Mf (y v a b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(h00 y v a b : ℂ), ((y * v : ℝ) : ℂ), ((b * q y a b : ℝ) : ℂ) - ((a * q y a b : ℝ) : ℂ) * Complex.I;
     ((y * v : ℝ) : ℂ), ((y ^ 2 / 2 : ℝ) : ℂ), 0;
     ((b * q y a b : ℝ) : ℂ) + ((a * q y a b : ℝ) : ℂ) * Complex.I, 0, (h22 y a b : ℂ)]

def G : Coefficients 3 := fun p => Mf (p 0).im (p 1).im (p 2).re (p 2).im

lemma cim (i : Fin 3) : ContDiff ℝ ∞ fun p : E3 => (p i).im :=
  Complex.imCLM.contDiff.comp (by fun_prop)
lemma cre (i : Fin 3) : ContDiff ℝ ∞ fun p : E3 => (p i).re :=
  Complex.reCLM.contDiff.comp (by fun_prop)

lemma csqrt : ContDiffOn ℝ ∞ (fun p : E3 => √(p 0).im) Om :=
  (cim 0).contDiffOn.sqrt fun p hp => (mem_Om.1 hp).1.ne'

lemma cD : ContDiffOn ℝ ∞ (fun p : E3 => D (p 0).im (p 2).re (p 2).im) Om :=
  contDiffOn_const.add ((((cre 2).pow 2).add ((cim 2).pow 2)).contDiffOn.mul csqrt)

lemma ch00 : ContDiffOn ℝ ∞ (fun p : E3 => h00 (p 0).im (p 1).im (p 2).re (p 2).im) Om := by
  have hy : ∀ p ∈ (Om : Set E3), (p 0).im ≠ 0 := fun p hp => (mem_Om.1 hp).1.ne'
  have hD : ∀ p : E3, D (p 0).im (p 2).re (p 2).im ≠ 0 := fun p => (D_pos _ _ _).ne'
  have cy := (cim 0).contDiffOn (s := (Om : Set E3))
  have cv := (cim 1).contDiffOn (s := (Om : Set E3))
  refine ((((contDiffOn_const.div (cy.pow 2) ?_).add ((cv.pow 2).div_const 2)).add
    (contDiffOn_const.div ((contDiffOn_const.mul (cy.pow 2)).mul cD) ?_)).sub
    (contDiffOn_const.div ((contDiffOn_const.mul (cy.pow 2)).mul (cD.pow 2)) ?_)) <;>
  · intro p hp
    have := hy p hp
    have := hD p
    positivity

lemma cq : ContDiffOn ℝ ∞ (fun p : E3 => q (p 0).im (p 2).re (p 2).im) Om := by
  refine contDiffOn_const.div ((contDiffOn_const.mul csqrt).mul (cD.pow 2)) fun p hp => ?_
  have := Real.sqrt_pos.2 (mem_Om.1 hp).1
  have := D_pos (p 0).im (p 2).re (p 2).im
  positivity

lemma ch22 : ContDiffOn ℝ ∞ (fun p : E3 => h22 (p 0).im (p 2).re (p 2).im) Om :=
  csqrt.div (cD.pow 2) fun p _ => (pow_pos (D_pos _ _ _) 2).ne'

lemma ofR {f : E3 → ℝ} (h : ContDiffOn ℝ ∞ f Om) : ContDiffOn ℝ ∞ (fun p => (f p : ℂ)) Om :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn h

lemma smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (fun p => G p i j) Om := by
  have cy := (cim 0).contDiffOn (s := (Om : Set E3))
  have cv := (cim 1).contDiffOn (s := (Om : Set E3))
  have ca := (cre 2).contDiffOn (s := (Om : Set E3))
  have cb := (cim 2).contDiffOn (s := (Om : Set E3))
  fin_cases i <;> fin_cases j
  · exact ofR ch00
  · exact ofR (cy.mul cv)
  · exact (ofR (cb.mul cq)).sub ((ofR (ca.mul cq)).mul contDiffOn_const)
  · exact ofR (cy.mul cv)
  · exact ofR ((cy.pow 2).div_const 2)
  · exact contDiffOn_const
  · exact (ofR (cb.mul cq)).add ((ofR (ca.mul cq)).mul contDiffOn_const)
  · exact contDiffOn_const
  · exact ofR ch22

lemma herm (p : E3) (i j : Fin 3) : G p j i = star (G p i j) := by
  fin_cases i <;> fin_cases j <;> simp [G, Mf, Complex.conj_ofReal, sub_eq_add_neg]

lemma pos {p : E3} (hp : p ∈ Om) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    0 < (∑ i, ∑ j, G p i j * v i * star (v j)).re := by
  obtain ⟨hy, hs⟩ := mem_Om.1 hp
  obtain ⟨r, hr, hry⟩ : ∃ r : ℝ, 0 < r ∧ (p 0).im = r ^ 2 :=
    ⟨√(p 0).im, Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩
  rw [hry] at hs
  have hsq : (r ^ 2 * (p 1).im) ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hs two_ne_zero
  have hsr : √(r ^ 2) = r := Real.sqrt_sq hr.le
  have hD := D_pos (r ^ 2) (p 2).re (p 2).im
  have hDe : D (r ^ 2) (p 2).re (p 2).im = 1 + ((p 2).re ^ 2 + (p 2).im ^ 2) * r := by
    simp [D, hsr]
  simp only [G, hry]
  set w := (p 1).im
  set a := (p 2).re
  set b := (p 2).im
  set d := D (r ^ 2) a b
  have hd1 : 1 ≤ d := by rw [hDe]; nlinarith [mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) hr.le]
  have key : (∑ i, ∑ j, Mf (r ^ 2) w a b i j * v i * star (v j)).re =
      ((r ^ 2 * (v 1).re + 2 * w * (v 0).re) ^ 2 + (r ^ 2 * (v 1).im + 2 * w * (v 0).im) ^ 2) / 2
      + r / d ^ 2 * (((v 2).re + (b * (v 0).re + a * (v 0).im) / (4 * r ^ 2)) ^ 2
          + ((v 2).im + (b * (v 0).im - a * (v 0).re) / (4 * r ^ 2)) ^ 2)
      + (3 - 3 / 2 * (r ^ 2 * w) ^ 2 + 1 / (8 * d)) / r ^ 4 * ((v 0).re ^ 2 + (v 0).im ^ 2) := by
    simp only [Fin.sum_univ_three, Mf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, Complex.star_def,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im, h00, q, h22, hsr]
    have hd0 : d ≠ 0 := hD.ne'
    simp only [show D (r ^ 2) a b = d from rfl]
    clear_value d
    field_simp
    rw [hDe]
    ring
  rw [key]
  have hc : 0 < (3 - 3 / 2 * (r ^ 2 * w) ^ 2 + 1 / (8 * d)) / r ^ 4 := by
    have : 0 < 1 / (8 * d) := by positivity
    apply div_pos _ (by positivity)
    linarith
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := fun h2 => hv (by ext i; fin_cases i <;> simp [h0, h1, h2])
      have : 0 < (v 2).re ^ 2 + (v 2).im ^ 2 := by
        have := Complex.normSq_pos.2 h2
        rw [Complex.normSq_apply] at this; linarith
      simp only [h0, h1, Complex.zero_re, Complex.zero_im]
      have h3 : 0 < r / d ^ 2 := by positivity
      have := mul_pos h3 this
      simpa using this
    · have : 0 < (v 1).re ^ 2 + (v 1).im ^ 2 := by
        have := Complex.normSq_pos.2 h1
        rw [Complex.normSq_apply] at this; linarith
      have h4 : 0 < ((r ^ 2 * (v 1).re + 2 * w * (v 0).re) ^ 2 + (r ^ 2 * (v 1).im + 2 * w * (v 0).im) ^ 2) / 2 := by
        have h5 : 0 < r ^ 4 * ((v 1).re ^ 2 + (v 1).im ^ 2) := by positivity
        simp only [h0, Complex.zero_re, Complex.zero_im]
        nlinarith
      positivity
  · have : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      have := Complex.normSq_pos.2 h0
      rw [Complex.normSq_apply] at this; linarith
    have := mul_pos hc this
    positivity

lemma inv (k m n : ℤ) {p : E3} (hp : p ∈ Om) (i j : Fin 3) :
    (cf k i : ℂ) * cf k j * G (act k m n p) i j = G p i j := by
  obtain ⟨hy, -⟩ := mem_Om.1 hp
  obtain ⟨r, hr, hry⟩ : ∃ r : ℝ, 0 < r ∧ (p 0).im = r ^ 2 :=
    ⟨√(p 0).im, Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩
  obtain ⟨e, he, hek⟩ : ∃ e : ℝ, 0 < e ∧ dl ^ k = e := ⟨_, zpow_pos dl_pos k, rfl⟩
  have e0 : cf k 0 = (e ^ 4)⁻¹ := by
    simp only [cf, Matrix.cons_val_zero]
    rw [← hek, ← zpow_natCast, ← zpow_mul, ← zpow_neg]; congr 1; push_cast; ring
  have e1 : cf k 1 = e ^ 4 := by
    simp only [cf, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hek, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have e2 : cf k 2 = e := by simp [cf, hek]
  have t2 : tr m n 2 = 0 := by simp [tr]
  have aim (i : Fin 3) : (act k m n p i).im = cf k i * (p i).im := by simp
  have are (i : Fin 3) : (act k m n p i).re = cf k i * (p i).re + tr m n i := by simp
  have a0 : (act k m n p 0).im = (r / e ^ 2) ^ 2 := by rw [aim, e0, hry]; field_simp
  have a1 : (act k m n p 1).im = e ^ 4 * (p 1).im := by rw [aim, e1]
  have a2 : (act k m n p 2).re = e * (p 2).re := by rw [are, e2, t2, add_zero]
  have a3 : (act k m n p 2).im = e * (p 2).im := by rw [aim, e2]
  have s1 : √((r / e ^ 2) ^ 2) = r / e ^ 2 := Real.sqrt_sq (by positivity)
  have s2 : √(r ^ 2) = r := Real.sqrt_sq hr.le
  have hDD : D ((r / e ^ 2) ^ 2) (e * (p 2).re) (e * (p 2).im) = D (r ^ 2) (p 2).re (p 2).im := by
    simp only [D, s1, s2]; field_simp
  have hD := (D_pos (r ^ 2) (p 2).re (p 2).im).ne'
  simp only [G, a0, a1, a2, a3, hry]
  have E0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have R0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have D0 : (D (r ^ 2) (p 2).re (p 2).im : ℂ) ≠ 0 := by exact_mod_cast hD
  fin_cases i <;> fin_cases j <;>
    simp [Mf, e0, e1, e2, h00, q, h22, hDD, s1, s2] <;> field_simp

end K
end
end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold

noncomputable section
namespace K

/-! ### Kähler identities -/

lemma holD_eq {f : E3 → ℂ} {p : E3} {i : Fin 3} {d1 d2 : ℂ} (hf : DifferentiableAt ℝ f p)
    (h1 : HasDerivAt (fun s : ℝ => f (p + s • EuclideanSpace.single i 1)) d1 0)
    (h2 : HasDerivAt (fun s : ℝ => f (p + s • EuclideanSpace.single i Complex.I)) d2 0) :
    holomorphicDerivative i f p = (d1 - Complex.I * d2) / 2 := by
  have key (e : E3) : HasDerivAt (fun s : ℝ => f (p + s • e)) (fderiv ℝ f p e) 0 :=
    hf.hasFDerivAt.hasLineDerivAt e
  simp only [holomorphicDerivative]
  rw [(key _).unique h1, (key _).unique h2]

variable {p : E3} (hp : p ∈ Om)
include hp

lemma diffG (j k : Fin 3) : DifferentiableAt ℝ (fun y => G y j k) p :=
  ((smooth j k).contDiffAt (Om.isOpen.mem_nhds hp)).differentiableAt (by simp)

lemma d0 {j k : Fin 3} {d : ℂ}
    (h : HasDerivAt (fun s : ℝ => Mf ((p 0).im + s) (p 1).im (p 2).re (p 2).im j k) d 0) :
    holomorphicDerivative 0 (fun y => G y j k) p = -Complex.I * d / 2 := by
  rw [holD_eq (diffG hp j k) (d1 := 0) (d2 := d)]
  · ring
  · simpa [G] using hasDerivAt_const (0 : ℝ) (G p j k)
  · simpa [G] using h

lemma d1 {j k : Fin 3} {d : ℂ}
    (h : HasDerivAt (fun s : ℝ => Mf (p 0).im ((p 1).im + s) (p 2).re (p 2).im j k) d 0) :
    holomorphicDerivative 1 (fun y => G y j k) p = -Complex.I * d / 2 := by
  rw [holD_eq (diffG hp j k) (d1 := 0) (d2 := d)]
  · ring
  · simpa [G] using hasDerivAt_const (0 : ℝ) (G p j k)
  · simpa [G] using h

lemma d2 {j k : Fin 3} {da db : ℂ}
    (ha : HasDerivAt (fun s : ℝ => Mf (p 0).im (p 1).im ((p 2).re + s) (p 2).im j k) da 0)
    (hb : HasDerivAt (fun s : ℝ => Mf (p 0).im (p 1).im (p 2).re ((p 2).im + s) j k) db 0) :
    holomorphicDerivative 2 (fun y => G y j k) p = (da - Complex.I * db) / 2 := by
  rw [holD_eq (diffG hp j k) (d1 := da) (d2 := db)]
  · simpa [G] using ha
  · simpa [G] using hb

omit hp in
lemma lin (c : ℝ) : HasDerivAt (fun s : ℝ => c + s) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add c

theorem k010 : holomorphicDerivative 0 (fun y => G y 1 0) p
    = holomorphicDerivative 1 (fun y => G y 0 0) p := by
  rw [d0 hp (d := (((p 1).im : ℝ) : ℂ)), d1 hp (d := (((p 1).im : ℝ) : ℂ))]
  · have := ((((lin (p 1).im).pow 2).div_const 2).const_add (3 / (p 0).im ^ 2)).add_const
      (3 / (16 * (p 0).im ^ 2 * D (p 0).im (p 2).re (p 2).im)) |>.sub_const
      (1 / (16 * (p 0).im ^ 2 * D (p 0).im (p 2).re (p 2).im ^ 2)) |>.ofReal_comp
    refine this.congr_deriv ?_
    simp
  · refine ((lin (p 0).im).mul_const (p 1).im).ofReal_comp.congr_deriv ?_
    simp

theorem k011 : holomorphicDerivative 0 (fun y => G y 1 1) p
    = holomorphicDerivative 1 (fun y => G y 0 1) p := by
  rw [d0 hp (d := (((p 0).im : ℝ) : ℂ)), d1 hp (d := (((p 0).im : ℝ) : ℂ))]
  · refine ((lin (p 1).im).const_mul (p 0).im).ofReal_comp.congr_deriv ?_
    simp
  · refine (((lin (p 0).im).pow 2).div_const 2).ofReal_comp.congr_deriv ?_
    simp

omit hp in
lemma dsq {y : ℝ} (hy : 0 < y) : HasDerivAt (fun s : ℝ => √(y + s)) (1 / (2 * √y)) 0 := by
  have := (lin y).sqrt (by simpa using hy.ne')
  simpa using this

omit hp in
lemma dDy {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    HasDerivAt (fun s : ℝ => D (y + s) a b) ((a ^ 2 + b ^ 2) * (1 / (2 * √y))) 0 :=
  ((dsq hy).const_mul _).const_add 1

omit hp in
lemma dDa (y a b : ℝ) : HasDerivAt (fun s : ℝ => D y (a + s) b) (2 * a * √y) 0 := by
  refine ((((lin a).pow 2).add_const (b ^ 2)).mul_const (√y)).const_add 1 |>.congr_deriv ?_
  simp

omit hp in
lemma dDb (y a b : ℝ) : HasDerivAt (fun s : ℝ => D y a (b + s)) (2 * b * √y) 0 := by
  refine ((((lin b).pow 2).const_add (a ^ 2)).mul_const (√y)).const_add 1 |>.congr_deriv ?_
  simp

omit hp in
/-- `h00` as a function of `D`. -/
lemma dh00 {y v D0 D' : ℝ} {f : ℝ → ℝ} (hy : 0 < y) (hD : 0 < D0) (hf0 : f 0 = D0)
    (h : HasDerivAt f D' 0) :
    HasDerivAt (fun s => 3 / y ^ 2 + v ^ 2 / 2 + 3 / (16 * y ^ 2 * f s) - 1 / (16 * y ^ 2 * f s ^ 2))
      (D' * (2 - 3 * D0) / (16 * y ^ 2 * D0 ^ 3)) 0 := by
  have h1 : 16 * y ^ 2 * f 0 ≠ 0 := by rw [hf0]; positivity
  have h2 : 16 * y ^ 2 * f 0 ^ 2 ≠ 0 := by rw [hf0]; positivity
  refine (((hasDerivAt_const 0 3).div (h.const_mul (16 * y ^ 2)) h1).const_add _).sub
    ((hasDerivAt_const 0 1).div ((h.pow 2).const_mul (16 * y ^ 2)) h2) |>.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, hf0]
  field_simp
  push_cast
  ring

omit hp in
/-- derivative of `(4 √y D²)⁻¹` when `y` is fixed. -/
lemma dqt {y D0 D' : ℝ} {f : ℝ → ℝ} (hy : 0 < y) (hD : 0 < D0) (hf0 : f 0 = D0)
    (h : HasDerivAt f D' 0) :
    HasDerivAt (fun s => 1 / (4 * √y * f s ^ 2)) (-D' / (2 * √y * D0 ^ 3)) 0 := by
  have hr := Real.sqrt_pos.2 hy
  have h2 : 4 * √y * f 0 ^ 2 ≠ 0 := by rw [hf0]; positivity
  refine ((hasDerivAt_const 0 1).div ((h.pow 2).const_mul (4 * √y)) h2) |>.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, hf0]
  field_simp
  push_cast
  ring

omit hp in
lemma dqy {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    HasDerivAt (fun s => q (y + s) a b)
      (-(1 + 3 * (a ^ 2 + b ^ 2) * √y) / (8 * √y ^ 3 * D y a b ^ 3)) 0 := by
  have hr := Real.sqrt_pos.2 hy
  have hD := D_pos y a b
  have h2 : 4 * √(y + 0) * D (y + 0) a b ^ 2 ≠ 0 := by rw [add_zero]; positivity
  refine ((hasDerivAt_const 0 1).div (((dsq hy).const_mul 4).mul ((dDy hy a b).pow 2)) h2)
    |>.congr_deriv ?_
  simp only [add_zero, Pi.pow_apply, Pi.mul_apply]
  field_simp
  simp only [D]
  push_cast
  ring

omit hp in
lemma dh22 {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    HasDerivAt (fun s => h22 (y + s) a b)
      ((1 - (a ^ 2 + b ^ 2) * √y) / (2 * √y * D y a b ^ 3)) 0 := by
  have hr := Real.sqrt_pos.2 hy
  have hD := D_pos y a b
  have h2 : D (y + 0) a b ^ 2 ≠ 0 := by rw [add_zero]; positivity
  refine ((dsq hy).div ((dDy hy a b).pow 2) h2) |>.congr_deriv ?_
  simp only [add_zero, Pi.pow_apply, Pi.mul_apply]
  field_simp
  simp only [D]
  push_cast
  ring

omit hp in
lemma alg1 {a b X A B : ℝ} (h1 : a * X = A) (h2 : b * X = B) :
    -Complex.I * (((b * X : ℝ) : ℂ) + ((a * X : ℝ) : ℂ) * Complex.I) / 2 = ((A : ℂ) - Complex.I * B) / 2 := by
  subst h1 h2
  push_cast
  linear_combination (-(a * X : ℂ) / 2) * Complex.I_sq

omit hp in
lemma alg2 {a b X1 X2 Q d : ℝ} (h1 : b * X1 = a * X2) (h2 : d = 2 * Q + a * X1 + b * X2) :
    -Complex.I * (d : ℂ) / 2 =
      ((((b * X1 : ℝ) : ℂ) - ((1 * Q + (a + 0) * X1 : ℝ) : ℂ) * Complex.I)
        - Complex.I * (((1 * Q + (b + 0) * X2 : ℝ) : ℂ) - ((a * X2 : ℝ) : ℂ) * Complex.I)) / 2 := by
  rw [h1, h2]
  push_cast
  linear_combination (-(a * X2 : ℂ) / 2) * Complex.I_sq

theorem k020 : holomorphicDerivative 0 (fun y => G y 2 0) p
    = holomorphicDerivative 2 (fun y => G y 0 0) p := by
  have hy := (mem_Om.1 hp).1
  have hr := Real.sqrt_pos.2 hy
  have hD := D_pos (p 0).im (p 2).re (p 2).im
  have e1 := dqy hy (p 2).re (p 2).im
  have f1 := (e1.const_mul (p 2).im).ofReal_comp.add
    ((e1.const_mul (p 2).re).ofReal_comp.mul_const Complex.I)
  have f2 := (dh00 (v := (p 1).im) hy hD (by simp) (dDa (p 0).im (p 2).re (p 2).im)).ofReal_comp
  have f3 := (dh00 (v := (p 1).im) hy hD (by simp) (dDb (p 0).im (p 2).re (p 2).im)).ofReal_comp
  rw [d0 hp (j := 2) (k := 0) f1, d2 hp (j := 0) (k := 0) f2 f3]
  have hs := Real.sq_sqrt hy.le
  have h4 : (p 0).im ^ 2 = √(p 0).im ^ 4 := by rw [← hs]; simp only [Real.sqrt_sq hr.le]; ring
  apply alg1
  · rw [h4]; field_simp; simp only [D]; ring
  · rw [h4]; field_simp; simp only [D]; ring

theorem k022 : holomorphicDerivative 0 (fun y => G y 2 2) p
    = holomorphicDerivative 2 (fun y => G y 0 2) p := by
  have hy := (mem_Om.1 hp).1
  have hr := Real.sqrt_pos.2 hy
  have hD := D_pos (p 0).im (p 2).re (p 2).im
  have e1 := dqt hy hD (by simp) (dDa (p 0).im (p 2).re (p 2).im)
  have e2 := dqt hy hD (by simp) (dDb (p 0).im (p 2).re (p 2).im)
  have f1 := (e1.const_mul (p 2).im).ofReal_comp.sub
    (((lin (p 2).re).mul e1).ofReal_comp.mul_const Complex.I)
  have f2 := ((lin (p 2).im).mul e2).ofReal_comp.sub
    ((e2.const_mul (p 2).re).ofReal_comp.mul_const Complex.I)
  rw [d0 hp (j := 2) (k := 2) (dh22 hy _ _).ofReal_comp, d2 hp (j := 0) (k := 2) f1 f2]
  simp only [add_zero (p 2).re, add_zero (p 2).im]
  have := alg2 (a := (p 2).re) (b := (p 2).im)
    (X1 := -(2 * (p 2).re * √(p 0).im) / (2 * √(p 0).im * D (p 0).im (p 2).re (p 2).im ^ 3))
    (X2 := -(2 * (p 2).im * √(p 0).im) / (2 * √(p 0).im * D (p 0).im (p 2).re (p 2).im ^ 3))
    (Q := 1 / (4 * √(p 0).im * D (p 0).im (p 2).re (p 2).im ^ 2))
    (d := (1 - ((p 2).re ^ 2 + (p 2).im ^ 2) * √(p 0).im) /
      (2 * √(p 0).im * D (p 0).im (p 2).re (p 2).im ^ 3)) (by ring)
      (by field_simp; simp only [D]; ring)
  simpa only [add_zero] using this

theorem kahler (i j k : Fin 3) : holomorphicDerivative i (fun y => G y j k) p
    = holomorphicDerivative j (fun y => G y i k) p := by
  have z0 {j k : Fin 3} (h : ∀ s : ℝ, Mf ((p 0).im + s) (p 1).im (p 2).re (p 2).im j k = Mf (p 0).im (p 1).im (p 2).re (p 2).im j k) :
      holomorphicDerivative 0 (fun y => G y j k) p = 0 := by
    rw [d0 hp (d := 0) (by simpa only [h] using hasDerivAt_const (0 : ℝ) _)]; simp
  have z1 {j k : Fin 3} (h : ∀ s : ℝ, Mf (p 0).im ((p 1).im + s) (p 2).re (p 2).im j k = Mf (p 0).im (p 1).im (p 2).re (p 2).im j k) :
      holomorphicDerivative 1 (fun y => G y j k) p = 0 := by
    rw [d1 hp (d := 0) (by simpa only [h] using hasDerivAt_const (0 : ℝ) _)]; simp
  have z2 {j k : Fin 3} (h : ∀ s u : ℝ, Mf (p 0).im (p 1).im s u j k = Mf (p 0).im (p 1).im (p 2).re (p 2).im j k) :
      holomorphicDerivative 2 (fun y => G y j k) p = 0 := by
    rw [d2 hp (da := 0) (db := 0) (by simpa only [h] using hasDerivAt_const (0 : ℝ) _)
      (by simpa only [h] using hasDerivAt_const (0 : ℝ) _)]; simp
  have a2 : holomorphicDerivative 0 (fun y => G y 1 2) p = holomorphicDerivative 1 (fun y => G y 0 2) p := by
    rw [z0 fun s => by simp [Mf], z1 fun s => by simp [Mf]]
  have a3 : holomorphicDerivative 0 (fun y => G y 2 1) p = holomorphicDerivative 2 (fun y => G y 0 1) p := by
    rw [z0 fun s => by simp [Mf], z2 fun s u => by simp [Mf]]
  have a4 (k : Fin 3) : holomorphicDerivative 1 (fun y => G y 2 k) p = holomorphicDerivative 2 (fun y => G y 1 k) p := by
    fin_cases k
    · exact (z1 fun s => by simp [Mf]).trans (z2 fun s u => by simp [Mf]).symm
    · exact (z1 fun s => by simp [Mf]).trans (z2 fun s u => by simp [Mf]).symm
    · exact (z1 fun s => by simp [Mf]).trans (z2 fun s u => by simp [Mf]).symm
  have b1 (k : Fin 3) : holomorphicDerivative 0 (fun y => G y 1 k) p = holomorphicDerivative 1 (fun y => G y 0 k) p := by
    fin_cases k
    exacts [k010 hp, k011 hp, a2]
  have b2 (k : Fin 3) : holomorphicDerivative 0 (fun y => G y 2 k) p = holomorphicDerivative 2 (fun y => G y 0 k) p := by
    fin_cases k
    exacts [k020 hp, a3, k022 hp]
  fin_cases i <;> fin_cases j
  exacts [rfl, b1 k, b2 k, (b1 k).symm, rfl, a4 k, (b2 k).symm, (a4 k).symm, rfl]

end K

theorem exK : ∃ G : Coefficients 3, Good G ∧ KahlerOn G :=
  ⟨K.G, ⟨K.smooth, fun p _ => K.herm p, fun _ hp => K.pos hp, fun k m n _ hp => K.inv k m n hp⟩,
    fun _ hp => K.kahler hp⟩

end
end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold Topology

noncomputable section

/-- First-order Wirtinger data of `f` at `p`. -/
structure W (f : E3 → ℂ) (d db : Fin 3 → ℂ) (p : E3) : Prop where
  diff : DifferentiableAt ℝ f p
  h1 : ∀ i, holomorphicDerivative i f p = d i
  h2 : ∀ i, antiholomorphicDerivative i f p = db i

namespace W
variable {f g : E3 → ℂ} {d db e eb : Fin 3 → ℂ} {p : E3}

lemma congr_f (h : W f d db p) (hg : g =ᶠ[𝓝 p] f) : W g d db p := by
  refine ⟨h.diff.congr_of_eventuallyEq hg, fun i => ?_, fun i => ?_⟩
  · rw [← h.h1 i]; simp only [holomorphicDerivative, hg.fderiv_eq]
  · rw [← h.h2 i]; simp only [antiholomorphicDerivative, hg.fderiv_eq]

lemma congr_d (h : W f d db p) (h1 : ∀ i, d i = e i) (h2 : ∀ i, db i = eb i) : W f e eb p :=
  ⟨h.diff, fun i => (h.h1 i).trans (h1 i), fun i => (h.h2 i).trans (h2 i)⟩

lemma const (c : ℂ) : W (fun _ => c) (fun _ => 0) (fun _ => 0) p := by
  refine ⟨differentiableAt_const c, fun i => ?_, fun i => ?_⟩ <;>
    simp [holomorphicDerivative, antiholomorphicDerivative]

lemma add (hf : W f d db p) (hg : W g e eb p) :
    W (fun q => f q + g q) (fun i => d i + e i) (fun i => db i + eb i) p := by
  refine ⟨hf.diff.add hg.diff, fun i => ?_, fun i => ?_⟩
  · rw [← hf.h1, ← hg.h1]
    simp only [holomorphicDerivative, fderiv_fun_add hf.diff hg.diff,
      add_apply]
    ring
  · rw [← hf.h2, ← hg.h2]
    simp only [antiholomorphicDerivative, fderiv_fun_add hf.diff hg.diff,
      add_apply]
    ring

lemma mul (hf : W f d db p) (hg : W g e eb p) :
    W (fun q => f q * g q) (fun i => d i * g p + f p * e i)
      (fun i => db i * g p + f p * eb i) p := by
  refine ⟨hf.diff.mul hg.diff, fun i => ?_, fun i => ?_⟩
  · rw [← hf.h1, ← hg.h1]
    simp only [holomorphicDerivative, fderiv_fun_mul hf.diff hg.diff,
      add_apply, smul_apply, smul_eq_mul]
    ring
  · rw [← hf.h2, ← hg.h2]
    simp only [antiholomorphicDerivative, fderiv_fun_mul hf.diff hg.diff,
      add_apply, smul_apply, smul_eq_mul]
    ring

lemma cmul (c : ℂ) (hf : W f d db p) :
    W (fun q => c * f q) (fun i => c * d i) (fun i => c * db i) p :=
  ((const c).mul hf).congr_d (fun i => by simp) (fun i => by simp)

/-- Composition of a real-valued function with a real function. -/
lemma comp_real {u : E3 → ℝ} {φ : ℝ → ℝ} {φ' : ℝ}
    (hu : W (fun q => (u q : ℂ)) d db p) (hφ : HasDerivAt φ φ' (u p)) :
    W (fun q => ((φ (u q) : ℝ) : ℂ)) (fun i => φ' * d i) (fun i => φ' * db i) p := by
  have hud : DifferentiableAt ℝ u p :=
    (Complex.reCLM.differentiableAt.comp p hu.diff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp)
  have h1 : HasFDerivAt (fun q => (u q : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hud.hasFDerivAt
  have h2 : HasFDerivAt (fun q => ((φ (u q) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (φ' • fderiv ℝ u p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hφ.comp_hasFDerivAt p hud.hasFDerivAt)
  refine ⟨h2.differentiableAt, fun i => ?_, fun i => ?_⟩
  · rw [← hu.h1]
    simp only [holomorphicDerivative, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  · rw [← hu.h2]
    simp only [antiholomorphicDerivative, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

lemma im (k : Fin 3) : W (fun q => ((q k).im : ℂ)) (fun i => if i = k then -Complex.I / 2 else 0)
    (fun i => if i = k then Complex.I / 2 else 0) p := by
  have h : HasFDerivAt (fun q : E3 => ((q k).im : ℂ)) (Complex.ofRealCLM.comp
      (Complex.imCLM.comp ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ))) p :=
    (Complex.ofRealCLM.comp (Complex.imCLM.comp
      ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ))).hasFDerivAt
  refine ⟨h.differentiableAt, fun i => ?_, fun i => ?_⟩ <;>
    by_cases hi : i = k <;>
    simp [holomorphicDerivative, antiholomorphicDerivative, h.fderiv, hi, eq_comm]

lemma coord (k : Fin 3) : W (fun q => q k) (fun i => if i = k then 1 else 0)
    (fun _ => 0) p := by
  have h : HasFDerivAt (fun q : E3 => q k)
      ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ) p :=
    ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
  refine ⟨h.differentiableAt, fun i => ?_, fun i => ?_⟩ <;>
    by_cases hi : i = k <;>
    simp [holomorphicDerivative, antiholomorphicDerivative, h.fderiv, hi, eq_comm]

lemma conj (k : Fin 3) : W (fun q => star (q k)) (fun _ => 0)
    (fun i => if i = k then 1 else 0) p := by
  have h : HasFDerivAt (fun q : E3 => star (q k)) (Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ)) p :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ)).hasFDerivAt
  refine ⟨h.differentiableAt, fun i => ?_, fun i => ?_⟩ <;>
    simp only [holomorphicDerivative, antiholomorphicDerivative, h.fderiv] <;>
    by_cases hi : i = k <;> simp [hi, eq_comm]

end W

/-- Second-order Wirtinger data on `Om`: `D i = ∂_i f`, `Db j = ∂̄_j f`, `M i j = ∂̄_j ∂_i f`. -/
structure W2 (f : E3 → ℝ) (D Db : E3 → Fin 3 → ℂ) (M : E3 → Fin 3 → Fin 3 → ℂ) : Prop where
  one : ∀ p ∈ Om, W (fun q => (f q : ℂ)) (D p) (Db p) p
  two : ∀ p ∈ Om, ∀ i, ∃ e, W (fun q => D q i) e (M p i) p

lemma W2.add {f g : E3 → ℝ} {D Db D' Db' M M'} (h : W2 f D Db M) (h' : W2 g D' Db' M') :
    W2 (fun p => f p + g p) (fun p i => D p i + D' p i) (fun p i => Db p i + Db' p i)
      (fun p i j => M p i j + M' p i j) :=
  ⟨fun p hp => by simpa using (h.one p hp).add (h'.one p hp), fun p hp i => by
    obtain ⟨e, he⟩ := h.two p hp i
    obtain ⟨e', he'⟩ := h'.two p hp i
    exact ⟨_, he.add he'⟩⟩

lemma W2.cmul {f : E3 → ℝ} {D Db M} (c : ℝ) (h : W2 f D Db M) :
    W2 (fun p => c * f p) (fun p i => c * D p i) (fun p i => c * Db p i)
      (fun p i j => c * M p i j) :=
  ⟨fun p hp => by simpa using (h.one p hp).cmul c, fun p hp i => by
    obtain ⟨e, he⟩ := h.two p hp i
    exact ⟨_, he.cmul c⟩⟩

lemma W2.const (c : ℝ) : W2 (fun _ => c) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) :=
  ⟨fun _ _ => W.const _, fun _ _ _ => ⟨_, W.const _⟩⟩

/-- Diagonal metric `exp φ_k`. -/
def dg (φ : Fin 3 → E3 → ℝ) : Coefficients 3 :=
  fun p => Matrix.diagonal fun k => ((Real.exp (φ k p) : ℝ) : ℂ)

lemma dg_curv {φ : Fin 3 → E3 → ℝ}
    {D Db : Fin 3 → E3 → Fin 3 → ℂ} {M : Fin 3 → E3 → Fin 3 → Fin 3 → ℂ} (h : ∀ k, W2 (φ k) (D k) (Db k) (M k))
    {p : E3} (hp : p ∈ Om) (i j k l : Fin 3) :
    chernCurvature (dg φ) p i j k l =
      if k = l then -((Real.exp (φ k p) : ℝ) : ℂ) * M k p i j else 0 := by
  have hinv : (dg φ p)⁻¹ = Matrix.diagonal fun k => (((Real.exp (φ k p))⁻¹ : ℝ) : ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [dg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_pos _).ne']; simp
  have hW : ∀ k, ∀ q ∈ Om, W (fun y => dg φ y k k) (fun i => (Real.exp (φ k q) : ℝ) * D k q i)
      (fun i => (Real.exp (φ k q) : ℝ) * Db k q i) q := fun k q hq => by
    simpa [dg] using ((h k).one q hq).comp_real (Real.hasDerivAt_exp _)
  have h0 : ∀ a b, a ≠ b → (fun y => dg φ y a b) = fun _ => 0 := fun a b hab => by
    ext y; simp [dg, hab]
  unfold chernCurvature
  rw [hinv]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k, if_pos rfl]
    · have hev : (holomorphicDerivative i fun y => dg φ y k k) =ᶠ[𝓝 p]
          fun q => ((Real.exp (φ k q) : ℝ) : ℂ) * D k q i := by
        filter_upwards [Om.isOpen.mem_nhds hp] with q hq using (hW k q hq).h1 i
      obtain ⟨e, he⟩ := (h k).two p hp i
      have hE := ((h k).one p hp).comp_real (Real.hasDerivAt_exp _)
      rw [((hE.mul he).congr_f hev).h2 j, (hW k p hp).h1, (hW k p hp).h2]
      have := (Real.exp_pos (φ k p)).ne'
      have h' : ((Real.exp (φ k p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
      rw [Complex.ofReal_inv]
      field_simp
      ring
    · intro b _ hb
      rw [h0 k b (Ne.symm hb), (W.const (p := p) 0).h1]; simp
    · simp
  · rw [if_neg hkl, h0 k l hkl]
    have : holomorphicDerivative (n := 3) i (fun _ => (0 : ℂ)) = fun _ => 0 := by
      ext q; exact (W.const (p := q) 0).h1 i
    rw [this, (W.const (p := p) 0).h2, neg_zero, zero_add]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : k = b
    · subst hb; rw [h0 k l hkl, (W.const (p := p) 0).h2]; simp
    · rw [h0 k b hb, (W.const (p := p) 0).h1]; simp

lemma dg_hsc {φ : Fin 3 → E3 → ℝ}
    {D Db : Fin 3 → E3 → Fin 3 → ℂ} {M : Fin 3 → E3 → Fin 3 → Fin 3 → ℂ} (h : ∀ k, W2 (φ k) (D k) (Db k) (M k))
    {p : E3} (hp : p ∈ Om) (v : E3) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      chernCurvature (dg φ) p i j k l * v i * star (v j) * v k * star (v l)).re =
    -∑ k, Real.exp (φ k p) * Complex.normSq (v k) *
      (∑ i, ∑ j, M k p i j * v i * star (v j)).re := by
  have : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      chernCurvature (dg φ) p i j k l * v i * star (v j) * v k * star (v l)) =
      -∑ k, ((Real.exp (φ k p) * Complex.normSq (v k) : ℝ) : ℂ) *
        (∑ i, ∑ j, M k p i j * v i * star (v j)) := by
    simp only [dg_curv h hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Fin.sum_univ_three,
      Complex.star_def]
    ring
  rw [this, Complex.neg_re, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

end
end M377
end

section
namespace M377

/-- The final real inequality. `V = |v1|²/y²`, `b = |v2|² y²`, `q = √y |v3|²`,
`X = √y |v3 + t v1/(4iy)|²`, `ρ = √y|t|²`, `E = exp (s²)`. -/
lemma final_ineq {V b q X ρ E Q1 Q2 Q3 : ℝ} (hV : 0 ≤ V) (hb : 0 ≤ b) (hq : 0 ≤ q) (hX : 0 ≤ X)
    (hρ : 0 ≤ ρ) (hE : 1 ≤ E) (hE3 : E ≤ 3) (hqX : q ≤ 2 * X + ρ * V / 8)
    (hne : 0 < V ∨ 0 < b ∨ 0 < q)
    (h1 : 3 * X / (1 + ρ) ^ 2 + V / 8 ≤ Q1) (h2 : b / 4 - 9 / 2 * V ≤ Q2)
    (h3 : X / (1 + ρ) ^ 2 - V / 4 ≤ Q3) :
    0 < 1000 * (1 + ρ) ^ 3 * V * Q1 + E * b * Q2 + (1 + ρ) * q * Q3 := by
  have hP : 0 < 1 + ρ := by linarith
  have e1 : 1000 * (1 + ρ) ^ 3 * V * (3 * X / (1 + ρ) ^ 2 + V / 8)
      = 3000 * (1 + ρ) * V * X + 125 * (1 + ρ) ^ 3 * V ^ 2 := by field_simp; ring
  have g1 : 3000 * (1 + ρ) * V * X + 125 * (1 + ρ) ^ 3 * V ^ 2 ≤ 1000 * (1 + ρ) ^ 3 * V * Q1 := by
    rw [← e1]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have g2 : b ^ 2 / 8 - 243 / 2 * V ^ 2 ≤ E * b * Q2 := by
    have : E * b * (b / 4 - 9 / 2 * V) ≤ E * b * Q2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hE) (sq_nonneg b), mul_nonneg (sub_nonneg.2 hE3) (sq_nonneg V),
      mul_nonneg (by linarith : 0 ≤ E) (sq_nonneg (b - 18 * V))]
  have e3 : (1 + ρ) * q * (X / (1 + ρ) ^ 2 - V / 4) = q * X / (1 + ρ) - (1 + ρ) * q * V / 4 := by
    field_simp
  have g3 : q * X / (1 + ρ) - (1 + ρ) * q * V / 4 ≤ (1 + ρ) * q * Q3 := by
    rw [← e3]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have g4 : (1 + ρ) * q * V / 4 ≤ (1 + ρ) * V * X / 2 + (1 + ρ) * ρ * V ^ 2 / 32 := by
    have := mul_le_mul_of_nonneg_left hqX (by positivity : 0 ≤ (1 + ρ) * V / 4)
    nlinarith
  have g5 : 0 ≤ q * X / (1 + ρ) := by positivity
  have g6 : 0 ≤ (1 + ρ) * V * X := by positivity
  have g7 : (1 + ρ) * ρ * V ^ 2 ≤ (1 + ρ) ^ 3 * V ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg V); nlinarith [mul_nonneg hρ hρ, pow_nonneg hρ 3]
  have g8 : V ^ 2 ≤ (1 + ρ) ^ 3 * V ^ 2 := by
    nlinarith [mul_nonneg (by nlinarith [mul_nonneg hρ hρ, pow_nonneg hρ 3] : 0 ≤ (1 + ρ) ^ 3 - 1)
      (sq_nonneg V)]
  rcases eq_or_lt_of_le hV with h | h
  · subst h
    rcases hne with h | h | h
    · exact absurd h (lt_irrefl _)
    · have : 0 < b ^ 2 := by positivity
      nlinarith
    · have : 0 < X := by linarith
      have : 0 < q * X / (1 + ρ) := by positivity
      nlinarith [sq_nonneg b]
  · have : 0 < V ^ 2 := by positivity
    nlinarith [sq_nonneg b]

end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold Topology

noncomputable section

lemma W2.comp {f : E3 → ℝ} {D Db M} (h : W2 f D Db M) (φ φ' φ'' : ℝ → ℝ)
    (h1 : ∀ p ∈ Om, HasDerivAt φ (φ' (f p)) (f p))
    (h2 : ∀ p ∈ Om, HasDerivAt φ' (φ'' (f p)) (f p)) :
    W2 (fun p => φ (f p)) (fun p i => φ' (f p) * D p i) (fun p i => φ' (f p) * Db p i)
      (fun p i j => φ'' (f p) * Db p j * D p i + φ' (f p) * M p i j) :=
  ⟨fun p hp => (h.one p hp).comp_real (h1 p hp), fun p hp i => by
    obtain ⟨e, he⟩ := h.two p hp i
    exact ⟨_, ((h.one p hp).comp_real (h2 p hp)).mul he⟩⟩

lemma W2.mul {f g : E3 → ℝ} {D Db D' Db' M M'} (h : W2 f D Db M) (h' : W2 g D' Db' M') :
    W2 (fun p => f p * g p) (fun p i => D p i * g p + f p * D' p i)
      (fun p i => Db p i * g p + f p * Db' p i)
      (fun p i j => (M p i j * g p + D p i * Db' p j) + (Db p j * D' p i + f p * M' p i j)) :=
  ⟨fun p hp => by simpa using (h.one p hp).mul (h'.one p hp), fun p hp i => by
    obtain ⟨e, he⟩ := h.two p hp i
    obtain ⟨e', he'⟩ := h'.two p hp i
    exact ⟨_, (he.mul (h'.one p hp)).add ((h.one p hp).mul he')⟩⟩

lemma W2.im (k : Fin 3) : W2 (fun p => (p k).im) (fun _ i => if i = k then -Complex.I / 2 else 0)
    (fun _ i => if i = k then Complex.I / 2 else 0) (fun _ _ _ => 0) :=
  ⟨fun _ _ => W.im k, fun _ _ _ => ⟨_, W.const _⟩⟩

lemma W2.nsq (k : Fin 3) : W2 (fun p => Complex.normSq (p k))
    (fun p i => if i = k then star (p k) else 0)
    (fun p i => if i = k then p k else 0) (fun _ i j => if i = k ∧ j = k then 1 else 0) := by
  refine ⟨fun p _ => ?_, fun p _ i => ?_⟩
  · refine (((W.coord k).mul (W.conj k)).congr_f (.of_forall fun q => ?_)).congr_d
      (fun i => ?_) (fun i => ?_)
    · simp [Complex.mul_conj]
    · by_cases h : i = k <;> simp [h]
    · by_cases h : i = k <;> simp [h]
  · by_cases h : i = k
    · simp only [h, if_true, true_and]; exact ⟨_, W.conj k⟩
    · simp only [h, if_false, false_and]; exact ⟨_, W.const _⟩

def yy (p : E3) : ℝ := (p 0).im
def LL (p : E3) : ℝ := Real.log (p 0).im
def SS (p : E3) : ℝ := ((p 0).im * (p 1).im) ^ 2
def rr (p : E3) : ℝ := Real.exp (1 / 2 * LL p)
def rho (p : E3) : ℝ := Complex.normSq (p 2) * rr p
def lam (p : E3) : ℝ := Real.log (1 + rho p)

lemma rr_pos (p) : 0 < rr p := Real.exp_pos _
lemma rho_nonneg (p) : 0 ≤ rho p := mul_nonneg (Complex.normSq_nonneg _) (rr_pos p).le

/-- `W2` data together with the value of the Levi form. -/
def Lev (f : E3 → ℝ) (Q : E3 → E3 → ℝ) : Prop :=
  ∃ D Db M, W2 f D Db M ∧ ∀ p ∈ Om, ∀ v : E3, (∑ i, ∑ j, M p i j * v i * star (v j)).re = Q p v

lemma Lev.add {f g Q R} (h : Lev f Q) (h' : Lev g R) :
    Lev (fun p => f p + g p) (fun p v => Q p v + R p v) := by
  obtain ⟨D, Db, M, h, hq⟩ := h
  obtain ⟨D', Db', M', h', hr⟩ := h'
  refine ⟨_, _, _, h.add h', fun p hp v => ?_⟩
  beta_reduce
  rw [← hq p hp, ← hr p hp, ← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Lev.cmul {f Q} (c : ℝ) (h : Lev f Q) : Lev (fun p => c * f p) (fun p v => c * Q p v) := by
  obtain ⟨D, Db, M, h, hq⟩ := h
  refine ⟨_, _, _, h.cmul c, fun p hp v => ?_⟩
  beta_reduce
  rw [← hq p hp, ← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Lev.const (c : ℝ) : Lev (fun _ => c) (fun _ _ => 0) :=
  ⟨_, _, _, W2.const c, fun p hp v => by simp⟩

def VV (p v : E3) : ℝ := Complex.normSq (v 0) / (p 0).im ^ 2
def XX (p v : E3) : ℝ :=
  rr p * Complex.normSq (v 2 + -Complex.I / 4 * ((p 0).im : ℂ)⁻¹ * p 2 * v 0)

def W2.LL' := (W2.im 0).comp Real.log (fun x => x⁻¹) (fun x => -(x ^ 2)⁻¹)
  (fun _ hp => Real.hasDerivAt_log (mem_Om.1 hp).1.ne')
  (fun _ hp => hasDerivAt_inv (mem_Om.1 hp).1.ne')

lemma lev_LL : Lev LL (fun p v => -(1 / 4) * VV p v) := by
  refine ⟨_, _, _, W2.LL', fun p hp v => ?_⟩
  have := (mem_Om.1 hp).1.ne'
  simp only [Fin.sum_univ_three, VV, Complex.normSq_apply]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_inv, -Complex.inv_re, -Complex.inv_im]
  field_simp
  ring

lemma lev_SS : Lev SS (fun p v => (p 1).im ^ 2 / 2 * Complex.normSq (v 0)
    + (p 0).im ^ 2 / 2 * Complex.normSq (v 1)
    + 2 * ((p 0).im * (p 1).im) * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)) := by
  refine ⟨_, _, _, ((W2.im 0).mul (W2.im 1)).comp (fun x => x ^ 2) (fun x => 2 * x) (fun _ => 2)
    (fun p _ => by simpa using hasDerivAt_pow 2 _)
    (fun p _ => by simpa using (hasDerivAt_id _).const_mul (2 : ℝ)), fun p hp v => ?_⟩
  simp only [Fin.sum_univ_three, Complex.normSq_apply]
  simp
  ring

def W2.rr' := ((W2.LL').cmul (1 / 2)).comp Real.exp Real.exp Real.exp
  (fun _ _ => Real.hasDerivAt_exp _) (fun _ _ => Real.hasDerivAt_exp _)

lemma lev_lam : Lev lam (fun p v => XX p v / (1 + rho p) ^ 2
    - rho p / (8 * (1 + rho p)) * VV p v) := by
  refine ⟨_, _, _, ((W2.const 1).add ((W2.nsq 2).mul W2.rr')).comp Real.log (fun x => x⁻¹)
    (fun x => -(x ^ 2)⁻¹)
    (fun p hp => Real.hasDerivAt_log (by have := rho_nonneg p; unfold rho rr LL at this; positivity))
    (fun p hp => hasDerivAt_inv (by have := rho_nonneg p; unfold rho rr LL at this; positivity)),
    fun p hp v => ?_⟩
  have h0 := (mem_Om.1 hp).1.ne'
  have hr : Real.exp (1 / 2 * Real.log (p 0).im) = rr p := rfl
  have hP : (1 + rho p) ≠ 0 := by have := rho_nonneg p; positivity
  simp only [Fin.sum_univ_three, VV, XX, hr]
  have hρ : Complex.normSq (p 2) * rr p = rho p := rfl
  simp only [hρ]
  generalize hP' : 1 + rho p = P at *
  have hP2 : Complex.normSq (p 2) * rr p = P - 1 := by rw [hρ, ← hP']; ring
  have : rho p = Complex.normSq (p 2) * rr p := rfl
  rw [this]
  generalize rr p = r at *
  simp only [Complex.normSq_apply] at *
  generalize (p 0).im = y at *
  simp [← Complex.ofReal_pow, ← Complex.ofReal_inv, -Complex.inv_re, -Complex.inv_im]
  field_simp
  have hPe : P = 1 + ((p 2).re * (p 2).re + (p 2).im * (p 2).im) * r := by linarith
  rw [hPe]
  ring

end
end M377
end

section
namespace M377
open OMA.S_mo_377751
open scoped ContDiff Manifold Topology

noncomputable section

def ph : Fin 3 → E3 → ℝ :=
  ![fun p => Real.log 1000 + (3 * lam p + (-2) * LL p), fun p => 2 * LL p + SS p,
    fun p => 1 / 2 * LL p + lam p]

lemma exp_LL {p : E3} (hp : p ∈ Om) : Real.exp (LL p) = (p 0).im := Real.exp_log (mem_Om.1 hp).1
lemma exp_lam (p : E3) : Real.exp (lam p) = 1 + rho p :=
  Real.exp_log (by have := rho_nonneg p; positivity)

lemma exp0 {p : E3} (hp : p ∈ Om) :
    Real.exp (ph 0 p) = 1000 * (1 + rho p) ^ 3 / (p 0).im ^ 2 := by
  have h3 : Real.exp (3 * lam p) = (1 + rho p) ^ 3 := by
    rw [← exp_lam, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-2 * LL p) = ((p 0).im ^ 2)⁻¹ := by
    rw [← exp_LL hp, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  simp only [ph, Matrix.cons_val_zero]
  rw [Real.exp_add, Real.exp_add, h3, h2, Real.exp_log (by norm_num)]
  ring

lemma exp1 {p : E3} (hp : p ∈ Om) :
    Real.exp (ph 1 p) = (p 0).im ^ 2 * Real.exp (SS p) := by
  simp only [ph, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Real.exp_add, ← exp_LL hp, ← Real.exp_nat_mul]; norm_num

lemma exp2 (p : E3) : Real.exp (ph 2 p) = rr p * (1 + rho p) := by
  simp only [ph, Matrix.cons_val]
  rw [Real.exp_add, exp_lam]; rfl

/-- The Levi forms of the three potentials. -/
def QQ : Fin 3 → E3 → E3 → ℝ :=
  let QL := fun p v => -(1 / 4) * VV p v
  let QS := fun (p v : E3) => (p 1).im ^ 2 / 2 * Complex.normSq (v 0)
    + (p 0).im ^ 2 / 2 * Complex.normSq (v 1)
    + 2 * ((p 0).im * (p 1).im) * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)
  let Ql := fun p v => XX p v / (1 + rho p) ^ 2 - rho p / (8 * (1 + rho p)) * VV p v
  ![fun p v => 0 + (3 * Ql p v + (-2) * QL p v), fun p v => 2 * QL p v + QS p v,
    fun p v => 1 / 2 * QL p v + Ql p v]

lemma lev_ph (k : Fin 3) : Lev (ph k) (QQ k) := by
  fin_cases k
  · exact (Lev.const _).add ((lev_lam.cmul 3).add (lev_LL.cmul (-2)))
  · exact (lev_LL.cmul 2).add lev_SS
  · exact (lev_LL.cmul (1 / 2)).add lev_lam

/-- `q ≤ 2 X + ρ V / 8` -/
lemma q_le {p : E3} (hp : p ∈ Om) (v : E3) :
    rr p * Complex.normSq (v 2) ≤ 2 * XX p v + rho p * VV p v / 8 := by
  have hy := (mem_Om.1 hp).1
  have hr := rr_pos p
  have : rho p * VV p v / 8 = rr p * (Complex.normSq (p 2) * Complex.normSq (v 0) /
      (8 * (p 0).im ^ 2)) := by unfold rho VV; field_simp
  rw [this, XX]
  have h2 : Complex.normSq (v 2) ≤
      2 * Complex.normSq (v 2 + -Complex.I / 4 * ((p 0).im : ℂ)⁻¹ * p 2 * v 0) +
      Complex.normSq (p 2) * Complex.normSq (v 0) / (8 * (p 0).im ^ 2) := by
    set c := -Complex.I / 4 * ((p 0).im : ℂ)⁻¹ * p 2 * v 0 with hc
    have : Complex.normSq (p 2) * Complex.normSq (v 0) / (8 * (p 0).im ^ 2) =
        2 * Complex.normSq c := by
      rw [hc]; simp only [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_neg,
        Complex.normSq_I, Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofNat]
      field_simp; ring
    rw [this]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg ((v 2).re + 2 * c.re), sq_nonneg ((v 2).im + 2 * c.im)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]

lemma Q2_le {y u V a b c d : ℝ} (hs2 : (y * u) ^ 2 < 1) (hV : 0 ≤ V)
    (hN : V * y ^ 2 = a ^ 2 + b ^ 2) :
    (c * c + d * d) * y ^ 2 / 4 - 9 / 2 * V ≤ 2 * (-(1 / 4) * V) +
      (u ^ 2 / 2 * (V * y ^ 2) + y ^ 2 / 2 * (c * c + d * d) + 2 * (y * u) * (a * c + b * d)) := by
  have e1 : 0 ≤ (y * c + 4 * (u * a)) ^ 2 := sq_nonneg _
  have e2 : 0 ≤ (y * d + 4 * (u * b)) ^ 2 := sq_nonneg _
  have e3 : u ^ 2 * (a ^ 2 + b ^ 2) ≤ V := by
    rw [← hN]; nlinarith
  have e4 : 0 ≤ u ^ 2 * (V * y ^ 2) := by positivity
  nlinarith

lemma hsc_dg : HSCOn (dg ph) := by
  intro p hp v hv
  choose D Db M h hq using lev_ph
  rw [dg_hsc h hp v, neg_lt_zero]
  rw [Finset.sum_congr rfl fun k _ => by rw [hq k p hp v]]
  rw [Fin.sum_univ_three]
  obtain ⟨hy, hs⟩ := mem_Om.1 hp
  have hρ := rho_nonneg p
  have hr := rr_pos p
  have hs2 : SS p < 1 := by
    unfold SS; rw [← sq_abs]; nlinarith [abs_nonneg ((p 0).im * (p 1).im)]
  have hs0 : 0 ≤ SS p := sq_nonneg _
  have hVd : Complex.normSq (v 0) = VV p v * (p 0).im ^ 2 := by unfold VV; field_simp
  have hV : 0 ≤ VV p v := div_nonneg (Complex.normSq_nonneg _) (by positivity)
  have hfr : rho p / (8 * (1 + rho p)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hfr' := mul_le_mul_of_nonneg_right hfr hV
  have key := final_ineq (V := VV p v) (b := Complex.normSq (v 1) * (p 0).im ^ 2)
    (q := rr p * Complex.normSq (v 2)) (X := XX p v) (ρ := rho p) (E := Real.exp (SS p))
    (Q1 := QQ 0 p v) (Q2 := QQ 1 p v) (Q3 := QQ 2 p v) hV
    (mul_nonneg (Complex.normSq_nonneg _) (by positivity))
    (mul_nonneg hr.le (Complex.normSq_nonneg _)) (mul_nonneg hr.le (Complex.normSq_nonneg _)) hρ
    (Real.one_le_exp hs0)
    ((Real.exp_le_exp.2 hs2.le).trans (by linarith [Real.exp_one_lt_d9])) (q_le hp v) ?_ ?_ ?_ ?_
  · rw [exp0 hp, exp1 hp, exp2, hVd]
    refine key.trans_eq ?_
    field_simp
  · by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2⟩ := hcon
    apply hv
    ext i
    apply Complex.normSq_eq_zero.1
    refine le_antisymm ?_ (Complex.normSq_nonneg _)
    fin_cases i
    · have : VV p v = 0 := le_antisymm c0 hV
      change Complex.normSq (v 0) ≤ 0
      simp [hVd, this]
    · exact nonpos_of_mul_nonpos_left c1 (by positivity)
    · exact nonpos_of_mul_nonpos_right c2 hr
  · simp only [QQ, Matrix.cons_val_zero]
    have : 3 * XX p v / (1 + rho p) ^ 2 = 3 * (XX p v / (1 + rho p) ^ 2) := by ring
    linarith
  · simp only [QQ, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hVd]
    simp only [Complex.normSq_apply (v 1)]
    exact Q2_le hs2 hV (by rw [← hVd, Complex.normSq_apply]; ring)
  · simp only [QQ, Matrix.cons_val]
    linarith

lemma cf01 (k : ℤ) : cf k 0 * cf k 1 = 1 := by
  simp only [cf, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← zpow_add₀ dl_pos.ne']; simp

lemma cfsq (k : ℤ) : cf k 2 ^ 4 * cf k 0 = 1 := by
  simp only [cf, Matrix.cons_val_zero, Matrix.cons_val]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ dl_pos.ne']
  have : k * ((4 : ℕ) : ℤ) + -4 * k = 0 := by push_cast; ring
  rw [this, zpow_zero]

lemma rr_sq {p : E3} (hp : p ∈ Om) : rr p ^ 2 = (p 0).im := by
  unfold rr; rw [← Real.exp_nat_mul, ← exp_LL hp]; congr 1; push_cast; ring

lemma act_im (k m n : ℤ) (p : E3) (i : Fin 3) : (act k m n p i).im = cf k i * (p i).im := by
  simp

lemma act_rr {p : E3} (hp : p ∈ Om) (k m n : ℤ) : cf k 2 ^ 2 * rr (act k m n p) = rr p := by
  have h1 := rr_sq hp
  have h2 := rr_sq (act_mem (k := k) (m := m) (n := n) hp)
  rw [act_im] at h2
  have := cf_pos k 2
  have a := rr_pos p
  have b := rr_pos (act k m n p)
  refine (sq_eq_sq₀ (by positivity) a.le).1 ?_
  rw [h1, mul_pow, h2]
  linear_combination (p 0).im * cfsq k

lemma act_rho {p : E3} (hp : p ∈ Om) (k m n : ℤ) : rho (act k m n p) = rho p := by
  unfold rho
  have : Complex.normSq (act k m n p 2) = cf k 2 ^ 2 * Complex.normSq (p 2) := by
    have h0 : tr m n 2 = 0 := rfl
    rw [act_apply, h0, Complex.ofReal_zero, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  rw [this, ← act_rr hp k m n]; ring

lemma act_SS {p : E3} (k m n : ℤ) : SS (act k m n p) = SS p := by
  unfold SS
  rw [act_im, act_im]
  congr 1
  linear_combination (p 0).im * (p 1).im * cf01 k

lemma act_exp {p : E3} (hp : p ∈ Om) (k m n : ℤ) (i : Fin 3) :
    cf k i * cf k i * Real.exp (ph i (act k m n p)) = Real.exp (ph i p) := by
  have hp' := act_mem (k := k) (m := m) (n := n) hp
  have hc := cf_pos k 0
  have hy := (mem_Om.1 hp).1
  fin_cases i
  · change cf k 0 * cf k 0 * Real.exp (ph 0 _) = Real.exp (ph 0 p)
    rw [exp0 hp, exp0 hp', act_rho hp, act_im]; field_simp
  · change cf k 1 * cf k 1 * Real.exp (ph 1 _) = Real.exp (ph 1 p)
    rw [exp1 hp, exp1 hp', act_SS, act_im]
    linear_combination (p 0).im ^ 2 * Real.exp (SS p) * (cf k 0 * cf k 1 + 1) * cf01 k
  · change cf k 2 * cf k 2 * Real.exp (ph 2 _) = Real.exp (ph 2 p)
    rw [exp2, exp2, act_rho hp, ← act_rr hp k m n]; ring

lemma smooth_im (k : Fin 3) : ContDiff ℝ ∞ fun p : E3 => (p k).im :=
  (Complex.imCLM.comp ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff
lemma smooth_re (k : Fin 3) : ContDiff ℝ ∞ fun p : E3 => (p k).re :=
  (Complex.reCLM.comp ((EuclideanSpace.proj k : E3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff

lemma smooth_LL : ContDiffOn ℝ ∞ LL Om :=
  (smooth_im 0).contDiffOn.log fun p hp => (mem_Om.1 hp).1.ne'
lemma smooth_lam : ContDiffOn ℝ ∞ lam Om := by
  refine ContDiffOn.log (contDiffOn_const.add (ContDiffOn.mul ?_
    (contDiffOn_const.mul smooth_LL).exp)) fun p hp => ?_
  · simp only [Complex.normSq_apply]
    exact (((smooth_re 2).mul (smooth_re 2)).add ((smooth_im 2).mul (smooth_im 2))).contDiffOn
  · exact (add_pos_of_pos_of_nonneg one_pos (rho_nonneg p)).ne'

lemma smooth_ph (k : Fin 3) : ContDiffOn ℝ ∞ (ph k) Om := by
  fin_cases k
  · exact contDiffOn_const.add ((contDiffOn_const.mul smooth_lam).add
      (contDiffOn_const.mul smooth_LL))
  · exact (contDiffOn_const.mul smooth_LL).add
      (((smooth_im 0).mul (smooth_im 1)).pow 2).contDiffOn
  · exact (contDiffOn_const.mul smooth_LL).add smooth_lam

lemma good_dg : Good (dg ph) where
  smooth i j := by
    by_cases h : i = j
    · subst h
      simp only [dg, Matrix.diagonal_apply_eq]
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth_ph i).exp
    · simp only [dg, Matrix.diagonal_apply_ne _ h]; exact contDiffOn_const
  herm p _ i j := by
    by_cases h : i = j
    · subst h; simp [dg, Complex.conj_ofReal, -Complex.ofReal_exp]
    · simp [dg, h, Ne.symm h]
  pos p _ v hv := by
    have : (∑ i, ∑ j, dg ph p i j * v i * star (v j)) =
        ((∑ i, Real.exp (ph i p) * Complex.normSq (v i) : ℝ) : ℂ) := by
      simp only [dg, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Complex.ofReal_mul, ← Complex.mul_conj]; rfl
    rw [this, Complex.ofReal_re]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (Real.exp_pos _) (Complex.normSq_pos.2 hi)⟩
  inv k m n p hp i j := by
    by_cases h : i = j
    · subst h
      simp only [dg, Matrix.diagonal_apply_eq]
      exact_mod_cast act_exp hp k m n i
    · simp [dg, h]

theorem exH : ∃ G : Coefficients 3, Good G ∧ HSCOn G := ⟨_, good_dg, hsc_dg⟩

end
end M377
end

section
namespace M377.E
open OMA.S_mo_377751

noncomputable section

lemma dl_lt_one : dl < 1 := by
  unfold dl
  have : √2 < 2 := by rw [Real.sqrt_lt] <;> norm_num
  linarith

lemma log_cf (k : ℤ) : Real.log (cf k 0) = k * (-4 * Real.log dl) := by
  simp only [cf, Matrix.cons_val_zero, Real.log_zpow]
  push_cast; ring

/-- An invariant continuous function of `(x, η, w)` attains its maximum. -/
lemma exists_max (q : ℝ × ℝ × ℝ → ℝ) (hq : Continuous q)
    (hinv : ∀ (k m n : ℤ) (x η w : ℝ), q (cf k 0 * x + (m + n * √2), η + Real.log (cf k 0),
      cf k 1 * w + (m - n * √2)) = q (x, η, w)) :
    ∃ x₀ η₀ w₀, ∀ x η w, q (x, η, w) ≤ q (x₀, η₀, w₀) := by
  set lam : ℝ := -4 * Real.log dl with hlam
  have hl : 0 < lam := by
    have := Real.log_neg dl_pos dl_lt_one
    linarith
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) lam ×ˢ Set.Icc (-3 : ℝ) 3) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨x₀, η₀, w₀⟩, -, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, 0, 0), by simp [hl.le]⟩ hq.continuousOn
  refine ⟨x₀, η₀, w₀, fun x η w => ?_⟩
  set k : ℤ := -⌊η / lam⌋ with hk
  set x' := cf k 0 * x
  set w' := cf k 1 * w
  have h2 : 0 < √2 := by positivity
  have h2' : √2 < 3 / 2 := by rw [Real.sqrt_lt] <;> norm_num
  set n : ℤ := round ((w' - x') / (2 * √2)) with hn
  set m : ℤ := round (-x' - n * √2) with hm
  have e1 := abs_le.1 (abs_sub_round (-x' - n * √2))
  have e2 := abs_le.1 (abs_sub_round ((w' - x') / (2 * √2)))
  rw [← hm] at e1
  rw [← hn] at e2
  have e3 : ((w' - x') / (2 * √2) - n) * (2 * √2) = w' - x' - 2 * n * √2 := by
    field_simp
  have e4 : -√2 ≤ w' - x' - 2 * n * √2 := by rw [← e3]; nlinarith [e2.1]
  have e5 : w' - x' - 2 * n * √2 ≤ √2 := by rw [← e3]; nlinarith [e2.2]
  rw [← hinv k m n x η w]
  apply hmax
  have f1 := Int.floor_le (η / lam)
  have f2 := (Int.lt_floor_add_one (η / lam)).le
  rw [le_div_iff₀ hl] at f1
  rw [div_le_iff₀ hl] at f2
  have hkl : Real.log (cf k 0) = -(⌊η / lam⌋ : ℝ) * lam := by
    rw [log_cf, hk]; push_cast; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only
  · linarith [e1.2]
  · linarith [e1.1]
  · rw [hkl]; linarith
  · rw [hkl]; linarith
  · linarith [e1.2]
  · linarith [e1.1]

end
end M377.E
end

section
namespace M377.E
open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

/-- Differentiation under an interval integral, everything globally continuous. -/
lemma hasDerivAt_int {f f' : ℝ × ℝ → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x t, HasDerivAt (fun x => f (x, t)) (f' (x, t)) x) (a b x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, f (x, t)) (∫ t in a..b, f' (x₀, t)) x₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hf'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (F := fun x t => f (x, t)) (F' := fun x t => f' (x, t))
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous fun t => f (x, t)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun t => f (x₀, t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t => f' (x₀, t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx =>
      hC (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ x _ => hd x t

lemma continuous_int {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {f : T × ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    Continuous fun x => ∫ t in a..b, f (x, t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x t => f (x, t))
    (by exact hf) a b

/-- Double version. -/
lemma hasDerivAt_int2 {f f' : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x p t, HasDerivAt (fun x => f (x, p, t)) (f' (x, p, t)) x) (a b c d x₀ : ℝ) :
    HasDerivAt (fun x => ∫ p in a..b, ∫ t in c..d, f (x, p, t))
      (∫ p in a..b, ∫ t in c..d, f' (x₀, p, t)) x₀ := by
  have c1 : Continuous fun q : ℝ × ℝ => ∫ t in c..d, f (q.1, q.2, t) :=
    continuous_int (f := fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2, q.2)) (by fun_prop) c d
  have c2 : Continuous fun q : ℝ × ℝ => ∫ t in c..d, f' (q.1, q.2, t) :=
    continuous_int (f := fun q : (ℝ × ℝ) × ℝ => f' (q.1.1, q.1.2, q.2)) (by fun_prop) c d
  exact hasDerivAt_int c1 c2 (fun x p => hasDerivAt_int (f := fun q => f (q.1, p, q.2))
    (f' := fun q => f' (q.1, p, q.2)) (by fun_prop) (by fun_prop) (fun x t => hd x p t) c d x) a b x₀

/-- The logarithmic weight. -/
lemma log_weight {X M M' : ℝ → ℂ} (hX : Continuous X) (hM' : Continuous M')
    (hd : ∀ p, HasDerivAt M (M' p) p) (h : ∀ p : ℝ, p * X p = p * M' p + M p) :
    ∫ p in (0 : ℝ)..1, (Real.negMulLog p : ℂ) * X p = ∫ p in (0 : ℝ)..1, M p := by
  have hM : Continuous M := continuous_iff_continuousAt.2 fun p => (hd p).continuousAt
  have hn : Continuous fun p : ℝ => (Real.negMulLog p : ℂ) :=
    Complex.continuous_ofReal.comp Real.continuous_negMulLog
  have key : ∫ p in (0 : ℝ)..1, ((Real.negMulLog p : ℂ) * X p - M p) =
      (Real.negMulLog 1 : ℂ) * M 1 - (Real.negMulLog 0 : ℂ) * M 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun p : ℝ => (Real.negMulLog p : ℂ) * M p)
      (hn.mul hM).continuousOn (fun p hp => ?_) (((hn.mul hX).sub hM).intervalIntegrable _ _)
    have h1 := (Real.hasDerivAt_negMulLog hp.1.ne').ofReal_comp.mul (hd p)
    refine h1.congr_deriv ?_
    have h2 := h p
    simp only [Real.negMulLog]
    push_cast
    linear_combination (Real.log p : ℂ) * h2
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun p : ℝ => (Real.negMulLog p : ℂ) * X p).intervalIntegrable _ _)
    (hM.intervalIntegrable _ _)] at key
  simpa [sub_eq_zero] using key

/-- Integration by parts on the circle. -/
lemma circle_parts {h h' e e' : ℝ → ℂ} (hh : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    (he : ∀ t, HasDerivAt e (e' t) t) (hc' : Continuous e')
    (hp : h (2 * Real.pi) = h 0) (hp' : e (2 * Real.pi) = e 0) :
    ∫ t in (0 : ℝ)..2 * Real.pi, e t * h' t = -∫ t in (0 : ℝ)..2 * Real.pi, e' t * h t := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => he t) (fun t _ => hh t)
    (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hp, hp']
  ring

lemma second_test {f f' : ℝ → ℝ} {x₀ c : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' c x₀) (hm : ∀ x, f x ≤ f x₀) : f' x₀ = 0 ∧ c ≤ 0 := by
  have hmax : IsLocalMax f x₀ := Eventually.of_forall hm
  have h0 : f' x₀ = 0 := hmax.hasDerivAt_eq_zero (hf x₀)
  refine ⟨h0, ?_⟩
  by_contra hc
  push Not at hc
  have hdf : deriv f = f' := funext fun x => (hf x).deriv
  have hmin : IsLocalMin f x₀ := isLocalMin_of_deriv_deriv_pos (by rw [hdf, hf'.deriv]; exact hc)
    (by rw [hdf, h0]) (hf x₀).continuousAt
  have hconst : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmin] with x hx using le_antisymm (hm x) hx
  have h1 : f' =ᶠ[𝓝 x₀] fun _ => 0 := by
    have := hconst.deriv
    rw [hdf] at this
    simpa using this
  have := (hf'.congr_of_eventuallyEq h1.symm).unique (hasDerivAt_const x₀ (0 : ℝ))
  linarith

end
end M377.E
end

section
namespace M377.E
open OMA.S_mo_377751 Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

def ex (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
def ex' (θ : ℝ) : ℂ := Complex.exp (-(θ * Complex.I))
def yy (η : ℝ) : ℂ := (Real.exp η : ℝ)
def Rr (r η : ℝ) : ℂ := (r * Real.exp (-η / 4) : ℝ)

/-- The point with `z = x + i e^η`, `w` real, `t = r e^{-η/4} p e^{iθ}`; coordinates `(x, η, p, θ)`. -/
def Pt (w r : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : E3 :=
  WithLp.toLp 2 ![(q.1 : ℂ) + yy q.2.1 * Complex.I, (w : ℂ), Rr r q.2.1 * q.2.2.1 * ex q.2.2.2]

lemma conj_ex (θ : ℝ) : conj (ex θ) = ex' θ := by
  simp [ex, ex', ← Complex.exp_conj]

lemma conj_ex' (θ : ℝ) : conj (ex' θ) = ex θ := by rw [← conj_ex, Complex.conj_conj]

lemma ex_mul_ex' (θ : ℝ) : ex θ * ex' θ = 1 := by
  rw [ex, ex', ← Complex.exp_add]; simp

lemma Pt_mem (w r : ℝ) (q) : Pt w r q ∈ Om := by
  rw [mem_Om]
  simp [Pt, yy, -Complex.ofReal_exp, Real.exp_pos]

lemma continuous_ex : Continuous ex := by unfold ex; fun_prop
lemma continuous_ex' : Continuous ex' := by unfold ex'; fun_prop
lemma continuous_yy : Continuous yy := by unfold yy; fun_prop
lemma continuous_Rr (r : ℝ) : Continuous (Rr r) := by unfold Rr; fun_prop

lemma continuous_Pt (r : ℝ) : Continuous fun s : ℝ × (ℝ × ℝ × ℝ × ℝ) => Pt s.1 r s.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop [ex, yy, Rr]

lemma continuous_Pt' (w r : ℝ) : Continuous (Pt w r) :=
  (continuous_Pt r).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ => (w, q))

lemma yy_d (η : ℝ) : HasDerivAt yy (yy η) η := (Real.hasDerivAt_exp η).ofReal_comp

lemma Rr_d (r η : ℝ) : HasDerivAt (Rr r) (-(1 / 4) * Rr r η) η := by
  have h : HasDerivAt (fun η : ℝ => r * Real.exp (-η / 4)) (-(1 / 4) * (r * Real.exp (-η / 4))) η := by
    have h1 : HasDerivAt (fun η : ℝ => -η / 4) (-1 / 4) η := (hasDerivAt_id η).neg.div_const 4
    refine (h1.exp.const_mul r).congr_deriv ?_
    ring
  refine h.ofReal_comp.congr_deriv ?_
  simp [Rr]

lemma ex_d (θ : ℝ) : HasDerivAt ex (Complex.I * ex θ) θ := by
  have h : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) (1 * Complex.I) θ :=
    (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  refine h.cexp.congr_deriv ?_
  simp [ex]; ring

lemma ex'_d (θ : ℝ) : HasDerivAt ex' (-Complex.I * ex' θ) θ := by
  have h : HasDerivAt (fun θ : ℝ => -((θ : ℂ) * Complex.I)) (-(1 * Complex.I)) θ :=
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).neg
  refine h.cexp.congr_deriv ?_
  simp [ex']; ring

lemma conj_Rr (r η : ℝ) : conj (Rr r η) = Rr r η := Complex.conj_ofReal _
lemma conj_yy (η : ℝ) : conj (yy η) = yy η := Complex.conj_ofReal _

lemma conj_four : conj (4 : ℂ) = 4 := map_ofNat _ 4

lemma hasDerivAt_E3 {γ : ℝ → Fin 3 → ℂ} {γ' : Fin 3 → ℂ} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) s) :
    HasDerivAt (fun s => (WithLp.toLp 2 (γ s) : E3)) (WithLp.toLp 2 γ') s :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap.hasFDerivAt
    (x := γ s)).comp_hasDerivAt s (hasDerivAt_pi.2 h)

lemma fderiv_apply_eq (g : E3 → ℂ) (P v : E3) :
    fderiv ℝ g P v = ∑ j, (holomorphicDerivative j g P * v j
      + antiholomorphicDerivative j g P * conj (v j)) := by
  have hv : v = ∑ j, ((v j).re • EuclideanSpace.single j (1 : ℂ)
      + (v j).im • EuclideanSpace.single j Complex.I) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, Complex.re_add_im]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul]
  simp only [holomorphicDerivative, antiholomorphicDerivative, Complex.real_smul]
  set A := fderiv ℝ g P (EuclideanSpace.single j 1)
  set B := fderiv ℝ g P (EuclideanSpace.single j Complex.I)
  have h1 : v j = (v j).re + (v j).im * Complex.I := (Complex.re_add_im _).symm
  have h2 : conj (v j) = (v j).re - (v j).im * Complex.I := by
    exact Complex.ext (by simp) (by simp)
  rw [h2]
  nth_rewrite 3 [h1]
  linear_combination ((v j).im * B : ℂ) * Complex.I_sq

section
variable {g : E3 → ℂ} (hg : ContDiffOn ℝ ∞ g Om)
include hg

lemma diffAt {P : E3} (hP : P ∈ Om) : DifferentiableAt ℝ g P :=
  (hg.contDiffAt (Om.isOpen.mem_nhds hP)).differentiableAt (by simp)

lemma smooth_fderiv (v : E3) : ContDiffOn ℝ ∞ (fun P => fderiv ℝ g P v) Om :=
  (hg.fderiv_of_isOpen Om.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma smooth_holo (j : Fin 3) : ContDiffOn ℝ ∞ (holomorphicDerivative j g) Om := by
  unfold holomorphicDerivative
  exact ((smooth_fderiv hg _).sub (contDiffOn_const.mul (smooth_fderiv hg _))).div_const _

lemma smooth_anti (j : Fin 3) : ContDiffOn ℝ ∞ (antiholomorphicDerivative j g) Om := by
  unfold antiholomorphicDerivative
  exact ((smooth_fderiv hg _).add (contDiffOn_const.mul (smooth_fderiv hg _))).div_const _

lemma cont_Pt (r : ℝ) : Continuous fun s : ℝ × (ℝ × ℝ × ℝ × ℝ) => g (Pt s.1 r s.2) :=
  hg.continuousOn.comp_continuous (continuous_Pt r) fun s => Pt_mem _ _ _

lemma cont_Pt' (w r : ℝ) : Continuous fun q => g (Pt w r q) :=
  hg.continuousOn.comp_continuous (continuous_Pt' w r) fun s => Pt_mem _ _ _

lemma chain {γ : ℝ → Fin 3 → ℂ} {γ' : Fin 3 → ℂ} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun s => γ s i) (γ' i) s) (hm : (WithLp.toLp 2 (γ s) : E3) ∈ Om) :
    HasDerivAt (fun s => g (WithLp.toLp 2 (γ s)))
      (∑ j, (holomorphicDerivative j g (WithLp.toLp 2 (γ s)) * γ' j
      + antiholomorphicDerivative j g (WithLp.toLp 2 (γ s)) * conj (γ' j))) s := by
  have := (diffAt hg hm).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_E3 h)
  rw [fderiv_apply_eq] at this
  exact this

variable (w r x η p θ : ℝ)

lemma Pt_dx : HasDerivAt (fun x => g (Pt w r (x, η, p, θ)))
    (holomorphicDerivative 0 g (Pt w r (x, η, p, θ))
      + antiholomorphicDerivative 0 g (Pt w r (x, η, p, θ))) x := by
  have := chain hg (γ := fun x => ![(x : ℂ) + yy η * Complex.I, (w : ℂ), Rr r η * p * ex θ])
    (γ' := ![1, 0, 0]) (s := x) (fun i => by
      fin_cases i
      · simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (yy η * Complex.I)
      · simpa using hasDerivAt_const x (w : ℂ)
      · simpa using hasDerivAt_const x (Rr r η * p * ex θ)) (Pt_mem w r (x, η, p, θ))
  simpa [Fin.sum_univ_three, Pt] using this

lemma Pt_dp : HasDerivAt (fun p => g (Pt w r (x, η, p, θ)))
    (Rr r η * (ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))
      + ex' θ * antiholomorphicDerivative 2 g (Pt w r (x, η, p, θ)))) p := by
  have := chain hg (γ := fun p : ℝ => ![(x : ℂ) + yy η * Complex.I, (w : ℂ), Rr r η * p * ex θ])
    (γ' := ![0, 0, Rr r η * ex θ]) (s := p) (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const p ((x : ℂ) + yy η * Complex.I)
      · simpa using hasDerivAt_const p (w : ℂ)
      · simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul (Rr r η)).mul_const (ex θ))
    (Pt_mem w r (x, η, p, θ))
  refine this.congr_deriv ?_
  simp [Fin.sum_univ_three, conj_ex, conj_Rr, conj_yy, conj_four, Pt]
  ring

lemma Pt_dθ : HasDerivAt (fun θ => g (Pt w r (x, η, p, θ)))
    (Rr r η * p * Complex.I * (ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))
      - ex' θ * antiholomorphicDerivative 2 g (Pt w r (x, η, p, θ)))) θ := by
  have := chain hg (γ := fun θ : ℝ => ![(x : ℂ) + yy η * Complex.I, (w : ℂ), Rr r η * p * ex θ])
    (γ' := ![0, 0, Rr r η * p * (Complex.I * ex θ)]) (s := θ) (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const θ ((x : ℂ) + yy η * Complex.I)
      · simpa using hasDerivAt_const θ (w : ℂ)
      · simpa using (ex_d θ).const_mul (Rr r η * p))
    (Pt_mem w r (x, η, p, θ))
  refine this.congr_deriv ?_
  simp [Fin.sum_univ_three, conj_ex, conj_Rr, conj_yy, conj_four, Pt]
  ring

lemma Pt_dη : HasDerivAt (fun η => g (Pt w r (x, η, p, θ)))
    (yy η * Complex.I * (holomorphicDerivative 0 g (Pt w r (x, η, p, θ))
      - antiholomorphicDerivative 0 g (Pt w r (x, η, p, θ)))
      - 1 / 4 * p * (Rr r η * (ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))
      + ex' θ * antiholomorphicDerivative 2 g (Pt w r (x, η, p, θ))))) η := by
  have := chain hg (γ := fun η : ℝ => ![(x : ℂ) + yy η * Complex.I, (w : ℂ), Rr r η * p * ex θ])
    (γ' := ![yy η * Complex.I, 0, -(1 / 4) * Rr r η * p * ex θ]) (s := η) (fun i => by
      fin_cases i
      · simpa using ((yy_d η).mul_const Complex.I).const_add (x : ℂ)
      · simpa using hasDerivAt_const η (w : ℂ)
      · simpa using ((Rr_d r η).mul_const (p : ℂ)).mul_const (ex θ))
    (Pt_mem w r (x, η, p, θ))
  refine this.congr_deriv ?_
  simp [Fin.sum_univ_three, conj_ex, conj_Rr, conj_yy, conj_four, Pt]
  ring

end

end
end M377.E
end

section
namespace M377.E
open OMA.S_mo_377751 MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ComplexConjugate

noncomputable section

lemma circle_eq {L N S : ℝ → ℂ} (hL : Continuous L) (hN : Continuous N)
    (hS : ∀ t, HasDerivAt S (L t - N t) t) (hp : S (2 * Real.pi) = S 0) :
    ∫ t in (0 : ℝ)..2 * Real.pi, L t = ∫ t in (0 : ℝ)..2 * Real.pi, N t := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun t _ => hS t) ((hL.sub hN).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hL.intervalIntegrable _ _) (hN.intervalIntegrable _ _), hp,
    sub_self, sub_eq_zero] at this
  exact this

lemma green {L N P Pp : ℝ × ℝ → ℂ} {S : ℝ → ℝ → ℂ} (hL : Continuous L) (hN : Continuous N)
    (hP : Continuous P) (hPp : Continuous Pp)
    (hd : ∀ p t, HasDerivAt (fun p => P (p, t)) (Pp (p, t)) p)
    (hS : ∀ p t, HasDerivAt (S p) (L (p, t) - (Pp (p, t) + N (p, t))) t)
    (hp : ∀ p, S p (2 * Real.pi) = S p 0) :
    ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, L (p, t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, P (1, t)) - (∫ t in (0 : ℝ)..2 * Real.pi, P (0, t))
        + ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, N (p, t) := by
  have h1 (p : ℝ) : ∫ t in (0 : ℝ)..2 * Real.pi, L (p, t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, Pp (p, t)) + ∫ t in (0 : ℝ)..2 * Real.pi, N (p, t) := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop [ex, ex', yy, Rr] : Continuous fun t => Pp (p, t)).intervalIntegrable _ _)
      ((by fun_prop [ex, ex', yy, Rr] : Continuous fun t => N (p, t)).intervalIntegrable _ _)]
    exact circle_eq (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (hS p) (hp p)
  simp_rw [h1]
  rw [intervalIntegral.integral_add ((continuous_int hPp _ _).intervalIntegrable _ _)
    ((continuous_int hN _ _).intervalIntegrable _ _)]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ => hasDerivAt_int hP hPp hd 0 (2 * Real.pi) p)
    ((continuous_int hPp _ _).intervalIntegrable _ _)

lemma greenlog {X K Kp : ℝ × ℝ → ℂ} {S : ℝ → ℝ → ℂ} (hX : Continuous X) (hK : Continuous K)
    (hKp : Continuous Kp) (hd : ∀ p t, HasDerivAt (fun p => K (p, t)) (Kp (p, t)) p)
    (hS : ∀ p t, HasDerivAt (S p) (p * X (p, t) - (p * Kp (p, t) + K (p, t))) t)
    (hp : ∀ p, S p (2 * Real.pi) = S p 0) :
    ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, (Real.negMulLog p : ℂ) * X (p, t) =
      ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, K (p, t) := by
  simp_rw [intervalIntegral.integral_const_mul]
  refine log_weight (continuous_int hX _ _) (continuous_int hKp _ _)
    (fun p => hasDerivAt_int hK hKp hd 0 (2 * Real.pi) p) fun p => ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((by fun_prop [ex, ex', yy, Rr] : Continuous fun t => (p : ℂ) * Kp (p, t)).intervalIntegrable _ _)
      ((by fun_prop [ex, ex', yy, Rr] : Continuous fun t => K (p, t)).intervalIntegrable _ _)]
  exact circle_eq (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (hS p) (hp p)

lemma ex_per : ex (2 * Real.pi) = ex 0 := by simp [ex, Complex.exp_two_pi_mul_I]
lemma ex'_per : ex' (2 * Real.pi) = ex' 0 := by
  rw [← conj_ex, ex_per, conj_ex]

lemma Pt_per (w r x η p : ℝ) : Pt w r (x, η, p, 2 * Real.pi) = Pt w r (x, η, p, 0) := by
  simp [Pt, ex_per]

lemma Pt_zero (w r x η θ : ℝ) : Pt w r (x, η, 0, θ) = Pt w r (x, η, 0, 0) := by
  simp [Pt]

/-- Mean value inequality on circles. -/
lemma mean_ge {g : E3 → ℂ} (hg : ContDiffOn ℝ ∞ g Om)
    (hpos : ∀ P ∈ Om, 0 < (antiholomorphicDerivative 2 (holomorphicDerivative 2 g) P).re)
    (w r x η p : ℝ) (hp : 0 ≤ p) :
    2 * Real.pi * (g (Pt w r (x, η, 0, 0))).re ≤
      (∫ θ in (0 : ℝ)..2 * Real.pi, g (Pt w r (x, η, p, θ))).re := by
  have h2 := smooth_holo hg 2
  have h2' := smooth_anti hg 2
  have h22 := smooth_holo h2 2
  have h22' := smooth_anti h2 2
  have c0 := cont_Pt' hg w r
  have c2 := cont_Pt' h2 w r
  have c2' := cont_Pt' h2' w r
  have c22 := cont_Pt' h22 w r
  have c22' := cont_Pt' h22' w r
  set R := Rr r η with hR
  let H : ℝ → ℂ := fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, g (Pt w r (x, η, p, θ))
  let gp : ℝ × ℝ → ℂ := fun q => R * (ex q.2 * holomorphicDerivative 2 g (Pt w r (x, η, q.1, q.2))
      + ex' q.2 * antiholomorphicDerivative 2 g (Pt w r (x, η, q.1, q.2)))
  have cgp : Continuous gp := by
    have a1 := c2.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    have a2 := c2'.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    simp only [Function.comp_def] at a1 a2
    simp only [gp]
    fun_prop [ex, ex', yy, Rr]
  let Q : ℝ × ℝ → ℂ := fun q => q.1 * (R * (ex q.2 * holomorphicDerivative 2 g (Pt w r (x, η, q.1, q.2))))
  let Qp : ℝ × ℝ → ℂ := fun q => R * (ex q.2 * holomorphicDerivative 2 g (Pt w r (x, η, q.1, q.2)))
    + q.1 * (R * (ex q.2 * (R * (ex q.2 * holomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, q.1, q.2))
      + ex' q.2 * antiholomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, q.1, q.2))))))
  have cQ : Continuous Q := by
    have a1 := c2.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    simp only [Function.comp_def] at a1
    simp only [Q]
    fun_prop [ex, ex', yy, Rr]
  have cQp : Continuous Qp := by
    have a1 := c2.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    have a2 := c22.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    have a3 := c22'.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))
    simp only [Function.comp_def] at a1 a2 a3
    simp only [Qp]
    fun_prop [ex, ex', yy, Rr]
  have dH (p : ℝ) : HasDerivAt H (∫ θ in (0 : ℝ)..2 * Real.pi, gp (p, θ)) p :=
    hasDerivAt_int (f := fun q => g (Pt w r (x, η, q.1, q.2)))
      (c0.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x, η, q.1, q.2))) cgp
      (fun p t => Pt_dp hg w r x η p t) 0 (2 * Real.pi) p
  let M : ℝ → ℂ := fun p => ∫ θ in (0 : ℝ)..2 * Real.pi, Q (p, θ)
  have dM (p : ℝ) : HasDerivAt M (∫ θ in (0 : ℝ)..2 * Real.pi, Qp (p, θ)) p := by
    refine hasDerivAt_int (f := Q) cQ cQp (fun p t => ?_) 0 (2 * Real.pi) p
    have := (Complex.ofRealCLM.hasDerivAt (x := p)).mul
      (((Pt_dp h2 w r x η p t).const_mul (ex t)).const_mul R)
    refine this.congr_deriv ?_
    simp [Qp, ← hR]
  have cPt (p : ℝ) : Continuous fun θ : ℝ => (x, η, p, θ) := by fun_prop [ex, ex', yy, Rr]
  have eM (p : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, Qp (p, θ) = ∫ θ in (0 : ℝ)..2 * Real.pi,
      2 * R ^ 2 * p * antiholomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, p, θ)) := by
    refine circle_eq (S := fun θ => -Complex.I * R * (ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))))
      (by fun_prop [ex, ex', yy, Rr]) (continuous_const.mul (c22'.comp (cPt p))) (fun θ => ?_)
      (by simp only [Pt_per, ex_per])
    refine (((ex_d θ).mul (Pt_dθ h2 w r x η p θ)).const_mul (-Complex.I * R)).congr_deriv ?_
    simp only [Qp, ← hR]
    linear_combination (-R * ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))
      - R ^ 2 * p * ex θ * (ex θ * holomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, p, θ))
        - ex' θ * antiholomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, p, θ)))) * Complex.I_sq
      - 2 * R ^ 2 * p * antiholomorphicDerivative 2 (holomorphicDerivative 2 g) (Pt w r (x, η, p, θ)) * ex_mul_ex' θ
  have eH (p : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, p * gp (p, θ) = ∫ θ in (0 : ℝ)..2 * Real.pi, 2 * Q (p, θ) := by
    refine circle_eq (S := fun θ => Complex.I * g (Pt w r (x, η, p, θ)))
      (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (fun θ => ?_) (by simp only [Pt_per])
    refine ((Pt_dθ hg w r x η p θ).const_mul Complex.I).congr_deriv ?_
    simp only [Q, gp, ← hR]
    linear_combination R * p * (ex θ * holomorphicDerivative 2 g (Pt w r (x, η, p, θ))
      - ex' θ * antiholomorphicDerivative 2 g (Pt w r (x, η, p, θ))) * Complex.I_sq
  have hRr : R = ((r * Real.exp (-η / 4) : ℝ) : ℂ) := rfl
  have reint {f : ℝ → ℂ} (hf : Continuous f) : (∫ θ in (0 : ℝ)..2 * Real.pi, f θ).re
      = ∫ θ in (0 : ℝ)..2 * Real.pi, (f θ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have monM : MonotoneOn (fun p => (M p).re) (Ici 0) := by
    have hd (p : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p (dM p)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun p _ => (hd p).continuousAt.continuousWithinAt)
      (fun p _ => (hd p).differentiableAt.differentiableWithinAt) fun p hp => ?_
    rw [interior_Ici] at hp
    have := (hd p).deriv
    simp only [Function.comp_def, Complex.reCLM_apply] at this
    rw [this, eM p]
    refine le_of_le_of_eq ?_ (reint (f := fun θ => 2 * R ^ 2 * p * antiholomorphicDerivative 2
      (holomorphicDerivative 2 g) (Pt w r (x, η, p, θ))) (continuous_const.mul (c22'.comp (cPt p)))).symm
    refine intervalIntegral.integral_nonneg tp fun θ _ => ?_
    have h0 := hpos _ (Pt_mem w r (x, η, p, θ))
    have h3 : (2 * R ^ 2 * p : ℂ) = ((2 * (r * Real.exp (-η / 4)) ^ 2 * p : ℝ) : ℂ) := by
      rw [hRr]; push_cast; ring
    rw [h3, Complex.re_ofReal_mul]
    have : 0 < p := hp
    positivity
  have M0 : M 0 = 0 := by simp [M, Q]
  have monH : MonotoneOn (fun p => (H p).re) (Ici 0) := by
    have hd (p : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p (dH p)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun p _ => (hd p).continuousAt.continuousWithinAt)
      (fun p _ => (hd p).differentiableAt.differentiableWithinAt) fun p hp => ?_
    rw [interior_Ici] at hp
    have hp' : 0 < p := hp
    have := (hd p).deriv
    simp only [Function.comp_def, Complex.reCLM_apply] at this
    rw [this]
    have h1 := eH p
    rw [intervalIntegral.integral_const_mul (p : ℂ) (fun θ => gp (p, θ)),
      intervalIntegral.integral_const_mul (2 : ℂ) (fun θ => Q (p, θ))] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at h2
    have h3 := monM (mem_Ici.2 le_rfl) (mem_Ici.2 hp'.le) hp'.le
    simp only [M0, Complex.zero_re] at h3
    have h4 : 0 ≤ p * (∫ θ in (0 : ℝ)..2 * Real.pi, gp (p, θ)).re := by
      rw [h2]; exact mul_nonneg zero_le_two h3
    exact nonneg_of_mul_nonneg_right h4 hp'
  have := monH (mem_Ici.2 le_rfl) (mem_Ici.2 hp) hp
  refine le_trans (le_of_eq ?_) this
  simp only [H, Pt_zero w r x η]
  simp

end
end M377.E
end

section
namespace M377.E
open OMA.S_mo_377751 MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ComplexConjugate

noncomputable section

/-- `h` along `Pt`, with its Wirtinger derivatives `A, A'` in `z` and `C, C'` in `t`. -/
structure Jet (r : ℝ) (h A A' C C' : ℝ × ℝ × ℝ × ℝ → ℂ) : Prop where
  ch : Continuous h
  cA : Continuous A
  cA' : Continuous A'
  cC : Continuous C
  cC' : Continuous C'
  dx : ∀ x η p t, HasDerivAt (fun x => h (x, η, p, t)) (A (x, η, p, t) + A' (x, η, p, t)) x
  dη : ∀ x η p t, HasDerivAt (fun η => h (x, η, p, t))
    (yy η * Complex.I * (A (x, η, p, t) - A' (x, η, p, t))
      - 1 / 4 * p * (Rr r η * (ex t * C (x, η, p, t) + ex' t * C' (x, η, p, t)))) η
  dp : ∀ x η p t, HasDerivAt (fun p => h (x, η, p, t))
    (Rr r η * (ex t * C (x, η, p, t) + ex' t * C' (x, η, p, t))) p
  dθ : ∀ x η p t, HasDerivAt (fun t => h (x, η, p, t))
    (Rr r η * p * Complex.I * (ex t * C (x, η, p, t) - ex' t * C' (x, η, p, t))) t
  per : ∀ x η p, h (x, η, p, 2 * Real.pi) = h (x, η, p, 0)

lemma jet_of {g : E3 → ℂ} (hg : ContDiffOn ℝ ∞ g Om) (w r : ℝ) :
    Jet r (fun q => g (Pt w r q)) (fun q => holomorphicDerivative 0 g (Pt w r q))
      (fun q => antiholomorphicDerivative 0 g (Pt w r q))
      (fun q => holomorphicDerivative 2 g (Pt w r q))
      (fun q => antiholomorphicDerivative 2 g (Pt w r q)) where
  ch := cont_Pt' hg w r
  cA := cont_Pt' (smooth_holo hg 0) w r
  cA' := cont_Pt' (smooth_anti hg 0) w r
  cC := cont_Pt' (smooth_holo hg 2) w r
  cC' := cont_Pt' (smooth_anti hg 2) w r
  dx x η p t := Pt_dx hg w r x η p t
  dη x η p t := Pt_dη hg w r x η p t
  dp x η p t := Pt_dp hg w r x η p t
  dθ x η p t := Pt_dθ hg w r x η p t
  per x η p := by simp only [Pt_per]

def Bf (r : ℝ) (h33 : ℝ × ℝ × ℝ × ℝ → ℂ) (x η : ℝ) : ℂ :=
  ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi,
    (Real.negMulLog p : ℂ) * (Rr r η ^ 2 * h33 (x, η, p, t))

def Uf (r : ℝ) (h13 h31 : ℝ × ℝ × ℝ × ℝ → ℂ) (x η : ℝ) : ℂ :=
  ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi,
    1 / 2 * Rr r η * (ex' t * h13 (x, η, p, t) + ex t * h31 (x, η, p, t))

def Wf (r : ℝ) (h13 h31 h33 : ℝ × ℝ × ℝ × ℝ → ℂ) (x η : ℝ) : ℂ :=
  ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi,
    (1 / 2 * yy η * Complex.I * Rr r η * (ex' t * h13 (x, η, p, t) - ex t * h31 (x, η, p, t))
      - 1 / 4 * Rr r η ^ 2 * p * h33 (x, η, p, t))

lemma cnml : Continuous fun p : ℝ => (Real.negMulLog p : ℂ) :=
  Complex.continuous_ofReal.comp Real.continuous_negMulLog

lemma Rr2_d (r η : ℝ) : HasDerivAt (fun η => Rr r η ^ 2) (-(1 / 2) * Rr r η ^ 2) η := by
  have h : HasDerivAt (fun η => Rr r η * Rr r η) _ η := (Rr_d r η).mul (Rr_d r η)
  simp only [← sq] at h
  exact h.congr_deriv (by ring)

lemma yR_d (r η : ℝ) : HasDerivAt (fun η => 1 / 2 * yy η * Complex.I * Rr r η)
    (3 / 8 * Complex.I * (yy η * Rr r η)) η := by
  refine ((((yy_d η).const_mul (1 / 2)).mul_const Complex.I).mul (Rr_d r η)).congr_deriv ?_
  ring

section
variable {r : ℝ} {h11 A11 A11' C11 C11' h13 A13 A13' C13 C13' h31 A31 A31' C31 C31'
  h33 A33 A33' C33 C33' : ℝ × ℝ × ℝ × ℝ → ℂ}
  (J11 : Jet r h11 A11 A11' C11 C11') (J13 : Jet r h13 A13 A13' C13 C13')
  (J31 : Jet r h31 A31 A31' C31 C31') (J33 : Jet r h33 A33 A33' C33 C33')
  (k1 : ∀ q, A33 q = C13 q) (k2 : ∀ q, A33' q = C31' q)
  (k3 : ∀ q, A13' q = C11' q) (k4 : ∀ q, A31 q = C11 q)

set_option maxHeartbeats 1000000 in
include J13 J31 J33 k1 k2 in
lemma dBx (x η : ℝ) : HasDerivAt (fun x => Bf r h33 x η) (Uf r h13 h31 x η) x := by
  obtain ⟨c13, -, -, d13, d13', -, -, p13, t13, q13⟩ := J13
  obtain ⟨c31, -, -, d31, d31', -, -, p31, t31, q31⟩ := J31
  obtain ⟨c33, a33, a33', d33, d33', x33, -, -, -, -⟩ := J33
  have cn := cnml
  have h := hasDerivAt_int2
    (f := fun q => (Real.negMulLog q.2.1 : ℂ) * (Rr r η ^ 2 * h33 (q.1, η, q.2.1, q.2.2)))
    (f' := fun q => (Real.negMulLog q.2.1 : ℂ) * (Rr r η ^ 2 *
      (A33 (q.1, η, q.2.1, q.2.2) + A33' (q.1, η, q.2.1, q.2.2))))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun x p t => ((x33 x η p t).const_mul (Rr r η ^ 2)).const_mul (Real.negMulLog p : ℂ))
    0 1 0 (2 * Real.pi) x
  refine h.congr_deriv ?_
  refine greenlog (X := fun q => Rr r η ^ 2 * (A33 (x, η, q.1, q.2) + A33' (x, η, q.1, q.2)))
    (K := fun q => 1 / 2 * Rr r η * (ex' q.2 * h13 (x, η, q.1, q.2) + ex q.2 * h31 (x, η, q.1, q.2)))
    (Kp := fun q => 1 / 2 * Rr r η *
      (ex' q.2 * (Rr r η * (ex q.2 * C13 (x, η, q.1, q.2) + ex' q.2 * C13' (x, η, q.1, q.2)))
      + ex q.2 * (Rr r η * (ex q.2 * C31 (x, η, q.1, q.2) + ex' q.2 * C31' (x, η, q.1, q.2)))))
    (S := fun p t => 1 / 2 * Rr r η *
      (-Complex.I * (ex' t * h13 (x, η, p, t)) + Complex.I * (ex t * h31 (x, η, p, t))))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun p t => (((p13 x η p t).const_mul (ex' t)).add ((p31 x η p t).const_mul (ex t))).const_mul
      (1 / 2 * Rr r η))
    (fun p t => ?_) (fun p => by simp only [q13, q31, ex_per, ex'_per])
  refine (((((ex'_d t).mul (t13 x η p t)).const_mul (-Complex.I)).add
    (((ex_d t).mul (t31 x η p t)).const_mul Complex.I)).const_mul (1 / 2 * Rr r η)).congr_deriv ?_
  simp only [k1, k2]
  set R := Rr r η
  linear_combination (1 / 2 * R * (ex' t * h13 (x, η, p, t) - R * p * ex' t *
      (ex t * C13 (x, η, p, t) - ex' t * C13' (x, η, p, t)) + ex t * h31 (x, η, p, t)
      + R * p * ex t * (ex t * C31 (x, η, p, t) - ex' t * C31' (x, η, p, t)))) * Complex.I_sq
    + p * R ^ 2 * (C13 (x, η, p, t) + C31' (x, η, p, t)) * ex_mul_ex' t

set_option maxHeartbeats 1000000 in
include J13 J31 J33 k1 k2 in
lemma dBη (x η : ℝ) : HasDerivAt (fun η => Bf r h33 x η) (Wf r h13 h31 h33 x η) η := by
  obtain ⟨c13, -, -, d13, d13', -, -, p13, t13, q13⟩ := J13
  obtain ⟨c31, -, -, d31, d31', -, -, p31, t31, q31⟩ := J31
  obtain ⟨c33, a33, a33', d33, d33', -, e33, p33, -, -⟩ := J33
  have cn := cnml
  have h := hasDerivAt_int2
    (f := fun q => (Real.negMulLog q.2.1 : ℂ) * (Rr r q.1 ^ 2 * h33 (x, q.1, q.2.1, q.2.2)))
    (f' := fun q => (Real.negMulLog q.2.1 : ℂ) * (-(1 / 2) * Rr r q.1 ^ 2 * h33 (x, q.1, q.2.1, q.2.2)
      + Rr r q.1 ^ 2 * (yy q.1 * Complex.I * (A33 (x, q.1, q.2.1, q.2.2) - A33' (x, q.1, q.2.1, q.2.2))
      - 1 / 4 * q.2.1 * (Rr r q.1 * (ex q.2.2 * C33 (x, q.1, q.2.1, q.2.2)
        + ex' q.2.2 * C33' (x, q.1, q.2.1, q.2.2))))))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun η p t => by
      refine (((Rr2_d r η).mul (e33 x η p t)).const_mul (Real.negMulLog p : ℂ)).congr_deriv ?_
      ring) 0 1 0 (2 * Real.pi) η
  refine h.congr_deriv ?_
  refine greenlog (X := fun q => (-(1 / 2) * Rr r η ^ 2 * h33 (x, η, q.1, q.2)
      + Rr r η ^ 2 * (yy η * Complex.I * (A33 (x, η, q.1, q.2) - A33' (x, η, q.1, q.2))
      - 1 / 4 * q.1 * (Rr r η * (ex q.2 * C33 (x, η, q.1, q.2) + ex' q.2 * C33' (x, η, q.1, q.2))))))
    (K := fun q => (1 / 2 * yy η * Complex.I * Rr r η *
      (ex' q.2 * h13 (x, η, q.1, q.2) - ex q.2 * h31 (x, η, q.1, q.2))
      - 1 / 4 * Rr r η ^ 2 * q.1 * h33 (x, η, q.1, q.2)))
    (Kp := fun q => (1 / 2 * yy η * Complex.I * Rr r η *
      (ex' q.2 * (Rr r η * (ex q.2 * C13 (x, η, q.1, q.2) + ex' q.2 * C13' (x, η, q.1, q.2)))
      - ex q.2 * (Rr r η * (ex q.2 * C31 (x, η, q.1, q.2) + ex' q.2 * C31' (x, η, q.1, q.2))))
      - 1 / 4 * Rr r η ^ 2 * (h33 (x, η, q.1, q.2)
        + q.1 * (Rr r η * (ex q.2 * C33 (x, η, q.1, q.2) + ex' q.2 * C33' (x, η, q.1, q.2))))))
    (S := fun p t => 1 / 2 * yy η * Complex.I * Rr r η *
      (-Complex.I * (ex' t * h13 (x, η, p, t)) + -Complex.I * (ex t * h31 (x, η, p, t))))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun p t => ((((p13 x η p t).const_mul (ex' t)).sub ((p31 x η p t).const_mul (ex t))).const_mul
      (1 / 2 * yy η * Complex.I * Rr r η)).sub
      ((((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul (1 / 4 * Rr r η ^ 2)).mul (p33 x η p t)).congr_deriv
        (by simp; ring)))
    (fun p t => ?_) (fun p => by simp only [q13, q31, ex_per, ex'_per])
  refine (((((ex'_d t).mul (t13 x η p t)).const_mul (-Complex.I)).add
    (((ex_d t).mul (t31 x η p t)).const_mul (-Complex.I))).const_mul
      (1 / 2 * yy η * Complex.I * Rr r η)).congr_deriv ?_
  simp only [k1, k2]
  set R := Rr r η
  set y := yy η
  linear_combination (1 / 2 * y * Complex.I * R * (ex' t * h13 (x, η, p, t) - R * p * ex' t *
      (ex t * C13 (x, η, p, t) - ex' t * C13' (x, η, p, t)) - ex t * h31 (x, η, p, t)
      - R * p * ex t * (ex t * C31 (x, η, p, t) - ex' t * C31' (x, η, p, t)))) * Complex.I_sq
    + y * Complex.I * p * R ^ 2 * (C13 (x, η, p, t) - C31' (x, η, p, t)) * ex_mul_ex' t

lemma int2_lin {f g h : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (c : ℂ) (d : ℝ) :
    c * (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..d, f (p, t)) + (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..d, g (p, t))
      - (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..d, h (p, t)) =
    ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..d, (c * f (p, t) + g (p, t) - h (p, t)) := by
  have e (p : ℝ) : ∫ t in (0 : ℝ)..d, (c * f (p, t) + g (p, t) - h (p, t)) =
      c * (∫ t in (0 : ℝ)..d, f (p, t)) + (∫ t in (0 : ℝ)..d, g (p, t)) - ∫ t in (0 : ℝ)..d, h (p, t) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _)
      (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _)
      (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _), intervalIntegral.integral_const_mul]
  have cf := continuous_int hf 0 d
  have cg := continuous_int hg 0 d
  have ch := continuous_int hh 0 d
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _)
      (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _)
      (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _), intervalIntegral.integral_const_mul]

variable (r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33') in
def uI (q : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  1 / 2 * Rr r q.2.1 * (ex' q.2.2.2 * (A13 q + A13' q) + ex q.2.2.2 * (A31 q + A31' q))

variable (r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33') in
def wI (q : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  3 / 8 * Complex.I * (yy q.2.1 * Rr r q.2.1) * (ex' q.2.2.2 * h13 q - ex q.2.2.2 * h31 q)
    + 1 / 2 * yy q.2.1 * Complex.I * Rr r q.2.1 *
      (ex' q.2.2.2 * (yy q.2.1 * Complex.I * (A13 q - A13' q)
        - 1 / 4 * q.2.2.1 * (Rr r q.2.1 * (ex q.2.2.2 * C13 q + ex' q.2.2.2 * C13' q)))
      - ex q.2.2.2 * (yy q.2.1 * Complex.I * (A31 q - A31' q)
        - 1 / 4 * q.2.2.1 * (Rr r q.2.1 * (ex q.2.2.2 * C31 q + ex' q.2.2.2 * C31' q))))
    + 1 / 8 * Rr r q.2.1 ^ 2 * q.2.2.1 * h33 q
    - 1 / 4 * Rr r q.2.1 ^ 2 * q.2.2.1 * (yy q.2.1 * Complex.I * (A33 q - A33' q)
      - 1 / 4 * q.2.2.1 * (Rr r q.2.1 * (ex q.2.2.2 * C33 q + ex' q.2.2.2 * C33' q)))

variable (r h13 h31 h33) in
def vI (q : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  1 / 2 * yy q.2.1 * Complex.I * Rr r q.2.1 * (ex' q.2.2.2 * h13 q - ex q.2.2.2 * h31 q)
    - 1 / 4 * Rr r q.2.1 ^ 2 * q.2.2.1 * h33 q

set_option maxHeartbeats 1000000 in
include J13 J31 in
lemma cuI : Continuous (uI r A13 A13' A31 A31') := by
  have := J13.cA; have := J13.cA'; have := J31.cA; have := J31.cA'
  unfold uI; fun_prop [ex, ex', yy, Rr]

set_option maxHeartbeats 1000000 in
include J13 J31 J33 in
lemma cwI : Continuous (wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33') := by
  have := J13.ch; have := J13.cA; have := J13.cA'; have := J13.cC; have := J13.cC'
  have := J31.ch; have := J31.cA; have := J31.cA'; have := J31.cC; have := J31.cC'
  have := J33.ch; have := J33.cA; have := J33.cA'; have := J33.cC; have := J33.cC'
  unfold wI; fun_prop [ex, ex', yy, Rr]

set_option maxHeartbeats 1000000 in
include J13 J31 J33 in
lemma cvI : Continuous (vI r h13 h31 h33) := by
  have := J13.ch; have := J31.ch; have := J33.ch
  unfold vI; fun_prop [ex, ex', yy, Rr]

set_option maxHeartbeats 1000000 in
include J13 J31 in
lemma dU (x η : ℝ) : HasDerivAt (fun x => Uf r h13 h31 x η)
    (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, uI r A13 A13' A31 A31' (x, η, p, t)) x := by
  have c1 := J13.ch
  have c2 := J31.ch
  have c3 := cuI J13 J31
  exact hasDerivAt_int2
    (f := fun q => 1 / 2 * Rr r η * (ex' q.2.2 * h13 (q.1, η, q.2.1, q.2.2) + ex q.2.2 * h31 (q.1, η, q.2.1, q.2.2)))
    (f' := fun q => uI r A13 A13' A31 A31' (q.1, η, q.2.1, q.2.2))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun x p t => (((J13.dx x η p t).const_mul (ex' t)).add ((J31.dx x η p t).const_mul (ex t))).const_mul
      (1 / 2 * Rr r η))
    0 1 0 (2 * Real.pi) x

set_option maxHeartbeats 1000000 in
include J13 J31 J33 in
lemma dW (x η : ℝ) : HasDerivAt (fun η => Wf r h13 h31 h33 x η)
    (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi,
      wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33' (x, η, p, t)) η := by
  have c1 := cvI J13 J31 J33
  have c2 := cwI J13 J31 J33
  refine hasDerivAt_int2 (f := fun q => vI r h13 h31 h33 (x, q.1, q.2.1, q.2.2))
    (f' := fun q => wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33' (x, q.1, q.2.1, q.2.2))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (fun η p t => ?_) 0 1 0 (2 * Real.pi) η
  have h1 := (yR_d r η).mul (((J13.dη x η p t).const_mul (ex' t)).sub ((J31.dη x η p t).const_mul (ex t)))
  have h2 := (((Rr2_d r η).const_mul (1 / 4)).mul_const (p : ℂ)).mul (J33.dη x η p t)
  refine (h1.sub h2).congr_deriv ?_
  simp only [wI, Pi.sub_apply]
  ring

set_option maxHeartbeats 1000000 in
include J11 J13 J31 J33 k1 k2 k3 k4 in
lemma greenT (x η : ℝ) :
    ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, (yy η ^ 2 * uI r A13 A13' A31 A31' (x, η, p, t)
      + wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33' (x, η, p, t)
      - vI r h13 h31 h33 (x, η, p, t)) =
      (∫ t in (0 : ℝ)..2 * Real.pi, (yy η ^ 2 * h11 (x, η, 1, t)
        - 1 / 4 * Complex.I * yy η * Rr r η * (ex' t * h13 (x, η, 1, t) - ex t * h31 (x, η, 1, t))
        + 1 / 16 * Rr r η ^ 2 * h33 (x, η, 1, t)))
      - (∫ t in (0 : ℝ)..2 * Real.pi, yy η ^ 2 * h11 (x, η, 0, t))
      + ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, 1 / 4 * Rr r η ^ 2 * p * h33 (x, η, p, t) := by
  have cu := cuI J13 J31
  have cw := cwI J13 J31 J33
  have cv := cvI J13 J31 J33
  obtain ⟨c11, -, -, d11, d11', -, -, p11, -, -⟩ := J11
  obtain ⟨c13, a13, a13', d13, d13', x13, e13, p13, t13, q13⟩ := J13
  obtain ⟨c31, a31, a31', d31, d31', x31, e31, p31, t31, q31⟩ := J31
  obtain ⟨c33, a33, a33', d33, d33', x33, e33, p33, -, -⟩ := J33
  refine (green (L := fun q => yy η ^ 2 * uI r A13 A13' A31 A31' (x, η, q.1, q.2)
      + wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33' (x, η, q.1, q.2)
      - vI r h13 h31 h33 (x, η, q.1, q.2))
    (N := fun q => 1 / 4 * Rr r η ^ 2 * q.1 * h33 (x, η, q.1, q.2))
    (P := fun q => yy η ^ 2 * h11 (x, η, q.1, q.2)
        - (q.1 : ℂ) * (1 / 4 * Complex.I * yy η * Rr r η * (ex' q.2 * h13 (x, η, q.1, q.2) - ex q.2 * h31 (x, η, q.1, q.2)))
        + (q.1 : ℂ) * (q.1 * (1 / 16 * Rr r η ^ 2 * h33 (x, η, q.1, q.2))))
    (Pp := fun q => yy η ^ 2 * (Rr r η * (ex q.2 * C11 (x, η, q.1, q.2) + ex' q.2 * C11' (x, η, q.1, q.2)))
        - (1 / 4 * Complex.I * yy η * Rr r η * (ex' q.2 * h13 (x, η, q.1, q.2) - ex q.2 * h31 (x, η, q.1, q.2))
        + q.1 * (1 / 4 * Complex.I * yy η * Rr r η *
          (ex' q.2 * (Rr r η * (ex q.2 * C13 (x, η, q.1, q.2) + ex' q.2 * C13' (x, η, q.1, q.2)))
          - ex q.2 * (Rr r η * (ex q.2 * C31 (x, η, q.1, q.2) + ex' q.2 * C31' (x, η, q.1, q.2))))))
        + 1 / 16 * Rr r η ^ 2 * (2 * q.1 * h33 (x, η, q.1, q.2)
          + q.1 ^ 2 * (Rr r η * (ex q.2 * C33 (x, η, q.1, q.2) + ex' q.2 * C33' (x, η, q.1, q.2)))))
    (S := fun p t => -(1 / 8) * yy η * Complex.I * Rr r η *
      (-Complex.I * (ex' t * h13 (x, η, p, t)) + -Complex.I * (ex t * h31 (x, η, p, t))))
    (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (fun p t => ?_) (fun p t => ?_) (fun p => by simp only [q13, q31, ex_per, ex'_per])).trans ?_
  · have i := Complex.ofRealCLM.hasDerivAt (x := p)
    refine ((((p11 x η p t).const_mul (yy η ^ 2)).sub (i.mul
      (((((p13 x η p t).const_mul (ex' t)).sub ((p31 x η p t).const_mul (ex t)))).const_mul
        (1 / 4 * Complex.I * yy η * Rr r η)))).add
      (i.mul (i.mul ((p33 x η p t).const_mul (1 / 16 * Rr r η ^ 2))))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.mul_apply, Pi.sub_apply]
    ring
  · refine (((((ex'_d t).mul (t13 x η p t)).const_mul (-Complex.I)).add
      (((ex_d t).mul (t31 x η p t)).const_mul (-Complex.I))).const_mul
        (-(1 / 8) * yy η * Complex.I * Rr r η)).congr_deriv ?_
    simp only [uI, wI, vI, k1, k2, k3, k4]
    set R := Rr r η
    set y := yy η
    linear_combination (-(1 / 8) * y * Complex.I * R * (ex' t * h13 (x, η, p, t) - R * p * ex' t *
      (ex t * C13 (x, η, p, t) - ex' t * C13' (x, η, p, t)) - ex t * h31 (x, η, p, t)
      - R * p * ex t * (ex t * C31 (x, η, p, t) - ex' t * C31' (x, η, p, t)))
      - 1 / 2 * y ^ 2 * R * (ex' t * (A13 (x, η, p, t) - C11' (x, η, p, t))
        - ex t * (C11 (x, η, p, t) - A31' (x, η, p, t)))) * Complex.I_sq
      - 1 / 4 * y * Complex.I * p * R ^ 2 * (C13 (x, η, p, t) - C31' (x, η, p, t)) * ex_mul_ex' t
  · simp

include J11 J13 J31 J33 k1 k2 k3 k4 in
/-- The second derivatives, and Green's formula for the Laplacian. -/
lemma second (x η : ℝ) : ∃ Ux Wη : ℂ, HasDerivAt (fun x => Uf r h13 h31 x η) Ux x ∧
    HasDerivAt (fun η => Wf r h13 h31 h33 x η) Wη η ∧
    yy η ^ 2 * Ux + Wη - Wf r h13 h31 h33 x η =
      (∫ t in (0 : ℝ)..2 * Real.pi, (yy η ^ 2 * h11 (x, η, 1, t)
        - 1 / 4 * Complex.I * yy η * Rr r η * (ex' t * h13 (x, η, 1, t) - ex t * h31 (x, η, 1, t))
        + 1 / 16 * Rr r η ^ 2 * h33 (x, η, 1, t)))
      - (∫ t in (0 : ℝ)..2 * Real.pi, yy η ^ 2 * h11 (x, η, 0, t))
      + ∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, 1 / 4 * Rr r η ^ 2 * p * h33 (x, η, p, t) := by
  have cu := cuI J13 J31
  have cw := cwI J13 J31 J33
  have cv := cvI J13 J31 J33
  refine ⟨_, _, dU J13 J31 x η, dW J13 J31 J33 x η, ?_⟩
  rw [← greenT J11 J13 J31 J33 k1 k2 k3 k4 x η]
  exact int2_lin (f := fun q => uI r A13 A13' A31 A31' (x, η, q.1, q.2))
    (g := fun q => wI r h13 A13 A13' C13 C13' h31 A31 A31' C31 C31' h33 A33 A33' C33 C33' (x, η, q.1, q.2))
    (h := fun q => vI r h13 h31 h33 (x, η, q.1, q.2)) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr])
    (yy η ^ 2) (2 * Real.pi)

end

end
end M377.E
end

section
namespace M377.E
open OMA.S_mo_377751 MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ComplexConjugate

noncomputable section

lemma anti_conj {f g : E3 → ℂ} (hfg : ∀ p ∈ Om, g p = conj (f p)) (hf : ContDiffOn ℝ ∞ f Om)
    (j : Fin 3) {P : E3} (hP : P ∈ Om) :
    antiholomorphicDerivative j g P = conj (holomorphicDerivative j f P) := by
  have h1 : g =ᶠ[𝓝 P] fun p => conj (f p) := by
    filter_upwards [Om.isOpen.mem_nhds hP] with p hp using hfg p hp
  have h2 : HasFDerivAt (fun p => conj (f p)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f P)) P :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp P (diffAt hf hP).hasFDerivAt
  simp only [antiholomorphicDerivative, holomorphicDerivative, h1.fderiv_eq, h2.fderiv]
  simp [conj_ofNat', sub_eq_add_neg]
where conj_ofNat' : conj (2 : ℂ) = 2 := map_ofNat _ 2

lemma cf01 (k : ℤ) : cf k 0 * cf k 1 = 1 := by
  simp only [cf, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← zpow_add₀ dl_pos.ne']; simp

lemma exp_cf (k : ℤ) (η : ℝ) : Real.exp (η + Real.log (cf k 0)) = cf k 0 * Real.exp η := by
  rw [Real.exp_add, Real.exp_log (cf_pos k 0), mul_comm]

lemma exp_cf4 (k : ℤ) (η : ℝ) :
    Real.exp (-(η + Real.log (cf k 0)) / 4) = cf k 2 * Real.exp (-η / 4) := by
  have h : cf k 2 = Real.exp (k * Real.log dl) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log dl_pos, Real.rpow_intCast]; rfl
  rw [h, ← Real.exp_add, log_cf]
  congr 1; ring

lemma Pt_act (k m n : ℤ) (w r x η p θ : ℝ) :
    Pt (cf k 1 * w + (m - n * √2)) r (cf k 0 * x + (m + n * √2), η + Real.log (cf k 0), p, θ) =
      act k m n (Pt w r (x, η, p, θ)) := by
  ext i
  fin_cases i
  · simp [Pt, yy, exp_cf, tr, -Complex.ofReal_exp]; ring
  · simp [Pt, tr]
  · simp only [Pt, Rr, exp_cf4, act_apply, tr]
    simp [-Complex.ofReal_exp]; ring

variable {G : Coefficients 3}

lemma _root_.M377.Good.diag_pos (hG : Good G) {P : E3} (hP : P ∈ Om) (i : Fin 3) : 0 < (G P i i).re := by
  have h := hG.pos P hP (Pi.single i 1) (by simp)
  fin_cases i <;> simpa [Fin.sum_univ_three, Pi.single_apply] using h

lemma _root_.M377.Good.inv_re (hG : Good G) (k m n : ℤ) {P : E3} (hP : P ∈ Om) (i : Fin 3) :
    cf k i ^ 2 * (G (act k m n P) i i).re = (G P i i).re := by
  rw [← hG.inv k m n P hP i i, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

theorem obstruct (hG : Good G) (hK : KahlerOn G) (hF : FttOn G) : False := by
  -- choose the radius
  let q0 : ℝ × ℝ × ℝ → ℝ := fun q =>
    (Real.exp q.2.1 ^ 2 * (G (Pt q.2.2 1 (q.1, q.2.1, 0, 0)) 0 0).re) /
      (Real.exp (-q.2.1 / 4) ^ 2 * (G (Pt q.2.2 1 (q.1, q.2.1, 0, 0)) 2 2).re)
  have cG (i : Fin 3) (r : ℝ) : Continuous fun q : ℝ × ℝ × ℝ => (G (Pt q.2.2 r (q.1, q.2.1, 0, 0)) i i).re :=
    Complex.continuous_re.comp ((cont_Pt (hG.smooth i i) r).comp
      (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ × ℝ => (q.2.2, (q.1, q.2.1, (0 : ℝ), (0 : ℝ)))))
  have q0c : Continuous q0 := by
    have h1 := cG 0 1
    have h2 := cG 2 1
    refine Continuous.div (by fun_prop [ex, ex', yy, Rr]) (by fun_prop [ex, ex', yy, Rr]) fun q => ?_
    have := hG.diag_pos (Pt_mem q.2.2 1 (q.1, q.2.1, 0, 0)) 2
    positivity
  obtain ⟨x₁, η₁, w₁, hq⟩ := exists_max q0 q0c (by
    intro k m n x η w
    have h0 := hG.inv_re k m n (Pt_mem w 1 (x, η, 0, 0)) 0
    have h2 := hG.inv_re k m n (Pt_mem w 1 (x, η, 0, 0)) 2
    simp only [q0, Pt_act, exp_cf, exp_cf4]
    rw [← h0, ← h2]
    congr 1 <;> ring)
  set r : ℝ := √(8 * q0 (x₁, η₁, w₁) + 1) with hr
  have hq0 : 0 ≤ q0 (x₁, η₁, w₁) := by
    have h1 := hG.diag_pos (Pt_mem w₁ 1 (x₁, η₁, 0, 0)) 0
    have h2 := hG.diag_pos (Pt_mem w₁ 1 (x₁, η₁, 0, 0)) 2
    simp only [q0]; positivity
  have hr2 : r ^ 2 = 8 * q0 (x₁, η₁, w₁) + 1 := Real.sq_sqrt (by linarith)
  -- the maximum of `B`
  let B : ℝ → ℝ → ℝ → ℂ := fun x η w => Bf r (fun q => G (Pt w r q) 2 2) x η
  have cB : Continuous fun q : ℝ × ℝ × ℝ => B q.1 q.2.1 q.2.2 := by
    have cn := cnml
    have c := (cont_Pt (hG.smooth 2 2) r).comp (by fun_prop [ex, ex', yy, Rr] :
      Continuous fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => (q.1.1.2.2, (q.1.1.1, q.1.1.2.1, q.1.2, q.2)))
    simp only [Function.comp_def] at c
    exact continuous_int (f := fun q : (ℝ × ℝ × ℝ) × ℝ => ∫ t in (0 : ℝ)..2 * Real.pi,
      (Real.negMulLog q.2 : ℂ) * (Rr r q.1.2.1 ^ 2 * G (Pt q.1.2.2 r (q.1.1, q.1.2.1, q.2, t)) 2 2))
      (continuous_int (f := fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        (Real.negMulLog q.1.2 : ℂ) * (Rr r q.1.1.2.1 ^ 2 *
          G (Pt q.1.1.2.2 r (q.1.1.1, q.1.1.2.1, q.1.2, q.2)) 2 2))
        ((cn.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ => q.1.2)).mul
          ((((continuous_Rr r).comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
            q.1.1.2.1)).pow 2).mul c)) _ _) _ _
  obtain ⟨x₀, η₀, w₀, hB⟩ := exists_max (fun q => (B q.1 q.2.1 q.2.2).re)
    (Complex.continuous_re.comp cB) (by
    intro k m n x η w
    simp only [B, Bf, Pt_act]
    congr 1
    refine intervalIntegral.integral_congr fun p _ => intervalIntegral.integral_congr fun t _ => ?_
    rw [← hG.inv k m n _ (Pt_mem w r (x, η, p, t)) 2 2]
    simp only [Rr, exp_cf4]
    push_cast; ring)
  simp only at hB
  -- the jets
  have J (i j : Fin 3) := jet_of (hG.smooth i j) w₀ r
  have hc (i j : Fin 3) : ∀ p ∈ Om, G p j i = conj (G p i j) := fun p hp => hG.herm p hp i j
  have k1 (q) : holomorphicDerivative 0 (fun P => G P 2 2) (Pt w₀ r q) =
      holomorphicDerivative 2 (fun P => G P 0 2) (Pt w₀ r q) := hK _ (Pt_mem _ _ _) 0 2 2
  have k4 (q) : holomorphicDerivative 0 (fun P => G P 2 0) (Pt w₀ r q) =
      holomorphicDerivative 2 (fun P => G P 0 0) (Pt w₀ r q) := hK _ (Pt_mem _ _ _) 0 2 0
  have k2 (q) : antiholomorphicDerivative 0 (fun P => G P 2 2) (Pt w₀ r q) =
      antiholomorphicDerivative 2 (fun P => G P 2 0) (Pt w₀ r q) := by
    rw [anti_conj (hc 2 2) (hG.smooth 2 2) 0 (Pt_mem _ _ _),
      anti_conj (hc 0 2) (hG.smooth 0 2) 2 (Pt_mem _ _ _), k1]
  have k3 (q) : antiholomorphicDerivative 0 (fun P => G P 0 2) (Pt w₀ r q) =
      antiholomorphicDerivative 2 (fun P => G P 0 0) (Pt w₀ r q) := by
    rw [anti_conj (hc 2 0) (hG.smooth 2 0) 0 (Pt_mem _ _ _),
      anti_conj (hc 0 0) (hG.smooth 0 0) 2 (Pt_mem _ _ _), k4]
  have dB1 (x : ℝ) := dBx (J 0 2) (J 2 0) (J 2 2) k1 k2 x η₀
  have dB2 (η : ℝ) := dBη (J 0 2) (J 2 0) (J 2 2) k1 k2 x₀ η
  obtain ⟨Ux, Wη, hU, hW, hT⟩ := second (J 0 0) (J 0 2) (J 2 0) (J 2 2) k1 k2 k3 k4 x₀ η₀
  have re_d {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
      HasDerivAt (fun x => (f x).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have t1 := second_test (fun x => re_d (dB1 x)) (re_d hU) (fun x => hB x η₀ w₀)
  have t2 := second_test (fun η => re_d (dB2 η)) (re_d hW) (fun η => hB x₀ η w₀)
  have reint {f : ℝ → ℂ} (hf : Continuous f) (b : ℝ) : (∫ θ in (0 : ℝ)..b, f θ).re
      = ∫ θ in (0 : ℝ)..b, (f θ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set E : ℝ := Real.exp η₀ with hE
  set ρ : ℝ := r * Real.exp (-η₀ / 4) with hρ
  have hyy : yy η₀ = (E : ℂ) := rfl
  have hRr : Rr r η₀ = (ρ : ℂ) := rfl
  have hE0 : 0 < E := Real.exp_pos _
  set g0 := (G (Pt w₀ r (x₀, η₀, 0, 0)) 0 0).re with hg0
  set F0 := (G (Pt w₀ r (x₀, η₀, 0, 0)) 2 2).re with hF0
  have F0pos : 0 < F0 := hG.diag_pos (Pt_mem _ _ _) 2
  have c00 := (J 0 0).ch
  have c02 := (J 0 2).ch
  have c20 := (J 2 0).ch
  have c22 := (J 2 2).ch
  have slice {h : ℝ × ℝ × ℝ × ℝ → ℂ} (hh : Continuous h) (p : ℝ) : Continuous fun t => h (x₀, η₀, p, t) :=
    hh.comp (by fun_prop [ex, ex', yy, Rr])
  -- the three terms
  have T1 : 0 ≤ (∫ t in (0 : ℝ)..2 * Real.pi, (yy η₀ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 0 0
        - 1 / 4 * Complex.I * yy η₀ * Rr r η₀ * (ex' t * G (Pt w₀ r (x₀, η₀, 1, t)) 0 2
          - ex t * G (Pt w₀ r (x₀, η₀, 1, t)) 2 0)
        + 1 / 16 * Rr r η₀ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 2 2)).re := by
    have s1 := slice c00 1
    have s2 := slice c02 1
    have s3 := slice c20 1
    have s4 := slice c22 1
    refine le_of_le_of_eq ?_ (reint (f := fun t => yy η₀ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 0 0
        - 1 / 4 * Complex.I * yy η₀ * Rr r η₀ * (ex' t * G (Pt w₀ r (x₀, η₀, 1, t)) 0 2
          - ex t * G (Pt w₀ r (x₀, η₀, 1, t)) 2 0)
        + 1 / 16 * Rr r η₀ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 2 2)
      (((continuous_const.mul s1).sub (continuous_const.mul ((continuous_ex'.mul s2).sub
      (continuous_ex.mul s3)))).add (continuous_const.mul s4)) _).symm
    refine intervalIntegral.integral_nonneg tp fun t _ => ?_
    have hv : (![(E : ℂ), 0, 1 / 4 * Complex.I * ρ * ex t] : Fin 3 → ℂ) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
      exact hE0.ne' this
    refine ((hG.pos _ (Pt_mem w₀ r (x₀, η₀, 1, t)) _ hv).le).trans (le_of_eq ?_)
    congr 1
    have e4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
    simp only [Fin.sum_univ_three, hyy, hRr]
    simp [conj_ex, e4]
    linear_combination (-(1 / 16) * ρ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 2 2 * ex t * ex' t) * Complex.I_sq
      + (1 / 16) * ρ ^ 2 * G (Pt w₀ r (x₀, η₀, 1, t)) 2 2 * ex_mul_ex' t
  have T2 : (∫ t in (0 : ℝ)..2 * Real.pi, yy η₀ ^ 2 * G (Pt w₀ r (x₀, η₀, 0, t)) 0 0).re =
      2 * Real.pi * (E ^ 2 * g0) := by
    simp only [Pt_zero w₀ r x₀ η₀]
    rw [intervalIntegral.integral_const, sub_zero, Complex.smul_re, smul_eq_mul, hyy,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have T3 : 1 / 4 * ρ ^ 2 * (Real.pi * F0) ≤ (∫ p in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi,
      1 / 4 * Rr r η₀ ^ 2 * p * G (Pt w₀ r (x₀, η₀, p, t)) 2 2).re := by
    have ci : Continuous fun p : ℝ => ∫ t in (0 : ℝ)..2 * Real.pi, G (Pt w₀ r (x₀, η₀, p, t)) 2 2 :=
      continuous_int (f := fun q : ℝ × ℝ => G (Pt w₀ r (x₀, η₀, q.1, q.2)) 2 2)
        (c22.comp (by fun_prop [ex, ex', yy, Rr] : Continuous fun q : ℝ × ℝ => (x₀, η₀, q.1, q.2))) _ _
    simp_rw [intervalIntegral.integral_const_mul]
    rw [reint (by fun_prop [ex, ex', yy, Rr])]
    have e : ∫ p in (0 : ℝ)..1, 1 / 4 * ρ ^ 2 * (2 * Real.pi * F0) * p = 1 / 4 * ρ ^ 2 * (Real.pi * F0) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [← e]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop [ex, ex', yy, Rr]) _ _)
      ((Complex.continuous_re.comp (by fun_prop [ex, ex', yy, Rr])).intervalIntegrable _ _) fun p hp => ?_
    have m := mean_ge (hG.smooth 2 2) (fun P hP => hF P hP) w₀ r x₀ η₀ p hp.1
    have h3 : (1 / 4 * Rr r η₀ ^ 2 * p : ℂ) = ((1 / 4 * ρ ^ 2 * p : ℝ) : ℂ) := by
      rw [hRr]; push_cast; ring
    rw [h3, Complex.re_ofReal_mul]
    have : 0 ≤ 1 / 4 * ρ ^ 2 * p := by have := hp.1; positivity
    nlinarith [mul_le_mul_of_nonneg_left m this]
  -- the radius is large enough
  have T4 : 8 * (E ^ 2 * g0) < ρ ^ 2 * F0 := by
    have h := hq x₀ η₀ w₀
    have hp0 : Pt w₀ 1 (x₀, η₀, 0, 0) = Pt w₀ r (x₀, η₀, 0, 0) := by simp [Pt]
    simp only [q0, hp0] at h
    simp only [q0] at hr2
    have hs : 0 < Real.exp (-η₀ / 4) ^ 2 * F0 := by positivity
    rw [div_le_iff₀ hs] at h
    rw [hρ, mul_pow, hr2]
    nlinarith
  have eU : (yy η₀ ^ 2 * Ux).re = E ^ 2 * Ux.re := by
    rw [hyy, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hTre := congrArg Complex.re hT
  rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.sub_re, T2, t2.1, eU] at hTre
  have hpi := Real.pi_pos
  have h1 : E ^ 2 * Ux.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) t1.2
  have h2 := t2.2
  nlinarith [mul_lt_mul_of_pos_left T4 hpi]

end
end M377.E
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377751.main) := by
  intro h
  obtain ⟨X, i1, i2, i3, i4, i5, i6, hto, hfrom⟩ := M377.transfer
  obtain ⟨GK, hGK, hK⟩ := M377.exK
  obtain ⟨GH, hGH, hH⟩ := M377.exH
  obtain ⟨g, hg, hgK, -⟩ := hto GK hGK
  obtain ⟨g', hg', -, hgH⟩ := hto GH hGH
  obtain ⟨k, hk, hkn⟩ := h 3 X ⟨g, hgK hK⟩ ⟨g', hg', hgH hH⟩
  obtain ⟨G, hG, hGk, hGf⟩ := hfrom k hk.1
  exact M377.E.obstruct hG (hGk hk) (hGf hkn)
