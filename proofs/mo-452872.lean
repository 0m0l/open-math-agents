import OMAStatements.S_mo_452872

/-! Proof draft held locally until statement PR128035 merges.
The original indicator kernel is retained. Smoothness follows from smooth
Banach-space Picard dependence and equivariance under spatial translations. -/

open Set Filter Metric
open scoped Topology

namespace OMA.CompactDerivativePreparation

variable {P X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def commute (g : C(X, P →L[ℝ] V)) : P →L[ℝ] C(X, V) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun x => g x v, by fun_prop⟩
      map_add' := by intro v w; ext x; simp
      map_smul' := by intro a v; ext x; simp }
    ‖g‖ (fun v => by
      change ‖(⟨fun x => g x v, by fun_prop⟩ : C(X, V))‖ ≤ ‖g‖ * ‖v‖
      apply (ContinuousMap.norm_le (⟨fun x => g x v, by fun_prop⟩ : C(X, V))
        (mul_nonneg (norm_nonneg g) (norm_nonneg v))).mpr
      intro x
      exact ((g x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v)))

lemma norm_commute_le (g : C(X, P →L[ℝ] V)) : ‖commute g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (commute g) (norm_nonneg g)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  exact ((g x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg v))

noncomputable def commuteCLM : C(X, P →L[ℝ] V) →L[ℝ] (P →L[ℝ] C(X, V)) :=
  LinearMap.mkContinuous
    { toFun := fun g : C(X, P →L[ℝ] V) => commute g
      map_add' := by intro g h; ext v x; simp [commute]
      map_smul' := by intro a g; ext v x; simp [commute] }
    1 (fun g => by
      change ‖commute g‖ ≤ 1 * ‖g‖
      simpa only [one_mul] using norm_commute_le g)

lemma commuteCLM_apply (g : C(X, P →L[ℝ] V)) (v : P) (x : X) :
    commuteCLM g v x = g x v := rfl

lemma hasFDerivAt_continuousMap
    (f : P → C(X, V)) (df : P → P →L[ℝ] C(X, V))
    (hdf : Continuous df)
    (hpoint : ∀ p x, HasFDerivAt (fun q => f q x)
      ((ContinuousMap.evalCLM ℝ x).comp (df p)) p) (p : P) :
    HasFDerivAt f (df p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, ‖df q - df p‖ < ε := by
    simpa only [dist_eq_norm] using (hdf.continuousAt.eventually (Metric.ball_mem_nhds (df p) hε))
  obtain ⟨δ, hδ, hδbound⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with h hh
  have hph : p + h ∈ ball p δ := by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hh
  have hp : p ∈ ball p δ := mem_ball_self hδ
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro x
  let g : P → V := fun q => f q x - (df p q) x
  let gd : P → P →L[ℝ] V := fun q =>
    (ContinuousMap.evalCLM ℝ x).comp (df q) - (ContinuousMap.evalCLM ℝ x).comp (df p)
  have hg : ∀ q ∈ ball p δ, HasFDerivWithinAt g (gd q) (ball p δ) q := by
    intro q hq
    exact ((hpoint q x).sub ((ContinuousMap.evalCLM ℝ x).comp (df p)).hasFDerivAt).hasFDerivWithinAt
  have hgd : ∀ q ∈ ball p δ, ‖gd q‖ ≤ ε := by
    intro q hq
    calc
      ‖gd q‖ ≤ ‖df q - df p‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro v
        change ‖((df q - df p) v) x‖ ≤ ‖df q - df p‖ * ‖v‖
        exact (((df q - df p) v).norm_coe_le_norm x).trans
          ((df q - df p).le_opNorm v)
      _ ≤ ε := (hδbound hq).le
  have hmean := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hgd hp hph
  have halgebra : g (p + h) - g p = (f (p + h) - f p - df p h) x := by
    dsimp [g]
    simp only [map_add, ContinuousMap.add_apply]
    abel
  simpa only [add_sub_cancel_left, halgebra] using hmean

lemma contDiff_succ_continuousMap {n : ℕ}
    (f : P → C(X, V)) (df : P → P →L[ℝ] C(X, V))
    (hdf : ContDiff ℝ n df)
    (hpoint : ∀ p x, HasFDerivAt (fun q => f q x)
      ((ContinuousMap.evalCLM ℝ x).comp (df p)) p) :
    ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_hasFDerivAt.mpr
    ⟨df, hdf, hasFDerivAt_continuousMap f df hdf.continuous hpoint⟩

lemma contDiff_succ_of_pointwise {n : ℕ}
    (f : P → C(X, V)) (G : P → C(X, P →L[ℝ] V))
    (hG : ContDiff ℝ n G)
    (hpoint : ∀ p x, HasFDerivAt (fun q => f q x) (G p x) p) :
    ContDiff ℝ (n + 1) f := by
  apply contDiff_succ_continuousMap f (fun p => commuteCLM (G p))
    (commuteCLM.contDiff.comp hG)
  intro p x
  convert! hpoint p x using 1

end OMA.CompactDerivativePreparation

open scoped ContDiff
open Topology

namespace OMA.TranslationPreparation

variable {E X V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def translate (q : E → X) (hq : Continuous q) (f : C(X,V)) (a : E) : C(X,V) :=
  ⟨fun x => f (x + q a), by fun_prop⟩

lemma continuous_translate (q : E → X) (hq : Continuous q) (f : C(X,V)) :
    Continuous (translate q hq f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.add (hq.comp continuous_fst))

lemma exists_derivative_lift (q : E → X) (hq : IsOpenQuotientMap q)
    (hadd : ∀ a b, q (a+b) = q a + q b) (f : C(X,V))
    (hf : ContDiff ℝ ∞ (fun a => f (q a))) :
    ∃ g : C(X,E →L[ℝ] V), ∀ a, g (q a) = fderiv ℝ (fun b => f (q b)) a := by
  classical
  let r : X → E := fun x => Classical.choose (hq.surjective x)
  have hr : ∀ x, q (r x) = x := fun x => Classical.choose_spec (hq.surjective x)
  let F : E → V := fun a => f (q a)
  have hinv : ∀ a b, q a = q b → fderiv ℝ F a = fderiv ℝ F b := by
    intro a b hab
    have heq : (fun z => F (a+z)) = (fun z => F (b+z)) := by
      funext z
      simp only [F, hadd, hab]
    have hh := congrArg (fun H : E → V => fderiv ℝ H 0) heq
    simpa only [fderiv_comp_add_left, add_zero] using hh
  let G : X → E →L[ℝ] V := fun x => fderiv ℝ F (r x)
  have hG : ∀ a, G (q a) = fderiv ℝ F a := fun a => hinv _ _ (hr (q a))
  have hcont : Continuous G := by
    apply hq.continuous_comp_iff.mp
    have heq : G ∘ q = fderiv ℝ F := funext hG
    rw [heq]
    exact (hf.fderiv_right (m := ∞) (by simp)).continuous
  exact ⟨⟨G,hcont⟩, hG⟩

lemma contDiff_translate_nat (n : ℕ) (q : E → X) (hq : IsOpenQuotientMap q)
    (hadd : ∀ a b, q (a+b) = q a + q b) (f : C(X,V))
    (hf : ContDiff ℝ ∞ (fun a => f (q a))) :
    ContDiff ℝ n (translate q hq.continuous f) := by
  induction n generalizing V with
  | zero => exact contDiff_zero.mpr (continuous_translate q hq.continuous f)
  | succ n ih =>
    obtain ⟨g,hg⟩ := exists_derivative_lift q hq hadd f hf
    have hgs : ContDiff ℝ ∞ (fun a => g (q a)) := by
      have heq : (fun a => g (q a)) = fderiv ℝ (fun a => f (q a)) := funext hg
      rw [heq]
      exact hf.fderiv_right (m := ∞) (by simp)
    apply CompactDerivativePreparation.contDiff_succ_of_pointwise
      (translate q hq.continuous f) (translate q hq.continuous g) (ih g hgs)
    intro a x
    obtain ⟨b,hb⟩ := hq.surjective x
    have heq : (fun c => translate q hq.continuous f c x) =
        (fun c => f (q (b+c))) := by
      funext c
      simp only [translate, ContinuousMap.coe_mk, hadd, hb]
    rw [heq]
    change HasFDerivAt (fun c => f (q (b+c))) (g (x+q a)) a
    rw [← hb, ← hadd, hg]
    exact (hasFDerivAt_comp_add_left b).mpr
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)

lemma contDiff_translate (q : E → X) (hq : IsOpenQuotientMap q)
    (hadd : ∀ a b, q (a+b) = q a + q b) (f : C(X,V))
    (hf : ContDiff ℝ ∞ (fun a => f (q a))) :
    ContDiff ℝ ∞ (translate q hq.continuous f) := by
  rw [contDiff_infty]
  exact fun n => contDiff_translate_nat n q hq hadd f hf

end OMA.TranslationPreparation

namespace OMA.TranslationPreparation

lemma contDiff_torus_translate (d : ℕ) (f : C((Fin d → AddCircle (1 : ℝ)), ℝ))
    (hf : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) =>
      f (fun i => (z i : AddCircle (1 : ℝ))))) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) =>
      ContinuousMap.compCLM ℝ ℝ
        (ContinuousMap.addRight (fun i => (z i : AddCircle (1 : ℝ)))) f) := by
  let q : EuclideanSpace ℝ (Fin d) → (Fin d → AddCircle (1 : ℝ)) :=
    fun z i => (z i : AddCircle (1 : ℝ))
  have hpi : IsOpenQuotientMap (fun z : Fin d → ℝ =>
      fun i => (z i : AddCircle (1 : ℝ))) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  have hq : IsOpenQuotientMap q :=
    hpi.comp (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenQuotientMap
  have hadd : ∀ a b, q (a+b) = q a + q b := by
    intro a b
    ext i
    simp [q]
  exact contDiff_translate q hq hadd f hf

end OMA.TranslationPreparation


open Filter
open scoped Topology ContDiff NNReal

namespace OMA.SmoothFixedPreparation

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma one_sub_derivative_invertible {K : ℝ≥0} (hK : K < 1)
    {f : E → E} (hf : LipschitzWith K f) (x : E) :
    (1 - fderiv ℝ f x).IsInvertible := by
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one
    (lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ hf) (show (K : ℝ) < 1 from hK))
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E v, ?_⟩
  change (v : E →L[ℝ] E) = 1 - fderiv ℝ f x
  exact hv

lemma contDiff_fixed_selection {K : ℝ≥0} (hK : K < 1)
    (Φ : P × E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hLip : ∀ p, LipschitzWith K (fun x => Φ (p, x)))
    (u : P → E) (hu : ∀ p, Φ (p, u p) = u p) : ContDiff ℝ ∞ u := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let F : P × E → E := fun z => z.2 - Φ z
  have hF : ContDiff ℝ ∞ F := contDiff_snd.sub hΦ
  have hpartial : fderiv ℝ F (p, u p) ∘L ContinuousLinearMap.inr ℝ P E =
      1 - fderiv ℝ (fun x => Φ (p, x)) (u p) := by
    have hpair : HasFDerivAt (fun x : E => (p, x))
        (ContinuousLinearMap.inr ℝ P E) (u p) := by
      convert! (hasFDerivAt_const p (u p)).prodMk (hasFDerivAt_id (u p)) using 1
    have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ (p, u p)) (p, u p) :=
      (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp := hdΦ.comp (u p) hpair
    have hdf := (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, u p))).sub hdΦ
    change fderiv ℝ (Prod.snd - Φ) (p, u p) ∘L ContinuousLinearMap.inr ℝ P E =
      1 - fderiv ℝ (Φ ∘ Prod.mk p) (u p)
    rw [hdf.fderiv, hcomp.fderiv]
    ext x
    simp
  have hi : (fderiv ℝ F (p, u p) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    rw [hpartial]
    exact one_sub_derivative_invertible hK (hLip p) (u p)
  have hpn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hF.contDiffAt.implicitFunction hpn hi
  have hψ : ContDiffAt ℝ ∞ ψ p := hF.contDiffAt.contDiffAt_implicitFunction hpn hi
  have hFeq : F (p, u p) = 0 := sub_eq_zero.mpr (hu p).symm
  have hevent : ∀ᶠ q in 𝓝 p, F (q, ψ q) = 0 := by
    simpa only [hFeq] using hF.contDiffAt.eventually_apply_implicitFunction hpn hi
  have heq : u =ᶠ[𝓝 p] ψ := by
    filter_upwards [hevent] with q hq
    have hfixψ : Φ (q, ψ q) = ψ q := (sub_eq_zero.mp hq).symm
    exact (show ContractingWith K (fun x => Φ (q, x)) from ⟨hK, hLip q⟩).fixedPoint_unique'
      (hu q) hfixψ
  exact hψ.congr_of_eventuallyEq heq

lemma exists_contDiff_fixed_selection {K : ℝ≥0} (hK : K < 1)
    (Φ : P × E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hLip : ∀ p, LipschitzWith K (fun x => Φ (p, x))) :
    ∃ u : P → E, ContDiff ℝ ∞ u ∧ ∀ p, Φ (p, u p) = u p := by
  let hcontract : ∀ p, ContractingWith K (fun x => Φ (p, x)) :=
    fun p => ⟨hK, hLip p⟩
  let u : P → E := fun p => ContractingWith.fixedPoint (fun x => Φ (p, x)) (hcontract p)
  have hu : ∀ p, Φ (p, u p) = u p := fun p => (hcontract p).fixedPoint_isFixedPt
  exact ⟨u, contDiff_fixed_selection hK Φ hΦ hLip u hu, hu⟩

end OMA.SmoothFixedPreparation


namespace OMA.S_mo_452872
open MeasureTheory Set
open scoped Topology ContDiff NNReal

lemma interactionBall_add (d : ℕ) (ε : ℝ) (x a : Torus d) :
    interactionBall d ε (x + a) = (fun y : Torus d => y + a) '' interactionBall d ε x := by
  ext y
  constructor
  · intro hy
    refine ⟨y - a, ?_, by simp⟩
    change (∑ i, (dist ((y - a) i) (x i)) ^ 2) ≤ ε ^ 2
    change (∑ i, (dist (y i) ((x + a) i)) ^ 2) ≤ ε ^ 2 at hy
    have hh : ∀ i, dist ((y - a) i) (x i) = dist (y i) ((x + a) i) := by
      intro i
      simpa using (dist_add_right (y i - a i) (x i) (a i)).symm
    simpa only [hh] using hy
  · rintro ⟨z, hz, rfl⟩
    simpa only [interactionBall, mem_ofPred_eq, Pi.add_apply, dist_add_right] using hz

lemma interactionBall_closed (d : ℕ) (ε : ℝ) (x : Torus d) :
    IsClosed (interactionBall d ε x) := by
  apply isClosed_le
  · fun_prop
  · fun_prop

lemma interactionBall_measurable (d : ℕ) (ε : ℝ) (x : Torus d) :
    MeasurableSet (interactionBall d ε x) := (interactionBall_closed d ε x).measurableSet

lemma integrable_sine_difference (d : ℕ) (ε : ℝ) (u : State d) (x : Torus d) :
    IntegrableOn (fun y => Real.sin (u y - u x)) (interactionBall d ε x) := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (Real.continuous_sin.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).sub aestronglyMeasurable_const)).restrict
  · exact Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (u y - u x))

lemma norm_interaction_le (d : ℕ) (ε σ : ℝ) (u : State d) (x : Torus d) :
    ‖interaction d ε σ u x‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real (interactionBall d ε x) := by
  rw [interaction, norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (Torus d)).restrict (interactionBall d ε x))
    (f := fun y => Real.sin (u y - u x))
    (Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (u y - u x)))
  simpa using h

lemma sine_pair_lipschitz (a b c d : ℝ) :
    |Real.sin (a - b) - Real.sin (c - d)| ≤ |a - c| + |b - d| := by
  calc
    _ ≤ |(a - b) - (c - d)| := Real.abs_sin_sub_sin_le _ _
    _ = |(a - c) - (b - d)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _

lemma norm_interaction_sub_le (d : ℕ) (ε σ : ℝ) (u v : State d) (x : Torus d) :
    ‖interaction d ε σ u x - interaction d ε σ v x‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| *
        ((∫ y in interactionBall d ε x, ‖u y - v y‖) +
          (volume : Measure (Torus d)).real (interactionBall d ε x) * ‖u x - v x‖) := by
  let μ : Measure (Torus d) := volume.restrict (interactionBall d ε x)
  have hu := integrable_sine_difference d ε u x
  have hv := integrable_sine_difference d ε v x
  have huv : Integrable (fun y => u y - v y) μ :=
    (((memLp_one_iff_integrable.mp (Lp.memLp u)).sub
      (memLp_one_iff_integrable.mp (Lp.memLp v))).restrict)
  have hnorm : Integrable (fun y => ‖u y - v y‖ + ‖u x - v x‖) μ :=
    huv.norm.add (integrable_const _)
  have hbound : ‖∫ y, Real.sin (u y - u x) - Real.sin (v y - v x) ∂μ‖ ≤
      (∫ y, ‖u y - v y‖ ∂μ) + μ.real Set.univ * ‖u x - v x‖ := by
    calc
      _ ≤ ∫ y, ‖Real.sin (u y - u x) - Real.sin (v y - v x)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, (‖u y - v y‖ + ‖u x - v x‖) ∂μ := by
        apply integral_mono_ae ((hu.sub hv).norm) hnorm
        exact Filter.Eventually.of_forall (fun y => by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using sine_pair_lipschitz (u y) (u x) (v y) (v x))
      _ = _ := by rw [integral_add huv.norm (integrable_const _), integral_const]; rfl
  simp only [interaction, ← mul_sub, norm_mul, Real.norm_eq_abs]
  rw [← integral_sub hu hv]
  simpa [μ] using mul_le_mul_of_nonneg_left hbound (abs_nonneg ((σ * ε ^ (d + 2))⁻¹))

lemma interaction_integral_fixed_ball (d : ℕ) (ε : ℝ) (u : Torus d → ℝ) (x : Torus d) :
    (∫ y in interactionBall d ε x, Real.sin (u y - u x)) =
      ∫ z in interactionBall d ε 0, Real.sin (u (z + x) - u x) := by
  have hm : ∀ z : Torus d, z + x ∈ interactionBall d ε x ↔
      z ∈ interactionBall d ε 0 := by
    intro z
    have hd : ∀ i, dist ((z + x) i) (x i) = dist (z i) ((0 : Torus d) i) := by
      intro i
      simpa using dist_add_right (z i) (0 : AddCircle (1 : ℝ)) (x i)
    simp only [interactionBall, mem_ofPred_eq, hd]
  rw [← integral_indicator (interactionBall_measurable d ε x),
    ← integral_indicator (interactionBall_measurable d ε 0)]
  calc
    _ = ∫ z : Torus d, (interactionBall d ε x).indicator
        (fun y => Real.sin (u y - u x)) (z + x) :=
      (integral_add_right_eq_self _ x).symm
    _ = _ := by
      congr 1
      funext z
      by_cases hz : z ∈ interactionBall d ε 0
      · simp [Set.indicator_of_mem, hz, (hm z).mpr hz]
      · simp [Set.indicator_of_notMem, hz, mt (hm z).mp hz]

lemma norm_interaction_sub_le_global (d : ℕ) (ε σ : ℝ) (u v : State d) (x : Torus d) :
    ‖interaction d ε σ u x - interaction d ε σ v x‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| *
        (‖u - v‖ + (volume : Measure (Torus d)).real Set.univ * ‖u x - v x‖) := by
  have huv : Integrable (fun y => u y - v y) (volume : Measure (Torus d)) :=
    (memLp_one_iff_integrable.mp (Lp.memLp u)).sub
      (memLp_one_iff_integrable.mp (Lp.memLp v))
  have hn : (∫ y : Torus d, ‖u y - v y‖) = ‖u - v‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with y hy
    simp only [hy, Pi.sub_apply]
  apply (norm_interaction_sub_le d ε σ u v x).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply add_le_add
  · rw [← hn]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun y => norm_nonneg (u y - v y))) huv.norm
  · exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (norm_nonneg _)

lemma norm_derivative_sub_le (d : ℕ) (ε σ : ℝ) (u v du dv : State d)
    (hdu : ∀ᵐ x ∂(volume : Measure (Torus d)), du x = interaction d ε σ u x)
    (hdv : ∀ᵐ x ∂(volume : Measure (Torus d)), dv x = interaction d ε σ v x) :
    ‖du - dv‖ ≤ (2 * |(σ * ε ^ (d + 2))⁻¹| *
      (volume : Measure (Torus d)).real Set.univ) * ‖u - v‖ := by
  let K := |(σ * ε ^ (d + 2))⁻¹|
  let M := (volume : Measure (Torus d)).real Set.univ
  have huv : Integrable (fun y => u y - v y) (volume : Measure (Torus d)) :=
    (memLp_one_iff_integrable.mp (Lp.memLp u)).sub
      (memLp_one_iff_integrable.mp (Lp.memLp v))
  have hn : (∫ y : Torus d, ‖u y - v y‖) = ‖u - v‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with y hy
    simp only [hy, Pi.sub_apply]
  have hint : Integrable (fun y : Torus d => K * (‖u - v‖ + M * ‖u y - v y‖)) volume :=
    ((integrable_const _).add (huv.norm.const_mul M)).const_mul K
  rw [L1.norm_eq_integral_norm]
  calc
    _ ≤ ∫ y : Torus d, K * (‖u - v‖ + M * ‖u y - v y‖) := by
      apply integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp (du - dv))).norm hint
      filter_upwards [hdu, hdv, Lp.coeFn_sub du dv] with y hy hz hw
      simpa only [hw, Pi.sub_apply, hy, hz] using norm_interaction_sub_le_global d ε σ u v y
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _) (huv.norm.const_mul M),
        integral_const, integral_const_mul, hn]
      simp only [smul_eq_mul]
      dsimp [K, M]
      ring

lemma solution_unique (d : ℕ) (ε σ : ℝ) (u v : ℝ → State d)
    (hu : IsSolution d ε σ u) (hv : IsSolution d ε σ v)
    (hzero : u 0 = v 0) : ∀ t ∈ Ici (0 : ℝ), u t = v t := by
  classical
  let U : ℝ → State d := fun t => if h : t ∈ Ici (0 : ℝ) then
    Classical.choose (hu.2 t h) else 0
  let V : ℝ → State d := fun t => if h : t ∈ Ici (0 : ℝ) then
    Classical.choose (hv.2 t h) else 0
  have hU : ∀ t (ht : t ∈ Ici (0 : ℝ)),
      HasDerivWithinAt u (U t) (Ici 0) t ∧
      ∀ᵐ x ∂(volume : Measure (Torus d)), U t x = interaction d ε σ (u t) x := by
    intro t ht
    simpa only [U, dif_pos ht] using Classical.choose_spec (hu.2 t ht)
  have hV : ∀ t (ht : t ∈ Ici (0 : ℝ)),
      HasDerivWithinAt v (V t) (Ici 0) t ∧
      ∀ᵐ x ∂(volume : Measure (Torus d)), V t x = interaction d ε σ (v t) x := by
    intro t ht
    simpa only [V, dif_pos ht] using Classical.choose_spec (hv.2 t ht)
  intro t ht
  have heq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => u s - v s) (f' := fun s => U s - V s)
    (K := 2 * |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real univ)
    (a := 0) (b := t)
    ((hu.1.sub hv.1).mono (fun s hs => hs.1))
    (fun s hs => ((hU s hs.1).1.sub (hV s hs.1).1).mono
      (Ici_subset_Ici.mpr hs.1))
    (sub_eq_zero.mpr hzero)
    (fun s hs => norm_derivative_sub_le d ε σ (u s) (v s) (U s) (V s)
      (hU s hs.1).2 (hV s hs.1).2)
    t ⟨ht, le_rfl⟩
  exact sub_eq_zero.mp heq

noncomputable def ballAverage (d : ℕ) (ε : ℝ) (u : C(Torus d, ℝ)) : C(Torus d, ℝ) where
  toFun := fun x => ∫ z in interactionBall d ε 0, u (z + x)
  continuous_toFun := continuous_parametric_integral_of_continuous
    (f := fun x z : Torus d => u (z + x)) (by fun_prop)
    (interactionBall_closed d ε 0).isCompact

lemma ballAverage_norm_le (d : ℕ) (ε : ℝ) (u : C(Torus d, ℝ)) :
    ‖ballAverage d ε u‖ ≤ (volume : Measure (Torus d)).real (interactionBall d ε 0) * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (measureReal_nonneg) (norm_nonneg _))).mpr
  intro x
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (Torus d)).restrict (interactionBall d ε 0))
    (f := fun z => u (z + x))
    (Filter.Eventually.of_forall (fun z => ContinuousMap.norm_coe_le_norm u (z + x)))
  simpa [ballAverage, mul_comm] using h

noncomputable def ballAverageCLM (d : ℕ) (ε : ℝ) :
    C(Torus d, ℝ) →L[ℝ] C(Torus d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := ballAverage d ε
      map_add' := by
        intro u v
        ext x
        exact integral_add
          ((u.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            (interactionBall_closed d ε 0).isCompact)
          ((v.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            (interactionBall_closed d ε 0).isCompact)
      map_smul' := by
        intro c u
        ext x
        exact integral_smul c (fun z => u (z + x)) }
    ((volume : Measure (Torus d)).real (interactionBall d ε 0)) (ballAverage_norm_le d ε)

noncomputable def continuousInteraction (d : ℕ) (ε σ : ℝ)
    (u : C(Torus d, ℝ)) : C(Torus d, ℝ) where
  toFun := fun x => (σ * ε ^ (d + 2))⁻¹ *
    ∫ z in interactionBall d ε 0, Real.sin (u (z + x) - u x)
  continuous_toFun := continuous_const.mul
    (continuous_parametric_integral_of_continuous
      (f := fun x z : Torus d => Real.sin (u (z + x) - u x)) (by fun_prop)
      (interactionBall_closed d ε 0).isCompact)

lemma continuousInteraction_norm_le (d : ℕ) (ε σ : ℝ) (u : C(Torus d, ℝ)) :
    ‖continuousInteraction d ε σ u‖ ≤
      |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real (interactionBall d ε 0) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) measureReal_nonneg)).mpr
  intro x
  change ‖(σ * ε ^ (d + 2))⁻¹ * _‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (Torus d)).restrict (interactionBall d ε 0))
    (f := fun z => Real.sin (u (z + x) - u x))
    (Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (u (z + x) - u x)))
  simpa using h

lemma continuousInteraction_norm_sub_le (d : ℕ) (ε σ : ℝ) (u v : C(Torus d, ℝ)) :
    ‖continuousInteraction d ε σ u - continuousInteraction d ε σ v‖ ≤
      (2 * |(σ * ε ^ (d + 2))⁻¹| *
        (volume : Measure (Torus d)).real (interactionBall d ε 0)) * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖(σ * ε ^ (d + 2))⁻¹ * _ - (σ * ε ^ (d + 2))⁻¹ * _‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_eq_abs]
  have hu : IntegrableOn (fun z => Real.sin (u (z + x) - u x)) (interactionBall d ε 0) :=
    (show Continuous (fun z => Real.sin (u (z + x) - u x)) by fun_prop).continuousOn.integrableOn_compact
      (interactionBall_closed d ε 0).isCompact
  have hv : IntegrableOn (fun z => Real.sin (v (z + x) - v x)) (interactionBall d ε 0) :=
    (show Continuous (fun z => Real.sin (v (z + x) - v x)) by fun_prop).continuousOn.integrableOn_compact
      (interactionBall_closed d ε 0).isCompact
  rw [← integral_sub hu hv]
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (Torus d)).restrict (interactionBall d ε 0))
    (f := fun z => Real.sin (u (z + x) - u x) - Real.sin (v (z + x) - v x))
    (C := 2 * ‖u - v‖) (Filter.Eventually.of_forall (fun z => by
      have h1 := ContinuousMap.norm_coe_le_norm (u - v) (z + x)
      have h2 := ContinuousMap.norm_coe_le_norm (u - v) x
      have h3 := sine_pair_lipschitz (u (z + x)) (u x) (v (z + x)) (v x)
      simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at *
      linarith))
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  simp only [Measure.real, Measure.restrict_apply_univ]
  ring_nf
  exact le_rfl

lemma exists_continuous_curve (d : ℕ) (ε σ T : ℝ) (hT : 0 < T)
    (u₀ : C(Torus d, ℝ)) : ∃ γ : ℝ → C(Torus d, ℝ), γ 0 = u₀ ∧
      ∀ t ∈ Icc (-T) T,
        HasDerivWithinAt γ (continuousInteraction d ε σ (γ t)) (Icc (-T) T) t := by
  let M : ℝ≥0 := ⟨|(σ * ε ^ (d + 2))⁻¹| *
    (volume : Measure (Torus d)).real (interactionBall d ε 0), by positivity⟩
  let K : ℝ≥0 := 2 * M
  let a : ℝ≥0 := M * ⟨T, hT.le⟩ + 1
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hK : LipschitzWith K (continuousInteraction d ε σ) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [dist_eq_norm]
    change ‖continuousInteraction d ε σ u - continuousInteraction d ε σ v‖ ≤
      (2 * (|(σ * ε ^ (d + 2))⁻¹| *
        (volume : Measure (Torus d)).real (interactionBall d ε 0))) * ‖u - v‖
    simpa only [mul_assoc] using continuousInteraction_norm_sub_le d ε σ u v
  have hp : IsPicardLindelof (fun _ : ℝ => continuousInteraction d ε σ) t₀ u₀ a 0 M K := by
    constructor
    · intro t ht
      exact hK.lipschitzOnWith
    · intro v hv
      exact continuousOn_const
    · intro t ht v hv
      exact continuousInteraction_norm_le d ε σ v
    · simp only [t₀, sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_one, a]
      change (M : ℝ) * T ≤ (M : ℝ) * T + 1 - 0
      linarith
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma continuousInteraction_toLp (d : ℕ) (ε σ : ℝ) (f : C(Torus d, ℝ)) :
    ∀ᵐ x ∂(volume : Measure (Torus d)),
      interaction d ε σ (ContinuousMap.toLp 1 volume ℝ f) x = continuousInteraction d ε σ f x := by
  have hf := ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (p := 1) f
  filter_upwards [hf] with x hx
  change (σ * ε ^ (d + 2))⁻¹ * _ = (σ * ε ^ (d + 2))⁻¹ * _
  rw [← interaction_integral_fixed_ball d ε (fun z => f z) x]
  congr 1
  apply setIntegral_congr_ae (interactionBall_measurable d ε x)
  filter_upwards [hf] with y hy
  intro _
  rw [hy, hx]

lemma solution_eq_curve_on (d : ℕ) (ε σ T : ℝ) (hT : 0 ≤ T)
    (u v dv : ℝ → State d) (hu : IsSolution d ε σ u)
    (hvcont : ContinuousOn v (Icc 0 T))
    (hvderiv : ∀ t ∈ Ico 0 T, HasDerivAt v (dv t) t)
    (hveq : ∀ t ∈ Ico 0 T, ∀ᵐ x ∂(volume : Measure (Torus d)),
      dv t x = interaction d ε σ (v t) x)
    (hzero : u 0 = v 0) : ∀ t ∈ Icc 0 T, u t = v t := by
  classical
  let U : ℝ → State d := fun t => if h : t ∈ Ici (0 : ℝ) then
    Classical.choose (hu.2 t h) else 0
  have hU : ∀ t (ht : t ∈ Ici (0 : ℝ)),
      HasDerivWithinAt u (U t) (Ici 0) t ∧
      ∀ᵐ x ∂(volume : Measure (Torus d)), U t x = interaction d ε σ (u t) x := by
    intro t ht
    simpa only [U, dif_pos ht] using Classical.choose_spec (hu.2 t ht)
  intro t ht
  apply sub_eq_zero.mp
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => u s - v s) (f' := fun s => U s - dv s)
    (K := 2 * |(σ * ε ^ (d + 2))⁻¹| * (volume : Measure (Torus d)).real univ)
    (a := 0) (b := T)
    ((hu.1.mono (fun s hs => hs.1)).sub hvcont)
    (fun s hs => ((hU s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).sub
      (hvderiv s hs).hasDerivWithinAt)
    (sub_eq_zero.mpr hzero)
    (fun s hs => norm_derivative_sub_le d ε σ (u s) (v s) (U s) (dv s)
      (hU s hs.1).2 (hveq s hs)) t ht

lemma exists_continuous_representative (d : ℕ) (ε σ : ℝ) (u : ℝ → State d)
    (hu : IsSolution d ε σ u) (u₀ : C(Torus d, ℝ))
    (hu₀ : ∀ᵐ x ∂(volume : Measure (Torus d)), u₀ x = u 0 x) :
    ∀ T ∈ Ici (0 : ℝ), ∃ f : C(Torus d, ℝ), ∀ᵐ x ∂(volume : Measure (Torus d)), f x = u T x := by
  intro T hT
  change 0 ≤ T at hT
  obtain ⟨γ, hγ0, hγ⟩ := exists_continuous_curve d ε σ (T + 1) (by linarith : 0 < T + 1) u₀
  let L : C(Torus d, ℝ) →L[ℝ] State d := ContinuousMap.toLp 1 (volume : Measure (Torus d)) ℝ
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt γ (continuousInteraction d ε σ (γ t)) t := by
    intro t ht
    exact (hγ t (by constructor <;> linarith [ht.1, ht.2])).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hzero : u 0 = L (γ 0) := by
    rw [hγ0]
    apply Lp.ext
    filter_upwards [hu₀, ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d)))
      (𝕜 := ℝ) (p := 1) u₀] with x hx hy
    exact hx.symm.trans hy.symm
  have hEq := solution_eq_curve_on d ε σ T hT u (fun t => L (γ t))
    (fun t => L (continuousInteraction d ε σ (γ t))) hu
    (by
      apply L.continuous.comp_continuousOn
      exact fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hd t ⟨ht.1, ht.2.le⟩))
    (fun t ht => by
      have hF := ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d)))
        (𝕜 := ℝ) (p := 1) (continuousInteraction d ε σ (γ t))
      filter_upwards [hF, continuousInteraction_toLp d ε σ (γ t)] with x hx hy
      exact hx.trans hy.symm)
    hzero T ⟨hT, le_rfl⟩
  refine ⟨γ T, ?_⟩
  have hf := ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d))) (𝕜 := ℝ) (p := 1) (γ T)
  rw [hEq]
  exact hf.symm

noncomputable def phaseExponential (d : ℕ) (u : C(Torus d, ℝ)) : C(Torus d, ℂ) :=
  NormedSpace.exp (Complex.I • (Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)) u)

lemma phaseExponential_apply (d : ℕ) (u : C(Torus d, ℝ)) (x : Torus d) :
    phaseExponential d u x = Complex.exp ((u x : ℂ) * Complex.I) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ x)
    (ContinuousMap.evalCLM ℝ x).continuous
    (Complex.I • (Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)) u)
  simpa [phaseExponential, ← Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_comm] using h

lemma phaseExponential_contDiff (d : ℕ) : ContDiff ℝ ∞ (phaseExponential d) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : C(Torus d, ℂ) → C(Torus d, ℂ)) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  exact hexp.comp ((Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)).contDiff.const_smul Complex.I)

noncomputable def sineMap (d : ℕ) (u : C(Torus d, ℝ)) : C(Torus d, ℝ) :=
  (Complex.imCLM.compLeftContinuous ℝ (Torus d)) (phaseExponential d u)

noncomputable def cosineMap (d : ℕ) (u : C(Torus d, ℝ)) : C(Torus d, ℝ) :=
  (Complex.reCLM.compLeftContinuous ℝ (Torus d)) (phaseExponential d u)

lemma sineMap_apply (d : ℕ) (u : C(Torus d, ℝ)) (x : Torus d) : sineMap d u x = Real.sin (u x) := by
  change (phaseExponential d u x).im = _
  rw [phaseExponential_apply, Complex.exp_ofReal_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]

lemma cosineMap_apply (d : ℕ) (u : C(Torus d, ℝ)) (x : Torus d) : cosineMap d u x = Real.cos (u x) := by
  change (phaseExponential d u x).re = _
  rw [phaseExponential_apply, Complex.exp_ofReal_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]

lemma sineMap_contDiff (d : ℕ) : ContDiff ℝ ∞ (sineMap d) :=
  (Complex.imCLM.compLeftContinuous ℝ (Torus d)).contDiff.comp (phaseExponential_contDiff d)

lemma cosineMap_contDiff (d : ℕ) : ContDiff ℝ ∞ (cosineMap d) :=
  (Complex.reCLM.compLeftContinuous ℝ (Torus d)).contDiff.comp (phaseExponential_contDiff d)

lemma continuousInteraction_eq (d : ℕ) (ε σ : ℝ) (u : C(Torus d, ℝ)) :
    continuousInteraction d ε σ u = (σ * ε ^ (d + 2))⁻¹ •
      (cosineMap d u * ballAverageCLM d ε (sineMap d u) -
        sineMap d u * ballAverageCLM d ε (cosineMap d u)) := by
  ext x
  change (σ * ε ^ (d + 2))⁻¹ * _ = (σ * ε ^ (d + 2))⁻¹ * _
  congr 1
  change (∫ z in interactionBall d ε 0, Real.sin (u (z + x) - u x)) =
    cosineMap d u x * (∫ z in interactionBall d ε 0, sineMap d u (z + x)) -
      sineMap d u x * (∫ z in interactionBall d ε 0, cosineMap d u (z + x))
  simp_rw [sineMap_apply, cosineMap_apply, Real.sin_sub]
  have hs : IntegrableOn (fun z => Real.sin (u (z + x))) (interactionBall d ε 0) :=
    (show Continuous (fun z => Real.sin (u (z + x))) by fun_prop).continuousOn.integrableOn_compact
      (interactionBall_closed d ε 0).isCompact
  have hc : IntegrableOn (fun z => Real.cos (u (z + x))) (interactionBall d ε 0) :=
    (show Continuous (fun z => Real.cos (u (z + x))) by fun_prop).continuousOn.integrableOn_compact
      (interactionBall_closed d ε 0).isCompact
  rw [integral_sub (hs.mul_const _) (hc.mul_const _), integral_mul_const, integral_mul_const]
  ring

lemma continuousInteraction_contDiff (d : ℕ) (ε σ : ℝ) :
    ContDiff ℝ ∞ (continuousInteraction d ε σ) := by
  have heq : continuousInteraction d ε σ = fun u => (σ * ε ^ (d + 2))⁻¹ •
      (cosineMap d u * ballAverageCLM d ε (sineMap d u) -
        sineMap d u * ballAverageCLM d ε (cosineMap d u)) :=
    funext (continuousInteraction_eq d ε σ)
  rw [heq]
  exact (((cosineMap_contDiff d).mul ((ballAverageCLM d ε).contDiff.comp (sineMap_contDiff d))).sub
    ((sineMap_contDiff d).mul ((ballAverageCLM d ε).contDiff.comp (cosineMap_contDiff d)))).const_smul _

section Paths
variable {J : Type} [TopologicalSpace J] [CompactSpace J] [LocallyCompactSpace J] [Nonempty J]

noncomputable def pathPhaseExponential (d : ℕ) (u : C(J, C(Torus d, ℝ))) : C(J, C(Torus d, ℂ)) :=
  NormedSpace.exp (Complex.I •
    ((Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J) u)

lemma pathPhaseExponential_apply (d : ℕ) (u : C(J, C(Torus d, ℝ))) (t : J) :
    pathPhaseExponential d u t = phaseExponential d (u t) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ (C(Torus d, ℂ)) t)
    (ContinuousMap.evalCLM ℝ t).continuous
    (Complex.I • ((Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J) u)
  change pathPhaseExponential d u t =
    NormedSpace.exp (Complex.I • (Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)) (u t))
  exact h

lemma pathPhaseExponential_contDiff (d : ℕ) :
    ContDiff ℝ ∞ (pathPhaseExponential (J := J) d) := by
  let L : C(J, C(Torus d, ℝ)) →L[ℝ] C(J, C(Torus d, ℂ)) :=
    (Complex.ofRealCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : C(J, C(Torus d, ℂ)) → C(J, C(Torus d, ℂ))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hL : ContDiff ℝ ∞ (fun w : C(J, C(Torus d, ℝ)) => L w) := by fun_prop
  exact hexp.comp (hL.const_smul Complex.I)

noncomputable def pathSineMap (d : ℕ) (u : C(J, C(Torus d, ℝ))) : C(J, C(Torus d, ℝ)) :=
  ((Complex.imCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J) (pathPhaseExponential d u)

noncomputable def pathCosineMap (d : ℕ) (u : C(J, C(Torus d, ℝ))) : C(J, C(Torus d, ℝ)) :=
  ((Complex.reCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J) (pathPhaseExponential d u)

lemma pathSineMap_apply (d : ℕ) (u : C(J, C(Torus d, ℝ))) (t : J) :
    pathSineMap d u t = sineMap d (u t) := by
  change (Complex.imCLM.compLeftContinuous ℝ (Torus d)) (pathPhaseExponential d u t) = _
  rw [pathPhaseExponential_apply]
  rfl

lemma pathCosineMap_apply (d : ℕ) (u : C(J, C(Torus d, ℝ))) (t : J) :
    pathCosineMap d u t = cosineMap d (u t) := by
  change (Complex.reCLM.compLeftContinuous ℝ (Torus d)) (pathPhaseExponential d u t) = _
  rw [pathPhaseExponential_apply]
  rfl

lemma pathSineMap_contDiff (d : ℕ) : ContDiff ℝ ∞ (pathSineMap (J := J) d) := by
  let L : C(J, C(Torus d, ℂ)) →L[ℝ] C(J, C(Torus d, ℝ)) :=
    (Complex.imCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J
  have hL : ContDiff ℝ ∞ (fun w : C(J, C(Torus d, ℂ)) => L w) := by fun_prop
  exact hL.comp (pathPhaseExponential_contDiff (J := J) d)

lemma pathCosineMap_contDiff (d : ℕ) : ContDiff ℝ ∞ (pathCosineMap (J := J) d) := by
  let L : C(J, C(Torus d, ℂ)) →L[ℝ] C(J, C(Torus d, ℝ)) :=
    (Complex.reCLM.compLeftContinuous ℝ (Torus d)).compLeftContinuous ℝ J
  have hL : ContDiff ℝ ∞ (fun w : C(J, C(Torus d, ℂ)) => L w) := by fun_prop
  exact hL.comp (pathPhaseExponential_contDiff (J := J) d)

noncomputable def pathInteraction (d : ℕ) (ε σ : ℝ) (u : C(J, C(Torus d, ℝ))) :
    C(J, C(Torus d, ℝ)) :=
  (σ * ε ^ (d + 2))⁻¹ •
    (pathCosineMap d u * (ballAverageCLM d ε).compLeftContinuous ℝ J (pathSineMap d u) -
      pathSineMap d u * (ballAverageCLM d ε).compLeftContinuous ℝ J (pathCosineMap d u))

lemma pathInteraction_apply (d : ℕ) (ε σ : ℝ) (u : C(J, C(Torus d, ℝ))) (t : J) :
    pathInteraction d ε σ u t = continuousInteraction d ε σ (u t) := by
  rw [continuousInteraction_eq]
  change _ = _
  simp only [pathInteraction, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply]
  change (σ * ε ^ (d + 2))⁻¹ •
    (pathCosineMap d u t * ballAverageCLM d ε (pathSineMap d u t) -
      pathSineMap d u t * ballAverageCLM d ε (pathCosineMap d u t)) = _
  rw [pathSineMap_apply, pathCosineMap_apply]

lemma pathInteraction_contDiff (d : ℕ) (ε σ : ℝ) :
    ContDiff ℝ ∞ (pathInteraction (J := J) d ε σ) := by
  let A : C(J, C(Torus d, ℝ)) →L[ℝ] C(J, C(Torus d, ℝ)) :=
    (ballAverageCLM d ε).compLeftContinuous ℝ J
  have hA : ContDiff ℝ ∞ (fun w : C(J, C(Torus d, ℝ)) => A w) := by fun_prop
  have hs := pathSineMap_contDiff (J := J) d
  have hc := pathCosineMap_contDiff (J := J) d
  change ContDiff ℝ ∞ (fun u : C(J, C(Torus d, ℝ)) => (σ * ε ^ (d + 2))⁻¹ •
    (pathCosineMap d u * A (pathSineMap d u) - pathSineMap d u * A (pathCosineMap d u)))
  have hm1 : ContDiff ℝ ∞ (fun u : C(J, C(Torus d, ℝ)) => pathCosineMap d u * A (pathSineMap d u)) := by
    exact ContDiff.mul (𝕜 := ℝ) (E := C(J, C(Torus d, ℝ))) (n := ∞) (𝔸 := C(J, C(Torus d, ℝ))) hc (hA.comp hs)
  have hm2 : ContDiff ℝ ∞ (fun u : C(J, C(Torus d, ℝ)) => pathSineMap d u * A (pathCosineMap d u)) := by
    exact ContDiff.mul (𝕜 := ℝ) (E := C(J, C(Torus d, ℝ))) (n := ∞) (𝔸 := C(J, C(Torus d, ℝ))) hs (hA.comp hc)
  exact (hm1.sub hm2).const_smul _

lemma pathInteraction_norm_sub_le (d : ℕ) (ε σ : ℝ) (u v : C(J, C(Torus d, ℝ))) :
    ‖pathInteraction d ε σ u - pathInteraction d ε σ v‖ ≤
      (2 * |(σ * ε ^ (d + 2))⁻¹| *
        (volume : Measure (Torus d)).real (interactionBall d ε 0)) * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  simp only [ContinuousMap.sub_apply, pathInteraction_apply]
  exact (continuousInteraction_norm_sub_le d ε σ (u t) (v t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) t) (by positivity))

end Paths

section TimeIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def timeIntegral {δ : ℝ} (hδ : 0 ≤ δ) (f : C(Icc (0 : ℝ) δ, E)) :
    C(Icc (0 : ℝ) δ, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ f s,
    continuousOn_iff_continuous_domRestrict.mp (by
      simpa only [uIcc_of_le hδ] using
        intervalIntegral.continuousOn_primitive_interval'
          (((continuous_IccExtend_iff (h := hδ)).mpr f.continuous).intervalIntegrable (μ := volume) (0 : ℝ) δ)
          (show (0 : ℝ) ∈ uIcc (0 : ℝ) δ by simp [hδ]))⟩

lemma timeIntegral_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (f : C(Icc (0 : ℝ) δ, E)) :
    ‖timeIntegral hδ f‖ ≤ δ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hδ (norm_nonneg _))).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (f := IccExtend hδ f) (C := ‖f‖)
    (fun s hs => ContinuousMap.norm_coe_le_norm f _)
  change ‖∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ f s‖ ≤ _
  have h' : ‖∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ f s‖ ≤ ‖f‖ * (t : ℝ) := by
    simpa only [sub_zero, abs_of_nonneg t.2.1] using h
  exact h'.trans (by nlinarith [mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg f)])

noncomputable def timeIntegralCLM {δ : ℝ} (hδ : 0 ≤ δ) :
    C(Icc (0 : ℝ) δ, E) →L[ℝ] C(Icc (0 : ℝ) δ, E) :=
  LinearMap.mkContinuous
    { toFun := timeIntegral hδ
      map_add' := by
        intro f g
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ (f + g) s) = _
        have heq : IccExtend hδ (f + g) = fun s => IccExtend hδ f s + IccExtend hδ g s := rfl
        rw [heq]
        exact intervalIntegral.integral_add
          (((continuous_IccExtend_iff (h := hδ)).mpr f.continuous).intervalIntegrable _ _)
          (((continuous_IccExtend_iff (h := hδ)).mpr g.continuous).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        ext t
        change (∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ (c • f) s) = _
        have heq : IccExtend hδ (c • f) = fun s => c • IccExtend hδ f s := rfl
        rw [heq]
        exact intervalIntegral.integral_smul c _ }
    δ (timeIntegral_norm_le hδ)

end TimeIntegral

abbrev TimePath (d : ℕ) (δ : ℝ) := C(Icc (0 : ℝ) δ, C(Torus d, ℝ))

noncomputable def picardMap (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : C(Torus d, ℝ) × TimePath d δ) : TimePath d δ := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  exact ContinuousMap.const _ p.1 + timeIntegralCLM hδ (pathInteraction d ε σ p.2)

lemma picardMap_contDiff (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (picardMap d ε σ hδ) := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  let C : C(Torus d, ℝ) →L[ℝ] TimePath d δ := ContinuousLinearMap.const ℝ _
  let J : TimePath d δ →L[ℝ] TimePath d δ := timeIntegralCLM hδ
  have hC : ContDiff ℝ ∞ (fun x : C(Torus d, ℝ) => C x) := by fun_prop
  have hJ : ContDiff ℝ ∞ (fun x : TimePath d δ => J x) := by fun_prop
  exact (hC.comp contDiff_fst).add (hJ.comp ((pathInteraction_contDiff d ε σ).comp contDiff_snd))

lemma picardMap_norm_sub_le (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : C(Torus d, ℝ)) (f g : TimePath d δ) :
    ‖picardMap d ε σ hδ (p, f) - picardMap d ε σ hδ (p, g)‖ ≤
      (δ * (2 * |(σ * ε ^ (d + 2))⁻¹| *
        (volume : Measure (Torus d)).real (interactionBall d ε 0))) * ‖f - g‖ := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  change ‖(_ + timeIntegralCLM hδ (pathInteraction d ε σ f)) -
    (_ + timeIntegralCLM hδ (pathInteraction d ε σ g))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact (timeIntegral_norm_le hδ _).trans
    ((mul_le_mul_of_nonneg_left (pathInteraction_norm_sub_le d ε σ f g) hδ).trans_eq (by ring))

lemma exists_smooth_local_flow (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ * (2 * |(σ * ε ^ (d + 2))⁻¹| *
      (volume : Measure (Torus d)).real (interactionBall d ε 0)) ≤ 1 / 2) :
    ∃ sol : C(Torus d, ℝ) → TimePath d δ, ContDiff ℝ ∞ sol ∧
      ∀ p, picardMap d ε σ hδ (p, sol p) = sol p := by
  apply OMA.SmoothFixedPreparation.exists_contDiff_fixed_selection (K := 1 / 2)
    (by norm_num) (picardMap d ε σ hδ) (picardMap_contDiff d ε σ hδ)
  intro p
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm]
  exact (picardMap_norm_sub_le d ε σ hδ p f g).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg (f - g)))

lemma fixed_path_solution (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : C(Torus d, ℝ)) (f : TimePath d δ)
    (hfix : picardMap d ε σ hδ (p, f) = f) :
    ∃ γ : ℝ → C(Torus d, ℝ), γ 0 = p ∧
      (∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt γ (continuousInteraction d ε σ (γ t)) t) ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) δ), γ t = f ⟨t, ht⟩ := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  let k : ℝ → C(Torus d, ℝ) := IccExtend hδ (pathInteraction d ε σ f)
  let γ : ℝ → C(Torus d, ℝ) := fun t => p + ∫ s in (0 : ℝ)..t, k s
  have hk : Continuous k := (continuous_IccExtend_iff (h := hδ)).mpr (pathInteraction d ε σ f).continuous
  have heq : ∀ t (ht : t ∈ Icc (0 : ℝ) δ), γ t = f ⟨t, ht⟩ := by
    intro t ht
    have h := congrArg (fun g : TimePath d δ => g ⟨t, ht⟩) hfix
    exact h
  refine ⟨γ, by simp [γ], ?_, heq⟩
  intro t ht
  have hm : StronglyMeasurableAtFilter k (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_univ hk.continuousOn t (mem_univ t)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable (0 : ℝ) t) hm hk.continuousAt).const_add p
  change HasDerivAt γ (k t) t at hd
  have hkt : k t = continuousInteraction d ε σ (γ t) := by
    dsimp [k]
    rw [IccExtend_of_mem hδ _ ht, pathInteraction_apply, heq t ht]
  rwa [hkt] at hd

noncomputable def spatialTranslate (d : ℕ) (a : Torus d) :
    C(Torus d, ℝ) →L[ℝ] C(Torus d, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ (ContinuousMap.addRight a)

lemma spatialTranslate_apply (d : ℕ) (a : Torus d) (f : C(Torus d, ℝ)) (x : Torus d) :
    spatialTranslate d a f x = f (x + a) := rfl

lemma continuousInteraction_translate (d : ℕ) (ε σ : ℝ) (a : Torus d) (f : C(Torus d, ℝ)) :
    continuousInteraction d ε σ (spatialTranslate d a f) =
      spatialTranslate d a (continuousInteraction d ε σ f) := by
  ext x
  change (σ * ε ^ (d + 2))⁻¹ * _ = (σ * ε ^ (d + 2))⁻¹ * _
  congr 1
  apply setIntegral_congr_fun (interactionBall_measurable d ε 0)
  intro z hz
  simp only [spatialTranslate_apply, add_assoc]
  rfl

noncomputable def pathTranslate (d : ℕ) {δ : ℝ} (a : Torus d) :
    TimePath d δ →L[ℝ] TimePath d δ :=
  (spatialTranslate d a).compLeftContinuous ℝ (Icc (0 : ℝ) δ)

lemma picardMap_translate (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Torus d) (p : C(Torus d, ℝ)) (f : TimePath d δ) :
    picardMap d ε σ hδ (spatialTranslate d a p, pathTranslate d a f) =
      pathTranslate d a (picardMap d ε σ hδ (p, f)) := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  apply ContinuousMap.ext
  intro t
  change spatialTranslate d a p +
      (∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ (pathInteraction d ε σ (pathTranslate d a f)) s) =
    spatialTranslate d a (p + ∫ s in (0 : ℝ)..(t : ℝ), IccExtend hδ (pathInteraction d ε σ f) s)
  rw [map_add]
  congr 1
  rw [← (spatialTranslate d a).intervalIntegral_comp_comm
    (((continuous_IccExtend_iff (h := hδ)).mpr (pathInteraction d ε σ f).continuous).intervalIntegrable _ _)]
  congr 1
  funext s
  change pathInteraction d ε σ (pathTranslate d a f) (projIcc 0 δ hδ s) =
    spatialTranslate d a (pathInteraction d ε σ f (projIcc 0 δ hδ s))
  rw [pathInteraction_apply, pathInteraction_apply]
  exact continuousInteraction_translate d ε σ a (f (projIcc 0 δ hδ s))

lemma fixed_path_translate (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ * (2 * |(σ * ε ^ (d + 2))⁻¹| *
      (volume : Measure (Torus d)).real (interactionBall d ε 0)) ≤ 1 / 2)
    (sol : C(Torus d, ℝ) → TimePath d δ)
    (hfix : ∀ p, picardMap d ε σ hδ (p, sol p) = sol p)
    (a : Torus d) (p : C(Torus d, ℝ)) :
    sol (spatialTranslate d a p) = pathTranslate d a (sol p) := by
  letI : Nonempty (Icc (0 : ℝ) δ) := ⟨⟨0, le_rfl, hδ⟩⟩
  have hfix' : picardMap d ε σ hδ (spatialTranslate d a p, pathTranslate d a (sol p)) =
      pathTranslate d a (sol p) := by rw [picardMap_translate, hfix p]
  have hbound := picardMap_norm_sub_le d ε σ hδ (spatialTranslate d a p)
    (sol (spatialTranslate d a p)) (pathTranslate d a (sol p))
  rw [hfix _, hfix'] at hbound
  have hhalf := mul_le_mul_of_nonneg_right hsmall
    (norm_nonneg (sol (spatialTranslate d a p) - pathTranslate d a (sol p)))
  have hn : ‖sol (spatialTranslate d a p) - pathTranslate d a (sol p)‖ = 0 := by
    nlinarith [norm_nonneg (sol (spatialTranslate d a p) - pathTranslate d a (sol p))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma local_flow_smooth_spatial_lift (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ * (2 * |(σ * ε ^ (d + 2))⁻¹| *
      (volume : Measure (Torus d)).real (interactionBall d ε 0)) ≤ 1 / 2)
    (sol : C(Torus d, ℝ) → TimePath d δ) (hsol : ContDiff ℝ ∞ sol)
    (hfix : ∀ p, picardMap d ε σ hδ (p, sol p) = sol p)
    (f : C(Torus d, ℝ))
    (htrans : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) =>
      spatialTranslate d (fun i => (z i : AddCircle (1 : ℝ))) f))
    (t : Icc (0 : ℝ) δ) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) =>
      sol f t (fun i => (z i : AddCircle (1 : ℝ)))) := by
  have hs := hsol.comp htrans
  let L : TimePath d δ →L[ℝ] C(Torus d, ℝ) := ContinuousMap.evalCLM ℝ t
  let R : C(Torus d, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : Torus d)
  have hL : ContDiff ℝ ∞ (fun x : TimePath d δ => L x) := by fun_prop
  have hR : ContDiff ℝ ∞ (fun x : C(Torus d, ℝ) => R x) := by fun_prop
  have hcomp := hR.comp (hL.comp hs)
  have heq : (fun z : EuclideanSpace ℝ (Fin d) =>
      R (L (sol (spatialTranslate d (fun i => (z i : AddCircle (1 : ℝ))) f)))) =
      fun z : EuclideanSpace ℝ (Fin d) => sol f t (fun i => (z i : AddCircle (1 : ℝ))) := by
    funext z
    have h := congrArg (fun g : TimePath d δ => g t (0 : Torus d))
      (fixed_path_translate d ε σ hδ hsmall sol hfix (fun i => (z i : AddCircle (1 : ℝ))) f)
    change sol (spatialTranslate d (fun i => (z i : AddCircle (1 : ℝ))) f) t 0 = _
    change sol (spatialTranslate d (fun i => (z i : AddCircle (1 : ℝ))) f) t 0 =
      sol f t ((0 : Torus d) + (fun i => (z i : AddCircle (1 : ℝ)))) at h
    simpa only [zero_add] using h
  rw [← heq]
  exact hcomp

lemma solution_shift (d : ℕ) (ε σ a : ℝ) (ha : 0 ≤ a) (u : ℝ → State d)
    (hu : IsSolution d ε σ u) : IsSolution d ε σ (fun t => u (a + t)) := by
  have hmaps : MapsTo (fun t : ℝ => a + t) (Ici 0) (Ici 0) := fun t ht => add_nonneg ha ht
  refine ⟨hu.1.comp (continuous_const.add continuous_id).continuousOn hmaps, ?_⟩
  intro t ht
  obtain ⟨v, hd, hv⟩ := hu.2 (a + t) (hmaps ht)
  refine ⟨v, ?_, hv⟩
  simpa only [one_smul, Function.comp_def] using
    hd.scomp t ((hasDerivWithinAt_id t (Ici (0 : ℝ))).const_add a) hmaps

lemma fixed_path_identification (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : ℝ → State d) (hu : IsSolution d ε σ u)
    (f : C(Torus d, ℝ))
    (hf : ∀ᵐ x ∂(volume : Measure (Torus d)), f x = u 0 x)
    (path : TimePath d δ) (hfix : picardMap d ε σ hδ (f, path) = path) :
    ∀ t (ht : t ∈ Icc (0 : ℝ) δ), u t = ContinuousMap.toLp 1 volume ℝ (path ⟨t, ht⟩) := by
  obtain ⟨γ, hγ0, hγ, hγpath⟩ := fixed_path_solution d ε σ hδ f path hfix
  let L : C(Torus d, ℝ) →L[ℝ] State d := ContinuousMap.toLp 1 (volume : Measure (Torus d)) ℝ
  have hzero : u 0 = L (γ 0) := by
    rw [hγ0]
    apply Lp.ext
    filter_upwards [hf, ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d)))
      (𝕜 := ℝ) (p := 1) f] with x hx hy
    exact hx.symm.trans hy.symm
  have hEq := solution_eq_curve_on d ε σ δ hδ u (fun t => L (γ t))
    (fun t => L (continuousInteraction d ε σ (γ t))) hu
    (by
      apply L.continuous.comp_continuousOn
      exact fun t ht => (hγ t ht).continuousAt.continuousWithinAt)
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hγ t ⟨ht.1, ht.2.le⟩))
    (fun t ht => by
      have hF := ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d)))
        (𝕜 := ℝ) (p := 1) (continuousInteraction d ε σ (γ t))
      filter_upwards [hF, continuousInteraction_toLp d ε σ (γ t)] with x hx hy
      exact hx.trans hy.symm)
    hzero
  intro t ht
  exact (hEq t ht).trans (congrArg L (hγpath t ht))

lemma smooth_local_step (d : ℕ) (ε σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : δ * (2 * |(σ * ε ^ (d + 2))⁻¹| *
      (volume : Measure (Torus d)).real (interactionBall d ε 0)) ≤ 1 / 2)
    (u : ℝ → State d) (hu : IsSolution d ε σ u)
    (hinit : HasSmoothRepresentative d (u 0)) :
    ∀ t ∈ Icc (0 : ℝ) δ, HasSmoothRepresentative d (u t) := by
  obtain ⟨f, hf, hfae⟩ := hinit
  obtain ⟨sol, hsol, hfix⟩ := exists_smooth_local_flow d ε σ hδ hsmall
  intro t ht
  refine ⟨sol f ⟨t, ht⟩, ?_, ?_⟩
  · exact local_flow_smooth_spatial_lift d ε σ hδ hsmall sol hsol hfix f
      (OMA.TranslationPreparation.contDiff_torus_translate d f hf) ⟨t, ht⟩
  · have heq := fixed_path_identification d ε σ hδ u hu f hfae (sol f) (hfix f) t ht
    rw [heq]
    exact (ContinuousMap.coeFn_toLp (μ := (volume : Measure (Torus d)))
      (𝕜 := ℝ) (p := 1) (sol f ⟨t, ht⟩)).symm

lemma smooth_global (d : ℕ) (ε σ : ℝ) (u : ℝ → State d)
    (hu : IsSolution d ε σ u) (hinit : HasSmoothRepresentative d (u 0)) :
    ∀ t ∈ Ici (0 : ℝ), HasSmoothRepresentative d (u t) := by
  let K : ℝ := 2 * |(σ * ε ^ (d + 2))⁻¹| *
    (volume : Measure (Torus d)).real (interactionBall d ε 0)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := 1 / (2 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : δ * K ≤ 1 / 2 := by
    dsimp [δ]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K + 1))).mpr
    nlinarith
  have hcover : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * δ),
      HasSmoothRepresentative d (u t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simpa [ht0] using hinit
    | succ n ih =>
      intro t ht
      by_cases htn : t ≤ (n : ℝ) * δ
      · exact ih t ⟨ht.1, htn⟩
      · have hn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
        have hstep := smooth_local_step d ε σ hδ.le hsmall
          (fun s => u ((n : ℝ) * δ + s)) (solution_shift d ε σ _ hn u hu)
          (by simpa using ih ((n : ℝ) * δ) ⟨hn, le_rfl⟩)
          (t - (n : ℝ) * δ) (by
            constructor
            · linarith
            · have hupper := ht.2
              rw [Nat.cast_succ, add_mul, one_mul] at hupper
              linarith)
        simpa only [add_sub_cancel] using hstep
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  have htn : t ≤ (n : ℝ) * δ := ((div_lt_iff₀ hδ).mp hn).le
  exact hcover n t ⟨ht, htn⟩

end OMA.S_mo_452872

theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d hd ε σ hε hσ u hu hinit
  exact OMA.S_mo_452872.smooth_global d ε σ u hu hinit


