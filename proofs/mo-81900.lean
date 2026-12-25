import OMAStatements.S_mo_81900
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Bundle
open scoped Manifold ContDiff Bundle

/-!
# Solution to MathOverflow 81900

We answer the question affirmatively using the complete two-dimensional hyperbolic plane
`H^2 = (R^2, e^{2 x_1} dx_0^2 + dx_1^2)` equipped with its global spin structure, Baum's
imaginary Killing spinor `sigma(x_0, x_1) = (0, e^{x_1 / 2})` with nonzero Killing constant
`c = i / 2`, and the smooth non-parallel trace-free Codazzi (hence divergence-free) symmetric
`(1, 1)`-tensor field `h(u_0, u_1) = (e^{-2 x_1} u_0, -e^{-2 x_1} u_1)` corresponding to the
holomorphic quadratic differential `Re(dz^2)` on the upper half-plane model of `H^2`.
-/

namespace MO81900Proof

open OMA.S_mo_81900

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def projCLM (i : Fin 2) : E2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def ec (u : E2) (i : Fin 2) : ℝ := u.ofLp i

private noncomputable def mkE2 (a b : ℝ) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a else b)

private lemma mkE2_zero (a b : ℝ) : ec (mkE2 a b) 0 = a := rfl

private lemma mkE2_one (a b : ℝ) : ec (mkE2 a b) 1 = b := rfl

private lemma ec_zero (i : Fin 2) : ec 0 i = 0 := rfl

private lemma ec_add (u v : E2) (i : Fin 2) : ec (u + v) i = ec u i + ec v i := rfl

private lemma ec_sub (u v : E2) (i : Fin 2) : ec (u - v) i = ec u i - ec v i := rfl

private lemma ec_smul (r : ℝ) (u : E2) (i : Fin 2) : ec (r • u) i = r * ec u i := rfl

private lemma e2_ext {u v : E2} (h0 : ec u 0 = ec v 0) (h1 : ec u 1 = ec v 1) : u = v := by
  ext i; fin_cases i; exact h0; exact h1

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : E2 => ec x i) :=
  (projCLM i).contDiff

private lemma contDiff_mkE2 {f₁ f₂ : E2 → ℝ}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x => mkE2 (f₁ x) (f₂ x)) := by
  have hpi : ContDiff ℝ ∞ (fun x (i : Fin 2) => if i = 0 then f₁ x else f₂ x) :=
    contDiff_pi.2 fun i => by fin_cases i; exact h₁; exact h₂
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

private lemma contDiffOn_coord_iff {s : Set E2} {V : E2 → E2} :
    ContDiffOn ℝ ∞ V s ↔
      ContDiffOn ℝ ∞ (fun x => ec (V x) 0) s ∧ ContDiffOn ℝ ∞ (fun x => ec (V x) 1) s := by
  constructor
  · intro h
    exact ⟨(contDiff_coord 0).comp_contDiffOn h, (contDiff_coord 1).comp_contDiffOn h⟩
  · rintro ⟨h0, h1⟩
    have heq : V = fun x => mkE2 (ec (V x) 0) (ec (V x) 1) := by
      funext x; apply e2_ext <;> rfl
    rw [heq]
    have hpi : ContDiffOn ℝ ∞ (fun x (i : Fin 2) =>
        if i = 0 then ec (V x) 0 else ec (V x) 1) s :=
      contDiffOn_pi.2 fun i => by fin_cases i; exact h0; exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi

private lemma smoothVFOn_iff (s : Set E2) (V : VectorField 2 E2) :
    IsSmoothVectorFieldOn 2 E2 s V ↔ ContDiffOn ℝ ∞ (fun x : E2 => (V x : E2)) s := by
  unfold IsSmoothVectorFieldOn
  constructor
  · intro h x hx
    have hsnd := (contMDiffWithinAt_iff.1 (h x hx)).2
    have hset : ((extChartAt (𝓡 2) x).symm ⁻¹' s ∩ Set.range (𝓡 2)) = s := by
      ext y; simp [extChartAt, chartAt_self_eq]
    have hpt : extChartAt (𝓡 2) x x = x := rfl
    have hfn : ((extChartAt (𝓡 2).tangent (⟨x, V x⟩ : TangentBundle (𝓡 2) E2)) ∘
        (fun y : E2 => (⟨y, V y⟩ : TangentBundle (𝓡 2) E2)) ∘ (extChartAt (𝓡 2) x).symm) =
        fun y : E2 => (y, (V y : E2)) := by
      funext y; simp [extChartAt, chartAt_self_eq]; rfl
    rw [hset, hpt, hfn] at hsnd
    exact contDiff_snd.contDiffAt.comp_contDiffWithinAt x hsnd
  · intro h x hx
    have hc : ContDiffWithinAt ℝ ∞ (fun y : E2 => (y, (V y : E2))) s x :=
      contDiffWithinAt_id.prodMk (h x hx)
    refine contMDiffWithinAt_iff.2 ⟨?_, ?_⟩
    · have hch : ContinuousAt
          (chartAt (ModelProd E2 E2) (⟨x, V x⟩ : TangentBundle (𝓡 2) E2)).symm
          (x, (V x : E2)) :=
        (chartAt (ModelProd E2 E2) (⟨x, V x⟩ : TangentBundle (𝓡 2) E2)).continuousAt_symm
          (by simp)
      exact (ContinuousAt.comp_continuousWithinAt
        (g := (chartAt (ModelProd E2 E2) (⟨x, V x⟩ : TangentBundle (𝓡 2) E2)).symm)
        (f := fun y : E2 => ((y, (V y : E2)) : ModelProd E2 E2))
        hch hc.continuousWithinAt).congr (fun y _ => by simp; rfl) (by simp; rfl)
    · have hset : ((extChartAt (𝓡 2) x).symm ⁻¹' s ∩ Set.range (𝓡 2)) = s := by
        ext y; simp [extChartAt, chartAt_self_eq]
      have hpt : extChartAt (𝓡 2) x x = x := rfl
      have hfn : ((extChartAt (𝓡 2).tangent (⟨x, V x⟩ : TangentBundle (𝓡 2) E2)) ∘
          (T% V) ∘ (extChartAt (𝓡 2) x).symm) = fun y : E2 => (y, (V y : E2)) := by
        funext y; simp [extChartAt, chartAt_self_eq]; rfl
      exact hset.symm ▸ hpt.symm ▸ hfn.symm ▸ hc

private lemma smoothVF_iff (V : VectorField 2 E2) :
    IsSmoothVectorField 2 E2 V ↔ ContDiff ℝ ∞ (fun x : E2 => (V x : E2)) :=
  contMDiffOn_univ.symm.trans ((smoothVFOn_iff Set.univ V).trans contDiffOn_univ)

private lemma smooth_real_iff {f : E2 → ℝ} :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f ↔ ContDiff ℝ ∞ f :=
  contMDiff_iff_contDiff

private lemma dirDeriv_eq (f : E2 → ℝ) (x : E2) (v : TangentSpace (𝓡 2) x) :
    dirDeriv 2 E2 f x v = fderiv ℝ f x (v : E2) := by
  unfold dirDeriv
  exact congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv (f := f) (x := x))) v

private lemma dirDerivC_eq (f : E2 → ℂ) (x : E2) (v : TangentSpace (𝓡 2) x) :
    dirDerivC 2 E2 f x v = fderiv ℝ f x (v : E2) := by
  unfold dirDerivC
  exact congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv (f := f) (x := x))) v

private lemma fderiv_exp_linear (a : ℝ) (x v : E2) :
    fderiv ℝ (fun y : E2 => Real.exp (a * ec y 1)) x v =
      a * ec v 1 * Real.exp (a * ec x 1) := by
  have h1 : HasFDerivAt (fun y : E2 => a * ec y 1) (a • projCLM 1) x :=
    (projCLM 1).hasFDerivAt.const_mul a
  rw [(h1.exp).fderiv]
  change Real.exp (a * ec x 1) * (a * ec v 1) = _
  ring

private lemma fderiv_add_val {f g : E2 → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E2) :
    fderiv ℝ (fun y => f y + g y) x v = fderiv ℝ f x v + fderiv ℝ g x v :=
  congrFun (congrArg DFunLike.coe (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv) v

private lemma fderiv_mul_val {f g : E2 → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E2) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  have h := congrFun (congrArg DFunLike.coe (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv) v
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  exact h

private lemma fderiv_neg_val {f : E2 → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f x) (v : E2) :
    fderiv ℝ (fun y => -f y) x v = -fderiv ℝ f x v :=
  congrFun (congrArg DFunLike.coe hf.hasFDerivAt.neg.fderiv) v

private lemma contDiff_fderiv_apply {f : E2 → ℝ} {V : E2 → E2}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (V x)) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hV

private lemma contDiffOn_fderiv_apply {s : Set E2} (hs : IsOpen s) {f : E2 → ℝ} {V : E2 → E2}
    (hf : ContDiffOn ℝ ∞ f s) (hV : ContDiffOn ℝ ∞ V s) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (V x)) s :=
  (hf.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hs (by simp)).clm_apply hV

/-! ### Hyperbolic metric `g = e^{2 x_1} dx_0^2 + dx_1^2` and its Levi-Civita connection -/

private noncomputable def hypMetric : TensorField02 2 E2 :=
  fun x =>
    Real.exp (2 * ec x 1) • (projCLM 0).smulRight (projCLM 0) +
      (projCLM 1).smulRight (projCLM 1)

private lemma hypMetric_apply (x : E2) (u v : TangentSpace (𝓡 2) x) :
    hypMetric x u v =
      Real.exp (2 * ec x 1) * (ec (u) 0 * ec (v) 0) + ec (u) 1 * ec (v) 1 := by
  change Real.exp (2 * ec x 1) * (ec (u) 0 * ec (v) 0) + ec (u) 1 * ec (v) 1 = _
  rfl

private lemma isRiemannian_hypMetric : IsRiemannianMetric 2 E2 hypMetric := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V hU hV
    rw [smooth_real_iff]
    have hU' := (smoothVF_iff U).1 hU
    have hV' := (smoothVF_iff V).1 hV
    have heq : (fun x => hypMetric x (U x) (V x)) = fun x =>
        Real.exp (2 * ec x 1) * (ec (U x) 0 * ec (V x) 0) +
          ec (U x) 1 * ec (V x) 1 :=
      funext fun x => hypMetric_apply x (U x) (V x)
    rw [heq]
    have hexp : ContDiff ℝ ∞ (fun x : E2 => Real.exp (2 * ec x 1)) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1))
    exact (hexp.mul (((contDiff_coord 0).comp hU').mul ((contDiff_coord 0).comp hV'))).add
      (((contDiff_coord 1).comp hU').mul ((contDiff_coord 1).comp hV'))
  · intro x u v
    rw [hypMetric_apply, hypMetric_apply]; ring
  · intro x u hu
    rw [hypMetric_apply]
    have hexp : 0 < Real.exp (2 * ec x 1) := Real.exp_pos _
    have hnot : ¬ (ec (u) 0 = 0 ∧ ec (u) 1 = 0) := fun ⟨h0, h1⟩ =>
      hu (e2_ext h0 h1)
    rcases not_and_or.1 hnot with h0 | h1
    · have hsq : 0 < ec (u) 0 * ec (u) 0 := mul_self_pos.2 h0
      nlinarith [mul_pos hexp hsq, mul_self_nonneg (ec (u) 1)]
    · have hsq : 0 < ec (u) 1 * ec (u) 1 := mul_self_pos.2 h1
      nlinarith [mul_nonneg (le_of_lt hexp) (mul_self_nonneg (ec (u) 0))]

private noncomputable def hypNabla : AffineConnection 2 E2 :=
  fun X Y x =>
    mkE2
      (fderiv ℝ (fun y : E2 => ec (Y y) 0) x (X x : E2) +
        ec (X x) 0 * ec (Y x) 1 + ec (X x) 1 * ec (Y x) 0)
      (fderiv ℝ (fun y : E2 => ec (Y y) 1) x (X x : E2) -
        Real.exp (2 * ec x 1) * ec (X x) 0 * ec (Y x) 0)

private lemma lieBracket_second_deriv {f : E2 → ℝ} {U V : E2 → E2}
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (x : E2) :
    fderiv ℝ (fun y => fderiv ℝ f y (V y)) x (U x) -
      fderiv ℝ (fun y => fderiv ℝ f y (U y)) x (V x) =
      fderiv ℝ f x (fderiv ℝ V x (U x) - fderiv ℝ U x (V x)) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (V y))
      ((fderiv ℝ f x).comp (fderiv ℝ V x) +
        (fderiv ℝ (fderiv ℝ f) x).flip (V x)) x :=
    (hdf.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hV.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (U y))
      ((fderiv ℝ f x).comp (fderiv ℝ U x) +
        (fderiv ℝ (fderiv ℝ f) x).flip (U x)) x :=
    (hdf.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hU.differentiable (by simp) x).hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  have hsym : fderiv ℝ (fderiv ℝ f) x (U x) (V x) =
      fderiv ℝ (fderiv ℝ f) x (V x) (U x) :=
    ((hf.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt
      (by simp)).eq (U x) (V x)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  linarith

private lemma fderiv_e2_coord {V : E2 → E2} (hV : ContDiff ℝ ∞ V) (x u : E2) (i : Fin 2) :
    fderiv ℝ (fun y => ec (V y) i) x u = ec (fderiv ℝ V x u) i := by
  have h : HasFDerivAt (fun y => projCLM i (V y)) ((projCLM i).comp (fderiv ℝ V x)) x :=
    (projCLM i).hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt
  exact congrFun (congrArg DFunLike.coe h.fderiv) u

private lemma isLeviCivita_hypNabla : IsLeviCivitaConnection 2 E2 hypMetric hypNabla := by
  have hexp : ContDiff ℝ ∞ (fun x : E2 => Real.exp (2 * ec x 1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1))
  have hsmooth : ∀ X Y : VectorField 2 E2,
      IsSmoothVectorField 2 E2 X → IsSmoothVectorField 2 E2 Y →
        IsSmoothVectorField 2 E2 (hypNabla X Y) := by
    intro X Y hX hY
    rw [smoothVF_iff]
    have hX' := (smoothVF_iff X).1 hX
    have hY' := (smoothVF_iff Y).1 hY
    have hX0 := (contDiff_coord 0).comp hX'
    have hX1 := (contDiff_coord 1).comp hX'
    have hY0 := (contDiff_coord 0).comp hY'
    have hY1 := (contDiff_coord 1).comp hY'
    exact contDiff_mkE2
      (((contDiff_fderiv_apply hY0 hX').add (hX0.mul hY1)).add (hX1.mul hY0))
      ((contDiff_fderiv_apply hY1 hX').sub ((hexp.mul hX0).mul hY0))
  refine ⟨hsmooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs X Y hX hY
    apply (smoothVFOn_iff s (hypNabla X Y)).2
    apply contDiffOn_coord_iff.2
    have hX' := (smoothVFOn_iff s X).1 hX
    have hY' := (smoothVFOn_iff s Y).1 hY
    obtain ⟨hX0, hX1⟩ := contDiffOn_coord_iff.1 hX'
    obtain ⟨hY0, hY1⟩ := contDiffOn_coord_iff.1 hY'
    exact ⟨((contDiffOn_fderiv_apply hs hY0 hX').add (hX0.mul hY1)).add (hX1.mul hY0),
      (contDiffOn_fderiv_apply hs hY1 hX').sub ((hexp.contDiffOn.mul hX0).mul hY0)⟩
  · intro s hs X₁ X₂ Y₁ Y₂ hX hY x hx
    have hfe0 : (fun y : E2 => ec (Y₁ y) 0) =ᶠ[nhds x] (fun y : E2 => ec (Y₂ y) 0) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy =>
        congrArg (fun v : E2 => ec v 0) (hY y hy)
    have hfe1 : (fun y : E2 => ec (Y₁ y) 1) =ᶠ[nhds x] (fun y : E2 => ec (Y₂ y) 1) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy =>
        congrArg (fun v : E2 => ec v 1) (hY y hy)
    apply e2_ext
    · dsimp only [hypNabla, mkE2_zero]
      rw [hfe0.fderiv_eq, show (X₁ x : E2) = (X₂ x : E2) from hX x hx, hY x hx]
    · dsimp only [hypNabla, mkE2_one]
      rw [hfe1.fderiv_eq, show (X₁ x : E2) = (X₂ x : E2) from hX x hx, hY x hx]
  · intro X₁ X₂ Y _ _ _ x
    set u₁ : E2 := X₁ x; set u₂ : E2 := X₂ x
    apply e2_ext
    · change fderiv ℝ (fun y : E2 => ec (Y y) 0) x (u₁ + u₂) +
          ec (u₁ + u₂) 0 * ec (Y x) 1 + ec (u₁ + u₂) 1 * ec (Y x) 0 =
        ec (hypNabla X₁ Y x : E2) 0 + ec (hypNabla X₂ Y x : E2) 0
      rw [map_add, ec_add, ec_add]; dsimp only [hypNabla, mkE2_zero]; ring
    · change fderiv ℝ (fun y : E2 => ec (Y y) 1) x (u₁ + u₂) -
          Real.exp (2 * ec x 1) * ec (u₁ + u₂) 0 * ec (Y x) 0 =
        ec (hypNabla X₁ Y x : E2) 1 + ec (hypNabla X₂ Y x : E2) 1
      rw [map_add, ec_add]; dsimp only [hypNabla, mkE2_one]; ring
  · intro f X Y _ _ _ x
    set u : E2 := X x
    apply e2_ext
    · change fderiv ℝ (fun y : E2 => ec (Y y) 0) x (f x • u) +
          ec (f x • u) 0 * ec (Y x) 1 + ec (f x • u) 1 * ec (Y x) 0 =
        f x * ec (hypNabla X Y x : E2) 0
      rw [map_smul, smul_eq_mul, ec_smul, ec_smul]; dsimp only [hypNabla, mkE2_zero]; ring
    · change fderiv ℝ (fun y : E2 => ec (Y y) 1) x (f x • u) -
          Real.exp (2 * ec x 1) * ec (f x • u) 0 * ec (Y x) 0 =
        f x * ec (hypNabla X Y x : E2) 1
      rw [map_smul, smul_eq_mul, ec_smul]; dsimp only [hypNabla, mkE2_one]; ring
  · intro X Y₁ Y₂ _ hY₁ hY₂ x
    have hY₁' := (smoothVF_iff Y₁).1 hY₁
    have hY₂' := (smoothVF_iff Y₂).1 hY₂
    have d1 : ∀ i, DifferentiableAt ℝ (fun y : E2 => ec (Y₁ y) i) x := fun i =>
      ((contDiff_coord i).comp hY₁').differentiable (by simp) x
    have d2 : ∀ i, DifferentiableAt ℝ (fun y : E2 => ec (Y₂ y) i) x := fun i =>
      ((contDiff_coord i).comp hY₂').differentiable (by simp) x
    apply e2_ext
    · change fderiv ℝ (fun y : E2 => ec (Y₁ y) 0 + ec (Y₂ y) 0) x (X x : E2) +
          ec (X x) 0 * (ec (Y₁ x) 1 + ec (Y₂ x) 1) +
          ec (X x) 1 * (ec (Y₁ x) 0 + ec (Y₂ x) 0) =
        ec (hypNabla X Y₁ x : E2) 0 + ec (hypNabla X Y₂ x : E2) 0
      have h := fderiv_add_val (d1 0) (d2 0) (X x : E2)
      dsimp only [hypNabla, mkE2_zero] at h ⊢; linarith
    · change fderiv ℝ (fun y : E2 => ec (Y₁ y) 1 + ec (Y₂ y) 1) x (X x : E2) -
          Real.exp (2 * ec x 1) * ec (X x) 0 * (ec (Y₁ x) 0 + ec (Y₂ x) 0) =
        ec (hypNabla X Y₁ x : E2) 1 + ec (hypNabla X Y₂ x : E2) 1
      have h := fderiv_add_val (d1 1) (d2 1) (X x : E2)
      dsimp only [hypNabla, mkE2_one] at h ⊢; linarith
  · intro f X Y hf _ hY x
    have df : DifferentiableAt ℝ f x := (smooth_real_iff.1 hf).differentiable (by simp) x
    have hY' := (smoothVF_iff Y).1 hY
    have dy : ∀ i, DifferentiableAt ℝ (fun y : E2 => ec (Y y) i) x := fun i =>
      ((contDiff_coord i).comp hY').differentiable (by simp) x
    apply e2_ext
    · rw [dirDeriv_eq]
      change fderiv ℝ (fun y : E2 => f y * ec (Y y) 0) x (X x : E2) +
          ec (X x) 0 * (f x * ec (Y x) 1) + ec (X x) 1 * (f x * ec (Y x) 0) =
        fderiv ℝ f x (X x : E2) * ec (Y x) 0 + f x * ec (hypNabla X Y x : E2) 0
      have h := fderiv_mul_val df (dy 0) (X x : E2)
      dsimp only [hypNabla, mkE2_zero] at h ⊢; linarith
    · rw [dirDeriv_eq]
      change fderiv ℝ (fun y : E2 => f y * ec (Y y) 1) x (X x : E2) -
          Real.exp (2 * ec x 1) * ec (X x) 0 * (f x * ec (Y x) 0) =
        fderiv ℝ f x (X x : E2) * ec (Y x) 1 + f x * ec (hypNabla X Y x : E2) 1
      have h := fderiv_mul_val df (dy 1) (X x : E2)
      dsimp only [hypNabla, mkE2_one] at h ⊢; linarith
  · intro X Y Z _ hY hZ x
    rw [dirDeriv_eq]
    have hY' := (smoothVF_iff Y).1 hY
    have hZ' := (smoothVF_iff Z).1 hZ
    have dY0 : DifferentiableAt ℝ (fun y : E2 => ec (Y y) 0) x :=
      ((contDiff_coord 0).comp hY').differentiable (by simp) x
    have dY1 : DifferentiableAt ℝ (fun y : E2 => ec (Y y) 1) x :=
      ((contDiff_coord 1).comp hY').differentiable (by simp) x
    have dZ0 : DifferentiableAt ℝ (fun y : E2 => ec (Z y) 0) x :=
      ((contDiff_coord 0).comp hZ').differentiable (by simp) x
    have dZ1 : DifferentiableAt ℝ (fun y : E2 => ec (Z y) 1) x :=
      ((contDiff_coord 1).comp hZ').differentiable (by simp) x
    have dexp : DifferentiableAt ℝ (fun y : E2 => Real.exp (2 * ec y 1)) x :=
      hexp.differentiable (by simp) x
    have heq : (fun y : E2 => hypMetric y (Y y) (Z y)) = fun y =>
        Real.exp (2 * ec y 1) * (ec (Y y) 0 * ec (Z y) 0) + ec (Y y) 1 * ec (Z y) 1 :=
      funext fun y => hypMetric_apply y (Y y) (Z y)
    have h1 := fderiv_add_val (dexp.fun_mul (dY0.fun_mul dZ0)) (dY1.fun_mul dZ1) (X x : E2)
    have h2 := fderiv_mul_val dexp (dY0.fun_mul dZ0) (X x : E2)
    have h3 := fderiv_mul_val dY0 dZ0 (X x : E2)
    have h4 := fderiv_mul_val dY1 dZ1 (X x : E2)
    rw [fderiv_exp_linear 2 x (X x : E2)] at h2
    have h0 := congrFun (congrArg DFunLike.coe
      (congrArg (fun g => fderiv ℝ g x) heq)) (X x : E2)
    have hlhs : fderiv ℝ (fun y => hypMetric y (Y y) (Z y)) x (X x : E2) =
        Real.exp (2 * ec x 1) *
          (ec (Y x) 0 * fderiv ℝ (fun y => ec (Z y) 0) x (X x : E2) +
            ec (Z x) 0 * fderiv ℝ (fun y => ec (Y y) 0) x (X x : E2)) +
        ec (Y x) 0 * ec (Z x) 0 * (2 * ec (X x) 1 * Real.exp (2 * ec x 1)) +
        (ec (Y x) 1 * fderiv ℝ (fun y => ec (Z y) 1) x (X x : E2) +
          ec (Z x) 1 * fderiv ℝ (fun y => ec (Y y) 1) x (X x : E2)) :=
      h0.trans (h1.trans (by linear_combination h2 + Real.exp (2 * ec x 1) * h3 + h4))
    have hrhs : hypMetric x (hypNabla X Y x) (Z x) + hypMetric x (Y x) (hypNabla X Z x) =
        Real.exp (2 * ec x 1) *
          (ec (Y x) 0 * fderiv ℝ (fun y => ec (Z y) 0) x (X x : E2) +
            ec (Z x) 0 * fderiv ℝ (fun y => ec (Y y) 0) x (X x : E2)) +
        ec (Y x) 0 * ec (Z x) 0 * (2 * ec (X x) 1 * Real.exp (2 * ec x 1)) +
        (ec (Y x) 1 * fderiv ℝ (fun y => ec (Z y) 1) x (X x : E2) +
          ec (Z x) 1 * fderiv ℝ (fun y => ec (Y y) 1) x (X x : E2)) := by
      rw [hypMetric_apply, hypMetric_apply]
      dsimp only [hypNabla, mkE2_zero, mkE2_one]; ring
    exact hlhs.trans hrhs.symm
  · intro X Y hX hY
    have hX' := (smoothVF_iff X).1 hX
    have hY' := (smoothVF_iff Y).1 hY
    refine ⟨?_, ?_⟩
    · exact (smoothVF_iff _).2 (((smoothVF_iff _).1 (hsmooth X Y hX hY)).sub
        ((smoothVF_iff _).1 (hsmooth Y X hY hX)))
    · intro f hf x
      have hf' := smooth_real_iff.1 hf
      have hw : ((hypNabla X Y x - hypNabla Y X x : TangentSpace (𝓡 2) x) : E2) =
          fderiv ℝ (fun y => (Y y : E2)) x (X x : E2) -
          fderiv ℝ (fun y => (X y : E2)) x (Y x : E2) := by
        apply e2_ext
        · change ec (hypNabla X Y x : E2) 0 - ec (hypNabla Y X x : E2) 0 =
            ec (fderiv ℝ (fun y => (Y y : E2)) x (X x : E2)) 0 -
            ec (fderiv ℝ (fun y => (X y : E2)) x (Y x : E2)) 0
          dsimp only [hypNabla, mkE2_zero]
          rw [fderiv_e2_coord hY' x (X x : E2) 0, fderiv_e2_coord hX' x (Y x : E2) 0]; ring
        · change ec (hypNabla X Y x : E2) 1 - ec (hypNabla Y X x : E2) 1 =
            ec (fderiv ℝ (fun y => (Y y : E2)) x (X x : E2)) 1 -
            ec (fderiv ℝ (fun y => (X y : E2)) x (Y x : E2)) 1
          dsimp only [hypNabla, mkE2_one]
          rw [fderiv_e2_coord hY' x (X x : E2) 1, fderiv_e2_coord hX' x (Y x : E2) 1]; ring
      simp only [dirDeriv_eq]
      exact (congrArg (fderiv ℝ f x) hw).trans (lieBracket_second_deriv hf' hX' hY' x).symm

/-! ### Global spin structure, Clifford multiplication, and canonical spin connection on `H^2` -/

private def s0 : Fin (spinorRank 2) := ⟨0, by simp [spinorRank]⟩

private def s1 : Fin (spinorRank 2) := ⟨1, by simp [spinorRank]⟩

private lemma s0_ne_s1 : s0 ≠ s1 := fun h => by
  have := congrArg Fin.val h; simp [s0, s1] at this

private lemma s1_ne_s0 : s1 ≠ s0 := s0_ne_s1.symm

private lemma fin_s2 (a : Fin (spinorRank 2)) : a = s0 ∨ a = s1 := by
  rcases a with ⟨k, hk⟩
  have hk2 : k < 2 := by simpa [spinorRank] using hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_s2 {α : Type*} [AddCommMonoid α] (f : Fin (spinorRank 2) → α) :
    ∑ r : Fin (spinorRank 2), f r = f s0 + f s1 := by
  let g : Fin 2 → α := fun r => f ⟨r.1, by simpa [spinorRank] using r.2⟩
  change ∑ r : Fin 2, g r = g 0 + g 1
  exact Fin.sum_univ_two g

private def hypGamma : Fin 2 → Matrix (Fin (spinorRank 2)) (Fin (spinorRank 2)) ℂ
  | 0 => Matrix.of fun p q : Fin (spinorRank 2) =>
      if p = s0 then (if q = s0 then 0 else -1) else (if q = s0 then 1 else 0)
  | 1 => Matrix.of fun p q : Fin (spinorRank 2) =>
      if p = s0 then (if q = s0 then Complex.I else 0) else (if q = s0 then 0 else -Complex.I)

private lemma isClifford_hypGamma : IsStandardCliffordRep 2 hypGamma := by
  refine ⟨?_, ?_⟩
  · intro i j
    ext p q
    simp only [Matrix.add_apply, Matrix.mul_apply, sum_s2]
    fin_cases i <;> fin_cases j <;>
      rcases fin_s2 p with rfl | rfl <;> rcases fin_s2 q with rfl | rfl
    all_goals simp [hypGamma, s1_ne_s0]; try simp [s0_ne_s1]
    all_goals ring
  · intro i
    ext p q
    fin_cases i <;>
      rcases fin_s2 p with rfl | rfl <;> rcases fin_s2 q with rfl | rfl
    all_goals simp [hypGamma, s1_ne_s0]; try simp [s0_ne_s1]

private noncomputable def hypFrame : Fin 2 → VectorField 2 E2
  | 0 => fun x => mkE2 (Real.exp (-(ec x 1))) 0
  | 1 => fun _ => mkE2 0 1

private lemma hypFrame_smooth (i : Fin 2) :
    IsSmoothVectorFieldOn 2 E2 Set.univ (hypFrame i) := by
  apply (smoothVFOn_iff Set.univ (hypFrame i)).2
  apply contDiffOn_univ.2
  fin_cases i
  · exact contDiff_mkE2 (Real.contDiff_exp.comp (contDiff_coord 1).neg) contDiff_const
  · exact contDiff_mkE2 contDiff_const contDiff_const

private lemma hypFrame_orthonormal (x : E2) :
    IsOrthonormalFrameAt 2 E2 hypMetric x (fun i => hypFrame i x) := by
  intro i j
  rw [hypMetric_apply]
  fin_cases i <;> fin_cases j <;> dsimp [hypFrame, mkE2_zero, mkE2_one]
  · rw [mul_zero, add_zero, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show 2 * ec x 1 + -(ec x 1) + -(ec x 1) = 0 by ring, Real.exp_zero]
  · simp
  · simp
  · simp

private lemma hypNabla_frame (X : VectorField 2 E2) (x : E2) (i j : Fin 2) :
    hypMetric x (hypNabla X (hypFrame i) x) (hypFrame j x) =
      if i = 0 ∧ j = 1 then -(Real.exp (ec x 1) * ec (X x) 0)
      else if i = 1 ∧ j = 0 then Real.exp (ec x 1) * ec (X x) 0
      else 0 := by
  have hd_neg : fderiv ℝ (fun y : E2 => Real.exp (-(ec y 1))) x (X x : E2) =
      -ec (X x) 1 * Real.exp (-(ec x 1)) := by
    simpa [neg_one_mul] using fderiv_exp_linear (-1) x (X x : E2)
  have hdc0 : fderiv ℝ (fun _ : E2 => (0 : ℝ)) x (X x : E2) = 0 := by
    exact congrFun (congrArg DFunLike.coe (fderiv_const_apply _)) (X x : E2)
  have hdc1 : fderiv ℝ (fun _ : E2 => (1 : ℝ)) x (X x : E2) = 0 := by
    exact congrFun (congrArg DFunLike.coe (fderiv_const_apply _)) (X x : E2)
  have hexp1 : Real.exp (2 * ec x 1) * Real.exp (-(ec x 1)) = Real.exp (ec x 1) := by
    rw [← Real.exp_add, show 2 * ec x 1 + -(ec x 1) = ec x 1 by ring]
  have h00 : fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 0) x (X x : E2) =
      -ec (X x) 1 * Real.exp (-(ec x 1)) := hd_neg
  have h01 : fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 1) x (X x : E2) = 0 := hdc0
  have h10 : fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 0) x (X x : E2) = 0 := hdc0
  have h11 : fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 1) x (X x : E2) = 0 := hdc1
  rw [hypMetric_apply]
  fin_cases i <;> fin_cases j
  · change Real.exp (2 * ec x 1) *
        ((fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 0) x (X x : E2) +
          ec (X x) 0 * 0 + ec (X x) 1 * Real.exp (-(ec x 1))) * Real.exp (-(ec x 1))) +
      (fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 1) x (X x : E2) -
        Real.exp (2 * ec x 1) * ec (X x) 0 * Real.exp (-(ec x 1))) * 0 = 0
    rw [h00, h01]; ring
  · change Real.exp (2 * ec x 1) *
        ((fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 0) x (X x : E2) +
          ec (X x) 0 * 0 + ec (X x) 1 * Real.exp (-(ec x 1))) * 0) +
      (fderiv ℝ (fun y : E2 => ec (hypFrame 0 y) 1) x (X x : E2) -
        Real.exp (2 * ec x 1) * ec (X x) 0 * Real.exp (-(ec x 1))) * 1 =
      -(Real.exp (ec x 1) * ec (X x) 0)
    rw [h01]; linear_combination -ec (X x) 0 * hexp1
  · change Real.exp (2 * ec x 1) *
        ((fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 0) x (X x : E2) +
          ec (X x) 0 * 1 + ec (X x) 1 * 0) * Real.exp (-(ec x 1))) +
      (fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 1) x (X x : E2) -
        Real.exp (2 * ec x 1) * ec (X x) 0 * 0) * 0 =
      Real.exp (ec x 1) * ec (X x) 0
    rw [h10]; linear_combination ec (X x) 0 * hexp1
  · change Real.exp (2 * ec x 1) *
        ((fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 0) x (X x : E2) +
          ec (X x) 0 * 1 + ec (X x) 1 * 0) * 0) +
      (fderiv ℝ (fun y : E2 => ec (hypFrame 1 y) 1) x (X x : E2) -
        Real.exp (2 * ec x 1) * ec (X x) 0 * 0) * 1 = 0
    rw [h11]; ring

private abbrev SpinFiber : E2 → Type := fun _ => Fin (spinorRank 2) → ℂ

private def matEnd (A : Matrix (Fin (spinorRank 2)) (Fin (spinorRank 2)) ℂ) :
    (Fin (spinorRank 2) → ℂ) →ₗ[ℂ] (Fin (spinorRank 2) → ℂ) :=
  Matrix.mulVecLin A

private noncomputable def hypCliff (x : E2) :
    TangentSpace (𝓡 2) x →ₗ[ℝ] (SpinFiber x →ₗ[ℂ] SpinFiber x) where
  toFun u :=
    ((Real.exp (ec x 1) * ec (u) 0 : ℝ) : ℂ) • matEnd (hypGamma 0) +
      ((ec (u) 1 : ℝ) : ℂ) • matEnd (hypGamma 1)
  map_add' u v := LinearMap.ext fun psi => funext fun p => by
    have a0 : ((Real.exp (ec x 1) * ec (u + v : E2) 0 : ℝ) : ℂ) =
        ((Real.exp (ec x 1) * ec u 0 : ℝ) : ℂ) + ((Real.exp (ec x 1) * ec v 0 : ℝ) : ℂ) := by
      change ((Real.exp (ec x 1) * (ec u 0 + ec v 0) : ℝ) : ℂ) = _; push_cast; ring
    have a1 : ((ec (u + v : E2) 1 : ℝ) : ℂ) = (ec u 1 : ℂ) + (ec v 1 : ℂ) := by
      change ((ec u 1 + ec v 1 : ℝ) : ℂ) = _; push_cast; rfl
    change ((Real.exp (ec x 1) * ec (u + v : E2) 0 : ℝ) : ℂ) * (hypGamma 0).mulVec psi p +
        ((ec (u + v : E2) 1 : ℝ) : ℂ) * (hypGamma 1).mulVec psi p =
      (((Real.exp (ec x 1) * ec u 0 : ℝ) : ℂ) * (hypGamma 0).mulVec psi p +
        (ec u 1 : ℂ) * (hypGamma 1).mulVec psi p) +
      (((Real.exp (ec x 1) * ec v 0 : ℝ) : ℂ) * (hypGamma 0).mulVec psi p +
        (ec v 1 : ℂ) * (hypGamma 1).mulVec psi p)
    rw [a0, a1]; ring
  map_smul' r u := LinearMap.ext fun psi => funext fun p => by
    have a0 : ((Real.exp (ec x 1) * ec (r • (u : E2)) 0 : ℝ) : ℂ) =
        (r : ℂ) * ((Real.exp (ec x 1) * ec u 0 : ℝ) : ℂ) := by
      change ((Real.exp (ec x 1) * (r * ec u 0) : ℝ) : ℂ) = _; push_cast; ring
    have a1 : ((ec (r • (u : E2)) 1 : ℝ) : ℂ) = (r : ℂ) * (ec u 1 : ℂ) := by
      change ((r * ec u 1 : ℝ) : ℂ) = _; push_cast; rfl
    change ((Real.exp (ec x 1) * ec (r • (u : E2)) 0 : ℝ) : ℂ) * (hypGamma 0).mulVec psi p +
        ((ec (r • (u : E2)) 1 : ℝ) : ℂ) * (hypGamma 1).mulVec psi p =
      (r : ℂ) * (((Real.exp (ec x 1) * ec u 0 : ℝ) : ℂ) * (hypGamma 0).mulVec psi p +
        (ec u 1 : ℂ) * (hypGamma 1).mulVec psi p)
    rw [a0, a1]; ring

private lemma hypCliff_apply (x : E2) (u : TangentSpace (𝓡 2) x) (psi : SpinFiber x) :
    hypCliff x u psi =
      ((Real.exp (ec x 1) * ec (u) 0 : ℝ) : ℂ) • (hypGamma 0).mulVec psi +
        ((ec (u) 1 : ℝ) : ℂ) • (hypGamma 1).mulVec psi := rfl

private lemma hypCliff_comp (x : E2) (u v : TangentSpace (𝓡 2) x) (psi : SpinFiber x) :
    hypCliff x u (hypCliff x v psi) =
      let a0 : ℂ := ((Real.exp (ec x 1) * ec (u) 0 : ℝ) : ℂ)
      let a1 : ℂ := ((ec (u) 1 : ℝ) : ℂ)
      let b0 : ℂ := ((Real.exp (ec x 1) * ec (v) 0 : ℝ) : ℂ)
      let b1 : ℂ := ((ec (v) 1 : ℝ) : ℂ)
      (-(a0 * b0 + a1 * b1)) • psi +
        (a0 * b1 - a1 * b0) • (hypGamma 0 * hypGamma 1).mulVec psi := by
  ext p
  simp only [hypCliff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, sum_s2]
  rcases fin_s2 p with rfl | rfl <;>
    simp [hypGamma, s1_ne_s0] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private def hypSFrame (q : Fin (spinorRank 2)) : Fin (spinorRank 2) → ℂ :=
  fun p => if p = q then 1 else 0

private noncomputable def hypSpinNabla :
    VectorField 2 E2 → ((x : E2) → SpinFiber x) → (x : E2) → SpinFiber x :=
  fun X psi x =>
    (∑ p : Fin (spinorRank 2),
      dirDerivC 2 E2 (fun y => psi y p) x (X x) • hypSFrame p) +
    ((1 / 4 : ℂ)) • ∑ i : Fin 2, ∑ j : Fin 2,
      (hypMetric x (hypNabla X (hypFrame i) x) (hypFrame j x) : ℂ) •
        hypCliff x (hypFrame i x) (hypCliff x (hypFrame j x) (psi x))

private noncomputable def hypSpin :
    RiemannianSpinStructure 2 E2 hypMetric hypNabla SpinFiber where
  iota := Unit
  U _ := Set.univ
  isOpen_U _ := isOpen_univ
  cover_U _ := ⟨(), Set.mem_univ _⟩
  gamma := hypGamma
  isClifford := isClifford_hypGamma
  frame _ := hypFrame
  frame_smooth _ := hypFrame_smooth
  frame_orthonormal _ x _ := hypFrame_orthonormal x
  transSO _ _ _ := 1
  transSpin _ _ _ := 1
  transSO_smooth _ _ _ _ := contMDiffOn_const
  transSpin_smooth _ _ _ _ := contMDiffOn_const
  frame_trans _ _ x _ j := by
    simp [Matrix.one_apply]
  spin_cover _ _ _ _ := by
    refine ⟨⟨[], Even.zero, by simp, by simp⟩, by simp, Matrix.det_one, fun j => ?_⟩
    simp [Matrix.one_apply]
  cocycle_refl _ _ _ := rfl
  cocycle_trans _ _ _ _ _ := (one_mul 1).symm
  sframe _ _ := hypSFrame
  scoord _ _ := LinearMap.id
  scoord_sframe _ _ _ p q := rfl
  sframe_scoord _ _ _ psi := by
    ext p
    rw [Finset.sum_apply, sum_s2]
    rcases fin_s2 p with rfl | rfl
    · simp [hypSFrame, s0_ne_s1]
    · simp [hypSFrame, s1_ne_s0]
  sframe_trans _ _ _ _ q := by
    ext p
    rw [Finset.sum_apply, sum_s2]
    rcases fin_s2 p with rfl | rfl <;> rcases fin_s2 q with rfl | rfl
    all_goals simp [hypSFrame, s1_ne_s0]; try simp [s0_ne_s1]
  sInner _ psi phi :=
    ∑ p : Fin (spinorRank 2), starRingEnd ℂ (psi p) * phi p
  sInner_local _ _ _ _ _ := rfl
  cliff := hypCliff
  cliff_frame _ x _ i q := by
    have hmul : Real.exp (ec x 1) * Real.exp (-(ec x 1)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ext p
    rw [hypCliff_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.sum_apply, sum_s2]
    fin_cases i <;> rcases fin_s2 p with rfl | rfl <;> rcases fin_s2 q with rfl | rfl
    all_goals
      dsimp only [Fin.isValue, hypFrame, mkE2_zero, mkE2_one, hypSFrame, hypGamma, Matrix.of_apply]
      try rw [hmul]
      simp only [↓reduceIte, s0_ne_s1, s1_ne_s0, mul_zero, mul_one, add_zero, zero_add,
        Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul]
  spinNabla := hypSpinNabla
  spinNabla_local _ _ _ _ _ _ _ := rfl

/-! ### Baum's imaginary Killing spinor `sigma(x) = (0, e^{x_1 / 2})` with `c = i / 2` -/

private noncomputable def hypSigma (x : E2) : SpinFiber x :=
  fun p => if p = s0 then 0 else ((Real.exp ((1 / 2 : ℝ) * ec x 1) : ℝ) : ℂ)

private noncomputable def hypC : ℂ := Complex.I / 2

private lemma isKillingSpinor_hypSigma :
    IsKillingSpinor 2 E2 hypSpin hypSigma hypC := by
  have hmul : ∀ x : E2, Real.exp (ec x 1) * Real.exp (-(ec x 1)) = 1 := fun x => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ p
    change ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : E2 => hypSigma x p) Set.univ
    rw [contMDiffOn_univ, contMDiff_iff_contDiff]
    rcases fin_s2 p with rfl | rfl
    · simp only [hypSigma, ↓reduceIte]; exact contDiff_const
    · simp only [hypSigma, s1_ne_s0, ↓reduceIte]
      exact Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1)))
  · refine ⟨0, fun h => ?_⟩
    have h1 : hypSigma 0 s1 = 0 := congrFun h s1
    simp only [hypSigma, s1_ne_s0, ↓reduceIte, Complex.ofReal_eq_zero] at h1
    exact (ne_of_gt (Real.exp_pos _)) h1
  · unfold hypC
    exact div_ne_zero Complex.I_ne_zero two_ne_zero
  · intro X _ x
    change hypSpinNabla X hypSigma x = hypC • hypCliff x (X x) (hypSigma x)
    have hd0 : dirDerivC 2 E2 (fun y => hypSigma y s0) x (X x) = 0 := by
      rw [dirDerivC_eq]
      have hfn : (fun y : E2 => hypSigma y s0) = fun _ => (0 : ℂ) := by
        funext y; simp [hypSigma]
      rw [hfn, fderiv_const_apply (0 : ℂ)]; rfl
    have hd1 : dirDerivC 2 E2 (fun y => hypSigma y s1) x (X x) =
        (((1 / 2 : ℝ) * ec (X x) 1 * Real.exp ((1 / 2 : ℝ) * ec x 1) : ℝ) : ℂ) := by
      rw [dirDerivC_eq]
      have hre : HasFDerivAt (fun y : E2 => Real.exp ((1 / 2 : ℝ) * ec y 1)) _ x :=
        ((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1))).differentiable
          (by simp) x).hasFDerivAt
      have hcomp := congrFun (congrArg DFunLike.coe
        (Complex.ofRealCLM.hasFDerivAt.comp x hre).fderiv) (X x : E2)
      have hfn : (fun y : E2 => hypSigma y s1) =
          (Complex.ofRealCLM ∘ fun y : E2 => Real.exp ((1 / 2 : ℝ) * ec y 1)) := by
        funext y; simp [hypSigma, s1_ne_s0]
      exact (congrFun (congrArg DFunLike.coe (congrArg (fun g => fderiv ℝ g x) hfn))
        (X x : E2)).trans (hcomp.trans
          (congrArg Complex.ofRealCLM (fderiv_exp_linear (1 / 2) x (X x : E2))))
    have hc0 : ∀ w, hypCliff x (hypFrame 0 x) w = (hypGamma 0).mulVec w := fun w => by
      rw [hypCliff_apply]; dsimp only [hypFrame, mkE2_zero, mkE2_one]; rw [hmul x]; simp
    have hc1 : ∀ w, hypCliff x (hypFrame 1 x) w = (hypGamma 1).mulVec w := fun w => by
      rw [hypCliff_apply]; dsimp only [hypFrame, mkE2_zero, mkE2_one]; simp
    have hmv : ∀ (A : Matrix (Fin (spinorRank 2)) (Fin (spinorRank 2)) ℂ)
        (w : Fin (spinorRank 2) → ℂ) (q : Fin (spinorRank 2)),
        A.mulVec w q = A q s0 * w s0 + A q s1 * w s1 := fun A w q => by
      simp only [Matrix.mulVec, dotProduct, sum_s2]
    ext p
    unfold hypSpinNabla hypC
    rw [hypCliff_apply]
    simp only [sum_s2, hd0, hd1, Fin.sum_univ_two, hypNabla_frame, hc0, hc1,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmv]
    rcases fin_s2 p with rfl | rfl
    · simp [hypSFrame, hypSigma, hypGamma, s0_ne_s1, s1_ne_s0]; ring
    · simp [hypSFrame, hypSigma, hypGamma, s1_ne_s0]
      linear_combination ((2 : ℂ)⁻¹ * (ec (X x) 1 : ℂ) *
        Complex.exp (2⁻¹ * (ec x 1 : ℂ))) * Complex.I_mul_I

/-! ### Smooth symmetric trace-free divergence-free non-parallel tensor `h` -/

private noncomputable def diagEnd : E2 →L[ℝ] E2 :=
  (projCLM 0).smulRight (mkE2 1 0) - (projCLM 1).smulRight (mkE2 0 1)

private noncomputable def hypH : EndField 2 E2 :=
  fun x => Real.exp (-2 * ec x 1) • diagEnd

private lemma hypH_zero (x : E2) (u : TangentSpace (𝓡 2) x) :
    ec (hypH x u) 0 = Real.exp (-2 * ec x 1) * ec (u) 0 := by
  dsimp [hypH, diagEnd, projCLM]
  change Real.exp (-2 * ec x 1) * (ec (u) 0 * 1 - ec (u) 1 * 0) = _
  ring

private lemma hypH_one (x : E2) (u : TangentSpace (𝓡 2) x) :
    ec (hypH x u) 1 = -(Real.exp (-2 * ec x 1) * ec (u) 1) := by
  dsimp [hypH, diagEnd, projCLM]
  change Real.exp (-2 * ec x 1) * (ec (u) 0 * 0 - ec (u) 1 * 1) = _
  ring

private lemma isSmooth_hypH : IsSmoothEndField 2 E2 hypH := by
  intro V hV
  apply (smoothVF_iff _).2
  have hV' := (smoothVF_iff V).1 hV
  have hexp : ContDiff ℝ ∞ (fun x : E2 => Real.exp (-2 * ec x 1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1))
  have heq : (fun x : E2 => (hypH x (V x) : E2)) = fun x =>
      mkE2 (Real.exp (-2 * ec x 1) * ec (V x) 0)
        (-(Real.exp (-2 * ec x 1) * ec (V x) 1)) := by
    funext x; exact e2_ext (hypH_zero x (V x)) (hypH_one x (V x))
  rw [heq]
  exact contDiff_mkE2
    (hexp.mul ((contDiff_coord 0).comp hV'))
    (hexp.mul ((contDiff_coord 1).comp hV')).neg

private lemma isSymmetric_hypH : IsSymmetricEnd 2 E2 hypMetric hypH := by
  intro x u v
  rw [hypMetric_apply, hypMetric_apply, hypH_zero, hypH_one, hypH_zero, hypH_one]
  ring

/-- Columns of a `2 x 2` orthogonal matrix are also orthonormal. -/
private lemma orth2_cols {p0 p1 q0 q1 : ℝ}
    (hp : p0 ^ 2 + p1 ^ 2 = 1) (hq : q0 ^ 2 + q1 ^ 2 = 1) (hpq : p0 * q0 + p1 * q1 = 0) :
    p0 ^ 2 + q0 ^ 2 = 1 ∧ p1 ^ 2 + q1 ^ 2 = 1 ∧ p0 * p1 + q0 * q1 = 0 := by
  have hdet : (p0 * q1 - p1 * q0) ^ 2 = 1 := by
    calc (p0 * q1 - p1 * q0) ^ 2
        = (p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2) - (p0 * q0 + p1 * q1) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hp, hq, hpq]
      _ = 1 := by ring
  have hc0 : p0 ^ 2 + q0 ^ 2 = 1 := by
    linear_combination (1 - q0 ^ 2) * hp + p1 ^ 2 * hq + (p0 * q0 - p1 * q1) * hpq
  have hc1 : p1 ^ 2 + q1 ^ 2 = 1 := by linarith
  have hcol : p0 * p1 + q0 * q1 = 0 := by
    have hsq : (p0 * p1 + q0 * q1) ^ 2 = 0 := by
      calc (p0 * p1 + q0 * q1) ^ 2
          = (p0 ^ 2 + q0 ^ 2) * (p1 ^ 2 + q1 ^ 2) - (p0 * q1 - p1 * q0) ^ 2 := by ring
        _ = 1 * 1 - 1 := by rw [hc0, hc1, hdet]
        _ = 0 := by ring
    exact sq_eq_zero_iff.1 hsq
  exact ⟨hc0, hc1, hcol⟩

private lemma orthonormal_coords (x : E2) (e : Fin 2 → TangentSpace (𝓡 2) x)
    (he : IsOrthonormalFrameAt 2 E2 hypMetric x e) :
    let p0 := Real.exp (ec x 1) * ec (e 0) 0
    let p1 := ec (e 0) 1
    let q0 := Real.exp (ec x 1) * ec (e 1) 0
    let q1 := ec (e 1) 1
    p0 ^ 2 + q0 ^ 2 = 1 ∧ p1 ^ 2 + q1 ^ 2 = 1 ∧ p0 * p1 + q0 * q1 = 0 := by
  have he2 : Real.exp (2 * ec x 1) = Real.exp (ec x 1) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have h00 := he 0 0; simp only [↓reduceIte, hypMetric_apply, he2] at h00
  have h11 := he 1 1; simp only [↓reduceIte, hypMetric_apply, he2] at h11
  have h01 := he 0 1; simp only [Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
    hypMetric_apply, he2] at h01
  exact orth2_cols
    (by linarith [h00])
    (by linarith [h11])
    (by linarith [h01])

private lemma isTraceFree_hypH : IsTraceFreeEnd 2 E2 hypMetric hypH := by
  intro x e he
  obtain ⟨hc0, hc1, _⟩ := orthonormal_coords x e he
  have he2 : Real.exp (2 * ec x 1) = Real.exp (ec x 1) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [Fin.sum_univ_two]
  simp only [hypMetric_apply, hypH_zero, hypH_one, he2]
  have halg :
      Real.exp (ec x 1) ^ 2 * (Real.exp (-2 * ec x 1) * ec (e 0) 0 * ec (e 0) 0) +
        -(Real.exp (-2 * ec x 1) * ec (e 0) 1) * ec (e 0) 1 +
      (Real.exp (ec x 1) ^ 2 * (Real.exp (-2 * ec x 1) * ec (e 1) 0 * ec (e 1) 0) +
        -(Real.exp (-2 * ec x 1) * ec (e 1) 1) * ec (e 1) 1) =
      Real.exp (-2 * ec x 1) *
        (((Real.exp (ec x 1) * ec (e 0) 0) ^ 2 + (Real.exp (ec x 1) * ec (e 1) 0) ^ 2) -
          (ec (e 0) 1 ^ 2 + ec (e 1) 1 ^ 2)) := by ring
  rw [halg, hc0, hc1, sub_self, mul_zero]

private lemma covDeriv_hypH_coords (X Y : VectorField 2 E2)
    (hY : IsSmoothVectorField 2 E2 Y) (x : E2) :
    Real.exp (ec x 1) * ec (covDerivEnd 2 E2 hypNabla hypH X Y x) 0 =
      -2 * Real.exp (-2 * ec x 1) *
        (ec (X x) 1 * (Real.exp (ec x 1) * ec (Y x) 0) +
          (Real.exp (ec x 1) * ec (X x) 0) * ec (Y x) 1) ∧
    ec (covDerivEnd 2 E2 hypNabla hypH X Y x) 1 =
      2 * Real.exp (-2 * ec x 1) *
        (ec (X x) 1 * ec (Y x) 1 -
          (Real.exp (ec x 1) * ec (X x) 0) * (Real.exp (ec x 1) * ec (Y x) 0)) := by
  have hY' := (smoothVF_iff Y).1 hY
  have hexp : DifferentiableAt ℝ (fun y : E2 => Real.exp (-2 * ec y 1)) x :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord 1))).differentiable (by simp) x
  have dY0 : DifferentiableAt ℝ (fun y : E2 => ec (Y y) 0) x :=
    ((contDiff_coord 0).comp hY').differentiable (by simp) x
  have dY1 : DifferentiableAt ℝ (fun y : E2 => ec (Y y) 1) x :=
    ((contDiff_coord 1).comp hY').differentiable (by simp) x
  have hd0 : fderiv ℝ (fun y : E2 => ec (hypH y (Y y)) 0) x (X x : E2) =
      -2 * ec (X x) 1 * Real.exp (-2 * ec x 1) * ec (Y x) 0 +
        Real.exp (-2 * ec x 1) * fderiv ℝ (fun y : E2 => ec (Y y) 0) x (X x : E2) := by
    have hfn : (fun y : E2 => ec (hypH y (Y y)) 0) =
        fun y => Real.exp (-2 * ec y 1) * ec (Y y) 0 := funext fun y => hypH_zero y (Y y)
    have hm := fderiv_mul_val hexp dY0 (X x : E2)
    rw [fderiv_exp_linear (-2) x (X x : E2)] at hm
    exact (congrFun (congrArg DFunLike.coe (congrArg (fun g => fderiv ℝ g x) hfn))
      (X x : E2)).trans (hm.trans (by ring))
  have hd1 : fderiv ℝ (fun y : E2 => ec (hypH y (Y y)) 1) x (X x : E2) =
      2 * ec (X x) 1 * Real.exp (-2 * ec x 1) * ec (Y x) 1 -
        Real.exp (-2 * ec x 1) * fderiv ℝ (fun y : E2 => ec (Y y) 1) x (X x : E2) := by
    have hfn : (fun y : E2 => ec (hypH y (Y y)) 1) =
        fun y => -(Real.exp (-2 * ec y 1) * ec (Y y) 1) := funext fun y => hypH_one y (Y y)
    have hn := fderiv_neg_val (hexp.fun_mul dY1) (X x : E2)
    have hm := fderiv_mul_val hexp dY1 (X x : E2)
    rw [fderiv_exp_linear (-2) x (X x : E2)] at hm
    exact (congrFun (congrArg DFunLike.coe (congrArg (fun g => fderiv ℝ g x) hfn))
      (X x : E2)).trans (hn.trans (by linarith))
  have hecancel : Real.exp (-2 * ec x 1) * Real.exp (ec x 1) * Real.exp (ec x 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show -2 * ec x 1 + ec x 1 + ec x 1 = 0 by ring, Real.exp_zero]
  have he2 : Real.exp (2 * ec x 1) * Real.exp (-2 * ec x 1) = 1 := by
    rw [← Real.exp_add, show 2 * ec x 1 + -2 * ec x 1 = 0 by ring, Real.exp_zero]
  constructor
  · rw [show ec (covDerivEnd 2 E2 hypNabla hypH X Y x) 0 =
        ec (hypNabla X (fun y => hypH y (Y y)) x) 0 - ec (hypH x (hypNabla X Y x)) 0 from rfl,
      hypH_zero x (hypNabla X Y x)]
    dsimp only [hypNabla, mkE2_zero]
    rw [hd0, hypH_zero x (Y x), hypH_one x (Y x)]; ring
  · rw [show ec (covDerivEnd 2 E2 hypNabla hypH X Y x) 1 =
        ec (hypNabla X (fun y => hypH y (Y y)) x) 1 - ec (hypH x (hypNabla X Y x)) 1 from rfl,
      hypH_one x (hypNabla X Y x)]
    dsimp only [hypNabla, mkE2_one]
    rw [hd1, hypH_zero x (Y x)]
    linear_combination (-2 * ec (X x) 0 * ec (Y x) 0) * he2 +
      (2 * ec (X x) 0 * ec (Y x) 0) * hecancel

private lemma isDivFree_hypH : IsDivergenceFreeEnd 2 E2 hypMetric hypNabla hypH := by
  intro x E hE horth
  obtain ⟨hc0, hc1, hcol⟩ := orthonormal_coords x (fun i => E i x) horth
  obtain ⟨h0a, h0b⟩ := covDeriv_hypH_coords (E 0) (E 0) (hE 0) x
  obtain ⟨h1a, h1b⟩ := covDeriv_hypH_coords (E 1) (E 1) (hE 1) x
  rw [Fin.sum_univ_two]
  apply e2_ext
  · have hsum : Real.exp (ec x 1) *
        (ec (covDerivEnd 2 E2 hypNabla hypH (E 0) (E 0) x : E2) 0 +
          ec (covDerivEnd 2 E2 hypNabla hypH (E 1) (E 1) x : E2) 0) = 0 := by
      rw [mul_add, h0a, h1a]
      linear_combination (-4 * Real.exp (-2 * ec x 1)) * hcol
    exact (mul_eq_zero.1 hsum).resolve_left (ne_of_gt (Real.exp_pos (ec x 1)))
  · change ec (covDerivEnd 2 E2 hypNabla hypH (E 0) (E 0) x : E2) 1 +
      ec (covDerivEnd 2 E2 hypNabla hypH (E 1) (E 1) x : E2) 1 = 0
    rw [h0b, h1b]
    linear_combination (2 * Real.exp (-2 * ec x 1)) * hc1 - (2 * Real.exp (-2 * ec x 1)) * hc0

private lemma hasZeroSpinorContraction_hypH :
    HasZeroSpinorContraction 2 E2 hypMetric hypNabla hypSpin hypSigma hypH := by
  intro x E Y hE hY horth
  obtain ⟨hc0, hc1, hcol⟩ := orthonormal_coords x (fun i => E i x) horth
  obtain ⟨h0a, h0b⟩ := covDeriv_hypH_coords (E 0) Y hY x
  obtain ⟨h1a, h1b⟩ := covDeriv_hypH_coords (E 1) Y hY x
  have hks := isKillingSpinor_hypSigma.2.2.2
  rw [Fin.sum_univ_two, hks (E 0) (hE 0) x, hks (E 1) (hE 1) x,
    map_smul, map_smul, ← smul_add]
  change hypC • (hypCliff x (covDerivEnd 2 E2 hypNabla hypH (E 0) Y x)
      (hypCliff x (E 0 x) (hypSigma x)) +
    hypCliff x (covDerivEnd 2 E2 hypNabla hypH (E 1) Y x)
      (hypCliff x (E 1 x) (hypSigma x))) = 0
  rw [hypCliff_comp, hypCliff_comp]
  dsimp only
  rw [h0a, h0b, h1a, h1b]
  set p0 : ℝ := Real.exp (ec x 1) * ec (E 0 x) 0
  set p1 : ℝ := ec (E 0 x) 1
  set q0 : ℝ := Real.exp (ec x 1) * ec (E 1 x) 0
  set q1 : ℝ := ec (E 1 x) 1
  set b0 : ℝ := Real.exp (ec x 1) * ec (Y x) 0
  set b1 : ℝ := ec (Y x) 1
  set r : ℝ := Real.exp (-2 * ec x 1)
  have hcoef1 :
      -(((-2 * r * (p1 * b0 + p0 * b1) : ℝ) : ℂ) * (p0 : ℂ) +
        ((2 * r * (p1 * b1 - p0 * b0) : ℝ) : ℂ) * (p1 : ℂ)) +
      -(((-2 * r * (q1 * b0 + q0 * b1) : ℝ) : ℂ) * (q0 : ℂ) +
        ((2 * r * (q1 * b1 - q0 * b0) : ℝ) : ℂ) * (q1 : ℂ)) = 0 := by
    have hre :
        -((-2 * r * (p1 * b0 + p0 * b1)) * p0 + (2 * r * (p1 * b1 - p0 * b0)) * p1) +
        -((-2 * r * (q1 * b0 + q0 * b1)) * q0 + (2 * r * (q1 * b1 - q0 * b0)) * q1) = 0 := by
      linear_combination (2 * r * b1) * hc0 - (2 * r * b1) * hc1 + (4 * r * b0) * hcol
    exact_mod_cast hre
  have hcoef2 :
      (((-2 * r * (p1 * b0 + p0 * b1) : ℝ) : ℂ) * (p1 : ℂ) -
        ((2 * r * (p1 * b1 - p0 * b0) : ℝ) : ℂ) * (p0 : ℂ)) +
      (((-2 * r * (q1 * b0 + q0 * b1) : ℝ) : ℂ) * (q1 : ℂ) -
        ((2 * r * (q1 * b1 - q0 * b0) : ℝ) : ℂ) * (q0 : ℂ)) = 0 := by
    have hre :
        ((-2 * r * (p1 * b0 + p0 * b1)) * p1 - (2 * r * (p1 * b1 - p0 * b0)) * p0) +
        ((-2 * r * (q1 * b0 + q0 * b1)) * q1 - (2 * r * (q1 * b1 - q0 * b0)) * q0) = 0 := by
      linear_combination (2 * r * b0) * hc0 - (2 * r * b0) * hc1 - (4 * r * b1) * hcol
    exact_mod_cast hre
  rw [add_add_add_comm, ← add_smul, ← add_smul, hcoef1, hcoef2,
    zero_smul, zero_smul, add_zero, smul_zero]

private lemma not_isParallel_hypH : ¬ IsParallelEnd 2 E2 hypNabla hypH := by
  intro hpar
  let e1 : VectorField 2 E2 := fun _ => mkE2 0 1
  have he1 : IsSmoothVectorField 2 E2 e1 :=
    (smoothVF_iff e1).2 (contDiff_mkE2 contDiff_const contDiff_const)
  have h0 : ec (covDerivEnd 2 E2 hypNabla hypH e1 e1 0) 1 = 0 :=
    congrArg (fun v : E2 => ec v 1) (hpar e1 e1 he1 he1 0)
  rw [(covDeriv_hypH_coords e1 e1 he1 0).2] at h0
  dsimp only [e1, mkE2_zero, mkE2_one, ec_zero] at h0; norm_num at h0

end MO81900Proof

theorem OMA.solution : type_of% @OMA.S_mo_81900.main := by
  refine ⟨2, by norm_num, MO81900Proof.E2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    MO81900Proof.hypMetric, MO81900Proof.hypNabla,
    MO81900Proof.isRiemannian_hypMetric, MO81900Proof.isLeviCivita_hypNabla,
    MO81900Proof.SpinFiber, inferInstance, inferInstance,
    MO81900Proof.hypSpin, MO81900Proof.hypSigma, MO81900Proof.hypC,
    MO81900Proof.isKillingSpinor_hypSigma, MO81900Proof.hypH,
    MO81900Proof.isSmooth_hypH, MO81900Proof.isSymmetric_hypH,
    MO81900Proof.isTraceFree_hypH, MO81900Proof.isDivFree_hypH,
    MO81900Proof.hasZeroSpinorContraction_hypH, MO81900Proof.not_isParallel_hypH⟩
