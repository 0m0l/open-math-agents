import OMAStatements.S_mo_401387
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace MO401387

open Filter MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology Interval
open OMA.S_mo_401387

section Basic

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma covDeriv_contDiff {A : ConnForm X F} {s : X → F} (v : X)
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (covDeriv A v s) := by
  unfold covDeriv
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ s x v) :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x => A x v (s x)) :=
    (hA.clm_apply contDiff_const).clm_apply hs
  exact h1.add h2

private lemma iterCovDeriv_contDiff {A : ConnForm X F} {s : X → F} (v : X) (k : ℕ)
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (iterCovDeriv A v k s) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact covDeriv_contDiff v hA ih

private lemma covDeriv_add_left (A : ConnForm X F) (u v : X) (s : X → F) (x : X) :
    covDeriv A (u + v) s x = covDeriv A u s x + covDeriv A v s x := by
  simp only [covDeriv, map_add, _root_.add_apply]
  abel

private lemma covDeriv_smul_left (A : ConnForm X F) (c : ℝ) (v : X) (s : X → F) (x : X) :
    covDeriv A (c • v) s x = c • covDeriv A v s x := by
  simp only [covDeriv, map_smul, _root_.smul_apply, smul_add]

private lemma covDeriv_add_right (A : ConnForm X F) (v : X) {s₁ s₂ : X → F} {x : X}
    (hs₁ : DifferentiableAt ℝ s₁ x) (hs₂ : DifferentiableAt ℝ s₂ x) :
    covDeriv A v (fun y => s₁ y + s₂ y) x = covDeriv A v s₁ x + covDeriv A v s₂ x := by
  simp only [covDeriv, fderiv_fun_add hs₁ hs₂, _root_.add_apply, map_add]
  abel

private lemma covDeriv_smul_const_right (A : ConnForm X F) (v : X) (c : ℝ) {s : X → F} {x : X}
    (hs : DifferentiableAt ℝ s x) :
    covDeriv A v (fun y => c • s y) x = c • covDeriv A v s x := by
  have hfd : fderiv ℝ (fun y => c • s y) x v = c • fderiv ℝ s x v := by
    have h := (hs.hasFDerivAt.const_smul c).fderiv
    change (fderiv ℝ (c • s) x) v = _
    simpa using congrArg (fun L => L v) h
  simp only [covDeriv, hfd, map_smul, smul_add]

private lemma covDeriv_smul_fun_right (A : ConnForm X F) (v : X) {f : X → ℝ} {s : X → F} {x : X}
    (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s x) :
    covDeriv A v (fun y => f y • s y) x =
      (fderiv ℝ f x v) • s x + f x • covDeriv A v s x := by
  have hfd : fderiv ℝ (fun y => f y • s y) x v = (fderiv ℝ f x v) • s x + f x • fderiv ℝ s x v := by
    have h := (hf.hasFDerivAt.smul hs.hasFDerivAt).fderiv
    change (fderiv ℝ (f • s) x) v = _
    simpa [ContinuousLinearMap.smulRight_apply, add_comm] using congrArg (fun L => L v) h
  simp only [covDeriv, hfd, map_smul, smul_add]
  abel

private lemma iterCovDeriv_smul {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    (c : ℝ) (v : X) (k : ℕ) {s : X → F} (hs : ContDiff ℝ ∞ s) :
    ∀ x, iterCovDeriv A (c • v) k s x = c ^ k • iterCovDeriv A v k s x := by
  induction k with
  | zero => intro x; simp [iterCovDeriv]
  | succ k ih =>
    intro x
    have hfun : iterCovDeriv A (c • v) k s = fun y => c ^ k • iterCovDeriv A v k s y :=
      funext ih
    have hk : ContDiff ℝ ∞ (iterCovDeriv A v k s) := iterCovDeriv_contDiff v k hA hs
    simp only [iterCovDeriv, hfun]
    rw [covDeriv_smul_left, covDeriv_smul_const_right A v (c ^ k) (hk.differentiable (by simp) x),
      smul_smul, pow_succ']

private lemma iterCovDeriv_two_add {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    (u v : X) {s : X → F} (hs : ContDiff ℝ ∞ s) (x : X) :
    iterCovDeriv A (u + v) 2 s x =
      iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
        covDeriv A v (covDeriv A u s) x + iterCovDeriv A v 2 s x := by
  have h1 : iterCovDeriv A (u + v) 1 s = fun y => covDeriv A u s y + covDeriv A v s y := by
    ext y; exact covDeriv_add_left A u v s y
  have hu : DifferentiableAt ℝ (covDeriv A u s) x :=
    (covDeriv_contDiff u hA hs).differentiable (by simp) x
  have hv : DifferentiableAt ℝ (covDeriv A v s) x :=
    (covDeriv_contDiff v hA hs).differentiable (by simp) x
  change covDeriv A (u + v) (iterCovDeriv A (u + v) 1 s) x = _
  rw [h1, covDeriv_add_left, covDeriv_add_right A u hu hv, covDeriv_add_right A v hu hv]
  simp only [iterCovDeriv]
  abel

private lemma extCovDeriv_asZeroForm_apply (A : ConnForm X F) {s : X → F} {x : X}
    (_hs : DifferentiableAt ℝ s x) (v : Fin 1 → X) :
    extCovDeriv A (asZeroForm s) x v = covDeriv A (v 0) s x := by
  simp only [extCovDeriv, ContinuousAlternatingMap.add_apply, covDeriv]
  congr 1
  · have h1 : extDeriv (asZeroForm s) x =
        ContinuousAlternatingMap.ofSubsingleton ℝ X F (0 : Fin 1) (fderiv ℝ s x) :=
      extDeriv_constOfIsEmpty s x
    rw [h1]
    rfl
  · simp only [wedgeEnd, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp [asZeroForm, ContinuousAlternatingMap.constOfIsEmpty_apply]

end Basic

section GradedLeibniz

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma differentiableAt_tensorSection {p : ℕ} {α : X → X [⋀^Fin p]→L[ℝ] ℝ} {s : X → F} {x : X}
    (hα : DifferentiableAt ℝ α x) (hs : DifferentiableAt ℝ s x) :
    DifferentiableAt ℝ (tensorSection α s) x := by
  have hbilin : IsBoundedBilinearMap ℝ (fun q : (X [⋀^Fin p]→L[ℝ] ℝ) × F => q.1.smulRight q.2) :=
    { add_left := fun α₁ α₂ z => by
        ext v
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
          add_smul]
      smul_left := fun c α z => by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply,
          smul_eq_mul, mul_smul]
      add_right := fun α z₁ z₂ => by
        ext v
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
          smul_add]
      smul_right := fun c α z => by
        ext v
        simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply]
        rw [smul_comm]
      bound := ⟨1, zero_lt_one, fun α z => by
        rw [one_mul]
        refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [ContinuousAlternatingMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        have hαv := α.le_opNorm v
        rw [Real.norm_eq_abs] at hαv
        calc |α v| * ‖z‖ ≤ (‖α‖ * ∏ i, ‖v i‖) * ‖z‖ := mul_le_mul_of_nonneg_right hαv (norm_nonneg _)
          _ = ‖α‖ * ‖z‖ * ∏ i, ‖v i‖ := by ring⟩ }
  exact ((hbilin.hasFDerivAt (α x, s x)).comp x (hα.hasFDerivAt.prodMk hs.hasFDerivAt)).differentiableAt

private lemma extCovDeriv_tensorSection (A : ConnForm X F) {p : ℕ}
    {α : X → X [⋀^Fin p]→L[ℝ] ℝ} {s : X → F} {x : X}
    (hα : DifferentiableAt ℝ α x) (hs : DifferentiableAt ℝ s x) :
    extCovDeriv A (tensorSection α s) x =
      tensorSection (extDeriv α) s x +
        ((-1 : ℝ) ^ p) • wedgeScalarOneForm α (extCovDeriv A (asZeroForm s)) x := by
  have hts : DifferentiableAt ℝ (tensorSection α s) x := differentiableAt_tensorSection hα hs
  ext v
  simp only [extCovDeriv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    tensorSection, ContinuousAlternatingMap.smulRight_apply]
  rw [extDeriv_apply hts, extDeriv_apply hα]
  have hwe : wedgeEnd A (tensorSection α s) x v =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • A x (v i) ((α x (i.removeNth v)) • s x) := by
    simp [wedgeEnd, ContinuousAlternatingMap.alternatizeUncurryFin_apply, tensorSection]
  have hws : wedgeScalarOneForm α (extCovDeriv A (asZeroForm s)) x v =
      ((-1 : ℝ) ^ p) • ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        (α x (i.removeNth v)) • extCovDeriv A (asZeroForm s) x (fun _ => v i) := by
    simp [wedgeScalarOneForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [hwe, hws, smul_smul, ← mul_pow]
  have hneg : ((-1 : ℝ) * (-1 : ℝ)) ^ p = 1 := by norm_num
  rw [hneg, one_smul]
  have hterm : ∀ i : Fin (p + 1),
      fderiv ℝ (fun y => (tensorSection α s y) (i.removeNth v)) x (v i) =
        (fderiv ℝ (fun y => α y (i.removeNth v)) x (v i)) • s x +
          (α x (i.removeNth v)) • fderiv ℝ s x (v i) := by
    intro i
    let ev : (X [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => X) ℝ (i.removeNth v)).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
    have hαw : DifferentiableAt ℝ (fun y => α y (i.removeNth v)) x :=
      (ev.hasFDerivAt.comp x hα.hasFDerivAt).differentiableAt
    have h := (hαw.hasFDerivAt.smul hs.hasFDerivAt).fderiv
    change (fderiv ℝ ((fun y => α y (i.removeNth v)) • s) x) (v i) = _
    simpa [ContinuousLinearMap.smulRight_apply, add_comm] using congrArg (fun L => L (v i)) h
  simp_rw [hterm, map_smul, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
  rw [add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_assoc]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : extCovDeriv A (asZeroForm s) x (fun _ => v i) =
        fderiv ℝ s x (v i) + A x (v i) (s x) :=
      extCovDeriv_asZeroForm_apply A hs (fun _ => v i)
    rw [h1, smul_add, smul_add]

end GradedLeibniz

section Curvature

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma extCovDeriv_asZeroForm_contDiff {A : ConnForm X F} {s : X → F}
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (extCovDeriv A (asZeroForm s)) := by
  have heq : extCovDeriv A (asZeroForm s) =
      fun x => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := F) (0 : Fin 1)
        (fderiv ℝ s x + (A x).flip (s x)) := by
    ext x v
    rw [extCovDeriv_asZeroForm_apply A (hs.differentiable (by simp) x) v]
    rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ s) := hs.fderiv_right (by simp)
  have hbilin : IsBoundedBilinearMap ℝ (fun q : (X →L[ℝ] F →L[ℝ] F) × F => q.1.flip q.2) :=
    { add_left := fun L₁ L₂ z => by ext v; rfl
      smul_left := fun c L z => by ext v; rfl
      add_right := fun L z₁ z₂ => by ext v; simp
      smul_right := fun c L z => by ext v; simp
      bound := ⟨1, zero_lt_one, fun L z => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        change ‖L v z‖ ≤ ‖L‖ * ‖z‖ * ‖v‖
        calc ‖L v z‖ ≤ ‖L v‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖L‖ * ‖v‖) * ‖z‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖L‖ * ‖z‖ * ‖v‖ := by ring⟩ }
  have hbc : ContDiff ℝ ∞ (fun q : (X →L[ℝ] F →L[ℝ] F) × F => q.1.flip q.2) := hbilin.contDiff
  have h2 : ContDiff ℝ ∞ (fun x => (A x).flip (s x)) := hbc.comp (hA.prodMk hs)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := F)
    (0 : Fin 1)).contDiff.comp (h1.add h2)

private lemma extCovDeriv_extCovDeriv_asZeroForm_apply {A : ConnForm X F} {s : X → F}
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) (x u v : X) :
    extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v] =
      covDeriv A u (covDeriv A v s) x - covDeriv A v (covDeriv A u s) x := by
  have hη : DifferentiableAt ℝ (extCovDeriv A (asZeroForm s)) x :=
    (extCovDeriv_asZeroForm_contDiff hA hs).differentiable (by simp) x
  have hfun : ∀ w : X, (fun y => extCovDeriv A (asZeroForm s) y ![w]) = covDeriv A w s := by
    intro w; ext y
    exact extCovDeriv_asZeroForm_apply A (hs.differentiable (by simp) y) ![w]
  have hr0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    ext i; fin_cases i; simp [Fin.removeNth]
  have hr1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    ext i; fin_cases i; simp [Fin.removeNth]
  simp only [extCovDeriv, ContinuousAlternatingMap.add_apply]
  rw [extDeriv_apply hη]
  have hwe : wedgeEnd A (extCovDeriv A (asZeroForm s)) x ![u, v] =
      A x u (extCovDeriv A (asZeroForm s) x ![v]) -
        A x v (extCovDeriv A (asZeroForm s) x ![u]) := by
    simp [wedgeEnd, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
      hr0, hr1, sub_eq_add_neg]
  rw [hwe, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1]
  rw [hfun v, hfun u,
    extCovDeriv_asZeroForm_apply A (hs.differentiable (by simp) x) ![v],
    extCovDeriv_asZeroForm_apply A (hs.differentiable (by simp) x) ![u] ]
  simp only [Matrix.cons_val_zero, covDeriv]
  abel

private lemma covDeriv_split {A : ConnForm X F} {s : X → F}
    (hA : ContDiff ℝ ∞ A) (hs : ContDiff ℝ ∞ s) (x u v : X) :
    covDeriv A u (covDeriv A v s) x =
      (2 : ℝ)⁻¹ •
          (iterCovDeriv A (u + v) 2 s x - iterCovDeriv A u 2 s x - iterCovDeriv A v 2 s x) +
        (2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v] := by
  rw [iterCovDeriv_two_add hA u v hs x, extCovDeriv_extCovDeriv_asZeroForm_apply hA hs x u v]
  have h1 :
      iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
          covDeriv A v (covDeriv A u s) x + iterCovDeriv A v 2 s x -
        iterCovDeriv A u 2 s x - iterCovDeriv A v 2 s x =
      covDeriv A u (covDeriv A v s) x + covDeriv A v (covDeriv A u s) x := by abel
  rw [h1, ← smul_add]
  have h2 :
      covDeriv A u (covDeriv A v s) x + covDeriv A v (covDeriv A u s) x +
        (covDeriv A u (covDeriv A v s) x - covDeriv A v (covDeriv A u s) x) =
      (2 : ℝ) • covDeriv A u (covDeriv A v s) x := by
    rw [two_smul]; abel
  rw [h2, smul_smul]
  norm_num

private lemma extCovDeriv_extCovDeriv_smul {A : ConnForm X F} {f : X → ℝ} {s : X → F}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s) (x : X) :
    extCovDeriv A (extCovDeriv A (asZeroForm (fun y => f y • s y))) x =
      f x • extCovDeriv A (extCovDeriv A (asZeroForm s)) x := by
  have hfs : ContDiff ℝ ∞ (fun y => f y • s y) := hf.smul hs
  ext m
  have hm : m = ![m 0, m 1] := by
    ext i; fin_cases i <;> rfl
  rw [hm]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [extCovDeriv_extCovDeriv_asZeroForm_apply hA hfs x (m 0) (m 1),
    extCovDeriv_extCovDeriv_asZeroForm_apply hA hs x (m 0) (m 1)]
  have hstep : ∀ u v : X,
      covDeriv A u (covDeriv A v (fun y => f y • s y)) x =
        (fderiv ℝ (fderiv ℝ f) x u v) • s x +
          (fderiv ℝ f x v) • covDeriv A u s x +
          (fderiv ℝ f x u) • covDeriv A v s x +
          f x • covDeriv A u (covDeriv A v s) x := by
    intro u v
    have hinner : covDeriv A v (fun y => f y • s y) =
        fun y => (fderiv ℝ f y v) • s y + f y • covDeriv A v s y := by
      ext y
      exact covDeriv_smul_fun_right A v (hf.differentiable (by simp) y)
        (hs.differentiable (by simp) y)
    rw [hinner]
    have hfv_cd : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hvs_cd : ContDiff ℝ ∞ (covDeriv A v s) := covDeriv_contDiff v hA hs
    have hd1 : DifferentiableAt ℝ (fun y => (fderiv ℝ f y v) • s y) x :=
      (hfv_cd.smul hs).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y => f y • covDeriv A v s y) x :=
      (hf.smul hvs_cd).differentiable (by simp) x
    rw [covDeriv_add_right A u hd1 hd2,
      covDeriv_smul_fun_right A u (hfv_cd.differentiable (by simp) x)
        (hs.differentiable (by simp) x),
      covDeriv_smul_fun_right A u (hf.differentiable (by simp) x)
        (hvs_cd.differentiable (by simp) x)]
    have h2nd : fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
      have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      have hd : DifferentiableAt ℝ (fderiv ℝ f) x := hfd_cd.differentiable (by simp) x
      have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using congrArg (fun L => L u) h
    rw [h2nd]
    abel
  rw [hstep (m 0) (m 1), hstep (m 1) (m 0)]
  have hsym : fderiv ℝ (fderiv ℝ f) x (m 0) (m 1) = fderiv ℝ (fderiv ℝ f) x (m 1) (m 0) :=
    (hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq (m 0) (m 1)
  rw [hsym, smul_sub]
  abel

end Curvature

section ParallelTransport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Right-multiplication Dyson series terms for `Q' t = Q t ∘ B t`, `Q 0 = id`. -/
private noncomputable def dysonTermR (B : ℝ → (F →L[ℝ] F)) : ℕ → ℝ → (F →L[ℝ] F)
  | 0, _ => ContinuousLinearMap.id ℝ F
  | k + 1, t => ∫ τ in (0 : ℝ)..t, (dysonTermR B k τ).comp (B τ)

/-- Left-multiplication Dyson series terms for `U' t = -(B t) ∘ U t`, `U 0 = id`. -/
private noncomputable def dysonTermL (B : ℝ → (F →L[ℝ] F)) : ℕ → ℝ → (F →L[ℝ] F)
  | 0, _ => ContinuousLinearMap.id ℝ F
  | k + 1, t => ∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonTermL B k τ))

omit [CompleteSpace F] in
private lemma dysonTermR_continuous {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (k : ℕ) :
    Continuous (dysonTermR B k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hc : Continuous (fun τ => (dysonTermR B k τ).comp (B τ)) :=
      (ContinuousLinearMap.compL ℝ F F F).continuous₂.comp (ih.prodMk hB)
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

omit [CompleteSpace F] in
private lemma dysonTermL_continuous {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (k : ℕ) :
    Continuous (dysonTermL B k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hc : Continuous (fun τ => -((B τ).comp (dysonTermL B k τ))) :=
      ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp (hB.prodMk ih)).neg
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

private lemma integral_abs_pow_eq (k : ℕ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..|t|, τ ^ k = |t| ^ (k + 1) / (k + 1 : ℝ) := by
  rw [integral_pow]
  simp

omit [CompleteSpace F] in
private lemma dysonTermR_norm_le {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B)
    {R M : ℝ} (hM : 0 ≤ M) (hBM : ∀ τ ∈ Set.Icc (-R) R, ‖B τ‖ ≤ M) (k : ℕ) :
    ∀ t ∈ Set.Icc (-R) R, ‖dysonTermR B k t‖ ≤ (M * |t|) ^ k / (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    intro t _
    simp only [dysonTermR, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    intro t ht
    have hstep : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        ‖(dysonTermR B k τ).comp (B τ)‖ ≤ M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
      intro τ hτ
      have hτR : τ ∈ Set.Icc (-R) R := by
        rw [Set.mem_Icc] at ht ⊢
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t, Set.mem_Icc] at hτ
          exact ⟨by linarith, by linarith⟩
        · rw [Set.uIcc_of_ge ht0, Set.mem_Icc] at hτ
          exact ⟨by linarith, by linarith⟩
      calc ‖(dysonTermR B k τ).comp (B τ)‖
          ≤ ‖dysonTermR B k τ‖ * ‖B τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((M * |τ|) ^ k / (Nat.factorial k : ℝ)) * M :=
            mul_le_mul (ih τ hτR) (hBM τ hτR) (norm_nonneg _) (by positivity)
        _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
            rw [mul_pow, pow_succ]; ring
    change ‖∫ τ in (0 : ℝ)..t, (dysonTermR B k τ).comp (B τ)‖ ≤ _
    have hint_norm : ∀ a b : ℝ, IntervalIntegrable (fun τ => M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k) volume a b :=
      fun a b => (continuous_const.mul (continuous_abs.pow k)).intervalIntegrable a b
    have hbd : ‖∫ τ in (0 : ℝ)..t, (dysonTermR B k τ).comp (B τ)‖ ≤
        M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
      rcases le_total 0 t with h0t | ht0
      · calc ‖∫ τ in (0 : ℝ)..t, (dysonTermR B k τ).comp (B τ)‖
            ≤ ∫ τ in (0 : ℝ)..t, ‖(dysonTermR B k τ).comp (B τ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm h0t
          _ ≤ ∫ τ in (0 : ℝ)..t, M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
              refine intervalIntegral.integral_mono_on h0t
                (((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
                  ((dysonTermR_continuous hB k).prodMk hB)).norm.intervalIntegrable 0 t)
                (hint_norm 0 t) fun τ hτ => hstep τ (by rwa [Set.uIcc_of_le h0t])
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ k := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              refine intervalIntegral.integral_congr fun τ hτ => ?_
              rw [Set.uIcc_of_le h0t] at hτ
              rw [abs_of_nonneg hτ.1]
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
              rw [abs_of_nonneg h0t, integral_pow]; simp
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ τ in t..(0 : ℝ), (dysonTermR B k τ).comp (B τ)‖
            ≤ ∫ τ in t..(0 : ℝ), ‖(dysonTermR B k τ).comp (B τ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht0
          _ ≤ ∫ τ in t..(0 : ℝ), M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
              refine intervalIntegral.integral_mono_on ht0
                (((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
                  ((dysonTermR_continuous hB k).prodMk hB)).norm.intervalIntegrable t 0)
                (hint_norm t 0) fun τ hτ => hstep τ (by rwa [Set.uIcc_of_ge ht0])
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ τ in t..(0 : ℝ), (-τ) ^ k := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              refine intervalIntegral.integral_congr fun τ hτ => ?_
              rw [Set.uIcc_of_le ht0] at hτ
              rw [abs_of_nonpos hτ.2]
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ u in (0 : ℝ)..(-t), u ^ k := by
              congr 1
              have hcomp := intervalIntegral.integral_comp_neg (a := t) (b := (0 : ℝ))
                (f := fun u => u ^ k)
              simpa using hcomp
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
              rw [abs_of_nonpos ht0, integral_pow]; simp
    calc ‖∫ τ in (0 : ℝ)..t, (dysonTermR B k τ).comp (B τ)‖
        ≤ M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := hbd
      _ = (M * |t|) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          rw [mul_pow, Nat.factorial_succ]
          push_cast
          field_simp

omit [CompleteSpace F] in
private lemma dysonTermL_norm_le {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B)
    {R M : ℝ} (hM : 0 ≤ M) (hBM : ∀ τ ∈ Set.Icc (-R) R, ‖B τ‖ ≤ M) (k : ℕ) :
    ∀ t ∈ Set.Icc (-R) R, ‖dysonTermL B k t‖ ≤ (M * |t|) ^ k / (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    intro t _
    simp only [dysonTermL, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    intro t ht
    have hstep : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        ‖-((B τ).comp (dysonTermL B k τ))‖ ≤ M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
      intro τ hτ
      have hτR : τ ∈ Set.Icc (-R) R := by
        rw [Set.mem_Icc] at ht ⊢
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t, Set.mem_Icc] at hτ
          exact ⟨by linarith, by linarith⟩
        · rw [Set.uIcc_of_ge ht0, Set.mem_Icc] at hτ
          exact ⟨by linarith, by linarith⟩
      rw [norm_neg]
      calc ‖(B τ).comp (dysonTermL B k τ)‖
          ≤ ‖B τ‖ * ‖dysonTermL B k τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ((M * |τ|) ^ k / (Nat.factorial k : ℝ)) :=
            mul_le_mul (hBM τ hτR) (ih τ hτR) (norm_nonneg _) hM
        _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
            rw [mul_pow, pow_succ]; ring
    change ‖∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonTermL B k τ))‖ ≤ _
    have hint_norm : ∀ a b : ℝ, IntervalIntegrable (fun τ => M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k) volume a b :=
      fun a b => (continuous_const.mul (continuous_abs.pow k)).intervalIntegrable a b
    have hbd : ‖∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonTermL B k τ))‖ ≤
        M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
      rcases le_total 0 t with h0t | ht0
      · calc ‖∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonTermL B k τ))‖
            ≤ ∫ τ in (0 : ℝ)..t, ‖-((B τ).comp (dysonTermL B k τ))‖ :=
              intervalIntegral.norm_integral_le_integral_norm h0t
          _ ≤ ∫ τ in (0 : ℝ)..t, M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
              refine intervalIntegral.integral_mono_on h0t
                (((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
                  (hB.prodMk (dysonTermL_continuous hB k))).neg.norm.intervalIntegrable 0 t)
                (hint_norm 0 t) fun τ hτ => hstep τ (by rwa [Set.uIcc_of_le h0t])
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ k := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              refine intervalIntegral.integral_congr fun τ hτ => ?_
              rw [Set.uIcc_of_le h0t] at hτ
              rw [abs_of_nonneg hτ.1]
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
              rw [abs_of_nonneg h0t, integral_pow]; simp
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ τ in t..(0 : ℝ), -((B τ).comp (dysonTermL B k τ))‖
            ≤ ∫ τ in t..(0 : ℝ), ‖-((B τ).comp (dysonTermL B k τ))‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht0
          _ ≤ ∫ τ in t..(0 : ℝ), M ^ (k + 1) / (Nat.factorial k : ℝ) * |τ| ^ k := by
              refine intervalIntegral.integral_mono_on ht0
                (((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
                  (hB.prodMk (dysonTermL_continuous hB k))).neg.norm.intervalIntegrable t 0)
                (hint_norm t 0) fun τ hτ => hstep τ (by rwa [Set.uIcc_of_ge ht0])
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ τ in t..(0 : ℝ), (-τ) ^ k := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              refine intervalIntegral.integral_congr fun τ hτ => ?_
              rw [Set.uIcc_of_le ht0] at hτ
              rw [abs_of_nonpos hτ.2]
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * ∫ u in (0 : ℝ)..(-t), u ^ k := by
              congr 1
              have hcomp := intervalIntegral.integral_comp_neg (a := t) (b := (0 : ℝ))
                (f := fun u => u ^ k)
              simpa using hcomp
          _ = M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := by
              rw [abs_of_nonpos ht0, integral_pow]; simp
    calc ‖∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonTermL B k τ))‖
        ≤ M ^ (k + 1) / (Nat.factorial k : ℝ) * (|t| ^ (k + 1) / (k + 1 : ℝ)) := hbd
      _ = (M * |t|) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
          rw [mul_pow, Nat.factorial_succ]
          push_cast
          field_simp

omit [CompleteSpace F] in
private lemma continuous_bound_on_Icc {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.Icc (-R) R, ‖B τ‖ ≤ M := by
  by_cases hR : -R ≤ R
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hB.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun τ hτ => le_trans (hM τ hτ) (le_max_left _ _)⟩
  · exact ⟨0, le_refl 0, fun τ hτ => absurd (le_trans hτ.1 hτ.2) hR⟩

private noncomputable def dysonSumR (B : ℝ → (F →L[ℝ] F)) (t : ℝ) : F →L[ℝ] F :=
  ∑' k : ℕ, dysonTermR B k t

private noncomputable def dysonSumL (B : ℝ → (F →L[ℝ] F)) (t : ℝ) : F →L[ℝ] F :=
  ∑' k : ℕ, dysonTermL B k t

omit [CompleteSpace F] in
private lemma dysonSumR_norm_summable {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    Summable (fun k => ‖dysonTermR B k t‖) := by
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB (|t| + 1)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => dysonTermR_norm_le hB hM hBM k t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
    (Real.summable_pow_div_factorial (M * |t|))

omit [CompleteSpace F] in
private lemma dysonSumL_norm_summable {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    Summable (fun k => ‖dysonTermL B k t‖) := by
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB (|t| + 1)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => dysonTermL_norm_le hB hM hBM k t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
    (Real.summable_pow_div_factorial (M * |t|))

private lemma dysonSumR_summable {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    Summable (fun k => dysonTermR B k t) :=
  (dysonSumR_norm_summable hB t).of_norm

private lemma dysonSumL_summable {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    Summable (fun k => dysonTermL B k t) :=
  (dysonSumL_norm_summable hB t).of_norm

omit [CompleteSpace F] in
private lemma dysonSumR_norm_le {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B)
    {R M : ℝ} (hM : 0 ≤ M) (hBM : ∀ τ ∈ Set.Icc (-R) R, ‖B τ‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    ‖dysonSumR B t‖ ≤ Real.exp (M * |t|) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc ‖∑' k : ℕ, dysonTermR B k t‖
      ≤ ∑' k : ℕ, ‖dysonTermR B k t‖ :=
        norm_tsum_le_tsum_norm (dysonSumR_norm_summable hB t)
    _ ≤ ∑' k : ℕ, (M * |t|) ^ k / (Nat.factorial k : ℝ) :=
        Summable.tsum_le_tsum (fun k => dysonTermR_norm_le hB hM hBM k t ht)
          (dysonSumR_norm_summable hB t) (Real.summable_pow_div_factorial (M * |t|))

private lemma dysonSumR_continuous {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) :
    Continuous (dysonSumR B) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
  have hcontOn : ContinuousOn (dysonSumR B) (Set.Icc (-R) R) := by
    refine continuousOn_tsum (u := fun k => (M * R) ^ k / (Nat.factorial k : ℝ))
      (fun k => (dysonTermR_continuous hB k).continuousOn)
      (Real.summable_pow_div_factorial (M * R)) fun k t ht => ?_
    have htabs : |t| ≤ R := abs_le.mpr ht
    calc ‖dysonTermR B k t‖
        ≤ (M * |t|) ^ k / (Nat.factorial k : ℝ) := dysonTermR_norm_le hB hM hBM k t ht
      _ ≤ (M * R) ^ k / (Nat.factorial k : ℝ) := by
          gcongr
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))

private lemma dysonSumL_continuous {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) :
    Continuous (dysonSumL B) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
  have hcontOn : ContinuousOn (dysonSumL B) (Set.Icc (-R) R) := by
    refine continuousOn_tsum (u := fun k => (M * R) ^ k / (Nat.factorial k : ℝ))
      (fun k => (dysonTermL_continuous hB k).continuousOn)
      (Real.summable_pow_div_factorial (M * R)) fun k t ht => ?_
    have htabs : |t| ≤ R := abs_le.mpr ht
    calc ‖dysonTermL B k t‖
        ≤ (M * |t|) ^ k / (Nat.factorial k : ℝ) := dysonTermL_norm_le hB hM hBM k t ht
      _ ≤ (M * R) ^ k / (Nat.factorial k : ℝ) := by
          gcongr
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))

omit [CompleteSpace F] in
private lemma dysonSumR_zero (B : ℝ → (F →L[ℝ] F)) :
    dysonSumR B 0 = ContinuousLinearMap.id ℝ F := by
  unfold dysonSumR
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [dysonTermR]

omit [CompleteSpace F] in
private lemma dysonSumL_zero (B : ℝ → (F →L[ℝ] F)) :
    dysonSumL B 0 = ContinuousLinearMap.id ℝ F := by
  unfold dysonSumL
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [dysonTermL]

private lemma dysonSumR_integral_eq {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    dysonSumR B t = ContinuousLinearMap.id ℝ F + ∫ τ in (0 : ℝ)..t, (dysonSumR B τ).comp (B τ) := by
  let R : ℝ := |t| + 1
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
  have hS_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), dysonTermR B k t) =
        ContinuousLinearMap.id ℝ F +
          ∫ τ in (0 : ℝ)..t, (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ) := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [dysonTermR, add_comm]
    congr 1
    have hsum_comp : ∀ τ, (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ) =
        ∑ k ∈ Finset.range N, (dysonTermR B k τ).comp (B τ) := by
      intro τ; ext z; simp
    simp_rw [hsum_comp]
    rw [intervalIntegral.integral_finsetSum]
    intro k _
    exact ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
      ((dysonTermR_continuous hB k).prodMk hB)).intervalIntegrable 0 t
  have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), dysonTermR B k t)
      atTop (𝓝 (dysonSumR B t)) :=
    ((dysonSumR_summable hB t).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hlimR : Tendsto
      (fun N : ℕ => ContinuousLinearMap.id ℝ F +
        ∫ τ in (0 : ℝ)..t, (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ))
      atTop (𝓝 (ContinuousLinearMap.id ℝ F + ∫ τ in (0 : ℝ)..t, (dysonSumR B τ).comp (B τ))) := by
    apply Tendsto.const_add
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail : Tendsto
        (fun N : ℕ => ((∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ)) * M * |t - 0|)
        atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun N : ℕ => (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
            ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ))
          atTop (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ))).sub
            (Real.summable_pow_div_factorial (M * R)).hasSum.tendsto_sum_nat
      simpa using (h0.mul_const M).mul_const |t - 0|
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    have hint1 : IntervalIntegrable (fun τ => (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ))
        volume 0 t :=
      ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
        ((continuous_finsetSum _ fun k _ => dysonTermR_continuous hB k).prodMk hB)).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun τ => (dysonSumR B τ).comp (B τ)) volume 0 t :=
      ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
        ((dysonSumR_continuous hB).prodMk hB)).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
    have hτR : τ ∈ Set.Icc (-R) R := by
      have hτ' : τ ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hτ
      have hR_def : R = |t| + 1 := rfl
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hτ'
        exact ⟨by linarith [abs_nonneg t, hτ'.1, hR_def], by linarith [le_abs_self t, hτ'.2, hR_def]⟩
      · rw [Set.uIcc_of_ge ht0] at hτ'
        exact ⟨by linarith [neg_abs_le t, hτ'.1, hR_def], by linarith [abs_nonneg t, hτ'.2, hR_def]⟩
    have hsub : (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ) - (dysonSumR B τ).comp (B τ) =
        ((∑ k ∈ Finset.range N, dysonTermR B k τ) - dysonSumR B τ).comp (B τ) := by
      ext z; simp
    rw [hsub]
    have hdiff_le : ‖(∑ k ∈ Finset.range N, dysonTermR B k τ) - dysonSumR B τ‖ ≤
        (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ) := by
      rw [norm_sub_rev]
      have htsum_sub := (dysonSumR_summable hB τ).sum_add_tsum_nat_add N
      have htsum_real := (Real.summable_pow_div_factorial (M * R)).sum_add_tsum_nat_add N
      have heq1 : dysonSumR B τ - ∑ k ∈ Finset.range N, dysonTermR B k τ =
          ∑' k : ℕ, dysonTermR B (k + N) τ := (eq_sub_of_add_eq' htsum_sub).symm
      have heq2 : (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ) =
          ∑' k : ℕ, (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := (eq_sub_of_add_eq' htsum_real).symm
      rw [heq1, heq2]
      have hsm1 : Summable (fun k => ‖dysonTermR B (k + N) τ‖) :=
        (dysonSumR_norm_summable hB τ).comp_injective (add_left_injective N)
      have hsm2 : Summable (fun k => (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ)) :=
        (Real.summable_pow_div_factorial (M * R)).comp_injective (add_left_injective N)
      calc ‖∑' k : ℕ, dysonTermR B (k + N) τ‖
          ≤ ∑' k : ℕ, ‖dysonTermR B (k + N) τ‖ := norm_tsum_le_tsum_norm hsm1
        _ ≤ ∑' k : ℕ, (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsm1 hsm2
            have htabs : |τ| ≤ R := abs_le.mpr hτR
            calc ‖dysonTermR B (k + N) τ‖
                ≤ (M * |τ|) ^ (k + N) / (Nat.factorial (k + N) : ℝ) :=
                  dysonTermR_norm_le hB hM hBM (k + N) τ hτR
              _ ≤ (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := by gcongr
    calc ‖((∑ k ∈ Finset.range N, dysonTermR B k τ) - dysonSumR B τ).comp (B τ)‖
        ≤ ‖(∑ k ∈ Finset.range N, dysonTermR B k τ) - dysonSumR B τ‖ * ‖B τ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
            ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ)) * M :=
          mul_le_mul hdiff_le (hBM τ hτR) (norm_nonneg _) (by
            have htsum_real := (Real.summable_pow_div_factorial (M * R)).sum_add_tsum_nat_add N
            rw [← eq_sub_of_add_eq' htsum_real]
            exact tsum_nonneg fun k => by positivity)
  have hlimL' : Tendsto
      (fun N : ℕ => ContinuousLinearMap.id ℝ F +
        ∫ τ in (0 : ℝ)..t, (∑ k ∈ Finset.range N, dysonTermR B k τ).comp (B τ))
      atTop (𝓝 (dysonSumR B t)) := by
    simpa only [← hS_eq] using hlimL
  exact tendsto_nhds_unique hlimL' hlimR

private lemma dysonSumL_integral_eq {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    dysonSumL B t = ContinuousLinearMap.id ℝ F + ∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonSumL B τ)) := by
  let R : ℝ := |t| + 1
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
  have hS_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), dysonTermL B k t) =
        ContinuousLinearMap.id ℝ F +
          ∫ τ in (0 : ℝ)..t, -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)) := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [dysonTermL, add_comm]
    congr 1
    have hsum_comp : ∀ τ, -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)) =
        ∑ k ∈ Finset.range N, -((B τ).comp (dysonTermL B k τ)) := by
      intro τ; ext z; simp [Finset.sum_neg_distrib]
    simp_rw [hsum_comp]
    rw [intervalIntegral.integral_finsetSum]
    intro k _
    exact ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
      (hB.prodMk (dysonTermL_continuous hB k))).neg.intervalIntegrable 0 t
  have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), dysonTermL B k t)
      atTop (𝓝 (dysonSumL B t)) :=
    ((dysonSumL_summable hB t).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hlimR : Tendsto
      (fun N : ℕ => ContinuousLinearMap.id ℝ F +
        ∫ τ in (0 : ℝ)..t, -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)))
      atTop (𝓝 (ContinuousLinearMap.id ℝ F + ∫ τ in (0 : ℝ)..t, -((B τ).comp (dysonSumL B τ)))) := by
    apply Tendsto.const_add
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail : Tendsto
        (fun N : ℕ => (M * ((∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ))) * |t - 0|)
        atTop (𝓝 0) := by
      have h0 : Tendsto
          (fun N : ℕ => (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
            ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ))
          atTop (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ))).sub
            (Real.summable_pow_div_factorial (M * R)).hasSum.tendsto_sum_nat
      simpa using (h0.const_mul M).mul_const |t - 0|
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    have hint1 : IntervalIntegrable (fun τ => -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)))
        volume 0 t :=
      ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
        (hB.prodMk (continuous_finsetSum _ fun k _ => dysonTermL_continuous hB k))).neg.intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun τ => -((B τ).comp (dysonSumL B τ))) volume 0 t :=
      ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp
        (hB.prodMk (dysonSumL_continuous hB))).neg.intervalIntegrable 0 t
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
    have hτR : τ ∈ Set.Icc (-R) R := by
      have hτ' : τ ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hτ
      have hR_def : R = |t| + 1 := rfl
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hτ'
        exact ⟨by linarith [abs_nonneg t, hτ'.1, hR_def], by linarith [le_abs_self t, hτ'.2, hR_def]⟩
      · rw [Set.uIcc_of_ge ht0] at hτ'
        exact ⟨by linarith [neg_abs_le t, hτ'.1, hR_def], by linarith [abs_nonneg t, hτ'.2, hR_def]⟩
    have hsub : -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)) -
        (-((B τ).comp (dysonSumL B τ))) =
        (B τ).comp (dysonSumL B τ - ∑ k ∈ Finset.range N, dysonTermL B k τ) := by
      ext z; simp [sub_eq_add_neg, add_comm]
    rw [hsub]
    have hdiff_le : ‖dysonSumL B τ - ∑ k ∈ Finset.range N, dysonTermL B k τ‖ ≤
        (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ) := by
      have htsum_sub := (dysonSumL_summable hB τ).sum_add_tsum_nat_add N
      have htsum_real := (Real.summable_pow_div_factorial (M * R)).sum_add_tsum_nat_add N
      have heq1 : dysonSumL B τ - ∑ k ∈ Finset.range N, dysonTermL B k τ =
          ∑' k : ℕ, dysonTermL B (k + N) τ := (eq_sub_of_add_eq' htsum_sub).symm
      have heq2 : (∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
          ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ) =
          ∑' k : ℕ, (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := (eq_sub_of_add_eq' htsum_real).symm
      rw [heq1, heq2]
      have hsm1 : Summable (fun k => ‖dysonTermL B (k + N) τ‖) :=
        (dysonSumL_norm_summable hB τ).comp_injective (add_left_injective N)
      have hsm2 : Summable (fun k => (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ)) :=
        (Real.summable_pow_div_factorial (M * R)).comp_injective (add_left_injective N)
      calc ‖∑' k : ℕ, dysonTermL B (k + N) τ‖
          ≤ ∑' k : ℕ, ‖dysonTermL B (k + N) τ‖ := norm_tsum_le_tsum_norm hsm1
        _ ≤ ∑' k : ℕ, (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsm1 hsm2
            have htabs : |τ| ≤ R := abs_le.mpr hτR
            calc ‖dysonTermL B (k + N) τ‖
                ≤ (M * |τ|) ^ (k + N) / (Nat.factorial (k + N) : ℝ) :=
                  dysonTermL_norm_le hB hM hBM (k + N) τ hτR
              _ ≤ (M * R) ^ (k + N) / (Nat.factorial (k + N) : ℝ) := by gcongr
    calc ‖(B τ).comp (dysonSumL B τ - ∑ k ∈ Finset.range N, dysonTermL B k τ)‖
        ≤ ‖B τ‖ * ‖dysonSumL B τ - ∑ k ∈ Finset.range N, dysonTermL B k τ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * ((∑' k : ℕ, (M * R) ^ k / (Nat.factorial k : ℝ)) -
            ∑ k ∈ Finset.range N, (M * R) ^ k / (Nat.factorial k : ℝ)) :=
          mul_le_mul (hBM τ hτR) hdiff_le (norm_nonneg _) hM
  have hlimL' : Tendsto
      (fun N : ℕ => ContinuousLinearMap.id ℝ F +
        ∫ τ in (0 : ℝ)..t, -((B τ).comp (∑ k ∈ Finset.range N, dysonTermL B k τ)))
      atTop (𝓝 (dysonSumL B t)) := by
    simpa only [← hS_eq] using hlimL
  exact tendsto_nhds_unique hlimL' hlimR

private lemma dysonSumR_hasDerivAt {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    HasDerivAt (dysonSumR B) ((dysonSumR B t).comp (B t)) t := by
  have hc : Continuous (fun τ => (dysonSumR B τ).comp (B τ)) :=
    (ContinuousLinearMap.compL ℝ F F F).continuous₂.comp ((dysonSumR_continuous hB).prodMk hB)
  have hftc := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have heq : (fun u => ContinuousLinearMap.id ℝ F +
      ∫ τ in (0 : ℝ)..u, (dysonSumR B τ).comp (B τ)) = dysonSumR B :=
    (funext (dysonSumR_integral_eq hB)).symm
  have h := hftc.const_add (ContinuousLinearMap.id ℝ F)
  rwa [heq] at h

private lemma dysonSumL_hasDerivAt {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    HasDerivAt (dysonSumL B) (-((B t).comp (dysonSumL B t))) t := by
  have hc : Continuous (fun τ => -((B τ).comp (dysonSumL B τ))) :=
    ((ContinuousLinearMap.compL ℝ F F F).continuous₂.comp (hB.prodMk (dysonSumL_continuous hB))).neg
  have hftc := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have heq : (fun u => ContinuousLinearMap.id ℝ F +
      ∫ τ in (0 : ℝ)..u, -((B τ).comp (dysonSumL B τ))) = dysonSumL B :=
    (funext (dysonSumL_integral_eq hB)).symm
  have h := hftc.const_add (ContinuousLinearMap.id ℝ F)
  rwa [heq] at h

omit [CompleteSpace F] in
private lemma linear_ode_right_unique {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B)
    {Q₁ Q₂ : ℝ → (F →L[ℝ] F)}
    (h1 : ∀ t, HasDerivAt Q₁ ((Q₁ t).comp (B t)) t)
    (h2 : ∀ t, HasDerivAt Q₂ ((Q₂ t).comp (B t)) t)
    (h0 : Q₁ 0 = Q₂ 0) : Q₁ = Q₂ := by
  ext t z
  let R : ℝ := |t| + 1
  obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
  let K : NNReal := ⟨M, hM⟩
  have hv : ∀ τ ∈ Set.Ioo (-R) R,
      LipschitzOnWith K (fun Q : F →L[ℝ] F => Q.comp (B τ)) Set.univ := by
    intro τ hτ
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun Q Q' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Q.comp (B τ) - Q'.comp (B τ) = (Q - Q').comp (B τ) := by ext w; simp
    rw [hsub]
    calc ‖(Q - Q').comp (B τ)‖
        ≤ ‖Q - Q'‖ * ‖B τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Q - Q'‖ * M := mul_le_mul_of_nonneg_left (hBM τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩) (norm_nonneg _)
      _ = (K : ℝ) * ‖Q - Q'‖ := by change ‖Q - Q'‖ * M = M * ‖Q - Q'‖; ring
  have heq : Q₁ t = Q₂ t := ODE_solution_unique_of_mem_Ioo hv
    (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by dsimp [R]; linarith [abs_nonneg t], by dsimp [R]; linarith [abs_nonneg t]⟩)
    (fun τ _ => ⟨h1 τ, Set.mem_univ _⟩)
    (fun τ _ => ⟨h2 τ, Set.mem_univ _⟩)
    h0
    (show t ∈ Set.Ioo (-R) R from ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  rw [heq]

private lemma dysonSumR_invertible {B : ℝ → (F →L[ℝ] F)} (hB : Continuous B) (t : ℝ) :
    ∃ e : F ≃L[ℝ] F, e.toContinuousLinearMap = dysonSumR B t := by
  have hRU : ∀ τ : ℝ, (dysonSumR B τ).comp (dysonSumL B τ) = ContinuousLinearMap.id ℝ F := by
    have hd : ∀ τ : ℝ, HasDerivAt (fun s => (dysonSumR B s).comp (dysonSumL B s)) 0 τ := by
      intro τ
      have h := (dysonSumR_hasDerivAt hB τ).clm_comp (dysonSumL_hasDerivAt hB τ)
      convert h using 1
      ext z; simp
    intro τ
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) τ 0
    simpa [dysonSumR_zero, dysonSumL_zero] using hconst
  have hUR : ∀ τ : ℝ, (dysonSumL B τ).comp (dysonSumR B τ) = ContinuousLinearMap.id ℝ F := by
    have hd1 : ∀ τ : ℝ, HasDerivAt (fun s => (dysonSumL B s).comp (dysonSumR B s))
        (((dysonSumL B τ).comp (dysonSumR B τ)).comp (B τ) -
          (B τ).comp ((dysonSumL B τ).comp (dysonSumR B τ))) τ := by
      intro τ
      have h := (dysonSumL_hasDerivAt hB τ).clm_comp (dysonSumR_hasDerivAt hB τ)
      convert h using 1
      ext z; simp [sub_eq_add_neg, add_comm]
    have hd2 : ∀ τ : ℝ, HasDerivAt (fun _ : ℝ => ContinuousLinearMap.id ℝ F)
        ((ContinuousLinearMap.id ℝ F).comp (B τ) - (B τ).comp (ContinuousLinearMap.id ℝ F)) τ := by
      intro τ
      have h0 : (0 : F →L[ℝ] F) =
          (ContinuousLinearMap.id ℝ F).comp (B τ) - (B τ).comp (ContinuousLinearMap.id ℝ F) := by
        ext z; simp
      rw [← h0]
      exact hasDerivAt_const τ (ContinuousLinearMap.id ℝ F)
    intro τ
    let R : ℝ := |τ| + 1
    obtain ⟨M, hM, hBM⟩ := continuous_bound_on_Icc hB R
    let K : NNReal := ⟨2 * M, by positivity⟩
    have hv : ∀ s ∈ Set.Ioo (-R) R,
        LipschitzOnWith K (fun W : F →L[ℝ] F => W.comp (B s) - (B s).comp W) Set.univ := by
      intro s hs
      rw [lipschitzOnWith_univ]
      refine LipschitzWith.of_dist_le_mul fun W W' => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (W.comp (B s) - (B s).comp W) - (W'.comp (B s) - (B s).comp W') =
          (W - W').comp (B s) - (B s).comp (W - W') := by
        ext z; simp; abel
      rw [hsub]
      have hsM : ‖B s‖ ≤ M := hBM s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      calc ‖(W - W').comp (B s) - (B s).comp (W - W')‖
          ≤ ‖(W - W').comp (B s)‖ + ‖(B s).comp (W - W')‖ := norm_sub_le _ _
        _ ≤ ‖W - W'‖ * ‖B s‖ + ‖B s‖ * ‖W - W'‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ ‖W - W'‖ * M + M * ‖W - W'‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hsM (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hsM (norm_nonneg _))
        _ = (K : ℝ) * ‖W - W'‖ := by change ‖W - W'‖ * M + M * ‖W - W'‖ = (2 * M) * ‖W - W'‖; ring
    exact ODE_solution_unique_of_mem_Ioo hv
      (show (0 : ℝ) ∈ Set.Ioo (-R) R from ⟨by dsimp [R]; linarith [abs_nonneg τ], by dsimp [R]; linarith [abs_nonneg τ]⟩)
      (fun s _ => ⟨hd1 s, Set.mem_univ _⟩)
      (fun s _ => ⟨hd2 s, Set.mem_univ _⟩)
      (by simp [dysonSumL_zero, dysonSumR_zero])
      (show τ ∈ Set.Ioo (-R) R from ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (dysonSumR B t) (dysonSumL B t)
    (fun z => by simpa using congrArg (fun L => L z) (hUR t))
    (fun z => by simpa using congrArg (fun L => L z) (hRU t)), ?_⟩
  ext z; rfl

end ParallelTransport

section CovariantTaylor

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private noncomputable def parallelTransport (A : ConnForm X F) (x v : X) : ℝ → (F →L[ℝ] F) :=
  dysonSumR (fun τ => A (x + τ • v) v)

omit [CompleteSpace F] in
private lemma ray_conn_continuous {A : ConnForm X F} (hA : ContDiff ℝ ∞ A) (x v : X) :
    Continuous (fun τ : ℝ => A (x + τ • v) v) := by
  have h1 : ContDiff ℝ ∞ (fun τ : ℝ => A (x + τ • v) v) :=
    (hA.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).clm_apply contDiff_const
  exact h1.continuous

private lemma parallelTransport_isParallelTransport {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    (x v : X) : IsParallelTransport A x v (parallelTransport A x v) :=
  ⟨dysonSumR_zero _, fun t => dysonSumR_hasDerivAt (ray_conn_continuous hA x v) t⟩

private lemma parallelTransport_unique {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    (x v : X) {Q : ℝ → (F →L[ℝ] F)} (hQ : IsParallelTransport A x v Q) :
    Q = parallelTransport A x v :=
  linear_ode_right_unique (ray_conn_continuous hA x v) hQ.2
    (parallelTransport_isParallelTransport hA x v).2
    (by rw [hQ.1, (parallelTransport_isParallelTransport hA x v).1])

private lemma hasDerivAt_parallelTransport_apply {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {h : X → F} (hh : ContDiff ℝ ∞ h) (x v : X) (t : ℝ) :
    HasDerivAt (fun τ => parallelTransport A x v τ (h (x + τ • v)))
      (parallelTransport A x v t (covDeriv A v h (x + t • v))) t := by
  have hP := (parallelTransport_isParallelTransport hA x v).2 t
  have hray : HasDerivAt (fun τ : ℝ => x + τ • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hh_comp : HasDerivAt (fun τ => h (x + τ • v)) (fderiv ℝ h (x + t • v) v) t :=
    (hh.differentiable (by simp) (x + t • v)).hasFDerivAt.comp_hasDerivAt t hray
  have hclm := hP.clm_apply hh_comp
  convert hclm using 1
  simp only [covDeriv, map_add, ContinuousLinearMap.comp_apply, add_comm]

private lemma covariant_taylor_integral {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {s : X → F} (hs : ContDiff ℝ ∞ s) (x v : X) (n : ℕ) :
    parallelTransport A x v 1 (s (x + v)) =
      (∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • iterCovDeriv A v k s x) +
        (Nat.factorial n : ℝ)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ n • parallelTransport A x v t (iterCovDeriv A v (n + 1) s (x + t • v)) := by
  have hPcont : Continuous (parallelTransport A x v) :=
    dysonSumR_continuous (ray_conn_continuous hA x v)
  have hWcont : ∀ k : ℕ, Continuous (fun t : ℝ => parallelTransport A x v t (iterCovDeriv A v k s (x + t • v))) := by
    intro k
    have hray : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hk : Continuous (fun t : ℝ => iterCovDeriv A v k s (x + t • v)) :=
      (iterCovDeriv_contDiff v k hA hs).continuous.comp hray
    exact hPcont.clm_apply hk
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, iterCovDeriv]
    rw [Finset.sum_range_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => parallelTransport A x v t (s (x + t • v)))
      (f' := fun t => parallelTransport A x v t (covDeriv A v s (x + t • v)))
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => hasDerivAt_parallelTransport_apply hA hs x v t)
      ((hWcont 1).intervalIntegrable 0 1)
    rw [hftc, (parallelTransport_isParallelTransport hA x v).1]
    simp [iterCovDeriv]
  | succ n ih =>
    rw [ih, Finset.sum_range_succ (n := n + 1), add_assoc]
    congr 1
    let u : ℝ → ℝ := fun t => ((Nat.factorial (n + 1) : ℝ)⁻¹) * (1 - t) ^ (n + 1)
    let u' : ℝ → ℝ := fun t => -((Nat.factorial n : ℝ)⁻¹ * (1 - t) ^ n)
    let w : ℝ → F := fun t => parallelTransport A x v t (iterCovDeriv A v (n + 1) s (x + t • v))
    let w' : ℝ → F := fun t => parallelTransport A x v t (iterCovDeriv A v (n + 2) s (x + t • v))
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have hmul := ((hasDerivAt_pow (n + 1) (1 - t)).comp t
        ((hasDerivAt_id t).const_sub (1 : ℝ))).const_mul (Nat.factorial (n + 1) : ℝ)⁻¹
      have hval : (Nat.factorial (n + 1) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (1 - t) ^ n * (-1)) = u' t := by
        simp only [u', Nat.factorial_succ]
        push_cast
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [← hval]
      exact hmul
    have hw : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t =>
      hasDerivAt_parallelTransport_apply hA (iterCovDeriv_contDiff v (n + 1) hA hs) x v t
    have hu'_cont : Continuous u' :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow n)).neg
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (u := u) (u' := u') (v := w) (v' := w')
      (fun t _ => (hu t).continuousAt.continuousWithinAt)
      (hWcont (n + 1)).continuousOn
      (fun t _ => hu t)
      (fun t _ => hw t)
      (hu'_cont.intervalIntegrable 0 1)
      ((hWcont (n + 2)).intervalIntegrable 0 1)
    have hu1 : u 1 = 0 := by simp [u]
    have hu0 : u 0 = (Nat.factorial (n + 1) : ℝ)⁻¹ := by simp [u]
    have hw0 : w 0 = iterCovDeriv A v (n + 1) s x := by
      simp [w, (parallelTransport_isParallelTransport hA x v).1]
    have hlhs : ∫ t in (0 : ℝ)..1, u t • w' t =
        (Nat.factorial (n + 1) : ℝ)⁻¹ •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) • w' t := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [u, smul_smul]
    have hrhs : ∫ t in (0 : ℝ)..1, u' t • w t =
        -((Nat.factorial n : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ n • w t) := by
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [u', smul_smul, neg_smul]
    rw [hlhs, hu1, hu0, hw0, hrhs, zero_smul, zero_sub, sub_neg_eq_add] at hibp
    change (Nat.factorial n : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ n • w t =
      (Nat.factorial (n + 1) : ℝ)⁻¹ • iterCovDeriv A v (n + 1) s x +
        (Nat.factorial (n + 1) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) • w' t
    rw [hibp]
    abel

end CovariantTaylor

section SecondOrderLimits

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma parallelTransport_uniform_bound {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {x₀ : ℝ → X} (hx₀ : Continuous x₀) (w : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖parallelTransport A (x₀ ε) (ε • w) t‖ ≤ C := by
  have hc : Continuous (fun p : ℝ × ℝ => A (x₀ p.1 + p.2 • (p.1 • w)) w) :=
    (hA.continuous.comp (hx₀.comp continuous_fst |>.add
      (continuous_snd.smul (continuous_fst.smul continuous_const)))).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) |>.exists_bound_of_continuousOn hc.continuousOn
  let M' : ℝ := max M 0
  refine ⟨Real.exp M', by positivity, fun ε hε t ht => ?_⟩
  have hBM : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ‖A (x₀ ε + τ • (ε • w)) (ε • w)‖ ≤ M' := by
    intro τ hτ
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |ε| ≤ 1 := abs_le.mpr hε
    have h2 : ‖A (x₀ ε + τ • (ε • w)) w‖ ≤ M' :=
      le_trans (hM (ε, τ) ⟨hε, hτ⟩) (le_max_left _ _)
    calc |ε| * ‖A (x₀ ε + τ • (ε • w)) w‖ ≤ 1 * M' :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = M' := one_mul M'
  have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  calc ‖parallelTransport A (x₀ ε) (ε • w) t‖
      ≤ Real.exp (M' * |t|) :=
        dysonSumR_norm_le (ray_conn_continuous hA (x₀ ε) (ε • w)) (le_max_right _ _) hBM ht1
    _ ≤ Real.exp M' := by
        apply Real.exp_le_exp.mpr
        have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
        calc M' * |t| ≤ M' * 1 := mul_le_mul_of_nonneg_left habs (le_max_right _ _)
          _ = M' := mul_one M'

private lemma covariant_taylor_rem_bound {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {h : X → F} (hh : ContDiff ℝ ∞ h) {x₀ : ℝ → X} (hx₀ : Continuous x₀) (w : X) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (-1 : ℝ) 1,
      ‖parallelTransport A (x₀ ε) (ε • w) 1 (h (x₀ ε + ε • w)) -
        ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • ε ^ k • iterCovDeriv A w k h (x₀ ε)‖ ≤
      C * |ε| ^ (n + 1) := by
  obtain ⟨CP, hCP0, hCP⟩ := parallelTransport_uniform_bound hA hx₀ w
  have hh_cont : Continuous (fun p : ℝ × ℝ => iterCovDeriv A w (n + 1) h (x₀ p.1 + p.2 • (p.1 • w))) :=
    (iterCovDeriv_contDiff w (n + 1) hA hh).continuous.comp
      (hx₀.comp continuous_fst |>.add
        (continuous_snd.smul (continuous_fst.smul continuous_const)))
  obtain ⟨Ch0, hCh0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.exists_bound_of_continuousOn hh_cont.continuousOn
  let Ch : ℝ := max Ch0 0
  have hCh_nonneg : 0 ≤ Ch := le_max_right _ _
  refine ⟨(Nat.factorial n : ℝ)⁻¹ * (CP * Ch), by positivity, fun ε hε => ?_⟩
  have htay := covariant_taylor_integral hA hh (x₀ ε) (ε • w) n
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • iterCovDeriv A (ε • w) k h (x₀ ε)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • ε ^ k • iterCovDeriv A w k h (x₀ ε) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iterCovDeriv_smul hA ε w k hh (x₀ ε)]
  rw [htay, hsum_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ)⁻¹)]
  have hint_le :
      ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n •
          parallelTransport A (x₀ ε) (ε • w) t (iterCovDeriv A (ε • w) (n + 1) h (x₀ ε + t • (ε • w)))‖ ≤
      CP * Ch * |ε| ^ (n + 1) := by
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := CP * Ch * |ε| ^ (n + 1)) fun t ht => by
          have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le zero_le_one] at ht
            exact ⟨le_of_lt ht.1, ht.2⟩
          rw [iterCovDeriv_smul hA ε w (n + 1) hh (x₀ ε + t • (ε • w)),
            map_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
          have h1t : |1 - t| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [ht01.2])]; linarith [ht01.1]
          have h1tn : |1 - t| ^ n ≤ 1 := by
            calc |1 - t| ^ n ≤ 1 ^ n := pow_le_pow_left₀ (abs_nonneg _) h1t n
              _ = 1 := one_pow n
          have hPt : ‖parallelTransport A (x₀ ε) (ε • w) t
              (iterCovDeriv A w (n + 1) h (x₀ ε + t • (ε • w)))‖ ≤ CP * Ch :=
            calc ‖parallelTransport A (x₀ ε) (ε • w) t
                    (iterCovDeriv A w (n + 1) h (x₀ ε + t • (ε • w)))‖
                ≤ ‖parallelTransport A (x₀ ε) (ε • w) t‖ *
                    ‖iterCovDeriv A w (n + 1) h (x₀ ε + t • (ε • w))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ CP * Ch :=
                  mul_le_mul (hCP ε hε t ht01) (le_trans (hCh0 (ε, t) ⟨hε, ht01⟩) (le_max_left _ _))
                    (norm_nonneg _) hCP0
          calc |1 - t| ^ n * (|ε| ^ (n + 1) *
                  ‖parallelTransport A (x₀ ε) (ε • w) t
                    (iterCovDeriv A w (n + 1) h (x₀ ε + t • (ε • w)))‖)
              ≤ 1 * (|ε| ^ (n + 1) * (CP * Ch)) :=
                mul_le_mul h1tn (mul_le_mul_of_nonneg_left hPt (by positivity))
                  (by positivity) zero_le_one
            _ = CP * Ch * |ε| ^ (n + 1) := by ring
  calc (Nat.factorial n : ℝ)⁻¹ *
        ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ n •
            parallelTransport A (x₀ ε) (ε • w) t
              (iterCovDeriv A (ε • w) (n + 1) h (x₀ ε + t • (ε • w)))‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * (CP * Ch * |ε| ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Nat.factorial n : ℝ)⁻¹ * (CP * Ch) * |ε| ^ (n + 1) := by ring

omit [CompleteSpace F] in
private lemma tendsto_of_cubic_bound {g : ℝ → F} {L : F} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ‖g ε - ε ^ 2 • L‖ ≤ K * |ε| ^ 3) :
    Tendsto (fun ε : ℝ => ε⁻¹ ^ 2 • g ε) (𝓝[≠] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hmem : Set.Ioo (-(min 1 (δ / (K + 1)))) (min 1 (δ / (K + 1))) ∈ 𝓝 (0 : ℝ) := by
    have hpos : 0 < min 1 (δ / (K + 1)) := lt_min zero_lt_one (by positivity)
    exact Ioo_mem_nhds (by linarith) hpos
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ε hε hε0
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε0
  have habs : |ε| < min 1 (δ / (K + 1)) := abs_lt.mpr hε
  have habs1 : |ε| ≤ 1 := le_of_lt (lt_of_lt_of_le habs (min_le_left _ _))
  have hεIcc : ε ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp habs1
  rw [dist_eq_norm]
  have hrew : ε⁻¹ ^ 2 • g ε - L = ε⁻¹ ^ 2 • (g ε - ε ^ 2 • L) := by
    rw [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hε0, one_pow, one_smul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
  have habs_pos : 0 < |ε| := abs_pos.mpr hε0
  have hle : |ε|⁻¹ ^ 2 * ‖g ε - ε ^ 2 • L‖ ≤ K * |ε| := by
    calc |ε|⁻¹ ^ 2 * ‖g ε - ε ^ 2 • L‖
        ≤ |ε|⁻¹ ^ 2 * (K * |ε| ^ 3) :=
          mul_le_mul_of_nonneg_left (hbd ε hεIcc) (by positivity)
      _ = K * |ε| := by
          have hne : |ε| ≠ 0 := ne_of_gt habs_pos
          field_simp
  have habs_lt : |ε| < δ / (K + 1) := lt_of_lt_of_le habs (min_le_right _ _)
  calc |ε|⁻¹ ^ 2 * ‖g ε - ε ^ 2 • L‖
      ≤ K * |ε| := hle
    _ ≤ (K + 1) * |ε| := by nlinarith
    _ < (K + 1) * (δ / (K + 1)) := by nlinarith
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma broken_path_cubic_bound {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {s : X → F} (hs : ContDiff ℝ ∞ s) (x u v : X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Set.Icc (-1 : ℝ) 1,
      ‖(parallelTransport A x (ε • u) 1
          (parallelTransport A (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
          s x - ε • (covDeriv A u s x + covDeriv A v s x)) -
        ε ^ 2 • ((2 : ℝ)⁻¹ • iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
          (2 : ℝ)⁻¹ • iterCovDeriv A v 2 s x)‖ ≤ K * |ε| ^ 3 := by
  have hx0_cont : Continuous (fun ε : ℝ => x + ε • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨CP, hCP0, hCP⟩ := parallelTransport_uniform_bound hA (x₀ := fun _ => x) continuous_const u
  obtain ⟨C0, hC0_nn, hC0⟩ := covariant_taylor_rem_bound hA hs hx0_cont v 2
  obtain ⟨C1, hC1_nn, hC1⟩ := covariant_taylor_rem_bound hA hs continuous_const u 2
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    covariant_taylor_rem_bound hA (covDeriv_contDiff v hA hs) continuous_const u 1
  obtain ⟨C3, hC3_nn, hC3⟩ :=
    covariant_taylor_rem_bound hA (iterCovDeriv_contDiff v 2 hA hs) continuous_const u 0
  refine ⟨CP * C0 + C1 + C2 + (2 : ℝ)⁻¹ * C3, by positivity, fun ε hε => ?_⟩
  let Pu := parallelTransport A x (ε • u) 1
  let Pv := parallelTransport A (x + ε • u) (ε • v) 1
  let r0 := Pv (s (x + ε • u + ε • v)) -
    (s (x + ε • u) + ε • covDeriv A v s (x + ε • u) +
      (2 : ℝ)⁻¹ • ε ^ 2 • iterCovDeriv A v 2 s (x + ε • u))
  let r1 := Pu (s (x + ε • u)) -
    (s x + ε • covDeriv A u s x + (2 : ℝ)⁻¹ • ε ^ 2 • iterCovDeriv A u 2 s x)
  let r2 := Pu (covDeriv A v s (x + ε • u)) -
    (covDeriv A v s x + ε • covDeriv A u (covDeriv A v s) x)
  let r3 := Pu (iterCovDeriv A v 2 s (x + ε • u)) - iterCovDeriv A v 2 s x
  have hr0 : ‖r0‖ ≤ C0 * |ε| ^ 3 := by
    simpa [r0, Pv, Finset.sum_range_succ, Nat.factorial, iterCovDeriv] using hC0 ε hε
  have hr1 : ‖r1‖ ≤ C1 * |ε| ^ 3 := by
    simpa [r1, Pu, Finset.sum_range_succ, Nat.factorial, iterCovDeriv] using hC1 ε hε
  have hr2 : ‖r2‖ ≤ C2 * |ε| ^ 2 := by
    simpa [r2, Pu, Finset.sum_range_succ, Nat.factorial, iterCovDeriv] using hC2 ε hε
  have hr3 : ‖r3‖ ≤ C3 * |ε| ^ 1 := by
    simpa [r3, Pu, Finset.sum_range_succ, Nat.factorial, iterCovDeriv] using hC3 ε hε
  have hdecomp :
      (Pu (Pv (s (x + ε • u + ε • v))) - s x - ε • (covDeriv A u s x + covDeriv A v s x)) -
        ε ^ 2 • ((2 : ℝ)⁻¹ • iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
          (2 : ℝ)⁻¹ • iterCovDeriv A v 2 s x) =
      Pu r0 + r1 + ε • r2 + ((2 : ℝ)⁻¹ * ε ^ 2) • r3 := by
    have hPv : Pv (s (x + ε • u + ε • v)) =
        r0 + s (x + ε • u) + ε • covDeriv A v s (x + ε • u) +
          (2 : ℝ)⁻¹ • ε ^ 2 • iterCovDeriv A v 2 s (x + ε • u) := by
      simp only [r0]; abel
    rw [hPv, map_add, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [r1, r2, r3, smul_add, smul_sub, smul_smul, mul_comm (2 : ℝ)⁻¹ (ε ^ 2)]
    have hsq : ε * ε = ε ^ 2 := (sq ε).symm
    simp only [hsq]
    abel
  rw [hdecomp]
  have hPu : ‖Pu‖ ≤ CP := hCP ε hε 1 ⟨zero_le_one, le_refl 1⟩
  have hb0 : ‖Pu r0‖ ≤ CP * C0 * |ε| ^ 3 := by
    calc ‖Pu r0‖ ≤ ‖Pu‖ * ‖r0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ CP * (C0 * |ε| ^ 3) := mul_le_mul hPu hr0 (norm_nonneg _) hCP0
      _ = CP * C0 * |ε| ^ 3 := by ring
  have hb2 : ‖ε • r2‖ ≤ C2 * |ε| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖r2‖ ≤ |ε| * (C2 * |ε| ^ 2) := mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
      _ = C2 * |ε| ^ 3 := by ring
  have hb3 : ‖((2 : ℝ)⁻¹ * ε ^ 2) • r3‖ ≤ (2 : ℝ)⁻¹ * C3 * |ε| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      abs_pow]
    calc (2 : ℝ)⁻¹ * |ε| ^ 2 * ‖r3‖
        ≤ (2 : ℝ)⁻¹ * |ε| ^ 2 * (C3 * |ε| ^ 1) :=
          mul_le_mul_of_nonneg_left hr3 (by positivity)
      _ = (2 : ℝ)⁻¹ * C3 * |ε| ^ 3 := by ring
  linarith [norm_add_le (Pu r0 + r1 + ε • r2) (((2 : ℝ)⁻¹ * ε ^ 2) • r3),
    norm_add_le (Pu r0 + r1) (ε • r2), norm_add_le (Pu r0) r1, hb0, hr1, hb2, hb3]

private lemma broken_path_tendsto {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {s : X → F} (hs : ContDiff ℝ ∞ s) (x u v : X) :
    Tendsto
      (fun ε : ℝ =>
        ε⁻¹ ^ 2 •
          (parallelTransport A x (ε • u) 1
              (parallelTransport A (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
            s x - ε • (covDeriv A u s x + covDeriv A v s x)))
      (𝓝[≠] 0)
      (𝓝 ((2 : ℝ)⁻¹ • iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
        (2 : ℝ)⁻¹ • iterCovDeriv A v 2 s x)) := by
  obtain ⟨K, hK, hbd⟩ := broken_path_cubic_bound hA hs x u v
  exact tendsto_of_cubic_bound hK hbd

private lemma parallelogram_diff_tendsto {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {s : X → F} (hs : ContDiff ℝ ∞ s) (x u v : X) :
    Tendsto
      (fun ε : ℝ =>
        ε⁻¹ ^ 2 •
          (parallelTransport A x (ε • u) 1
              (parallelTransport A (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
            parallelTransport A x (ε • v) 1
              (parallelTransport A (x + ε • v) (ε • u) 1 (s (x + ε • u + ε • v)))))
      (𝓝[≠] 0)
      (𝓝 (extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v])) := by
  have h1 := broken_path_tendsto hA hs x u v
  have h2 := broken_path_tendsto hA hs x v u
  have hsub := h1.sub h2
  convert hsub using 1
  · ext ε
    have hcomm : x + ε • v + ε • u = x + ε • u + ε • v := by abel
    rw [hcomm, ← smul_sub]
    congr 1
    abel
  · rw [extCovDeriv_extCovDeriv_asZeroForm_apply hA hs x u v]
    abel

private lemma diagonal_diff_tendsto {A : ConnForm X F} (hA : ContDiff ℝ ∞ A)
    {s : X → F} (hs : ContDiff ℝ ∞ s) (x u v : X) :
    Tendsto
      (fun ε : ℝ =>
        ε⁻¹ ^ 2 •
          (parallelTransport A x (ε • u) 1
              (parallelTransport A (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
            parallelTransport A x (ε • (u + v)) 1 (s (x + ε • u + ε • v))))
      (𝓝[≠] 0)
      (𝓝 ((2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v])) := by
  have h1 := broken_path_tendsto hA hs x u v
  obtain ⟨Cd, hCd_nn, hCd⟩ := covariant_taylor_rem_bound hA hs continuous_const (u + v) 2
  have hdiag :
      Tendsto
        (fun ε : ℝ =>
          ε⁻¹ ^ 2 •
            (parallelTransport A x (ε • (u + v)) 1 (s (x + ε • u + ε • v)) -
              s x - ε • (covDeriv A u s x + covDeriv A v s x)))
        (𝓝[≠] 0)
        (𝓝 ((2 : ℝ)⁻¹ • iterCovDeriv A (u + v) 2 s x)) := by
    refine tendsto_of_cubic_bound hCd_nn fun ε hε => ?_
    have hadd : x + ε • u + ε • v = x + ε • (u + v) := by rw [smul_add, add_assoc]
    rw [hadd]
    have h := hCd ε hε
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, iterCovDeriv] at h
    have hf0 : (Nat.factorial 0 : ℝ)⁻¹ = 1 := by norm_num
    have hf1 : (Nat.factorial 1 : ℝ)⁻¹ = 1 := by norm_num
    have hf2 : (Nat.factorial 2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hf0, hf1, hf2, one_smul, one_smul, one_smul] at h
    have h1' : covDeriv A (u + v) s x = covDeriv A u s x + covDeriv A v s x :=
      covDeriv_add_left A u v s x
    rw [h1'] at h
    convert h using 2
    simp only [iterCovDeriv, smul_smul, mul_comm (ε ^ 2) (2 : ℝ)⁻¹]
    abel
  have hsub := h1.sub hdiag
  convert hsub using 1
  · ext ε
    rw [← smul_sub]
    congr 1
    abel
  · rw [covDeriv_split hA hs x u v]
    simp only [smul_sub]
    abel

end SecondOrderLimits

theorem main_proof :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (A : ConnForm X F), ContDiff ℝ ∞ A →
      (∀ (p : ℕ) (α : X → X [⋀^Fin p]→L[ℝ] ℝ) (s : X → F) (x : X),
        DifferentiableAt ℝ α x → DifferentiableAt ℝ s x →
        extCovDeriv A (tensorSection α s) x =
          tensorSection (extDeriv α) s x +
            ((-1 : ℝ) ^ p) • wedgeScalarOneForm α (extCovDeriv A (asZeroForm s)) x) ∧
      (∀ (f : X → ℝ) (s : X → F) (x : X), ContDiff ℝ ∞ f → ContDiff ℝ ∞ s →
        extCovDeriv A (extCovDeriv A (asZeroForm (fun y => f y • s y))) x =
          f x • extCovDeriv A (extCovDeriv A (asZeroForm s)) x) ∧
      (∀ (s : X → F) (x u v : X), ContDiff ℝ ∞ s →
        extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v] =
          covDeriv A u (covDeriv A v s) x - covDeriv A v (covDeriv A u s) x ∧
        covDeriv A u (covDeriv A v s) x =
          (2 : ℝ)⁻¹ •
              (iterCovDeriv A (u + v) 2 s x - iterCovDeriv A u 2 s x - iterCovDeriv A v 2 s x) +
            (2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v]) ∧
      ∃ P : X → X → ℝ → (F →L[ℝ] F),
        (∀ x v : X,
          IsParallelTransport A x v (P x v) ∧
          (∀ Q : ℝ → (F →L[ℝ] F), IsParallelTransport A x v Q → Q = P x v) ∧
          (∀ t : ℝ, ∃ e : F ≃L[ℝ] F, e.toContinuousLinearMap = P x v t)) ∧
        (∀ (s : X → F) (x v : X) (n : ℕ), ContDiff ℝ ∞ s →
          P x v 1 (s (x + v)) =
            (∑ k ∈ Finset.range (n + 1), (Nat.factorial k : ℝ)⁻¹ • iterCovDeriv A v k s x) +
              (Nat.factorial n : ℝ)⁻¹ •
                ∫ t in (0 : ℝ)..1,
                  (1 - t) ^ n • P x v t (iterCovDeriv A v (n + 1) s (x + t • v))) ∧
        (∀ (s : X → F) (x u v : X), ContDiff ℝ ∞ s →
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  s x - ε • (covDeriv A u s x + covDeriv A v s x)))
            (𝓝[≠] 0)
            (𝓝 ((2 : ℝ)⁻¹ • iterCovDeriv A u 2 s x + covDeriv A u (covDeriv A v s) x +
              (2 : ℝ)⁻¹ • iterCovDeriv A v 2 s x)) ∧
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  P x (ε • v) 1 (P (x + ε • v) (ε • u) 1 (s (x + ε • u + ε • v)))))
            (𝓝[≠] 0)
            (𝓝 (extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v])) ∧
          Tendsto
            (fun ε : ℝ =>
              ε⁻¹ ^ 2 •
                (P x (ε • u) 1 (P (x + ε • u) (ε • v) 1 (s (x + ε • u + ε • v))) -
                  P x (ε • (u + v)) 1 (s (x + ε • u + ε • v))))
            (𝓝[≠] 0)
            (𝓝 ((2 : ℝ)⁻¹ • extCovDeriv A (extCovDeriv A (asZeroForm s)) x ![u, v]))) := by
  intro X _ _ F _ _ _ A hA
  refine ⟨?_, ?_, ?_, parallelTransport A, ?_, ?_, ?_⟩
  · intro p α s x hα hs
    exact extCovDeriv_tensorSection A hα hs
  · intro f s x hf hs
    exact extCovDeriv_extCovDeriv_smul hA hf hs x
  · intro s x u v hs
    exact ⟨extCovDeriv_extCovDeriv_asZeroForm_apply hA hs x u v, covDeriv_split hA hs x u v⟩
  · intro x v
    exact ⟨parallelTransport_isParallelTransport hA x v,
      fun Q hQ => parallelTransport_unique hA x v hQ,
      fun t => dysonSumR_invertible (ray_conn_continuous hA x v) t⟩
  · intro s x v n hs
    exact covariant_taylor_integral hA hs x v n
  · intro s x u v hs
    exact ⟨broken_path_tendsto hA hs x u v,
      parallelogram_diff_tendsto hA hs x u v,
      diagonal_diff_tendsto hA hs x u v⟩

end MO401387

theorem OMA.solution : type_of% @OMA.S_mo_401387.main := MO401387.main_proof
