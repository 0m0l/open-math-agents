import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @longvvy
/-!
# Second-order periodic Navier–Stokes energy

For w = ∂ᵢ∂ⱼv, pair the twice differentiated equation with w. The three
stretching terms require a bound of L times the energy each. In the two
mixed terms this bound holds after summation, by grouping the derivatives
of ∂ⱼv (respectively ∂ᵢv) by output coordinate.

The cube integration, pressure and diffusion lemmas and the local integral
differentiation argument are adapted from the upstream periodic L² proof
(NavierStokesL2Energy, blob 9840270401513118233048adec1dd27478c371a3).
Source https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H1.lean
-/

namespace PeriodicHessian

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter
open scoped Laplacian Topology BigOperators RealInnerProductSpace

private abbrev unitCube : Set ℝ³ := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private noncomputable def basisVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

private lemma isCompact_unitCube : IsCompact unitCube := by
  have himg : unitCube =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
    ext z
    simp only [unitCube, mem_ofPred_eq, mem_image, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun hz => ⟨fun i => z i, hz, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact hg⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous

private lemma measurableSet_unitCube : MeasurableSet unitCube :=
  isCompact_unitCube.measurableSet

private lemma integrableOn_unitCube_of_continuous {f : ℝ³ → ℝ} (hf : Continuous f) :
    IntegrableOn f unitCube :=
  hf.continuousOn.integrableOn_compact isCompact_unitCube

private lemma volume_unitCube_lt_top : volume unitCube < ⊤ :=
  isCompact_unitCube.measure_lt_top

/- ### Periodic integration by parts on `[0, 1]³` -/

private lemma toLp_insertNth_eq_add_smul (i : Fin 3) (y : Fin 2 → ℝ) (s : ℝ) :
    (WithLp.toLp 2 (i.insertNth s y) : ℝ³) =
      (WithLp.toLp 2 (i.insertNth 0 y) : ℝ³) + s • basisVec i := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec, EuclideanSpace.single,
    PiLp.single_apply]
  by_cases hji : j = i
  · subst hji
    simp [Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, hji]

private lemma hasDerivAt_toLp_insertNth (i : Fin 3) (y : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (WithLp.toLp 2 (i.insertNth t y) : ℝ³)) (basisVec i) s := by
  have hfun : (fun t : ℝ => (WithLp.toLp 2 (i.insertNth t y) : ℝ³)) =
      fun t : ℝ => (WithLp.toLp 2 (i.insertNth 0 y) : ℝ³) + t • basisVec i :=
    funext (toLp_insertNth_eq_add_smul i y)
  rw [hfun]
  have h := ((hasDerivAt_id' s).smul_const (basisVec i)).const_add
    (WithLp.toLp 2 (i.insertNth 0 y) : ℝ³)
  rwa [one_smul] at h

private lemma integral_unitCube_partial_eq_zero {g : ℝ³ → ℝ}
    (hg : ContDiff ℝ 1 g) (hper : IsOnePeriodic g) (i : Fin 3) :
    (∫ x in unitCube, fderiv ℝ g x (basisVec i)) = 0 := by
  let f : ℝ³ → ℝ := fun x => fderiv ℝ g x (basisVec i)
  have hf_cont : Continuous f :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- Step 1: Pull back from `ℝ³` to `Fin 3 → ℝ`
  let C3 : Set (Fin 3 → ℝ) := Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1
  have hpre1 : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' unitCube = C3 := by
    ext y
    simp only [unitCube, C3, mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
    rfl
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hstep1 : (∫ x in unitCube, f x) = ∫ y in C3, f (WithLp.toLp 2 y) := by
    rw [← hpre1]
    exact (hmp1.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
      f unitCube).symm
  -- Step 2: Split coordinate `i` via `MeasurableEquiv.piFinSuccAbove`
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  let C2 : Set (Fin 2 → ℝ) := Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1
  have hmp2 : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hpre2 : e ⁻¹' C3 = Icc (0 : ℝ) 1 ×ˢ C2 := by
    ext ⟨s, y⟩
    simp only [e, C3, C2, mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · intro h
      refine ⟨by simpa [Fin.insertNth_apply_same] using h i, fun k => ?_⟩
      simpa [Fin.insertNth_apply_succAbove] using h (i.succAbove k)
    · rintro ⟨hs, hy⟩ j
      by_cases hji : j = i
      · subst hji; simpa [Fin.insertNth_apply_same] using hs
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simpa [Fin.insertNth_apply_succAbove] using hy k
  have hstep2 : (∫ y in C3, f (WithLp.toLp 2 y)) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ C2, f (WithLp.toLp 2 (i.insertNth p.1 p.2)) := by
    rw [← hpre2]
    exact (hmp2.setIntegral_preimage_emb e.measurableEmbedding (fun y => f (WithLp.toLp 2 y)) C3).symm
  -- Step 3: Apply Fubini and 1D FTC on `[0, 1]`
  have hcont_p : Continuous (fun p : ℝ × (Fin 2 → ℝ) => f (WithLp.toLp 2 (i.insertNth p.1 p.2))) := by
    have hcont_ins : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (WithLp.toLp 2 (i.insertNth p.1 p.2) : ℝ³)) := by
      have h1 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => (i.insertNth p.1 p.2 : Fin 3 → ℝ)) :=
        continuous_pi fun j => by
          by_cases hji : j = i
          · subst hji; simpa [Fin.insertNth_apply_same] using continuous_fst
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply k).comp continuous_snd
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp h1
    exact hf_cont.comp hcont_ins
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => f (WithLp.toLp 2 (i.insertNth p.1 p.2)))
      (Icc (0 : ℝ) 1 ×ˢ C2) :=
    hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  rw [hstep1, hstep2]
  have hfubini : (∫ p in Icc (0 : ℝ) 1 ×ˢ C2, f (WithLp.toLp 2 (i.insertNth p.1 p.2))) =
      ∫ y in C2, ∫ s in Icc (0 : ℝ) 1, f (WithLp.toLp 2 (i.insertNth s y)) := by
    have hvol : (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict (Icc (0 : ℝ) 1 ×ˢ C2) =
        (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict C2) := by
      rw [Measure.prod_restrict]
      rfl
    rw [hvol]
    exact MeasureTheory.integral_prod_symm _ (by rwa [IntegrableOn, hvol] at hint_prod)
  rw [hfubini]
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro y _
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let φ : ℝ → ℝ := fun s => g (WithLp.toLp 2 (i.insertNth s y))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (f (WithLp.toLp 2 (i.insertNth s y))) s := by
    intro s _
    have hgd := (hg.differentiable one_ne_zero (WithLp.toLp 2 (i.insertNth s y))).hasFDerivAt
    exact hgd.comp_hasDerivAt s (hasDerivAt_toLp_insertNth i y s)
  have hint_s : IntervalIntegrable (fun s => f (WithLp.toLp 2 (i.insertNth s y))) volume 0 1 := by
    have hcs : Continuous (fun s : ℝ => f (WithLp.toLp 2 (i.insertNth s y))) :=
      hcont_p.comp (continuous_id.prodMk continuous_const)
    exact hcs.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s]
  dsimp only [φ]
  rw [toLp_insertNth_eq_add_smul i y 1, one_smul]
  have h0 : WithLp.toLp 2 (i.insertNth 0 y) + basisVec i =
      WithLp.toLp 2 (i.insertNth 0 y) + EuclideanSpace.single i 1 := rfl
  rw [h0, hper, sub_self]

/- ### Pressure cancellation and dissipativity of the Laplacian -/

private lemma basisFun_apply_eq (i : Fin 3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ) i = basisVec i := by
  ext j
  simp [EuclideanSpace.basisFun_apply, basisVec, EuclideanSpace.single, PiLp.single_apply]

private lemma inner_basisVec (u : ℝ³) (i : Fin 3) : ⟪basisVec i, u⟫_ℝ = u i := by
  rw [← basisFun_apply_eq, EuclideanSpace.basisFun_inner]

private lemma eq_sum_smul_basisVec (u : ℝ³) : u = ∑ i : Fin 3, u i • basisVec i := by
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' u).symm
  convert h using 2 with i
  rw [basisFun_apply_eq, inner_basisVec]

private lemma divergence_eq_sum_fderiv (w : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ w x = ∑ i : Fin 3, (fderiv ℝ w x (basisVec i)) i := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisFun_apply_eq]
  exact inner_basisVec (fderiv ℝ w x (basisVec i)) i

private noncomputable def coordCLM (i : Fin 3) : ℝ³ →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ ℝ³ (basisVec i)

private lemma coordCLM_apply (i : Fin 3) (u : ℝ³) : coordCLM i u = u i := by
  dsimp only [coordCLM]
  rw [InnerProductSpace.toDual_apply_apply]
  exact inner_basisVec u i

private lemma coord_eq_comp (w : ℝ³ → ℝ³) (i : Fin 3) :
    (fun z => w z i) = coordCLM i ∘ w :=
  funext fun z => (coordCLM_apply i (w z)).symm

private lemma isOnePeriodic_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → F} (hper : IsOnePeriodic w) (u : ℝ³) :
    IsOnePeriodic (fun x => fderiv ℝ w x u) := by
  intro x j
  have heq : (fun y => w (y + EuclideanSpace.single j 1)) = w := funext fun y => hper y j
  have hcomp : fderiv ℝ (fun y => w (y + EuclideanSpace.single j 1)) x =
      fderiv ℝ w (x + EuclideanSpace.single j 1) :=
    fderiv_comp_add_right (EuclideanSpace.single j 1)
  rw [heq] at hcomp
  exact congrArg (fun L => L u) hcomp.symm

private lemma integral_unitCube_inner_gradient_eq_zero {w : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
    (hw_per : IsOnePeriodic w) (hq_per : IsOnePeriodic q)
    (hdiv : ∀ x, ∇⬝ w x = 0) :
    (∫ x in unitCube, ⟪w x, gradient q x⟫_ℝ) = 0 := by
  have hpw : ∀ x : ℝ³, ⟪w x, gradient q x⟫_ℝ =
      ∑ i : Fin 3, fderiv ℝ (fun z => w z i * q z) x (basisVec i) := by
    intro x
    have hwd : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have hqd : DifferentiableAt ℝ q x := hq.differentiable (by simp) x
    have hgrad : ⟪w x, gradient q x⟫_ℝ = fderiv ℝ q x (w x) := by
      rw [real_inner_comm]
      change (InnerProductSpace.toDual ℝ ℝ³ ((InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ q x))) (w x) = _
      simp
    have hprod : ∀ i : Fin 3,
        fderiv ℝ (fun z => w z i * q z) x (basisVec i) =
          (fderiv ℝ w x (basisVec i)) i * q x + w x i * fderiv ℝ q x (basisVec i) := by
      intro i
      have hwi : HasFDerivAt (fun z => w z i) ((coordCLM i).comp (fderiv ℝ w x)) x := by
        rw [coord_eq_comp]
        exact (coordCLM i).hasFDerivAt.comp x hwd.hasFDerivAt
      have hfm := (hwi.mul hqd.hasFDerivAt).fderiv
      change fderiv ℝ ((fun z => w z i) * q) x (basisVec i) = _
      rw [hfm]
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, coordCLM_apply]
      ring
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul, ← divergence_eq_sum_fderiv, hdiv x,
      zero_mul, zero_add]
    rw [hgrad]
    conv_lhs => rw [eq_sum_smul_basisVec (w x)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  simp_rw [hpw]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have hci : ContDiff ℝ 1 (fun z => w z i * q z) := by
      have hw_i : ContDiff ℝ ∞ (fun z => w z i) := by
        rw [coord_eq_comp]
        exact (coordCLM i).contDiff.comp hw
      exact (hw_i.mul hq).of_le (by decide)
    have hpi : IsOnePeriodic (fun z => w z i * q z) := fun x j => by simp [hw_per x j, hq_per x j]
    exact integral_unitCube_partial_eq_zero hci hpi i
  · intro i _
    have hci : ContDiff ℝ 1 (fun z => w z i * q z) := by
      have hw_i : ContDiff ℝ ∞ (fun z => w z i) := by
        rw [coord_eq_comp]
        exact (coordCLM i).contDiff.comp hw
      exact (hw_i.mul hq).of_le (by decide)
    exact integrableOn_unitCube_of_continuous ((hci.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma iteratedFDeriv_two_eq_fderiv_partial {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (x u : ℝ³) :
    iteratedFDeriv ℝ 2 w x ![u, u] = fderiv ℝ (fun z => fderiv ℝ w z u) x u := by
  rw [iteratedFDeriv_two_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
  have heval : HasFDerivAt (fun z => fderiv ℝ w z u)
      ((ContinuousLinearMap.apply ℝ ℝ³ u).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ³ u).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [heval.fderiv]
  simp

private lemma laplacian_eq_sum_fderiv_partial {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (x : ℝ³) :
    Δ w x = ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ w z (basisVec i)) x (basisVec i) := by
  have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisFun_apply_eq, iteratedFDeriv_two_eq_fderiv_partial hw x (basisVec i)]

private lemma integral_unitCube_inner_laplacian_nonpos {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsOnePeriodic w) :
    (∫ x in unitCube, ⟪w x, Δ w x⟫_ℝ) ≤ 0 := by
  have hpw : ∀ x : ℝ³, ⟪w x, Δ w x⟫_ℝ =
      ∑ i : Fin 3, (fderiv ℝ (fun z => ⟪w z, fderiv ℝ w z (basisVec i)⟫_ℝ) x (basisVec i) -
        ‖fderiv ℝ w x (basisVec i)‖ ^ 2) := by
    intro x
    rw [laplacian_eq_sum_fderiv_partial hw x, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hwd : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have hdw_smooth : ContDiff ℝ ∞ (fun z => fderiv ℝ w z (basisVec i)) :=
      (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hdwd : DifferentiableAt ℝ (fun z => fderiv ℝ w z (basisVec i)) x :=
      hdw_smooth.differentiable (by simp) x
    have hprod := (hwd.hasFDerivAt.inner ℝ hdwd.hasFDerivAt).fderiv
    have happ := congrArg (fun L => L (basisVec i)) hprod
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at happ
    rw [happ, real_inner_self_eq_norm_sq]
    ring
  simp_rw [hpw]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_nonpos fun i _ => ?_
    have hdw_smooth : ContDiff ℝ ∞ (fun z => fderiv ℝ w z (basisVec i)) :=
      (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hci : ContDiff ℝ 1 (fun z => ⟪w z, fderiv ℝ w z (basisVec i)⟫_ℝ) :=
      (hw.inner ℝ hdw_smooth).of_le (by decide)
    have hpi : IsOnePeriodic (fun z => ⟪w z, fderiv ℝ w z (basisVec i)⟫_ℝ) := fun x j => by
      simp [hw_per x j, isOnePeriodic_fderiv hw_per (basisVec i) x j]
    have hint1 : IntegrableOn (fun x => fderiv ℝ (fun z => ⟪w z, fderiv ℝ w z (basisVec i)⟫_ℝ) x (basisVec i))
        unitCube :=
      integrableOn_unitCube_of_continuous ((hci.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hint2 : IntegrableOn (fun x => ‖fderiv ℝ w x (basisVec i)‖ ^ 2) unitCube :=
      integrableOn_unitCube_of_continuous (hdw_smooth.continuous.norm.pow 2)
    rw [MeasureTheory.integral_sub hint1 hint2, integral_unitCube_partial_eq_zero hci hpi i, zero_sub]
    have hnn : 0 ≤ ∫ x in unitCube, ‖fderiv ℝ w x (basisVec i)‖ ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_unitCube fun x _ => sq_nonneg _
    linarith
  · intro i _
    have hdw_smooth : ContDiff ℝ ∞ (fun z => fderiv ℝ w z (basisVec i)) :=
      (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hci : ContDiff ℝ 1 (fun z => ⟪w z, fderiv ℝ w z (basisVec i)⟫_ℝ) :=
      (hw.inner ℝ hdw_smooth).of_le (by decide)
    exact (integrableOn_unitCube_of_continuous ((hci.continuous_fderiv one_ne_zero).clm_apply continuous_const)).sub
      (integrableOn_unitCube_of_continuous (hdw_smooth.continuous.norm.pow 2))

/-- Local differentiation of kinetic energy for a smooth space-time field.
Only interior smoothness is needed, so this applies to spatial derivatives. -/
private lemma energy_deriv {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv_open : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in unitCube, ‖v x s‖ ^ 2)
      (∫ x in unitCube, 2 * ⟪v x t₀, fderiv ℝ (↿v) (x, t₀) (0, 1)⟫_ℝ) t₀ := by
  have hopen : IsOpen (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  let δ : ℝ := min t₀ (T - t₀) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < t₀ := ht₀.1
    have h2 : 0 < T - t₀ := sub_pos.mpr ht₀.2
    dsimp [δ]
    positivity
  have hball_sub : Metric.ball t₀ δ ⊆ Icc (t₀ - δ) (t₀ + δ) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hIcc_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T := by
    intro t ht
    have hd1 : δ ≤ t₀ / 2 := by dsimp [δ]; linarith [min_le_left t₀ (T - t₀)]
    have hd2 : δ ≤ (T - t₀) / 2 := by dsimp [δ]; linarith [min_le_right t₀ (T - t₀)]
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  let dtV : ℝ³ → ℝ → ℝ³ := fun x t => fderiv ℝ (↿v) (x, t) (0, 1)
  let F' : ℝ → ℝ³ → ℝ := fun t x => 2 * ⟪v x t, dtV x t⟫_ℝ
  have hdtV_eq : ∀ x, ∀ t ∈ Ioo 0 T,
      HasDerivAt (v x ·) (dtV x t) t ∧ derivWithin (v x ·) (Ici 0) t = dtV x t := by
    intro x t ht
    have hcd : ContDiffAt ℝ ∞ (↿v) (x, t) := hv_open.contDiffAt (hopen.mem_nhds ⟨mem_univ _, ht⟩)
    have hfd : HasFDerivAt (↿v) (fderiv ℝ (↿v) (x, t)) (x, t) :=
      (hcd.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hd : HasDerivAt (v x ·) (dtV x t) t := hfd.comp_hasDerivAt t hline
    refine ⟨hd, ?_⟩
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1), hd.deriv]
  have hcont_F' : ContinuousOn (fun q : ℝ³ × ℝ => F' q.2 q.1) (unitCube ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    have hK_sub : unitCube ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ univ ×ˢ Ioo (0 : ℝ) T :=
      Set.prod_mono (subset_univ _) hIcc_sub
    have hcont_df : ContinuousOn (fderiv ℝ (↿v)) (univ ×ˢ Ioo (0 : ℝ) T) :=
      (hv_open.fderivWithin hopen.uniqueDiffOn (m := 0) (by decide)).continuousOn.congr fun q hq =>
        (fderivWithin_of_isOpen hopen hq).symm
    have hcont_dtV : ContinuousOn (fun q : ℝ³ × ℝ => dtV q.1 q.2) (unitCube ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
      (hcont_df.mono hK_sub).clm_apply continuousOn_const
    exact continuousOn_const.mul ((hv_open.continuousOn.mono hK_sub).inner hcont_dtV)
  obtain ⟨M, hM⟩ := (isCompact_unitCube.prod isCompact_Icc).exists_bound_of_continuousOn hcont_F'
  have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict unitCube)
    (F := fun t x => ‖v x t‖ ^ 2) (F' := F') (bound := fun _ : ℝ³ => max M 0)
    (s := Metric.ball t₀ δ) (x₀ := t₀)
    (Metric.ball_mem_nhds t₀ hδ_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
      have hslice : ContDiff ℝ ∞ (v · t) :=
        contDiffOn_univ.mp (hv_open.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun x _ => ⟨mem_univ _, hIcc_sub (hball_sub ht)⟩))
      exact (hslice.continuous.norm.pow 2).aestronglyMeasurable)
    (by
      have hslice : ContDiff ℝ ∞ (v · t₀) :=
        contDiffOn_univ.mp (hv_open.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun x _ => ⟨mem_univ _, ht₀⟩))
      exact integrableOn_unitCube_of_continuous (hslice.continuous.norm.pow 2))
    (by
      have hpair : ContinuousOn (fun x : ℝ³ => (x, t₀)) unitCube :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hcomp : ContinuousOn ((fun q : ℝ³ × ℝ => F' q.2 q.1) ∘ fun x : ℝ³ => (x, t₀)) unitCube :=
        hcont_F'.comp hpair fun x hx => ⟨hx, hball_sub (Metric.mem_ball_self hδ_pos)⟩
      exact hcomp.aestronglyMeasurable measurableSet_unitCube)
    (by
      refine (ae_restrict_iff' measurableSet_unitCube).mpr (Eventually.of_forall fun x hx t ht => ?_)
      exact (hM (x, t) ⟨hx, hball_sub ht⟩).trans (le_max_left M 0))
    (integrableOn_const (hs := volume_unitCube_lt_top.ne))
    (by
      refine Eventually.of_forall fun x t ht => ?_
      have hd := (hdtV_eq x t (hIcc_sub (hball_sub ht))).1
      have hsq := hd.inner ℝ hd
      have heq : (fun s => ‖v x s‖ ^ 2) = fun s => ⟪v x s, v x s⟫_ℝ :=
        funext fun s => (real_inner_self_eq_norm_sq (v x s)).symm
      have hval : F' t x = ⟪v x t, dtV x t⟫_ℝ + ⟪dtV x t, v x t⟫_ℝ := by
        dsimp only [F']
        rw [real_inner_comm (dtV x t) (v x t)]
        ring
      rw [heq, hval]
      exact hsq)
  exact hleib.2

/- Spatial differentiation of the equation -/

private noncomputable def D {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x a

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

private lemma smooth_D (hf : ContDiff ℝ ∞ f) (a : E) : ContDiff ℝ ∞ (D a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma D_two {x : E} (hf : ContDiffAt ℝ ∞ f x) (a b : E) :
    D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh := (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ F b) ∘ fderiv ℝ f) x a = _
  rw [hh.fderiv]
  rfl

private lemma D_swap (hf : ContDiff ℝ ∞ f) (a b : E) :
    D a (D b f) = D b (D a f) := by
  funext x
  rw [D_two hf.contDiffAt, D_two hf.contDiffAt]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; decide) a b

private lemma D_sum (g : Fin 3 → E → F) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a x : E) :
    D a (fun y => ∑ i, g i y) x = ∑ i, D a (g i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => (hg i).differentiable (by simp) x)]
  simp

end

private lemma lap_form {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) :
    Δ v = fun x => ∑ i, D (basisVec i) (D (basisVec i) v) x :=
  funext (laplacian_eq_sum_fderiv_partial hv)

private lemma lap_diff {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) :
    Differentiable ℝ (Δ v) := by
  rw [lap_form hv]
  exact Differentiable.fun_sum fun i _ =>
    (smooth_D (smooth_D hv (basisVec i)) (basisVec i)).differentiable (by simp)

private lemma D_lap {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) (a x : ℝ³) :
    D a (Δ v) x = Δ (D a v) x := by
  rw [lap_form hv, lap_form (smooth_D hv a),
    D_sum (fun i => D (basisVec i) (D (basisVec i) v))
      (fun i => smooth_D (smooth_D hv _) _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_swap (smooth_D hv (basisVec i)) a, D_swap hv a]

private lemma grad_smooth {q : ℝ³ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (gradient q) :=
  (toDual ℝ ℝ³).symm.toContinuousLinearEquiv.contDiff.comp
    (hq.fderiv_right (m := ∞) (by simp))

private lemma D_grad {q : ℝ³ → ℝ} (hq : ContDiff ℝ ∞ q) (a x : ℝ³) :
    D a (gradient q) x = gradient (D a q) x := by
  let L := (toDual ℝ ℝ³).symm.toContinuousLinearEquiv
  have h := L.hasFDerivAt.comp x
    ((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (L ∘ fderiv ℝ q) x a = L (fderiv ℝ (D a q) x)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  apply congrArg L
  ext b
  change _ = D b (D a q) x
  rw [D_swap hq b a, D_two hq.contDiffAt]

private lemma div_D {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, ∇⬝ v x = 0) (a x : ℝ³) : ∇⬝ (D a v) x = 0 := by
  let g := fun i => coordCLM i ∘ D (basisVec i) v
  have z : (fun y => ∑ i, g i y) = (fun _ => (0 : ℝ)) := by
    funext y
    simpa only [g, Function.comp_apply, coordCLM_apply, D, divergence_eq_sum_fderiv]
      using hdiv y
  have h := D_sum g (fun i => (coordCLM i).contDiff.comp (smooth_D hv _)) a x
  rw [z] at h
  have hz : D a (fun _ : ℝ³ => (0 : ℝ)) x = 0 := by simp [D]
  rw [divergence_eq_sum_fderiv, ← hz, h]
  apply Finset.sum_congr rfl
  intro i _
  have he := (coordCLM i).hasFDerivAt.comp x
    ((smooth_D hv (basisVec i)).differentiable (by simp) x).hasFDerivAt
  change D (basisVec i) (D a v) x i = fderiv ℝ (coordCLM i ∘ D (basisVec i) v) x a
  rw [he.fderiv, ContinuousLinearMap.comp_apply, coordCLM_apply, D_swap hv]
  rfl

private lemma D_adv {v w : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (a x : ℝ³) :
    D a (fun y => fderiv ℝ w y (v y)) x =
      fderiv ℝ w x (D a v x) + fderiv ℝ (D a w) x (v x) := by
  change fderiv ℝ (fun y => fderiv ℝ w y (v y)) x a =
    fderiv ℝ w x (D a v x) + D (v x) (D a w) x
  rw [fderiv_clm_apply ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (hv.differentiable (by simp) x), D_swap hw (v x), D_two hw.contDiffAt]
  rfl

private lemma adv_diff {v w : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) : Differentiable ℝ (fun y => fderiv ℝ w y (v y)) :=
  ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply
    (hv.differentiable (by simp))

/- Mixed space-time derivatives at interior times. -/

private lemma space_slice {f : ℝ³ × ℝ → ℝ³} {x : ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x,t)) (a : ℝ³) :
    D a (fun y => f (y,t)) x = D (a,0) f (x,t) := by
  have h := hf.hasFDerivAt.comp (f := fun y => (y,t)) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  change fderiv ℝ (f ∘ fun y => (y,t)) x a = _
  rw [h.fderiv]
  rfl

private lemma time_slice {v : ℝ³ → ℝ → ℝ³} {x : ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ (↿v) (x,t)) (ht : 0 < t) :
    derivWithin (v x ·) (Ici 0) t = D ((0,1) : ℝ³ × ℝ) (↿v) (x,t) := by
  have hline : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact (hf.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma mixed {v : ℝ³ → ℝ → ℝ³} {t : ℝ} (ht : 0 < t)
    (hv : ∀ x, ContDiffAt ℝ ∞ (↿v) (x,t)) (a x : ℝ³) :
    D ((0,1) : ℝ³ × ℝ) (D (a,0) (↿v)) (x,t) =
      D a (fun y => derivWithin (v y ·) (Ici 0) t) x := by
  have dt : (fun y => derivWithin (v y ·) (Ici 0) t) =
      (fun y => D ((0,1) : ℝ³ × ℝ) (↿v) (y,t)) :=
    funext fun y => time_slice ((hv y).differentiableAt (by simp)) ht
  have hd : DifferentiableAt ℝ (D ((0,1) : ℝ³ × ℝ) (↿v)) (x,t) :=
    ((hv x).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      |>.clm_apply (differentiableAt_const _)
  rw [dt, space_slice hd, D_two (hv x), D_two (hv x)]
  exact (hv x).isSymmSndFDerivAt (by simp; decide) _ _

/-- Applying one spatial derivative to the PDE produces two convection terms. -/
private lemma differentiated_eq {v : ℝ³ → ℝ³} {p : ℝ³ → ℝ} {u : ℝ³ → ℝ³}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (he : ∀ x, u x + fderiv ℝ v x (v x) = Δ v x - gradient p x)
    (a x : ℝ³) :
    D a u x = Δ (D a v) x - gradient (D a p) x -
      (fderiv ℝ v x (D a v x) + fderiv ℝ (D a v) x (v x)) := by
  have hu : u = fun y => Δ v y - gradient p y - fderiv ℝ v y (v y) :=
    funext fun y => eq_sub_of_add_eq (he y)
  have hd := lap_diff hv x
  have hg := (grad_smooth hp).differentiable (by simp) x
  have hc := adv_diff hv hv x
  rw [hu, ← D_lap hv, ← D_grad hp, ← D_adv hv hv]
  unfold D
  rw [fderiv_fun_sub (f := fun y => Δ v y - gradient p y) (hd.sub hg) hc,
    fderiv_fun_sub hd hg]
  rfl

/-- The integrated derivative of the energy of a spatial derivative. -/
private lemma deriv_direction {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (a : ℝ³) :
    HasDerivAt (fun s => ∫ x in unitCube, ‖D a (v · s) x‖ ^ 2)
      (∫ x in unitCube, 2 * ⟪D a (v · t) x,
        D a (fun y => derivWithin (v y ·) (Ici 0) t) x⟫_ℝ) t := by
  have ho : IsOpen (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hs (s : ℝ) (h : s ∈ Ioo 0 T) (x : ℝ³) : ContDiffAt ℝ ∞ (↿v) (x,s) :=
    hv.contDiffAt (ho.mem_nhds ⟨mem_univ _, h⟩)
  let w : ℝ³ → ℝ → ℝ³ := fun x s => D (a,0) (↿v) (x,s)
  have hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ioo 0 T) :=
    (hv.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs' (s : ℝ) (h : s ∈ Ioo 0 T) : D a (v · s) = (w · s) :=
    funext fun x => space_slice ((hs s h x).differentiableAt (by simp)) a
  have hm (x : ℝ³) : fderiv ℝ (↿w) (x,t) (0,1) =
      D a (fun y => derivWithin (v y ·) (Ici 0) t) x := mixed ht.1 (hs t ht) a x
  have h := energy_deriv hw ht
  simp_rw [hm] at h
  rw [hs' t ht]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs0
  rw [hs' s hs0]

/- Energy estimate on a single time slice. -/

private lemma transport_zero {v w : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (pv : IsOnePeriodic v) (pw : IsOnePeriodic w)
    (hdiv : ∀ x, ∇⬝ v x = 0) :
    (∫ x in unitCube, ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) = 0 := by
  let q := fun x => ⟪w x, w x⟫_ℝ
  have hq : ContDiff ℝ ∞ q := hw.inner ℝ hw
  have pq : IsOnePeriodic q := fun x i => by simp only [q, pw x i]
  have he (x : ℝ³) :
      ⟪v x, gradient q x⟫_ℝ = 2 * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ := by
    have hd := hw.differentiable (by simp) x
    rw [real_inner_comm]
    change (toDual ℝ ℝ³ ((toDual ℝ ℝ³).symm (fderiv ℝ q x))) (v x) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    unfold q
    rw [fderiv_inner_apply ℝ hd hd, real_inner_comm (fderiv ℝ w x (v x)), two_mul]
  have h := integral_unitCube_inner_gradient_eq_zero hv hq pv pq hdiv
  simp_rw [he, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma stretching_lower {v w : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) {L : ℝ} (hL : ∀ x, ‖fderiv ℝ v x‖ ≤ L) :
    -L * (∫ x in unitCube, ‖w x‖ ^ 2) ≤
      ∫ x in unitCube, ⟪w x, fderiv ℝ v x (w x)⟫_ℝ := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on
    (integrableOn_unitCube_of_continuous (continuous_const.mul (hw.continuous.norm.pow 2)))
    (integrableOn_unitCube_of_continuous
      (hw.continuous.inner ((hv.continuous_fderiv (by simp)).clm_apply hw.continuous)))
    measurableSet_unitCube
  intro x _
  have h := (fderiv ℝ v x).le_of_opNorm_le (hL x) (w x)
  have hb := (abs_real_inner_le_norm (w x) (fderiv ℝ v x (w x))).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  calc
    -L * ‖w x‖ ^ 2 = -(‖w x‖ * (L * ‖w x‖)) := by ring
    _ ≤ _ := (abs_le.mp hb).1

/-- Contribution of diffusion, pressure, transport and the term Dv(w). -/
private lemma energy_bound {v w : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
    (pv : IsOnePeriodic v) (pw : IsOnePeriodic w) (pq : IsOnePeriodic q)
    (dv : ∀ x, ∇⬝ v x = 0) (dw : ∀ x, ∇⬝ w x = 0)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ v x‖ ≤ L) :
    (∫ x in unitCube, 2 * ⟪w x, Δ w x - gradient q x -
      (fderiv ℝ v x (w x) + fderiv ℝ w x (v x))⟫_ℝ) ≤
        2 * L * ∫ x in unitCube, ‖w x‖ ^ 2 := by
  have i₁ : IntegrableOn (fun x => ⟪w x, Δ w x⟫_ℝ) unitCube :=
    integrableOn_unitCube_of_continuous (hw.continuous.inner (lap_diff hw).continuous)
  have i₂ : IntegrableOn (fun x => ⟪w x, gradient q x⟫_ℝ) unitCube :=
    integrableOn_unitCube_of_continuous (hw.continuous.inner (grad_smooth hq).continuous)
  have i₃ : IntegrableOn (fun x => ⟪w x, fderiv ℝ v x (w x)⟫_ℝ) unitCube :=
    integrableOn_unitCube_of_continuous
      (hw.continuous.inner ((hv.continuous_fderiv (by simp)).clm_apply hw.continuous))
  have i₄ : IntegrableOn (fun x => ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) unitCube :=
    integrableOn_unitCube_of_continuous
      (hw.continuous.inner ((hw.continuous_fderiv (by simp)).clm_apply hv.continuous))
  simp_rw [inner_sub_right, inner_add_right]
  have i₁₂ : IntegrableOn (fun x => ⟪w x, Δ w x⟫_ℝ - ⟪w x, gradient q x⟫_ℝ) unitCube :=
    i₁.sub i₂
  have i₃₄ : IntegrableOn (fun x => ⟪w x, fderiv ℝ v x (w x)⟫_ℝ +
    ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) unitCube := i₃.add i₄
  rw [integral_const_mul, integral_sub i₁₂ i₃₄, integral_sub i₁ i₂,
    integral_add i₃ i₄, integral_unitCube_inner_gradient_eq_zero hw hq pw pq dw,
    transport_zero hv hw pv pw dv, sub_zero, add_zero]
  linarith only [integral_unitCube_inner_laplacian_nonpos hw pw, stretching_lower hv hw hL]

/- The mixed convection terms are bounded as quadratic forms on rows. -/

private lemma dot_coordinates (u v : ℝ³) : ⟪u, v⟫_ℝ = ∑ k : Fin 3, u k * v k := by
  conv_lhs => rw [eq_sum_smul_basisVec u]
  simp only [sum_inner, real_inner_smul_left, inner_basisVec]

/-- For each row r of B the corresponding contribution is ⟪r, A r⟫.
Keeping the full row together avoids a dimension factor in the estimate. -/
private lemma mixed_lower (A B : ℝ³ →L[ℝ] ℝ³) {L : ℝ} (h : ‖A‖ ≤ L) :
    -L * (∑ i, ‖B (basisVec i)‖ ^ 2) ≤
      ∑ i, ⟪B (basisVec i), B (A (basisVec i))⟫_ℝ := by
  have row_bound (k : Fin 3) :
      -L * (∑ i, B (basisVec i) k * B (basisVec i) k) ≤
        ∑ i, B (basisVec i) k * B (A (basisVec i)) k := by
    let r := (toDual ℝ ℝ³).symm ((coordCLM k).comp B)
    have row (z : ℝ³) : ⟪r, z⟫_ℝ = B z k := by
      change toDual ℝ ℝ³ ((toDual ℝ ℝ³).symm ((coordCLM k).comp B)) z = _
      rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, coordCLM_apply]
    have coord (i : Fin 3) : B (basisVec i) k = r i := by
      rw [← row, real_inner_comm, inner_basisVec]
    have expand : ⟪r, A r⟫_ℝ = ∑ i, r i * B (A (basisVec i)) k := by
      calc
        _ = ⟪r, A (∑ i, r i • basisVec i)⟫_ℝ := by rw [← eq_sum_smul_basisVec]
        _ = _ := by
          rw [map_sum, inner_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, real_inner_smul_right, row]
    simp_rw [coord]
    rw [← dot_coordinates, real_inner_self_eq_norm_sq, ← expand]
    have hb := (abs_real_inner_le_norm r (A r)).trans
      (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le h r) (norm_nonneg r))
    calc
      -L * ‖r‖ ^ 2 = -(‖r‖ * (L * ‖r‖)) := by ring
      _ ≤ _ := (abs_le.mp hb).1
  simp_rw [← real_inner_self_eq_norm_sq, dot_coordinates]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun i k =>
    B (basisVec i) k * B (A (basisVec i)) k)]
  exact Finset.sum_le_sum fun k _ => row_bound k

/- Differentiate the transport equation again. -/

private lemma D_sub {f g : ℝ³ → ℝ³} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a x : ℝ³) : D a (fun y => f y - g y) x = D a f x - D a g x := by
  unfold D
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

private lemma D_add {f g : ℝ³ → ℝ³} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a x : ℝ³) : D a (fun y => f y + g y) x = D a f x + D a g x := by
  unfold D
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

private lemma second_eq {v : ℝ³ → ℝ³} {p : ℝ³ → ℝ} {u : ℝ³ → ℝ³}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (he : ∀ x, u x + fderiv ℝ v x (v x) = Δ v x - gradient p x)
    (a b x : ℝ³) :
    D a (D b u) x = Δ (D a (D b v)) x - gradient (D a (D b p)) x -
      (fderiv ℝ v x (D a (D b v) x) + fderiv ℝ (D a (D b v)) x (v x)) -
      fderiv ℝ (D b v) x (D a v x) - fderiv ℝ (D a v) x (D b v x) := by
  have h₁ := lap_diff (smooth_D hv b)
  have h₂ := (grad_smooth (smooth_D hp b)).differentiable (by simp)
  have h₃ := adv_diff (smooth_D hv b) hv
  have h₄ := adv_diff hv (smooth_D hv b)
  rw [show D b u = _ from funext (differentiated_eq hv hp he b),
    D_sub (h₁.fun_sub h₂) (h₃.fun_add h₄), D_sub h₁ h₂, D_add h₃ h₄,
    D_lap (smooth_D hv b), D_grad (smooth_D hp b),
    D_adv (smooth_D hv b) hv, D_adv hv (smooth_D hv b)]
  abel

/-- Apply the one-derivative differentiation formula to the smooth space-time
field ∂ᵦv, and commute its time derivative past ∂ᵦ. -/
private lemma deriv_second {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (a b : ℝ³) :
    HasDerivAt (fun s => ∫ x in unitCube, ‖D a (D b (v · s)) x‖ ^ 2)
      (∫ x in unitCube, 2 * ⟪D a (D b (v · t)) x,
        D a (D b (fun y => derivWithin (v y ·) (Ici 0) t)) x⟫_ℝ) t := by
  have ho : IsOpen (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hs (s : ℝ) (h : s ∈ Ioo 0 T) (x : ℝ³) : ContDiffAt ℝ ∞ (↿v) (x,s) :=
    hv.contDiffAt (ho.mem_nhds ⟨mem_univ _, h⟩)
  let w : ℝ³ → ℝ → ℝ³ := fun x s => D (b,0) (↿v) (x,s)
  have hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ioo 0 T) :=
    (hv.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hs' (s : ℝ) (h : s ∈ Ioo 0 T) : D b (v · s) = (w · s) :=
    funext fun x => space_slice ((hs s h x).differentiableAt (by simp)) b
  have hm : (fun y => derivWithin (w y ·) (Ici 0) t) =
      D b (fun y => derivWithin (v y ·) (Ici 0) t) := by
    funext x
    have hd := hw.contDiffAt (ho.mem_nhds (x := (x,t)) ⟨mem_univ _, ht⟩)
    rw [time_slice (hd.differentiableAt (by simp)) ht.1]
    exact mixed ht.1 (hs t ht) b x
  have h := deriv_direction hw ht a
  rw [hs' t ht, ← hm]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
  rw [hs' s h]

/- An integrated estimate for all first directions i at fixed j. -/

private noncomputable def E (v : ℝ³ → ℝ³) (a b : ℝ³) : ℝ :=
  ∫ x in unitCube, ‖D a (D b v) x‖ ^ 2

private noncomputable def C (v : ℝ³ → ℝ³) (a b : ℝ³) : ℝ :=
  ∫ x in unitCube, ⟪D a (D b v) x, fderiv ℝ (D b v) x (D a v x)⟫_ℝ

private lemma cont_cross {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) (a b : ℝ³) :
    Continuous (fun x => ⟪D a (D b v) x, fderiv ℝ (D b v) x (D a v x)⟫_ℝ) :=
  (smooth_D (smooth_D hv b) a).continuous.inner
    (adv_diff (smooth_D hv a) (smooth_D hv b)).continuous

private lemma cross_lower {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ v x‖ ≤ L) (b : ℝ³) :
    -L * (∑ i, E v (basisVec i) b) ≤ ∑ i, C v (basisVec i) b := by
  let g := fun i x => ‖D (basisVec i) (D b v) x‖ ^ 2
  let f := fun i x => ⟪D (basisVec i) (D b v) x,
    fderiv ℝ (D b v) x (D (basisVec i) v x)⟫_ℝ
  have hg (i) : Continuous (g i) :=
    (smooth_D (smooth_D hv b) (basisVec i)).continuous.norm.pow 2
  have hf (i) : Continuous (f i) := cont_cross hv (basisVec i) b
  change -L * (∑ i, ∫ x in unitCube, g i x) ≤ ∑ i, ∫ x in unitCube, f i x
  rw [← integral_finsetSum Finset.univ (f := g)
      (fun i _ => integrableOn_unitCube_of_continuous (hg i)),
    ← integral_finsetSum Finset.univ (f := f)
      (fun i _ => integrableOn_unitCube_of_continuous (hf i)),
    ← integral_const_mul]
  apply setIntegral_mono_on
    (integrableOn_unitCube_of_continuous
      (continuous_const.mul (continuous_finsetSum _ fun i _ => hg i)))
    (integrableOn_unitCube_of_continuous (continuous_finsetSum _ fun i _ => hf i))
    measurableSet_unitCube
  intro x _
  exact mixed_lower (fderiv ℝ v x) (fderiv ℝ (D b v) x) (hL x)

private noncomputable def rate (v u : ℝ³ → ℝ³) (a b : ℝ³) : ℝ :=
  ∫ x in unitCube, 2 * ⟪D a (D b v) x, D a (D b u) x⟫_ℝ

/-- Isolate the two mixed terms. Swapping the spatial derivatives of v
turns the second of these terms into the first with a and b exchanged. -/
private lemma pair_bound {v u : ℝ³ → ℝ³} {p : ℝ³ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (pv : IsOnePeriodic v) (pp : IsOnePeriodic p)
    (dv : ∀ x, ∇⬝ v x = 0)
    (he : ∀ x, u x + fderiv ℝ v x (v x) = Δ v x - gradient p x)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ v x‖ ≤ L) (a b : ℝ³) :
    rate v u a b ≤ 2 * L * E v a b - 2 * C v a b - 2 * C v b a := by
  let w := D a (D b v)
  let q := D a (D b p)
  let main := fun x => Δ w x - gradient q x -
    (fderiv ℝ v x (w x) + fderiv ℝ w x (v x))
  let F := fun x => ⟪w x, main x⟫_ℝ
  let G := fun (c d : ℝ³) x =>
    ⟪D c (D d v) x, fderiv ℝ (D d v) x (D c v x)⟫_ℝ
  have hw : ContDiff ℝ ∞ w := smooth_D (smooth_D hv b) a
  have hq : ContDiff ℝ ∞ q := smooth_D (smooth_D hp b) a
  have pw : IsOnePeriodic w := isOnePeriodic_fderiv (isOnePeriodic_fderiv pv b) a
  have pq : IsOnePeriodic q := isOnePeriodic_fderiv (isOnePeriodic_fderiv pp b) a
  have dw : ∀ x, ∇⬝ w x = 0 := div_D (smooth_D hv b) (div_D hv dv b) a
  have hF : IntegrableOn F unitCube := by
    apply integrableOn_unitCube_of_continuous
    exact hw.continuous.inner
      (((lap_diff hw).continuous.sub (grad_smooth hq).continuous).sub
        ((adv_diff hw hv).continuous.add (adv_diff hv hw).continuous))
  have hG (c d : ℝ³) : IntegrableOn (G c d) unitCube :=
    integrableOn_unitCube_of_continuous (cont_cross hv c d)
  have hx (x : ℝ³) : ⟪D a (D b v) x, D a (D b u) x⟫_ℝ =
      F x - G a b x - G b a x := by
    rw [second_eq hv hp he, inner_sub_right, inner_sub_right]
    dsimp only [F, G, main, w, q]
    rw [D_swap hv b a]
  have hmain : (∫ x in unitCube, 2 * F x) ≤ 2 * L * E v a b :=
    energy_bound hv hw hq pv pw pq dv dw hL
  rw [integral_const_mul] at hmain
  unfold rate
  simp_rw [hx]
  have hFG : IntegrableOn (fun x => F x - G a b x) unitCube := hF.sub (hG a b)
  rw [integral_const_mul, integral_sub hFG (hG b a),
    integral_sub hF (hG a b), mul_sub, mul_sub]
  exact sub_le_sub (sub_le_sub hmain le_rfl) le_rfl

/-- Summing over both indices allows the two mixed terms to use the same bound. -/
private lemma sum_bound {d e c : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    (hd : ∀ i j, d i j ≤ 2 * L * e i j - 2 * c i j - 2 * c j i)
    (hc : ∀ j, -L * (∑ i, e i j) ≤ ∑ i, c i j) :
    (∑ i, ∑ j, d i j) ≤ 6 * L * ∑ i, ∑ j, e i j := by
  have hc' : -L * (∑ i, ∑ j, e i j) ≤ ∑ i, ∑ j, c i j := by
    rw [Finset.sum_comm (f := e), Finset.sum_comm (f := c), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hc j
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hd i j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => c j i)] at h
  linarith only [h, hc']

private lemma split_energy {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) :
    (∫ x in unitCube, ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ v) x (basisVec i) (basisVec j)‖ ^ 2) =
      ∑ i, ∑ j, E v (basisVec i) (basisVec j) := by
  have h (i j : Fin 3) (x : ℝ³) :
      fderiv ℝ (fderiv ℝ v) x (basisVec i) (basisVec j) =
      D (basisVec i) (D (basisVec j) v) x := (D_two hv.contDiffAt _ _).symm
  have hg (i j : Fin 3) : Continuous (fun x => ‖D (basisVec i) (D (basisVec j) v) x‖ ^ 2) :=
    (smooth_D (smooth_D hv _) _).continuous.norm.pow 2
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ fun j _ => integrableOn_unitCube_of_continuous (hg i j)
  · intro i _
    exact integrableOn_unitCube_of_continuous (continuous_finsetSum _ fun j _ => hg i j)

private theorem hessian_estimate :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro T _ v p h t ht L hL
  obtain ⟨eqn, div, hv, hp, pv, pp⟩ := h
  have ht' : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hs (s : ℝ) (h : s ∈ Ico 0 T) : ContDiff ℝ ∞ (v · s) :=
    contDiffOn_univ.mp (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨mem_univ _, h⟩))
  have hq : ContDiff ℝ ∞ (p · t) :=
    contDiffOn_univ.mp (hp.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨mem_univ _, ht'⟩))
  let u := fun x => derivWithin (v x ·) (Ici 0) t
  let d := fun i j => rate (v · t) u (basisVec i) (basisVec j)
  let F := fun i j (s : ℝ) => E (v · s) (basisVec i) (basisVec j)
  refine ⟨∑ i, ∑ j, d i j, ?_, ?_⟩
  · have hd (i j : Fin 3) : HasDerivAt (F i j) (d i j) t :=
      deriv_second (hv.mono (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)) ht
        (basisVec i) (basisVec j)
    have hd' (i : Fin 3) :
        HasDerivAt (fun s => ∑ j, F i j s) (∑ j, d i j) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd i j
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd' i)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
    exact split_energy (hs s (Ioo_subset_Ico_self h))
  · change (∑ i, ∑ j, d i j) ≤ 6 * L * ∫ x in unitCube,
      ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ (v · t)) x (basisVec i) (basisVec j)‖ ^ 2
    rw [split_energy (hs t ht')]
    apply sum_bound (c := fun i j => C (v · t) (basisVec i) (basisVec j))
    · intro i j
      exact pair_bound (hs t ht') hq (pv t ht') (pp t ht')
        (fun x => div x t ht') (fun x => eqn x t ht') hL (basisVec i) (basisVec j)
    · intro j
      exact cross_lower (hs t ht') hL (basisVec j)

end PeriodicHessian

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  PeriodicHessian.hessian_estimate
