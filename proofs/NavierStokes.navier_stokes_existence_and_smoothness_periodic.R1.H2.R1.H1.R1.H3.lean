import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.H3`

Port of the merged main proof of the identical step
`NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H1` (same `H` up to
binder type ascriptions `x : ℝ³`); all credit for the proof goes to its authors. Ported by @bigdegenenergy.

We prove the classical Leray `L²` kinetic energy dissipation inequality on the periodic unit cube
`Q = [0, 1]³` for smooth, divergence-free, spatially `1`-periodic solutions `(v, p)` of the
three-dimensional Navier–Stokes equations at unit viscosity `ν = 1`:
`E(t) = ∫ x in Q, ‖v x t‖ ^ 2 ≤ ∫ x in Q, ‖u₀ x‖ ^ 2` for all `t ∈ [0, T)`.

The proof proceeds in three self-contained steps:
1. **Periodic integration by parts on `Q`**: Using volume-preserving coordinate splitting
   (`PiLp.volume_preserving_toLp`, `volume_preserving_piFinSuccAbove`), Fubini's theorem, and the
   1D fundamental theorem of calculus on `[0, 1]`, we show `∫ x in Q, fderiv ℝ g x (e i) = 0` for
   every `C¹` spatially `1`-periodic scalar function `g : ℝ³ → ℝ`.
2. **Cancellation of pressure and advection, and negativity of viscosity**: For every smooth,
   divergence-free, `1`-periodic velocity `w : ℝ³ → ℝ³` and `1`-periodic pressure `q : ℝ³ → ℝ`:
   - `∫ x in Q, ⟪w x, gradient q x⟫_ℝ = 0`,
   - `∫ x in Q, ⟪w x, fderiv ℝ w x (w x)⟫_ℝ = 0`,
   - `∫ x in Q, ⟪w x, Δ w x⟫_ℝ = -∑ i, ∫ x in Q, ‖fderiv ℝ w x (e i)‖ ^ 2 ≤ 0`.
3. **Energy monotonicity**: On `(0, T)`, differentiating under the integral sign gives
   `E'(t) = 2 * ∫ x in Q, ⟪v x t, ∂_t v x t⟫_ℝ = 2 * ∫ x in Q, ⟪v x t, Δ (v · t) x⟫_ℝ ≤ 0`.
   Combined with continuity of `E` on `[0, T)`, the mean value theorem yields `E(t) ≤ E(0)` for all
   `t ∈ [0, T)`.
-/

namespace NavierStokesL2Energy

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

/- ### Part 1: Periodic integration by parts on `[0, 1]³` -/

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

/- ### Part 2: Pointwise identities and cancellation of pressure, advection, and viscosity -/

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

private lemma isOnePeriodic_fderiv {w : ℝ³ → ℝ³} (hper : IsOnePeriodic w) (u : ℝ³) :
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

private lemma integral_unitCube_inner_advection_eq_zero {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ ∞ w) (hw_per : IsOnePeriodic w) (hdiv : ∀ x, ∇⬝ w x = 0) :
    (∫ x in unitCube, ⟪w x, fderiv ℝ w x (w x)⟫_ℝ) = 0 := by
  have hpw : ∀ x : ℝ³, 2 * ⟪w x, fderiv ℝ w x (w x)⟫_ℝ =
      ∑ i : Fin 3, fderiv ℝ (fun z => w z i * ‖w z‖ ^ 2) x (basisVec i) := by
    intro x
    have hwd : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have hnorm : HasFDerivAt (fun z => ‖w z‖ ^ 2)
        ((fderivInnerCLM ℝ (w x, w x)).comp ((fderiv ℝ w x).prod (fderiv ℝ w x))) x := by
      have heq : (fun z => ‖w z‖ ^ 2) = fun z => ⟪w z, w z⟫_ℝ :=
        funext fun z => (real_inner_self_eq_norm_sq (w z)).symm
      rw [heq]
      exact hwd.hasFDerivAt.inner ℝ hwd.hasFDerivAt
    have hprod : ∀ i : Fin 3,
        fderiv ℝ (fun z => w z i * ‖w z‖ ^ 2) x (basisVec i) =
          (fderiv ℝ w x (basisVec i)) i * ‖w x‖ ^ 2 +
            2 * (w x i * ⟪w x, fderiv ℝ w x (basisVec i)⟫_ℝ) := by
      intro i
      have hwi : HasFDerivAt (fun z => w z i) ((coordCLM i).comp (fderiv ℝ w x)) x := by
        rw [coord_eq_comp]
        exact (coordCLM i).hasFDerivAt.comp x hwd.hasFDerivAt
      have hfm := (hwi.mul hnorm).fderiv
      change fderiv ℝ ((fun z => w z i) * (fun z => ‖w z‖ ^ 2)) x (basisVec i) = _
      rw [hfm]
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, coordCLM_apply]
      rw [real_inner_comm (fderiv ℝ w x (basisVec i)) (w x)]
      ring
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul, ← divergence_eq_sum_fderiv, hdiv x,
      zero_mul, zero_add, ← Finset.mul_sum]
    congr 1
    nth_rw 2 [eq_sum_smul_basisVec (w x)]
    rw [map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, inner_smul_right]
  have h2 : (∫ x in unitCube, 2 * ⟪w x, fderiv ℝ w x (w x)⟫_ℝ) = 0 := by
    simp_rw [hpw]
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      have hci : ContDiff ℝ 1 (fun z => w z i * ‖w z‖ ^ 2) := by
        have hw_i : ContDiff ℝ ∞ (fun z => w z i) := by
          rw [coord_eq_comp]
          exact (coordCLM i).contDiff.comp hw
        have hsq : ContDiff ℝ ∞ (fun z => ‖w z‖ ^ 2) := by
          have : (fun z => ‖w z‖ ^ 2) = fun z => ⟪w z, w z⟫_ℝ :=
            funext fun z => (real_inner_self_eq_norm_sq (w z)).symm
          rw [this]
          exact hw.inner ℝ hw
        exact (hw_i.mul hsq).of_le (by decide)
      have hpi : IsOnePeriodic (fun z => w z i * ‖w z‖ ^ 2) := fun x j => by simp [hw_per x j]
      exact integral_unitCube_partial_eq_zero hci hpi i
    · intro i _
      have hci : ContDiff ℝ 1 (fun z => w z i * ‖w z‖ ^ 2) := by
        have hw_i : ContDiff ℝ ∞ (fun z => w z i) := by
          rw [coord_eq_comp]
          exact (coordCLM i).contDiff.comp hw
        have hsq : ContDiff ℝ ∞ (fun z => ‖w z‖ ^ 2) := by
          have : (fun z => ‖w z‖ ^ 2) = fun z => ⟪w z, w z⟫_ℝ :=
            funext fun z => (real_inner_self_eq_norm_sq (w z)).symm
          rw [this]
          exact hw.inner ℝ hw
        exact (hw_i.mul hsq).of_le (by decide)
      exact integrableOn_unitCube_of_continuous ((hci.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rw [MeasureTheory.integral_const_mul] at h2
  linarith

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

/- ### Part 3: Continuity, differentiation under the integral sign, and energy dissipation -/

private lemma continuousOn_energy {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContinuousOn (fun t : ℝ => ∫ x in unitCube, ‖v x t‖ ^ 2) (Ico 0 T) := by
  intro t₀ ht₀
  let b : ℝ := (t₀ + T) / 2
  have ht0b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hbT : b < T := by dsimp [b]; linarith [ht₀.2]
  let K : Set (ℝ³ × ℝ) := unitCube ×ˢ Icc 0 b
  have hK_comp : IsCompact K := isCompact_unitCube.prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ Ico 0 T := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact ⟨mem_univ _, ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hcont_sq : ContinuousOn (fun p : ℝ³ × ℝ => ‖(↿v) p‖ ^ 2) K :=
    (hv.continuousOn.mono hK_sub).norm.pow 2
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_sq
  have hmem : Ico 0 b ∈ 𝓝[Ico 0 T] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio b, Iio_mem_nhds ht0b, ?_⟩
    intro t ⟨ht1, ht2⟩
    exact ⟨ht2.1, ht1⟩
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ : ℝ³ => max M 0) ?_ ?_ ?_ ?_
  · filter_upwards [hmem] with t ht
    have hslice : Continuous (fun x : ℝ³ => ‖v x t‖ ^ 2) :=
      (continuousOn_univ.mp (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ _, ht.1, lt_trans ht.2 hbT⟩)).continuousOn).norm.pow 2
    exact hslice.aestronglyMeasurable
  · filter_upwards [hmem] with t ht
    refine (ae_restrict_iff' measurableSet_unitCube).mpr (Eventually.of_forall fun x hx => ?_)
    exact (hM (x, t) ⟨hx, ht.1, ht.2.le⟩).trans (le_max_left M 0)
  · exact integrableOn_const (hs := volume_unitCube_lt_top.ne)
  · refine (ae_restrict_iff' measurableSet_unitCube).mpr (Eventually.of_forall fun x _ => ?_)
    have hct : ContinuousOn (fun t : ℝ => ‖v x t‖ ^ 2) (Ico 0 T) :=
      (hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_univ _, ht⟩)).norm.pow 2
    exact hct t₀ ht₀

private lemma hasDerivAt_energy_nonpos {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} {T : ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hp_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ E' : ℝ, HasDerivAt (fun t : ℝ => ∫ x in unitCube, ‖v x t‖ ^ 2) E' t₀ ∧ E' ≤ 0 := by
  have hopen : IsOpen (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hsub_open : (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ³ × ℝ)) ⊆ univ ×ˢ Ico 0 T :=
    Set.prod_mono Subset.rfl Ioo_subset_Ico_self
  have hv_open : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ioo (0 : ℝ) T) := hv.mono hsub_open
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
      have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self (hIcc_sub (hball_sub ht))
      have hslice : ContDiff ℝ ∞ (v · t) :=
        contDiffOn_univ.mp (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun x _ => ⟨mem_univ _, ht_ico⟩))
      exact (hslice.continuous.norm.pow 2).aestronglyMeasurable)
    (by
      have hslice : ContDiff ℝ ∞ (v · t₀) :=
        contDiffOn_univ.mp (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun x _ => ⟨mem_univ _, Ioo_subset_Ico_self ht₀⟩))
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
  refine ⟨∫ x in unitCube, F' t₀ x, hleib.2, ?_⟩
  -- Evaluate the derivative via Navier-Stokes PDE and Part 2
  have ht₀_ico : t₀ ∈ Ico 0 T := Ioo_subset_Ico_self ht₀
  have hw_smooth : ContDiff ℝ ∞ (v · t₀) :=
    contDiffOn_univ.mp (hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨mem_univ _, ht₀_ico⟩))
  have hq_smooth : ContDiff ℝ ∞ (p · t₀) :=
    contDiffOn_univ.mp (hp.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ => ⟨mem_univ _, ht₀_ico⟩))
  have hF'_eq : ∀ x : ℝ³, F' t₀ x =
      2 * (⟪v x t₀, Δ (v · t₀) x⟫_ℝ - ⟪v x t₀, gradient (p · t₀) x⟫_ℝ -
        ⟪v x t₀, fderiv ℝ (v · t₀) x (v x t₀)⟫_ℝ) := by
    intro x
    dsimp only [F']
    have hdt := (hdtV_eq x t₀ ht₀).2
    have heq := hpde x t₀ ht₀_ico
    rw [hdt] at heq
    have hsolve : dtV x t₀ = Δ (v · t₀) x - gradient (p · t₀) x - fderiv ℝ (v · t₀) x (v x t₀) := by
      have := eq_sub_of_add_eq heq
      exact this
    rw [hsolve, inner_sub_right, inner_sub_right]
  simp_rw [hF'_eq, MeasureTheory.integral_const_mul]
  have hint_lap : IntegrableOn (fun x => ⟪v x t₀, Δ (v · t₀) x⟫_ℝ) unitCube := by
    have hcont_lap : Continuous (Δ (v · t₀)) := by
      have heq : Δ (v · t₀) =
          fun x => ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ (v · t₀) z (basisVec i)) x (basisVec i) :=
        funext (laplacian_eq_sum_fderiv_partial hw_smooth)
      rw [heq]
      refine continuous_finsetSum _ fun i _ => ?_
      have hdw : ContDiff ℝ ∞ (fun z => fderiv ℝ (v · t₀) z (basisVec i)) :=
        (hw_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (hdw.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integrableOn_unitCube_of_continuous (hw_smooth.continuous.inner hcont_lap)
  have hint_grad : IntegrableOn (fun x => ⟪v x t₀, gradient (p · t₀) x⟫_ℝ) unitCube := by
    have hcont_grad : Continuous (gradient (p · t₀)) := by
      have : gradient (p · t₀) = fun x => (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ (p · t₀) x) := rfl
      rw [this]
      exact (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (hq_smooth.continuous_fderiv (by simp))
    exact integrableOn_unitCube_of_continuous (hw_smooth.continuous.inner hcont_grad)
  have hint_adv : IntegrableOn (fun x => ⟪v x t₀, fderiv ℝ (v · t₀) x (v x t₀)⟫_ℝ) unitCube :=
    integrableOn_unitCube_of_continuous
      (hw_smooth.continuous.inner ((hw_smooth.continuous_fderiv (by simp)).clm_apply hw_smooth.continuous))
  have hint_lg : IntegrableOn (fun x => ⟪v x t₀, Δ (v · t₀) x⟫_ℝ - ⟪v x t₀, gradient (p · t₀) x⟫_ℝ)
      unitCube := hint_lap.sub hint_grad
  rw [MeasureTheory.integral_sub hint_lg hint_adv,
    MeasureTheory.integral_sub hint_lap hint_grad,
    integral_unitCube_inner_gradient_eq_zero hw_smooth hq_smooth (hv_per t₀ ht₀_ico)
      (hp_per t₀ ht₀_ico) (fun x => hdiv x t₀ ht₀_ico),
    integral_unitCube_inner_advection_eq_zero hw_smooth (hv_per t₀ ht₀_ico)
      (fun x => hdiv x t₀ ht₀_ico),
    sub_zero, sub_zero]
  have hlap_np := integral_unitCube_inner_laplacian_nonpos hw_smooth (hv_per t₀ ht₀_ico)
  linarith

theorem h1_proof :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1.H3 := by
  intro u₀ _hu₀ T hT v p ⟨hpde, hdiv, hinit, hv, hp, hv_per, hp_per⟩
  let E : ℝ → ℝ := fun t => ∫ x in unitCube, ‖v x t‖ ^ 2
  refine ⟨E 0, MeasureTheory.setIntegral_nonneg measurableSet_unitCube (fun _ _ => sq_nonneg _), ?_⟩
  intro t ht
  have hcont : ContinuousOn E (Icc 0 t) :=
    (continuousOn_energy hv).mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
  have hanti : AntitoneOn E (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨E', hE', _⟩ := hasDerivAt_energy_nonpos hpde hdiv hv hp hv_per hp_per
        ⟨hs.1, lt_trans hs.2 ht.2⟩
      exact hE'.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨E', hE', hnp⟩ := hasDerivAt_energy_nonpos hpde hdiv hv hp hv_per hp_per
        ⟨hs.1, lt_trans hs.2 ht.2⟩
      rw [hE'.deriv]
      exact hnp
  exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1

end NavierStokesL2Energy

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1.H3 :=
  NavierStokesL2Energy.h1_proof
