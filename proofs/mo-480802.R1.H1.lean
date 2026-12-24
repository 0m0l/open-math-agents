import OMAReductions.R_mo_480802_R1
import Mathlib

-- Step mo-480802.R1.H1
-- Credit: @longvvy

/-!
# Prescribed closed 4-ball filling of a round 3-sphere in ℝ⁶ (`mo-480802.R1.H1`)

Given a compact smooth oriented 3-manifold `M` smoothly embedded by `f` into `ℝ⁶` whose image is a
round 3-sphere `c + r • ι '' S³` in an affine 4-plane (`r > 0`, `ι : ℝ⁴ →ₗᵢ[ℝ] ℝ⁶`), we endow the
closed unit 4-ball `D = Metric.closedBall (0 : Space 4) 1` with a `C^∞` manifold-with-boundary
structure (`ChartedSpace (EuclideanHalfSpace 4) D`, `IsManifold (𝓡∂ 4) ∞ D`) using:
- one interior translation chart `u ↦ u + 2 e₀` on `‖u‖ < 1`, and
- eight axis boundary charts `u ↦ (1 - ‖T u‖², (T u)₁, (T u)₂, (T u)₃)` on `(T u)₀ < 0`
  (where `T` swaps coordinate `0` with `k : Fin 4` and optionally flips sign).

Its boundary is `{u : D | u.val ∈ Metric.sphere 0 1}`, `g u = c + r • ι u.val` is a `C^∞`
embedding, and a constant ambient 4-form `±vol₀` (pulled back from the standard determinant on
`Space 4` along the orthogonal projection `ι.adjoint`) orients `D` and agrees with `formsM` on `S³`
by connectedness of `M ≃ₜ S³`.
-/

namespace OMA.RoundSphereFilling

open Manifold OMA.S_mo_480802
open scoped ContDiff Manifold RealInnerProductSpace Topology

section BallCharts

private noncomputable def e0 : Space 4 :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then 1 else 0)

private lemma e0_apply (i : Fin 4) : e0 i = if i = 0 then 1 else 0 := rfl

private lemma norm_sq_space4 (x : Space 4) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
  ring

private lemma abs_coord_le_norm (x : Space 4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def tailSq (x : Space 4) : ℝ :=
  (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2

private lemma continuous_tailSq : Continuous tailSq := by
  unfold tailSq
  have h1 : Continuous (fun x : Space 4 => x 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  have h2 : Continuous (fun x : Space 4 => x 2) := PiLp.continuous_apply 2 (fun _ => ℝ) 2
  have h3 : Continuous (fun x : Space 4 => x 3) := PiLp.continuous_apply 2 (fun _ => ℝ) 3
  fun_prop

private lemma contDiff_tailSq : ContDiff ℝ ∞ tailSq := by
  have h1 : ContDiff ℝ ∞ (fun x : Space 4 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Space 4 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have h3 : ContDiff ℝ ∞ (fun x : Space 4 => x 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)

private noncomputable def swapNeg (k : Fin 4) (s : Bool) : Space 4 ≃ₗᵢ[ℝ] Space 4 where
  toFun x := WithLp.toLp 2 (fun i =>
    (if i = 0 then (if s then (1 : ℝ) else -1) else 1) * x (Equiv.swap 0 k i))
  invFun y := WithLp.toLp 2 (fun i =>
    (if Equiv.swap 0 k i = 0 then (if s then (1 : ℝ) else -1) else 1) * y (Equiv.swap 0 k i))
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]
  left_inv x := by
    ext i
    change (if Equiv.swap 0 k i = 0 then (if s then (1 : ℝ) else -1) else 1) *
      ((if Equiv.swap 0 k i = 0 then (if s then (1 : ℝ) else -1) else 1) *
        x (Equiv.swap 0 k (Equiv.swap 0 k i))) = x i
    rw [Equiv.swap_apply_self]
    by_cases h : Equiv.swap 0 k i = 0
    · simp only [h, ↓reduceIte]
      cases s <;> norm_num
    · simp only [h, ↓reduceIte]
      ring
  right_inv y := by
    ext i
    change (if i = 0 then (if s then (1 : ℝ) else -1) else 1) *
      ((if Equiv.swap 0 k (Equiv.swap 0 k i) = 0 then (if s then (1 : ℝ) else -1) else 1) *
        y (Equiv.swap 0 k (Equiv.swap 0 k i))) = y i
    rw [Equiv.swap_apply_self]
    by_cases h : i = 0
    · simp only [h, ↓reduceIte]
      cases s <;> norm_num
    · simp only [h, ↓reduceIte]
      ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    have hsq : ∀ i : Fin 4,
        ((if i = 0 then (if s then (1 : ℝ) else -1) else 1) * x (Equiv.swap 0 k i)) ^ 2 =
          (x (Equiv.swap 0 k i)) ^ 2 := fun i => by
      split_ifs <;> ring
    change ∑ i : Fin 4, ((if i = 0 then (if s then (1 : ℝ) else -1) else 1) * x (Equiv.swap 0 k i)) ^ 2 =
      ∑ j : Fin 4, (x j) ^ 2
    simp_rw [hsq]
    exact Equiv.sum_comp (Equiv.swap 0 k) (fun j => (x j) ^ 2)

private lemma swapNeg_apply_zero (k : Fin 4) (s : Bool) (x : Space 4) :
    swapNeg k s x 0 = (if s then (1 : ℝ) else -1) * x k := by
  simp [swapNeg]

private noncomputable def phiInt (x : Space 4) : Space 4 := x + (2 : ℝ) • e0

private noncomputable def psiInt (z : Space 4) : Space 4 := z - (2 : ℝ) • e0

private lemma contDiff_phiInt : ContDiff ℝ ∞ phiInt :=
  contDiff_id.add contDiff_const

private lemma contDiff_psiInt : ContDiff ℝ ∞ psiInt :=
  contDiff_id.sub contDiff_const

private lemma phiInt_psiInt (z : Space 4) : phiInt (psiInt z) = z := by
  simp [phiInt, psiInt]

private lemma psiInt_phiInt (x : Space 4) : psiInt (phiInt x) = x := by
  simp [phiInt, psiInt]

private noncomputable def phiBdry (k : Fin 4) (s : Bool) (x : Space 4) : Space 4 :=
  WithLp.toLp 2 (fun i : Fin 4 =>
    if i = 0 then 1 - ‖swapNeg k s x‖ ^ 2 else swapNeg k s x i)

private noncomputable def psiBdry (k : Fin 4) (s : Bool) (z : Space 4) : Space 4 :=
  (swapNeg k s).symm
    (WithLp.toLp 2 (fun i : Fin 4 =>
      if i = 0 then -Real.sqrt (1 - z 0 - tailSq z) else z i))

private lemma contDiff_phiBdry (k : Fin 4) (s : Bool) : ContDiff ℝ ∞ (phiBdry k s) := by
  unfold phiBdry
  apply contDiff_euclidean.2
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    have hnorm : ContDiff ℝ ∞ (fun x : Space 4 => ‖swapNeg k s x‖ ^ 2) := by
      have h : (fun x : Space 4 => ‖swapNeg k s x‖ ^ 2) =
          fun x => ⟪swapNeg k s x, swapNeg k s x⟫ := by
        ext x
        rw [real_inner_self_eq_norm_sq]
      rw [h]
      exact (swapNeg k s).toContinuousLinearMap.contDiff.inner ℝ
        (swapNeg k s).toContinuousLinearMap.contDiff
    exact contDiff_const.sub hnorm
  · simp only [hi, ↓reduceIte]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (swapNeg k s).toContinuousLinearMap.contDiff

private lemma fderiv_phiBdry_zero (k : Fin 4) (s : Bool) (u : Space 4) :
    (fderiv ℝ (phiBdry k s) u u) 0 = -2 * ‖u‖ ^ 2 := by
  have hcomp : (fun x : Space 4 => phiBdry k s x 0) =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ phiBdry k s := rfl
  have hfun : (fun x : Space 4 => phiBdry k s x 0) = fun x : Space 4 => 1 - ⟪x, x⟫ := by
    ext x
    change (if (0 : Fin 4) = 0 then 1 - ‖swapNeg k s x‖ ^ 2 else swapNeg k s x 0) = _
    simp only [↓reduceIte, (swapNeg k s).norm_map, real_inner_self_eq_norm_sq]
  have hproj : (fderiv ℝ (phiBdry k s) u u) 0 =
      fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ phiBdry k s) u u := by
    have hcd : DifferentiableAt ℝ (phiBdry k s) u :=
      (contDiff_phiBdry k s).differentiable (by simp) u
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp u hcd.hasFDerivAt).fderiv
    rw [hc]
    rfl
  rw [hproj, ← hcomp, hfun]
  have hinn : HasFDerivAt (fun x : Space 4 => ⟪x, x⟫)
      (fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ (Space 4)).prod (ContinuousLinearMap.id ℝ (Space 4))) u :=
    (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  have hsub : HasFDerivAt (fun x : Space 4 => (1 : ℝ) - ⟪x, x⟫)
      (0 - fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ (Space 4)).prod (ContinuousLinearMap.id ℝ (Space 4))) u :=
    (hasFDerivAt_const (1 : ℝ) u).sub hinn
  rw [hsub.fderiv]
  simp only [sub_apply, zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, real_inner_self_eq_norm_sq]
  ring

private lemma contDiffOn_psiBdry (k : Fin 4) (s : Bool) :
    ContDiffOn ℝ ∞ (psiBdry k s) {z : Space 4 | z 0 + tailSq z < 1} := by
  unfold psiBdry
  refine (swapNeg k s).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
  apply contDiffOn_euclidean.2
  intro i
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    refine ContDiffOn.neg ?_
    intro z hz
    have hz_pos : 1 - z 0 - tailSq z ≠ 0 := by
      change z 0 + tailSq z < 1 at hz
      linarith
    have harg : ContDiff ℝ ∞ (fun w : Space 4 => 1 - w 0 - tailSq w) :=
      (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub contDiff_tailSq
    exact (harg.contDiffAt.sqrt hz_pos).contDiffWithinAt
  · simp only [hi, ↓reduceIte]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn

private lemma psiBdry_phiBdry (k : Fin 4) (s : Bool) {x : Space 4}
    (hx : swapNeg k s x 0 < 0) :
    psiBdry k s (phiBdry k s x) = x := by
  unfold psiBdry phiBdry
  set y := swapNeg k s x
  set p : Space 4 := WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then 1 - ‖y‖ ^ 2 else y i)
  have hp0 : p 0 = 1 - ‖y‖ ^ 2 := rfl
  have hp1 : p 1 = y 1 := rfl
  have hp2 : p 2 = y 2 := rfl
  have hp3 : p 3 = y 3 := rfl
  have h1 : 1 - p 0 - tailSq p = (y 0) ^ 2 := by
    have hsq := norm_sq_space4 y
    dsimp [tailSq]
    rw [hp0, hp1, hp2, hp3]
    linarith
  have hsqrt : -Real.sqrt ((y 0) ^ 2) = y 0 := by
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]
  have hy : WithLp.toLp 2 (fun i : Fin 4 =>
      if i = 0 then -Real.sqrt (1 - p 0 - tailSq p) else p i) = y := by
    ext i
    by_cases hi : i = 0
    · subst hi
      change -Real.sqrt (1 - p 0 - tailSq p) = y 0
      rw [h1, hsqrt]
    · change (if i = 0 then -Real.sqrt (1 - p 0 - tailSq p) else p i) = y i
      simp [hi, p]
  rw [hy, (swapNeg k s).symm_apply_apply]

private lemma phiBdry_psiBdry (k : Fin 4) (s : Bool) {z : Space 4}
    (hz : z 0 + tailSq z < 1) :
    phiBdry k s (psiBdry k s z) = z := by
  unfold phiBdry psiBdry
  rw [(swapNeg k s).apply_symm_apply]
  set w : Space 4 := WithLp.toLp 2 (fun i : Fin 4 =>
    if i = 0 then -Real.sqrt (1 - z 0 - tailSq z) else z i)
  have hnonneg : 0 ≤ 1 - z 0 - tailSq z := by linarith
  have hw0 : w 0 = -Real.sqrt (1 - z 0 - tailSq z) := rfl
  have hw1 : w 1 = z 1 := rfl
  have hw2 : w 2 = z 2 := rfl
  have hw3 : w 3 = z 3 := rfl
  have hw_sq : ‖w‖ ^ 2 = 1 - z 0 := by
    rw [norm_sq_space4 w, hw0, hw1, hw2, hw3, neg_sq, Real.sq_sqrt hnonneg]
    dsimp [tailSq]
    ring
  ext i
  by_cases hi : i = 0
  · subst hi
    change 1 - ‖w‖ ^ 2 = z 0
    rw [hw_sq]
    ring
  · change (if i = 0 then 1 - ‖w‖ ^ 2 else w i) = z i
    simp [w, hi]

private lemma norm_sq_psiBdry (k : Fin 4) (s : Bool) {z : Space 4} (hz : z 0 + tailSq z < 1) :
    ‖psiBdry k s z‖ ^ 2 = 1 - z 0 := by
  unfold psiBdry
  rw [(swapNeg k s).symm.norm_map, norm_sq_space4]
  have hnonneg : 0 ≤ 1 - z 0 - tailSq z := by linarith
  change (-Real.sqrt (1 - z 0 - tailSq z)) ^ 2 + ((z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2) = 1 - z 0
  rw [neg_sq, Real.sq_sqrt hnonneg]
  dsimp [tailSq]
  ring

private lemma phiBdry_mem_target (k : Fin 4) (s : Bool) {x : Space 4}
    (hx : swapNeg k s x 0 < 0) :
    phiBdry k s x 0 + tailSq (phiBdry k s x) < 1 := by
  unfold phiBdry tailSq
  change (1 - ‖swapNeg k s x‖ ^ 2) + ((swapNeg k s x 1) ^ 2 + (swapNeg k s x 2) ^ 2 + (swapNeg k s x 3) ^ 2) < 1
  have hsq := norm_sq_space4 (swapNeg k s x)
  have hpos : 0 < (swapNeg k s x 0) ^ 2 := sq_pos_of_ne_zero hx.ne
  linarith

private lemma psiBdry_mem_source (k : Fin 4) (s : Bool) {z : Space 4}
    (hz : z 0 + tailSq z < 1) :
    swapNeg k s (psiBdry k s z) 0 < 0 := by
  unfold psiBdry
  rw [(swapNeg k s).apply_symm_apply]
  change -Real.sqrt (1 - z 0 - tailSq z) < 0
  rw [neg_lt_zero]
  exact Real.sqrt_pos.mpr (by linarith)

private lemma mem_closedBall_iff_norm_le_one (x : Space 4) :
    x ∈ Metric.closedBall (0 : Space 4) 1 ↔ ‖x‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]

private abbrev D4 := Metric.closedBall (0 : Space 4) 1

private noncomputable def intChart :
    OpenPartialHomeomorph D4 (EuclideanHalfSpace 4) where
  source := {u | ‖u.val‖ < 1}
  target := {z | ‖psiInt z.val‖ < 1}
  toFun u := ⟨phiInt u.val, by
    change 0 ≤ (u.val + (2 : ℝ) • e0) 0
    have h0 : |u.val 0| ≤ ‖u.val‖ := abs_coord_le_norm u.val 0
    have hball : ‖u.val‖ ≤ 1 := (mem_closedBall_iff_norm_le_one u.val).mp u.property
    have h1 : -1 ≤ u.val 0 := (abs_le.mp (h0.trans hball)).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, ↓reduceIte, mul_one]
    linarith⟩
  invFun z := ⟨if h : ‖psiInt z.val‖ ≤ 1 then psiInt z.val else 0, by
    by_cases h : ‖psiInt z.val‖ ≤ 1
    · simp [h]
    · simp [h]⟩
  map_source' := by
    intro u hu
    change ‖psiInt (phiInt u.val)‖ < 1
    rwa [psiInt_phiInt]
  map_target' := by
    intro z hz
    change ‖psiInt z.val‖ < 1 at hz
    change ‖(if h : ‖psiInt z.val‖ ≤ 1 then psiInt z.val else 0 : Space 4)‖ < 1
    simpa [hz.le] using hz
  left_inv' := by
    intro u _
    ext1
    change (if h : ‖psiInt (phiInt u.val)‖ ≤ 1 then psiInt (phiInt u.val) else 0) = u.val
    rw [psiInt_phiInt]
    have hle : ‖u.val‖ ≤ 1 := (mem_closedBall_iff_norm_le_one u.val).mp u.property
    rw [dif_pos hle]
  right_inv' := by
    intro z hz
    change ‖psiInt z.val‖ < 1 at hz
    ext1
    change phiInt (if h : ‖psiInt z.val‖ ≤ 1 then psiInt z.val else 0) = z.val
    rw [dif_pos hz.le, phiInt_psiInt]
  open_source := (isOpen_lt continuous_norm continuous_const).preimage continuous_subtype_val
  open_target := ((isOpen_lt continuous_norm continuous_const).preimage
    contDiff_psiInt.continuous).preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp
      (contDiff_phiInt.continuous.comp continuous_subtype_val).continuousOn) _
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun z : EuclideanHalfSpace 4 =>
        if h : ‖psiInt z.val‖ ≤ 1 then psiInt z.val else 0)
        {z | ‖psiInt z.val‖ < 1} := by
      refine (contDiff_psiInt.continuous.comp continuous_subtype_val).continuousOn.congr ?_
      intro z hz
      change ‖psiInt z.val‖ < 1 at hz
      dsimp only
      rw [dif_pos hz.le]
      rfl
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _

private noncomputable def bdryChart (k : Fin 4) (s : Bool) :
    OpenPartialHomeomorph D4 (EuclideanHalfSpace 4) where
  source := {u | swapNeg k s u.val 0 < 0}
  target := {z | z.val 0 + tailSq z.val < 1}
  toFun u := ⟨phiBdry k s u.val, by
    change 0 ≤ 1 - ‖swapNeg k s u.val‖ ^ 2
    have hnorm : ‖swapNeg k s u.val‖ ≤ 1 := by
      rw [(swapNeg k s).norm_map]
      exact (mem_closedBall_iff_norm_le_one u.val).mp u.property
    nlinarith [norm_nonneg (swapNeg k s u.val)]⟩
  invFun z := ⟨if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0, by
    by_cases h : ‖psiBdry k s z.val‖ ≤ 1
    · simp [h]
    · simp [h]⟩
  map_source' := by
    intro u hu
    exact phiBdry_mem_target k s hu
  map_target' := by
    intro z hz
    change z.val 0 + tailSq z.val < 1 at hz
    have hsq : ‖psiBdry k s z.val‖ ^ 2 = 1 - z.val 0 := norm_sq_psiBdry k s hz
    have hz0 : 0 ≤ z.val 0 := z.property
    have hle : ‖psiBdry k s z.val‖ ≤ 1 := by
      nlinarith [norm_nonneg (psiBdry k s z.val)]
    change swapNeg k s (if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0) 0 < 0
    rw [dif_pos hle]
    exact psiBdry_mem_source k s hz
  left_inv' := by
    intro u hu
    change swapNeg k s u.val 0 < 0 at hu
    have hps : psiBdry k s (phiBdry k s u.val) = u.val := psiBdry_phiBdry k s hu
    have hle : ‖psiBdry k s (phiBdry k s u.val)‖ ≤ 1 := by
      rw [hps]
      exact (mem_closedBall_iff_norm_le_one u.val).mp u.property
    ext1
    change (if h : ‖psiBdry k s (phiBdry k s u.val)‖ ≤ 1 then
      psiBdry k s (phiBdry k s u.val) else 0) = u.val
    rw [dif_pos hle]
    exact hps
  right_inv' := by
    intro z hz
    change z.val 0 + tailSq z.val < 1 at hz
    have hsq : ‖psiBdry k s z.val‖ ^ 2 = 1 - z.val 0 := norm_sq_psiBdry k s hz
    have hz0 : 0 ≤ z.val 0 := z.property
    have hle : ‖psiBdry k s z.val‖ ≤ 1 := by
      nlinarith [norm_nonneg (psiBdry k s z.val)]
    ext1
    change phiBdry k s (if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0) = z.val
    rw [dif_pos hle]
    exact phiBdry_psiBdry k s hz
  open_source := by
    have hcont : Continuous (fun u : D4 => swapNeg k s u.val 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp
        ((swapNeg k s).continuous.comp continuous_subtype_val)
    exact isOpen_lt hcont continuous_const
  open_target := by
    have hcont : Continuous (fun z : EuclideanHalfSpace 4 => z.val 0 + tailSq z.val) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_subtype_val).add
        (continuous_tailSq.comp continuous_subtype_val)
    exact isOpen_lt hcont continuous_const
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp
      ((contDiff_phiBdry k s).continuous.comp continuous_subtype_val).continuousOn) _
  continuousOn_invFun := by
    have hcont0 : ContinuousOn (fun z : EuclideanHalfSpace 4 => psiBdry k s z.val)
        {z : EuclideanHalfSpace 4 | z.val 0 + tailSq z.val < 1} := by
      refine (contDiffOn_psiBdry k s).continuousOn.comp continuous_subtype_val.continuousOn ?_
      intro z hz
      exact hz
    have hcont : ContinuousOn (fun z : EuclideanHalfSpace 4 =>
        if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0)
        {z : EuclideanHalfSpace 4 | z.val 0 + tailSq z.val < 1} := by
      refine hcont0.congr ?_
      intro z hz
      change z.val 0 + tailSq z.val < 1 at hz
      have hsq : ‖psiBdry k s z.val‖ ^ 2 = 1 - z.val 0 := norm_sq_psiBdry k s hz
      have hz0 : 0 ≤ z.val 0 := z.property
      have hle : ‖psiBdry k s z.val‖ ≤ 1 := by
        nlinarith [norm_nonneg (psiBdry k s z.val)]
      dsimp only
      rw [dif_pos hle]
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _

private lemma exists_coord_ne_zero_of_not_lt_one (u : D4) (h : ¬ ‖u.val‖ < 1) :
    ∃ k : Fin 4, u.val k ≠ 0 := by
  by_contra hno
  push Not at hno
  have hzero : u.val = 0 := by
    ext i
    exact hno i
  apply h
  rw [hzero]
  norm_num

private noncomputable def pickK (u : D4) (h : ¬ ‖u.val‖ < 1) : Fin 4 :=
  Classical.choose (exists_coord_ne_zero_of_not_lt_one u h)

private noncomputable def pickS (u : D4) (h : ¬ ‖u.val‖ < 1) : Bool :=
  decide (u.val (pickK u h) < 0)

private lemma swapNeg_pick_lt_zero (u : D4) (h : ¬ ‖u.val‖ < 1) :
    swapNeg (pickK u h) (pickS u h) u.val 0 < 0 := by
  have hne : u.val (pickK u h) ≠ 0 :=
    Classical.choose_spec (exists_coord_ne_zero_of_not_lt_one u h)
  rw [swapNeg_apply_zero]
  dsimp [pickS]
  by_cases hneg : u.val (pickK u h) < 0
  · simp [hneg]
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < u.val (pickK u h) := lt_of_le_of_ne (not_lt.mp hneg) hne.symm
    linarith

private noncomputable def ballChartedSpace : ChartedSpace (EuclideanHalfSpace 4) D4 where
  atlas := insert intChart (Set.range (fun p : Fin 4 × Bool => bdryChart p.1 p.2))
  chartAt u := if h : ‖u.val‖ < 1 then intChart else bdryChart (pickK u h) (pickS u h)
  mem_chart_source u := by
    by_cases h : ‖u.val‖ < 1
    · simp only [h, ↓reduceDIte]
      exact h
    · simp only [h, ↓reduceDIte]
      exact swapNeg_pick_lt_zero u h
  chart_mem_atlas u := by
    by_cases h : ‖u.val‖ < 1
    · simp [h]
    · simp only [h, ↓reduceDIte, Set.mem_insert_iff, Set.mem_range]
      right
      exact ⟨(pickK u h, pickS u h), rfl⟩

private lemma chart_data (e : OpenPartialHomeomorph D4 (EuclideanHalfSpace 4))
    (he : e ∈ ballChartedSpace.atlas) :
    ∃ (U W : Set (Space 4)) (φ ψ : Space 4 → Space 4),
      IsOpen U ∧ IsOpen W ∧
      ContDiff ℝ ∞ φ ∧ ContDiffOn ℝ ∞ ψ W ∧
      (∀ x ∈ U, φ x ∈ W ∧ ψ (φ x) = x) ∧
      (∀ z ∈ W, ψ z ∈ U ∧ φ (ψ z) = z) ∧
      (∀ u : D4, u ∈ e.source → u.val ∈ U ∧ (e u).val = φ u.val) ∧
      (∀ z : EuclideanHalfSpace 4, z ∈ e.target → z.val ∈ W ∧ (e.symm z).val = ψ z.val) := by
  change e ∈ insert intChart (Set.range (fun p : Fin 4 × Bool => bdryChart p.1 p.2)) at he
  rcases he with rfl | ⟨⟨k, s⟩, rfl⟩
  · refine ⟨Metric.ball 0 1, {z | ‖psiInt z‖ < 1}, phiInt, psiInt,
      Metric.isOpen_ball, isOpen_lt (continuous_norm.comp contDiff_psiInt.continuous) continuous_const,
      contDiff_phiInt, contDiff_psiInt.contDiffOn, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, psiInt_phiInt x⟩
      change ‖psiInt (phiInt x)‖ < 1
      rw [psiInt_phiInt]
      simpa [Metric.mem_ball, dist_zero_right] using hx
    · intro z hz
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz, phiInt_psiInt z⟩
    · intro u hu
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right, intChart] using hu, rfl⟩
    · intro z hz
      change ‖psiInt z.val‖ < 1 at hz
      have hle : ‖psiInt z.val‖ ≤ 1 := hz.le
      refine ⟨hz, ?_⟩
      change (if h : ‖psiInt z.val‖ ≤ 1 then psiInt z.val else 0) = psiInt z.val
      dsimp only
      rw [dif_pos hle]
  · refine ⟨{x | swapNeg k s x 0 < 0}, {z | z 0 + tailSq z < 1}, phiBdry k s, psiBdry k s,
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp (swapNeg k s).continuous) continuous_const,
      isOpen_lt ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).add continuous_tailSq) continuous_const,
      contDiff_phiBdry k s, contDiffOn_psiBdry k s, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨phiBdry_mem_target k s hx, psiBdry_phiBdry k s hx⟩
    · intro z hz
      exact ⟨psiBdry_mem_source k s hz, phiBdry_psiBdry k s hz⟩
    · intro u hu
      exact ⟨hu, rfl⟩
    · intro z hz
      change z.val 0 + tailSq z.val < 1 at hz
      have hsq : ‖psiBdry k s z.val‖ ^ 2 = 1 - z.val 0 := norm_sq_psiBdry k s hz
      have hz0 : 0 ≤ z.val 0 := z.property
      have hle : ‖psiBdry k s z.val‖ ≤ 1 := by
        nlinarith [norm_nonneg (psiBdry k s z.val)]
      refine ⟨hz, ?_⟩
      change (if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0) = psiBdry k s z.val
      dsimp only
      rw [dif_pos hle]

private lemma bdryChart_data (k : Fin 4) (s : Bool) :
    let e := bdryChart k s
    let U := {x : Space 4 | swapNeg k s x 0 < 0}
    let W := {z : Space 4 | z 0 + tailSq z < 1}
    IsOpen U ∧ IsOpen W ∧
    ContDiff ℝ ∞ (phiBdry k s) ∧ ContDiffOn ℝ ∞ (psiBdry k s) W ∧
    (∀ x ∈ U, phiBdry k s x ∈ W ∧ psiBdry k s (phiBdry k s x) = x) ∧
    (∀ z ∈ W, psiBdry k s z ∈ U ∧ phiBdry k s (psiBdry k s z) = z) ∧
    (∀ u : D4, u ∈ e.source → u.val ∈ U ∧ (e u).val = phiBdry k s u.val) ∧
    (∀ z : EuclideanHalfSpace 4, z ∈ e.target → z.val ∈ W ∧ (e.symm z).val = psiBdry k s z.val) := by
  refine ⟨isOpen_lt ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp (swapNeg k s).continuous) continuous_const,
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).add continuous_tailSq) continuous_const,
    contDiff_phiBdry k s, contDiffOn_psiBdry k s, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨phiBdry_mem_target k s hx, psiBdry_phiBdry k s hx⟩
  · intro z hz
    exact ⟨psiBdry_mem_source k s hz, phiBdry_psiBdry k s hz⟩
  · intro u hu
    exact ⟨hu, rfl⟩
  · intro z hz
    change z.val 0 + tailSq z.val < 1 at hz
    have hsq : ‖psiBdry k s z.val‖ ^ 2 = 1 - z.val 0 := norm_sq_psiBdry k s hz
    have hz0 : 0 ≤ z.val 0 := z.property
    have hle : ‖psiBdry k s z.val‖ ≤ 1 := by
      nlinarith [norm_nonneg (psiBdry k s z.val)]
    refine ⟨hz, ?_⟩
    change (if h : ‖psiBdry k s z.val‖ ≤ 1 then psiBdry k s z.val else 0) = psiBdry k s z.val
    dsimp only
    rw [dif_pos hle]

private lemma isManifold_ball :
    @IsManifold ℝ _ (Space 4) _ _ (EuclideanHalfSpace 4) _ (𝓡∂ 4) ∞ D4 _ ballChartedSpace := by
  let _ := ballChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨U, W, φ, ψ, _, hW, hφ, hψ, _, _, _, hsym⟩ := chart_data e he
  obtain ⟨U', W', φ', ψ', _, _, hφ', hψ', _, _, hto', _⟩ := chart_data e' he'
  have hcomp : ContDiffOn ℝ ∞ (φ' ∘ ψ) W := hφ'.comp_contDiffOn hψ
  refine (hcomp.mono ?_).congr ?_
  · intro z hz
    obtain ⟨hz_src, hz_rng⟩ := hz
    obtain ⟨z0, hz0⟩ := hz_rng
    have hz_eq : (𝓡∂ 4).symm z = z0 := by
      rw [← hz0]
      exact (𝓡∂ 4).left_inv z0
    have hmem_tar : z0 ∈ e.target := by
      rw [← hz_eq]
      exact hz_src.1
    have hz0_val : z0.val = z := hz0
    rw [← hz0_val]
    exact (hsym z0 hmem_tar).1
  · intro z hz
    obtain ⟨hz_src, hz_rng⟩ := hz
    obtain ⟨z0, hz0⟩ := hz_rng
    have hz_eq : (𝓡∂ 4).symm z = z0 := by
      rw [← hz0]
      exact (𝓡∂ 4).left_inv z0
    have hmem_tar : z0 ∈ e.target := by
      rw [← hz_eq]
      exact hz_src.1
    have hmem_src' : e.symm z0 ∈ e'.source := by
      rw [← hz_eq]
      exact hz_src.2
    obtain ⟨_, hsym_eq⟩ := hsym z0 hmem_tar
    obtain ⟨_, hto'_eq⟩ := hto' (e.symm z0) hmem_src'
    have hz0_val : z0.val = z := hz0
    change (e' (e.symm ((𝓡∂ 4).symm z))).val = φ' (ψ z)
    rw [hz_eq, hto'_eq, hsym_eq, hz0_val]

private lemma boundary_ball :
    letI := ballChartedSpace
    (𝓡∂ 4).boundary D4 = {u : D4 | u.val ∈ Metric.sphere 0 1} := by
  let _ := ballChartedSpace
  ext u
  change (𝓡∂ 4).IsBoundaryPoint u ↔ u.val ∈ Metric.sphere 0 1
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    Set.mem_ofPred]
  rw [Metric.mem_sphere, dist_zero_right]
  have hle : ‖u.val‖ ≤ 1 := (mem_closedBall_iff_norm_le_one u.val).mp u.property
  by_cases hlt : ‖u.val‖ < 1
  · have hchart : chartAt (EuclideanHalfSpace 4) u = intChart := by
      change (if h : ‖u.val‖ < 1 then intChart else bdryChart (pickK u h) (pickS u h)) = intChart
      simp [hlt]
    have hval : (extChartAt (𝓡∂ 4) u u) 0 = u.val 0 + 2 := by
      change (chartAt (EuclideanHalfSpace 4) u u).val 0 = _
      rw [hchart]
      change (phiInt u.val) 0 = _
      simp [phiInt, e0_apply]
    have h0 : |u.val 0| ≤ ‖u.val‖ := abs_coord_le_norm u.val 0
    have h1 : -1 ≤ u.val 0 := (abs_le.mp (h0.trans hle)).1
    rw [hval]
    constructor <;> intro h <;> linarith
  · have heq : ‖u.val‖ = 1 := le_antisymm hle (not_lt.mp hlt)
    have hchart : chartAt (EuclideanHalfSpace 4) u = bdryChart (pickK u hlt) (pickS u hlt) := by
      change (if h : ‖u.val‖ < 1 then intChart else bdryChart (pickK u h) (pickS u h)) = _
      simp [hlt]
    have hval : (extChartAt (𝓡∂ 4) u u) 0 = 1 - ‖u.val‖ ^ 2 := by
      change (chartAt (EuclideanHalfSpace 4) u u).val 0 = _
      rw [hchart]
      change (phiBdry (pickK u hlt) (pickS u hlt) u.val) 0 = _
      unfold phiBdry
      change 1 - ‖swapNeg (pickK u hlt) (pickS u hlt) u.val‖ ^ 2 = _
      rw [(swapNeg _ _).norm_map]
    rw [hval, heq]
    norm_num

end BallCharts

section EmbeddingAndForms

private lemma adjoint_comp_linearIsometry (ι : Space 4 →ₗᵢ[ℝ] Ambient) (u : Space 4) :
    ι.toContinuousLinearMap.adjoint (ι u) = u := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact ι.inner_map_map u v

private lemma isSmoothEmbedding_g
    (c : Ambient) (r : ℝ) (hr : 0 < r) (ι : Space 4 →ₗᵢ[ℝ] Ambient) :
    letI := ballChartedSpace
    IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ (fun u : D4 => c + r • ι u.val) := by
  let _ := ballChartedSpace
  have _ := isManifold_ball
  let g : D4 → Ambient := fun u => c + r • ι u.val
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun u : Space 4 => c + r • ι u) :=
      Continuous.add continuous_const (Continuous.const_smul ι.continuous r)
    exact h1.comp continuous_subtype_val
  have hg_emb : Topology.IsEmbedding g := by
    let L : Ambient → Space 4 := fun y => r⁻¹ • ι.toContinuousLinearMap.adjoint (y - c)
    have hL_cont : Continuous L :=
      Continuous.const_smul
        (ι.toContinuousLinearMap.adjoint.continuous.comp (continuous_id.sub continuous_const)) r⁻¹
    have hleft : Function.LeftInverse L (fun u : Space 4 => c + r • ι u) := by
      intro u
      dsimp [L]
      rw [add_sub_cancel_left, map_smul, adjoint_comp_linearIsometry, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    have hcomp_id : L ∘ (fun u : Space 4 => c + r • ι u) = id := funext hleft
    have hF_emb : Topology.IsEmbedding (fun u : Space 4 => c + r • ι u) :=
      ⟨Topology.IsInducing.of_comp
        (Continuous.add continuous_const (Continuous.const_smul ι.continuous r)) hL_cont
        (by rw [hcomp_id]; exact Topology.IsInducing.id),
      hleft.injective⟩
    exact hF_emb.comp Topology.IsEmbedding.subtypeVal
  refine ⟨?_, hg_emb⟩
  let K : Submodule ℝ Ambient := LinearMap.range ι.toLinearMap
  let eK : Space 4 ≃L[ℝ] K :=
    (LinearEquiv.ofInjective ι.toLinearMap ι.injective).toContinuousLinearEquiv
  let equiv : (Space 4 × ↥Kᗮ) ≃L[ℝ] Ambient :=
    (ContinuousLinearEquiv.prodCongr eK (ContinuousLinearEquiv.refl ℝ ↥Kᗮ)).trans
      (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal).toContinuousLinearEquiv
  have hequiv_fst : ∀ u : Space 4, equiv (u, 0) = ι u := by
    intro u
    change (eK u : Ambient) + ((0 : Kᗮ) : Ambient) = ι u
    simp [eK]
  refine ⟨↥Kᗮ, inferInstance, inferInstance, ?_⟩
  intro w
  let e := chartAt (EuclideanHalfSpace 4) w
  have he : e ∈ ballChartedSpace.atlas := chart_mem_atlas _ w
  obtain ⟨U, W, φ, ψ, hU, hW, hφ, hψ, hUW, hWU, hto, hsym⟩ := chart_data e he
  let A : Space 4 × ↥Kᗮ → Ambient := fun p => c + r • equiv p
  let B : Ambient → Space 4 × ↥Kᗮ := fun y => r⁻¹ • equiv.symm (y - c)
  have hAB : ∀ p, B (A p) = p := by
    intro p
    dsimp [A, B]
    rw [add_sub_cancel_left, map_smul, equiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  have hBA : ∀ y, A (B y) = y := by
    intro y
    dsimp [A, B]
    rw [map_smul, equiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      add_sub_cancel]
  have hA_cd : ContDiff ℝ ∞ A :=
    contDiff_const.add (equiv.contDiff.const_smul r)
  have hB_cd : ContDiff ℝ ∞ B :=
    (equiv.symm.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul r⁻¹
  let codChart : OpenPartialHomeomorph Ambient Ambient :=
    { source := {y : Ambient | (B y).1 ∈ U}
      target := {y : Ambient | (equiv.symm y).1 ∈ W}
      toFun := fun y => equiv (φ (B y).1, (B y).2)
      invFun := fun y => A (ψ (equiv.symm y).1, (equiv.symm y).2)
      map_source' := by
        intro y hy
        change (equiv.symm (equiv (φ (B y).1, (B y).2))).1 ∈ W
        rw [equiv.symm_apply_apply]
        exact (hUW _ hy).1
      map_target' := by
        intro y hy
        change (B (A (ψ (equiv.symm y).1, (equiv.symm y).2))).1 ∈ U
        rw [hAB]
        exact (hWU _ hy).1
      left_inv' := by
        intro y hy
        rw [equiv.symm_apply_apply]
        change A (ψ (φ (B y).1), (B y).2) = y
        rw [(hUW _ hy).2, Prod.mk.eta, hBA]
      right_inv' := by
        intro y hy
        rw [hAB]
        change equiv (φ (ψ (equiv.symm y).1), (equiv.symm y).2) = y
        rw [(hWU _ hy).2, Prod.mk.eta, equiv.apply_symm_apply]
      open_source := hU.preimage (continuous_fst.comp hB_cd.continuous)
      open_target := hW.preimage (continuous_fst.comp equiv.symm.continuous)
      continuousOn_toFun :=
        (equiv.continuous.comp ((hφ.continuous.comp (continuous_fst.comp hB_cd.continuous)).prodMk
          (continuous_snd.comp hB_cd.continuous))).continuousOn
      continuousOn_invFun := by
        have hψc : ContinuousOn (fun y : Ambient => ψ (equiv.symm y).1)
            {y : Ambient | (equiv.symm y).1 ∈ W} :=
          hψ.continuousOn.comp (continuous_fst.comp equiv.symm.continuous).continuousOn
            (fun y hy => hy)
        exact hA_cd.continuous.comp_continuousOn
          (hψc.prodMk (continuous_snd.comp equiv.symm.continuous).continuousOn) }
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas (𝓡 6) ∞ Ambient := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have h1 : ContDiff ℝ ∞ (fun y : Ambient => equiv (φ (B y).1, (B y).2)) :=
        equiv.contDiff.comp ((hφ.comp (ContDiff.fst hB_cd)).prodMk (ContDiff.snd hB_cd))
      simpa [codChart] using h1.contDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have hψ_on : ContDiffOn ℝ ∞ (fun y : Ambient => ψ (equiv.symm y).1)
          {y : Ambient | (equiv.symm y).1 ∈ W} :=
        hψ.comp (ContDiff.fst equiv.symm.contDiff).contDiffOn (fun y hy => hy)
      have h2 : ContDiffOn ℝ ∞ (fun y : Ambient => A (ψ (equiv.symm y).1, (equiv.symm y).2))
          {y : Ambient | (equiv.symm y).1 ∈ W} :=
        hA_cd.comp_contDiffOn (hψ_on.prodMk (ContDiff.snd equiv.symm.contDiff).contDiffOn)
      simpa [codChart] using h2
  have hw_src : w ∈ e.source := mem_chart_source _ w
  have hgw_src : g w ∈ codChart.source := by
    change (B (c + r • ι w.val)).1 ∈ U
    have hgw_eq : c + r • ι w.val = A (w.val, 0) := by
      dsimp [A]
      rw [hequiv_fst]
    rw [hgw_eq, hAB]
    exact (hto w hw_src).1
  refine IsImmersionAtOfComplement.mk_of_continuousAt hg_cont.continuousAt equiv e codChart
    hw_src hgw_src (IsManifold.subset_maximalAtlas (I := 𝓡∂ 4) (n := ∞) (M := D4) he) hcod_mem ?_
  intro z hz
  have hz_tar : (𝓡∂ 4).symm z ∈ e.target := by
    simpa [OpenPartialHomeomorph.extend] using hz.2
  have hz_rng : z ∈ Set.range (𝓡∂ 4) := by
    simpa [OpenPartialHomeomorph.extend] using hz.1
  obtain ⟨z0, rfl⟩ := hz_rng
  have hz0_eq : (𝓡∂ 4).symm ((𝓡∂ 4) z0) = z0 := (𝓡∂ 4).left_inv z0
  rw [hz0_eq] at hz_tar
  obtain ⟨hzW, hsym_eq⟩ := hsym z0 hz_tar
  have hgw_eq : g (e.symm z0) = A (ψ z0.val, 0) := by
    change c + r • ι (e.symm z0).val = c + r • equiv (ψ z0.val, 0)
    rw [hsym_eq, hequiv_fst]
  change codChart (g (e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) z0)))) = equiv (((𝓡∂ 4) z0), 0)
  rw [hz0_eq, hgw_eq]
  change equiv (φ (B (A (ψ z0.val, 0))).1, (B (A (ψ z0.val, 0))).2) = equiv (z0.val, 0)
  rw [hAB]
  dsimp
  rw [(hWU _ hzW).2]

private noncomputable def b3 : Module.Basis (Fin 3) ℝ (Space 3) := PiLp.basisFun 2 ℝ (Fin 3)
private noncomputable def b4 : Module.Basis (Fin 4) ℝ (Space 4) := PiLp.basisFun 2 ℝ (Fin 4)
private noncomputable def b6 : Module.Basis (Fin 6) ℝ Ambient := PiLp.basisFun 2 ℝ (Fin 6)

private lemma det_ne_zero_of_linearIndependent3
    {v : Fin 3 → Space 3} (hv : LinearIndependent ℝ v) : b3.det v ≠ 0 := by
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simp)
  exact ((Module.Basis.is_basis_iff_det b3 (v := v)).mp ⟨hv, hsp⟩).ne_zero

private lemma det_ne_zero_of_linearIndependent4
    {v : Fin 4 → Space 4} (hv : LinearIndependent ℝ v) : b4.det v ≠ 0 := by
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simp)
  exact ((Module.Basis.is_basis_iff_det b4 (v := v)).mp ⟨hv, hsp⟩).ne_zero

private lemma mfderiv_g_props
    (c : Ambient) (r : ℝ) (_hr : 0 < r) (ι : Space 4 →ₗᵢ[ℝ] Ambient)
    (hg_emb : letI := ballChartedSpace
      IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ (fun u : D4 => c + r • ι u.val))
    (w : D4) :
    letI := ballChartedSpace
    (∃ L : Space 4 ≃L[ℝ] Space 4,
      mfderiv (𝓡∂ 4) (𝓡 6) (fun u : D4 => c + r • ι u.val) w =
        (r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap) ∧
    (w ∈ (𝓡∂ 4).boundary D4 →
      ∃ normal : Space 4,
        let chartDerivative : Space 4 →L[ℝ] Space 4 :=
          mfderiv (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w : D4 → Space 4) w
        chartDerivative normal 0 < 0 ∧
        mfderiv (𝓡∂ 4) (𝓡 6) (fun u : D4 => c + r • ι u.val) w normal = r • ι w.val) := by
  classical
  let _ := ballChartedSpace
  have _ := isManifold_ball
  let g : D4 → Ambient := fun u => c + r • ι u.val
  have hmd : MDifferentiableAt (𝓡∂ 4) (𝓡 6) g w :=
    (hg_emb.contMDiff.mdifferentiable (by simp)) w
  have hmfd_fun : ∀ (e : OpenPartialHomeomorph D4 (EuclideanHalfSpace 4))
      (he_eq : e = chartAt (EuclideanHalfSpace 4) w)
      (U W : Set (Space 4)) (φ ψ : Space 4 → Space 4),
      IsOpen U → IsOpen W → ContDiff ℝ ∞ φ → ContDiffOn ℝ ∞ ψ W →
      (∀ x ∈ U, φ x ∈ W ∧ ψ (φ x) = x) →
      (∀ z ∈ W, ψ z ∈ U ∧ φ (ψ z) = z) →
      (∀ u : D4, u ∈ e.source → u.val ∈ U ∧ (e u).val = φ u.val) →
      (∀ z : EuclideanHalfSpace 4, z ∈ e.target → z.val ∈ W ∧ (e.symm z).val = ψ z.val) →
      ∃ L : Space 4 ≃L[ℝ] Space 4,
        mfderiv (𝓡∂ 4) (𝓡 6) g w = (r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap ∧
        mfderiv (𝓡∂ 4) (𝓡 6) g w (fderiv ℝ φ w.val w.val) = r • ι w.val := by
    intro e he_eq U W φ ψ hU hW hφ hψ hUW hWU hto hsym
    have hw_src : w ∈ e.source := by rw [he_eq]; exact mem_chart_source _ w
    have hwU : w.val ∈ U := (hto w hw_src).1
    have hφ_eq : (e w).val = φ w.val := (hto w hw_src).2
    have hmemW : φ w.val ∈ W := (hUW w.val hwU).1
    have hφ_diff : DifferentiableAt ℝ φ w.val := hφ.contDiffAt.differentiableAt (by simp)
    have hψ_diff : DifferentiableAt ℝ ψ (φ w.val) :=
      (hψ.contDiffAt (hW.mem_nhds hmemW)).differentiableAt (by simp)
    have h_id1 : (ψ ∘ φ) =ᶠ[𝓝 w.val] id := by
      filter_upwards [hU.mem_nhds hwU] with x hx
      exact (hUW x hx).2
    have h_id2 : (φ ∘ ψ) =ᶠ[𝓝 (φ w.val)] id := by
      filter_upwards [hW.mem_nhds hmemW] with z hz
      exact (hWU z hz).2
    have hcomp1 : (fderiv ℝ ψ (φ w.val)).comp (fderiv ℝ φ w.val) =
        ContinuousLinearMap.id ℝ (Space 4) := by
      rw [← fderiv_comp _ hψ_diff hφ_diff, h_id1.fderiv_eq, fderiv_id]
    have hcomp2 : (fderiv ℝ φ w.val).comp (fderiv ℝ ψ (φ w.val)) =
        ContinuousLinearMap.id ℝ (Space 4) := by
      have hψ_eq : ψ (φ w.val) = w.val := (hUW w.val hwU).2
      have hφ_diff' : DifferentiableAt ℝ φ (ψ (φ w.val)) := by rw [hψ_eq]; exact hφ_diff
      have hc := fderiv_comp (φ w.val) hφ_diff' hψ_diff
      rw [h_id2.fderiv_eq, fderiv_id] at hc
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun T : Space 4 →L[ℝ] Space 4 => T v) hc.symm
      change (fderiv ℝ φ (ψ (φ w.val))) ((fderiv ℝ ψ (φ w.val)) v) = v at hv
      rw [hψ_eq] at hv
      exact hv
    let L : Space 4 ≃L[ℝ] Space 4 :=
      { toLinearMap := (fderiv ℝ ψ (φ w.val)).toLinearMap
        invFun := fderiv ℝ φ w.val
        left_inv := fun v => congrArg (fun T : Space 4 →L[ℝ] Space 4 => T v) hcomp2
        right_inv := fun v => congrArg (fun T : Space 4 →L[ℝ] Space 4 => T v) hcomp1
        continuous_toFun := (fderiv ℝ ψ (φ w.val)).continuous
        continuous_invFun := (fderiv ℝ φ w.val).continuous }
    have hge_ev : (g ∘ (extChartAt (𝓡∂ 4) w).symm) =ᶠ[𝓝[Set.range (𝓡∂ 4)] (extChartAt (𝓡∂ 4) w w)]
        (fun z => c + r • ι (ψ z)) := by
      have htar_nhds : (extChartAt (𝓡∂ 4) w).target ∈ 𝓝[Set.range (𝓡∂ 4)] (extChartAt (𝓡∂ 4) w w) :=
        extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) w
      filter_upwards [htar_nhds] with z hz
      have hz_rng : z ∈ Set.range (𝓡∂ 4) := (extChartAt_target_subset_range (I := 𝓡∂ 4) w) hz
      obtain ⟨z0, rfl⟩ := hz_rng
      have hz0_tar : z0 ∈ e.target := by
        have h1 : (𝓡∂ 4).symm ((𝓡∂ 4) z0) ∈ (chartAt (EuclideanHalfSpace 4) w).target := hz.2
        rw [← he_eq, (𝓡∂ 4).left_inv z0] at h1
        exact h1
      have hsym_eq := (hsym z0 hz0_tar).2
      change g ((chartAt (EuclideanHalfSpace 4) w).symm ((𝓡∂ 4).symm ((𝓡∂ 4) z0))) =
        c + r • ι (ψ z0.val)
      rw [← he_eq, (𝓡∂ 4).left_inv z0]
      change c + r • ι (e.symm z0).val = c + r • ι (ψ z0.val)
      rw [hsym_eq]
    have hf_eq : mfderiv (𝓡∂ 4) (𝓡 6) g w =
        (r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap := by
      have hext_eq : extChartAt (𝓡∂ 4) w w = φ w.val := by
        change (chartAt (EuclideanHalfSpace 4) w w).val = φ w.val
        rw [← he_eq]
        exact hφ_eq
      have hG_has : HasFDerivAt (fun z : Space 4 => c + r • ι (ψ z))
          ((r • ι.toContinuousLinearMap).comp (fderiv ℝ ψ (φ w.val))) (φ w.val) := by
        have h1 : (fun z : Space 4 => c + r • ι (ψ z)) =
            (fun z : Space 4 => c + (r • ι.toContinuousLinearMap) (ψ z)) := rfl
        rw [h1]
        exact ((r • ι.toContinuousLinearMap).hasFDerivAt.comp (φ w.val) hψ_diff.hasFDerivAt).const_add c
      have hG_within : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 4) (𝓡 6) w g)
          ((r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap)
          (Set.range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) w w) := by
        have hge_at : g ((extChartAt (𝓡∂ 4) w).symm (extChartAt (𝓡∂ 4) w w)) =
            c + r • ι (ψ (extChartAt (𝓡∂ 4) w w)) :=
          hge_ev.self_of_nhdsWithin (Set.mem_range_self _)
        have hG_w := hG_has.hasFDerivWithinAt (s := Set.range (𝓡∂ 4))
        nth_rw 2 [← hext_eq] at hG_w
        change HasFDerivWithinAt (fun z => c + r • ι (ψ z))
          ((r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap)
          (Set.range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) w w) at hG_w
        exact hG_w.congr_of_eventuallyEq hge_ev hge_at
      have h_has : HasMFDerivAt (𝓡∂ 4) (𝓡 6) g w
          ((r • ι.toContinuousLinearMap).comp L.toContinuousLinearMap) :=
        ⟨hmd.continuousAt, hG_within⟩
      exact h_has.mfderiv
    refine ⟨L, hf_eq, ?_⟩
    rw [hf_eq]
    change (r • ι.toContinuousLinearMap) (fderiv ℝ ψ (φ w.val) (fderiv ℝ φ w.val w.val)) = r • ι w.val
    have hn : fderiv ℝ ψ (φ w.val) (fderiv ℝ φ w.val w.val) = w.val :=
      congrArg (fun T : Space 4 →L[ℝ] Space 4 => T w.val) hcomp1
    rw [hn]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨U, W, φ, ψ, hU, hW, hφ, hψ, hUW, hWU, hto, hsym⟩ :=
      chart_data (chartAt (EuclideanHalfSpace 4) w) (chart_mem_atlas _ w)
    obtain ⟨L, hL, _⟩ := hmfd_fun _ rfl U W φ ψ hU hW hφ hψ hUW hWU hto hsym
    exact ⟨L, hL⟩
  · intro hw_bdry
    have hw_sph : w.val ∈ Metric.sphere 0 1 := by
      rw [boundary_ball] at hw_bdry
      exact hw_bdry
    have hnorm1 : ‖w.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hnlt : ¬ ‖w.val‖ < 1 := by linarith
    have hchart : bdryChart (pickK w hnlt) (pickS w hnlt) = chartAt (EuclideanHalfSpace 4) w := by
      change bdryChart (pickK w hnlt) (pickS w hnlt) =
        if h : ‖w.val‖ < 1 then intChart else bdryChart (pickK w h) (pickS w h)
      simp [hnlt]
    obtain ⟨hU, hW, hφ, hψ, hUW, hWU, hto, hsym⟩ :=
      bdryChart_data (pickK w hnlt) (pickS w hnlt)
    obtain ⟨L, _, hnorm_eq⟩ := hmfd_fun _ hchart _ _ _ _ hU hW hφ hψ hUW hWU hto hsym
    let normal : Space 4 := fderiv ℝ (phiBdry (pickK w hnlt) (pickS w hnlt)) w.val w.val
    refine ⟨normal, ?_, hnorm_eq⟩
    have hchart_id : (mfderiv (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w : D4 → Space 4) w : Space 4 →L[ℝ] Space 4) =
        ContinuousLinearMap.id ℝ (Space 4) := by
      have hmd_ext : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w : D4 → Space 4) w :=
        (contMDiffAt_extChartAt (I := 𝓡∂ 4) (x := w) (n := ∞)).mdifferentiableAt (by simp)
      have h_id_ev : writtenInExtChartAt (𝓡∂ 4) (𝓡 4) w (extChartAt (𝓡∂ 4) w : D4 → Space 4) =ᶠ[𝓝[Set.range (𝓡∂ 4)] (extChartAt (𝓡∂ 4) w w)] id := by
        filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) w] with z hz
        exact (extChartAt (𝓡∂ 4) w).right_inv hz
      have h_w : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 4) (𝓡 4) w (extChartAt (𝓡∂ 4) w : D4 → Space 4))
          (ContinuousLinearMap.id ℝ (Space 4)) (Set.range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) w w) :=
        ((hasFDerivAt_id (extChartAt (𝓡∂ 4) w w)).hasFDerivWithinAt).congr_of_eventuallyEq
          h_id_ev (h_id_ev.self_of_nhdsWithin (Set.mem_range_self _))
      have h_has : HasMFDerivAt (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) w : D4 → Space 4) w
          (ContinuousLinearMap.id ℝ (Space 4)) := ⟨hmd_ext.continuousAt, h_w⟩
      exact h_has.mfderiv
    dsimp only
    rw [hchart_id, ContinuousLinearMap.id_apply]
    dsimp [normal]
    rw [fderiv_phiBdry_zero, hnorm1]
    norm_num

private lemma continuous_alternating_ambient (eta : AmbientForm 4) :
    Continuous (fun v : Fin 4 → Ambient => eta v) := by
  have hexp : ∀ v : Fin 4 → Ambient,
      eta v = ∑ g : Fin 4 → Fin 6, (∏ i : Fin 4, v i (g i)) * eta (fun i => b6 (g i)) := by
    intro v
    have hrep : (fun i : Fin 4 => ∑ j ∈ (Finset.univ : Finset (Fin 6)), (v i j) • b6 j) = v := by
      ext i k
      exact congrArg (fun x : Ambient => x k) (b6.sum_repr (v i))
    conv_lhs => rw [← hrep]
    change eta.toMultilinearMap (fun i : Fin 4 => ∑ j ∈ Finset.univ, v i j • b6 j) = _
    rw [MultilinearMap.map_sum_finset, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl
  have hexp_fun : (fun v : Fin 4 → Ambient => eta v) =
      fun v : Fin 4 → Ambient => ∑ g : Fin 4 → Fin 6, (∏ i : Fin 4, v i (g i)) * eta (fun i => b6 (g i)) :=
    funext hexp
  rw [hexp_fun]
  refine continuous_finsetSum _ fun g _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  exact (PiLp.continuous_apply 2 (fun _ => ℝ) (g i)).comp (continuous_apply i)

private lemma alternating_eq_smul_b3 (eta : AlternatingMap ℝ (Space 3) ℝ (Fin 3))
    (frame : Fin 3 → Space 3) :
    eta frame = eta b3 * b3.det frame := by
  have h := eta.eq_smul_basis_det b3
  have h1 := congrArg (fun f : AlternatingMap ℝ (Space 3) ℝ (Fin 3) => f frame) h
  simpa [AlternatingMap.smul_apply, smul_eq_mul] using h1

private lemma alternating_comp_eq_det_mul (eta : AlternatingMap ℝ (Space 3) ℝ (Fin 3))
    (L : Space 3 →ₗ[ℝ] Space 3) :
    eta.compLinearMap L b3 = L.det * eta b3 := by
  have h := eta.eq_smul_basis_det b3
  have h1 := congrArg (fun f : AlternatingMap ℝ (Space 3) ℝ (Fin 3) => f.compLinearMap L b3) h
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
    Module.Basis.det_apply] at h1
  have hdet : (b3.toMatrix fun i => L (b3 i)).det = L.det := by
    rw [← LinearMap.det_toMatrix b3 L]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix, LinearMap.toMatrix_apply]
  rw [hdet, mul_comm (eta b3)] at h1
  exact h1

private lemma linearIndependent_cons_ortho {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) {v : Fin n → E}
    (hv : LinearIndependent ℝ v) (horth : ∀ i, ⟪u, v i⟫ = 0) :
    LinearIndependent ℝ (Fin.cons u v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : c 0 * ⟪u, u⟫ = 0 := by
    have h1 := congrArg (fun w => ⟪u, w⟫) hc
    simp only [inner_zero_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      inner_add_right, inner_smul_right, inner_sum, horth, mul_zero, Finset.sum_const_zero,
      add_zero] at h1
    exact h1
  have hc0' : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right (inner_self_ne_zero.mpr hu)
  have hrest : ∑ i : Fin n, c i.succ • v i = 0 := by
    simpa [Fin.sum_univ_succ, hc0'] using hc
  have hci := (Fintype.linearIndependent_iff.mp hv) (fun i => c i.succ) hrest
  intro i
  cases i using Fin.cases with
  | zero => exact hc0'
  | succ i => exact hci i

private lemma mfderiv_injective_of_isImmersion
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {f : M → Ambient} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f) (x : M) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 6) f x) := by
  obtain ⟨F, _, _, himm⟩ := hf.isImmersion
  let himmx := himm x
  let equiv := himmx.equiv
  have hEq := himmx.writtenInCharts
  let dom := himmx.domChart
  let cod := himmx.codChart
  have hx_dom : x ∈ dom.source := himmx.mem_domChart_source
  have hfx_cod : f x ∈ cod.source := himmx.mem_codChart_source
  have hdom_mem := himmx.domChart_mem_maximalAtlas
  have hcod_mem := himmx.codChart_mem_maximalAtlas
  have hψ_md : MDifferentiableAt (𝓡 3) (𝓡 3) dom x :=
    (contMDiffAt_of_mem_maximalAtlas hdom_mem hx_dom).mdifferentiableAt (by simp)
  have hcod_md : MDifferentiableAt (𝓡 6) (𝓡 6) cod (f x) :=
    (contMDiffAt_of_mem_maximalAtlas hcod_mem hfx_cod).mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt (𝓡 3) (𝓡 6) f x :=
    (hf.contMDiff.mdifferentiable (by simp)) x
  have hdom_inv : MDifferentiableAt (𝓡 3) (𝓡 3) dom.symm (dom x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hdom_mem (dom.map_source hx_dom)).mdifferentiableAt (by simp)
  have h_eq_nhds : (cod ∘ f ∘ dom.symm) =ᶠ[𝓝 (dom x)] (equiv ∘ (·, (0 : F))) := by
    have htar : (dom.extend (𝓡 3)).target ∈ 𝓝 (dom x) := by
      simpa [OpenPartialHomeomorph.extend] using dom.open_target.mem_nhds (dom.map_source hx_dom)
    filter_upwards [htar] with z hz
    exact hEq hz
  have hf_comp : mfderiv (𝓡 3) (𝓡 6) (cod ∘ f ∘ dom.symm) (dom x) =
      equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Space 3) F) := by
    rw [mfderiv_eq_fderiv, h_eq_nhds.fderiv_eq]
    have h1 : (equiv ∘ (·, (0 : F))) =
        ⇑(equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Space 3) F)) := rfl
    rw [h1, ContinuousLinearMap.fderiv]
  have hchain : mfderiv (𝓡 3) (𝓡 6) (cod ∘ f ∘ dom.symm) (dom x) =
      (mfderiv (𝓡 6) (𝓡 6) cod (f x)).comp
        ((mfderiv (𝓡 3) (𝓡 6) f x).comp (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x))) := by
    have hdom_eq : dom.symm (dom x) = x := dom.left_inv hx_dom
    have hf_md' : MDifferentiableAt (𝓡 3) (𝓡 6) f (dom.symm (dom x)) := by rwa [hdom_eq]
    have hcod_md' : MDifferentiableAt (𝓡 6) (𝓡 6) cod ((f ∘ dom.symm) (dom x)) := by
      change MDifferentiableAt (𝓡 6) (𝓡 6) cod (f (dom.symm (dom x)))
      rwa [hdom_eq]
    have h1 := HasMFDerivAt.comp (dom x) hf_md'.hasMFDerivAt hdom_inv.hasMFDerivAt
    have h2 := HasMFDerivAt.comp (dom x) hcod_md'.hasMFDerivAt h1
    have hmf := h2.mfderiv
    change mfderiv (𝓡 3) (𝓡 6) (cod ∘ f ∘ dom.symm) (dom x) =
      (mfderiv (𝓡 6) (𝓡 6) cod ((f ∘ dom.symm) (dom x))).comp
        ((mfderiv (𝓡 3) (𝓡 6) f (dom.symm (dom x))).comp (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x))) at hmf
    have h_f_eq : (f ∘ dom.symm) (dom x) = f x := by simp [hdom_eq]
    rw [h_f_eq, hdom_eq] at hmf
    exact hmf
  rw [hchain] at hf_comp
  have hinj_lhs : Function.Injective
      ((mfderiv (𝓡 6) (𝓡 6) cod (f x)).comp
        ((mfderiv (𝓡 3) (𝓡 6) f x).comp (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x)))) := by
    rw [hf_comp]
    exact equiv.injective.comp (fun a b h => (Prod.mk.inj h).1)
  have hsurj_dom_symm : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x)) := by
    have h_dom_inv : (dom.symm ∘ dom) =ᶠ[𝓝 x] id := by
      filter_upwards [dom.open_source.mem_nhds hx_dom] with y hy
      exact dom.left_inv hy
    have h_comp_id : (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x)).comp (mfderiv (𝓡 3) (𝓡 3) dom x) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) := by
      rw [← mfderiv_comp x hdom_inv hψ_md]
      have : mfderiv (𝓡 3) (𝓡 3) (dom.symm ∘ dom) x = mfderiv (𝓡 3) (𝓡 3) id x :=
        Filter.EventuallyEq.mfderiv_eq h_dom_inv
      rw [this, mfderiv_id]
    intro v
    exact ⟨mfderiv (𝓡 3) (𝓡 3) dom x v,
      congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x => T v) h_comp_id⟩
  have hinj_comp : Function.Injective ((mfderiv (𝓡 6) (𝓡 6) cod (f x)).comp (mfderiv (𝓡 3) (𝓡 6) f x)) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := hsurj_dom_symm a
    obtain ⟨b', rfl⟩ := hsurj_dom_symm b
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) dom.symm (dom x)) (hinj_lhs hab)
  exact Function.Injective.of_comp hinj_comp

private lemma mfderiv_R3_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    {f : M → Ambient} {x : M} (hmd : MDifferentiableAt (𝓡 3) (𝓡 6) f x)
    (hdiff : DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x)) :
    mfderiv (𝓡 3) (𝓡 6) f x = fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x) := by
  have h_w : HasFDerivWithinAt (writtenInExtChartAt (𝓡 3) (𝓡 6) x f)
      (fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x))
      (Set.range (𝓡 3)) (extChartAt (𝓡 3) x x) :=
    hdiff.hasFDerivAt.hasFDerivWithinAt
  have h_has : HasMFDerivAt (𝓡 3) (𝓡 6) f x
      (fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x x)) :=
    ⟨hmd.continuousAt, h_w⟩
  exact h_has.mfderiv

private lemma tx_range_ortho {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M] {f : M → Ambient} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {c : Ambient} {r : ℝ} (hr : 0 < r) {ι : Space 4 →ₗᵢ[ℝ] Ambient}
    (hrange : Set.range f = (fun u : Space 4 => c + r • ι u) '' Metric.sphere 0 1)
    (x : M) (v : Space 3) :
    let P := ι.toContinuousLinearMap.adjoint
    let u := r⁻¹ • P (f x - c)
    ι (P (mfderiv (𝓡 3) (𝓡 6) f x v)) = mfderiv (𝓡 3) (𝓡 6) f x v ∧
    ⟪u, P (mfderiv (𝓡 3) (𝓡 6) f x v)⟫ = 0 := by
  let P := ι.toContinuousLinearMap.adjoint
  let u_of : Ambient → Space 4 := fun y => r⁻¹ • P (y - c)
  let u := u_of (f x)
  have hP_iota : ∀ w : Space 4, P (ι w) = w := adjoint_comp_linearIsometry ι
  let e := extChartAt (𝓡 3) x
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 6) f x := (hf.contMDiff.mdifferentiable (by simp)) x
  have hf_cd : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 6) ∞ f x := hf.contMDiff x
    have h2 : ContMDiffAt (𝓡 3) (𝓡 6) ∞ (f ∘ e.symm) (e x) := by
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm (e x) :=
        (contMDiffOn_extChartAt_symm (I := 𝓡 3) x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      exact h1.comp_of_eq hs (e.left_inv (mem_extChartAt_source x))
    exact contMDiffAt_iff_contDiffAt.mp h2
  have hf_diff : DifferentiableAt ℝ (f ∘ e.symm) (e x) := hf_cd.differentiableAt (by simp)
  have htar : e.target ∈ 𝓝 (e x) := (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have h_range_ev : (fun z => ι (P (f (e.symm z) - c)) - (f (e.symm z) - c)) =ᶠ[𝓝 (e x)]
      fun _ => (0 : Ambient) := by
    filter_upwards [htar] with z _
    have hz_img : f (e.symm z) ∈ (fun w : Space 4 => c + r • ι w) '' Metric.sphere 0 1 := by
      rw [← hrange]
      exact Set.mem_range_self _
    obtain ⟨w, _, hw⟩ := hz_img
    simp only [← hw, add_sub_cancel_left, map_smul, hP_iota, sub_self]
  have h_norm_ev : (fun z => ⟪u_of (f (e.symm z)), u_of (f (e.symm z))⟫) =ᶠ[𝓝 (e x)]
      fun _ => (1 : ℝ) := by
    filter_upwards [htar] with z _
    have hz_img : f (e.symm z) ∈ (fun w : Space 4 => c + r • ι w) '' Metric.sphere 0 1 := by
      rw [← hrange]
      exact Set.mem_range_self _
    obtain ⟨w, hw_sph, hw⟩ := hz_img
    have huw : u_of (f (e.symm z)) = w := by
      dsimp [u_of]
      rw [← hw, add_sub_cancel_left, map_smul, hP_iota, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [huw, real_inner_self_eq_norm_sq]
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    rw [hw1, one_pow]
  have h_diff_r : fderiv ℝ (fun z => ι (P (f (e.symm z) - c)) - (f (e.symm z) - c)) (e x) = 0 := by
    rw [h_range_ev.fderiv_eq, (hasFDerivAt_const (0 : Ambient) (e x)).fderiv]
  have h_r1 : HasFDerivAt (fun z => ι (P (f (e.symm z) - c)) - (f (e.symm z) - c))
      ((ι.toContinuousLinearMap.comp P).comp (fderiv ℝ (f ∘ e.symm) (e x)) -
        fderiv ℝ (f ∘ e.symm) (e x)) (e x) := by
    have h1 : HasFDerivAt (fun z => f (e.symm z) - c) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
      hf_diff.hasFDerivAt.sub_const c
    exact ((ι.toContinuousLinearMap.comp P).hasFDerivAt.comp (e x) h1).sub h1
  have h_eq1 : (ι.toContinuousLinearMap.comp P).comp (fderiv ℝ (f ∘ e.symm) (e x)) =
      fderiv ℝ (f ∘ e.symm) (e x) := sub_eq_zero.mp (h_r1.fderiv.symm.trans h_diff_r)
  have h_u_has : HasFDerivAt (fun z => u_of (f (e.symm z)))
      ((r⁻¹ • P).comp (fderiv ℝ (f ∘ e.symm) (e x))) (e x) := by
    have h1 : HasFDerivAt (fun z => f (e.symm z) - c) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
      hf_diff.hasFDerivAt.sub_const c
    exact (r⁻¹ • P).hasFDerivAt.comp (e x) h1
  have h_n_has : HasFDerivAt (fun z => ⟪u_of (f (e.symm z)), u_of (f (e.symm z))⟫)
      (fderivInnerCLM ℝ (u, u) ∘L
        (((r⁻¹ • P).comp (fderiv ℝ (f ∘ e.symm) (e x))).prod
          ((r⁻¹ • P).comp (fderiv ℝ (f ∘ e.symm) (e x))))) (e x) := by
    have h0 : u_of (f (e.symm (e x))) = u := by
      dsimp [u, u_of]
      rw [e.left_inv (mem_extChartAt_source x)]
    have hinn := h_u_has.inner ℝ h_u_has
    rw [h0] at hinn
    exact hinn
  have h_n_zero : fderiv ℝ (fun z => ⟪u_of (f (e.symm z)), u_of (f (e.symm z))⟫) (e x) = 0 := by
    rw [h_norm_ev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) (e x)).fderiv]
  have h_n_eq := h_n_has.fderiv.symm.trans h_n_zero
  rw [mfderiv_R3_eq hmd hf_diff]
  change ι (P (fderiv ℝ (f ∘ e.symm) (e x) v)) = fderiv ℝ (f ∘ e.symm) (e x) v ∧
    ⟪u, P (fderiv ℝ (f ∘ e.symm) (e x) v)⟫ = 0
  constructor
  · exact congrArg (fun T : Space 3 →L[ℝ] Ambient => T v) h_eq1
  · have hv0 := congrArg (fun T : Space 3 →L[ℝ] ℝ => T v) h_n_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_apply, zero_apply] at hv0
    have hr0 : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    have hsum : r⁻¹ * ⟪u, P (fderiv ℝ (f ∘ e.symm) (e x) v)⟫ +
        r⁻¹ * ⟪u, P (fderiv ℝ (f ∘ e.symm) (e x) v)⟫ = 0 := by
      simpa [inner_smul_right, inner_smul_left, real_inner_comm] using hv0
    have hmul : r⁻¹ * (2 * ⟪u, P (fderiv ℝ (f ∘ e.symm) (e x) v)⟫) = 0 := by linarith
    have h2 : 2 * ⟪u, P (fderiv ℝ (f ∘ e.symm) (e x) v)⟫ = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hr0
    linarith

private lemma connected_of_sphere_homeo {M : Type} [TopologicalSpace M]
    {f : M → Ambient} (hf_emb : Topology.IsEmbedding f)
    {c : Ambient} {r : ℝ} (hr : 0 < r) {ι : Space 4 →ₗᵢ[ℝ] Ambient}
    (hrange : Set.range f = (fun u : Space 4 => c + r • ι u) '' Metric.sphere 0 1) :
    ConnectedSpace M := by
  let P := ι.toContinuousLinearMap.adjoint
  let u_of : Ambient → Space 4 := fun y => r⁻¹ • P (y - c)
  have hP_iota : ∀ v : Space 4, P (ι v) = v := adjoint_comp_linearIsometry ι
  have h_rank : 1 < Module.rank ℝ (Space 4) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h_sph_conn : IsConnected (Metric.sphere (0 : Space 4) 1) :=
    isConnected_sphere h_rank 0 zero_le_one
  let F0 : Metric.sphere (0 : Space 4) 1 → Set.range f :=
    fun v => ⟨c + r • ι v.val, by
      have hv : c + r • ι v.val ∈ (fun w : Space 4 => c + r • ι w) '' Metric.sphere 0 1 :=
        ⟨v.val, v.property, rfl⟩
      rwa [← hrange] at hv⟩
  let G0 : Set.range f → Metric.sphere (0 : Space 4) 1 :=
    fun y => ⟨u_of y.val, by
      have hy : y.val ∈ (fun w : Space 4 => c + r • ι w) '' Metric.sphere 0 1 :=
        hrange ▸ y.property
      obtain ⟨w, hw, hwy⟩ := hy
      have heq : u_of y.val = w := by
        dsimp [u_of]
        rw [← hwy, add_sub_cancel_left, map_smul, hP_iota, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rwa [heq]⟩
  let h_sph_rng : Metric.sphere (0 : Space 4) 1 ≃ₜ Set.range f :=
    { toFun := F0
      invFun := G0
      left_inv := fun v => by
        ext1
        dsimp [F0, G0, u_of]
        rw [add_sub_cancel_left, map_smul, hP_iota, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun y => by
        ext1
        have hy : y.val ∈ (fun w : Space 4 => c + r • ι w) '' Metric.sphere 0 1 :=
          hrange ▸ y.property
        obtain ⟨w, _, hwy⟩ := hy
        dsimp [F0, G0, u_of]
        rw [← hwy, add_sub_cancel_left, map_smul, map_smul, hP_iota, smul_smul,
          mul_inv_cancel₀ hr.ne', one_smul, map_smul]
      continuous_toFun :=
        (Continuous.add continuous_const
          (Continuous.const_smul (ι.continuous.comp continuous_subtype_val) r)).subtype_mk _
      continuous_invFun :=
        (Continuous.const_smul
          (P.continuous.comp (continuous_subtype_val.sub continuous_const)) r⁻¹).subtype_mk _ }
  let h_M_rng : M ≃ₜ Set.range f := hf_emb.toHomeomorph
  let h_M_sph : M ≃ₜ Metric.sphere (0 : Space 4) 1 := h_M_rng.trans h_sph_rng.symm
  have hne : Nonempty M := ⟨h_M_sph.symm ⟨e0, by
    rw [Metric.mem_sphere, dist_zero_right]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_space4]
    simp [e0_apply]⟩⟩
  have h_sph_cs : ConnectedSpace (Metric.sphere (0 : Space 4) 1) :=
    Subtype.connectedSpace h_sph_conn
  have hpre : IsPreconnected (Set.univ : Set M) := by
    let _ := h_sph_cs
    have himg : h_M_sph.symm '' Set.univ = Set.univ := by
      rw [Set.image_univ]
      exact h_M_sph.symm.surjective.range_eq
    rw [← himg]
    exact isPreconnected_univ.image h_M_sph.symm h_M_sph.symm.continuous.continuousOn
  exact { isPreconnected_univ := hpre, toNonempty := hne }

private lemma rho_continuous {M : Type} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M] {f : M → Ambient} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f)
    {formsM : M → AmbientForm 3} (ho : Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM)
    {r : ℝ} (ι : Space 4 →ₗᵢ[ℝ] Ambient)
    (u : M → Space 4) (hu_cont : Continuous u)
    (vol0 : AmbientForm 4)
    (α β : M → ℝ)
    (hα_def : ∀ x, α x = formsM x (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i)))
    (hβ_def : ∀ x, β x = vol0 (Fin.cons (r • ι (u x)) (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i))))
    (hβ_ne : ∀ x, β x ≠ 0) :
    Continuous (fun x => α x / β x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let e₀ := extChartAt (𝓡 3) x₀
  have hU₀_open : IsOpen e₀.source := isOpen_extChartAt_source x₀
  have hT₀_open : IsOpen e₀.target := isOpen_extChartAt_target x₀
  have hx₀_mem : x₀ ∈ e₀.source := mem_extChartAt_source x₀
  have hf_md : ∀ x : M, MDifferentiableAt (𝓡 3) (𝓡 6) f x :=
    fun x => (hf.contMDiff.mdifferentiable (by simp)) x
  have hf₀_md : ContMDiffOn (𝓡 3) (𝓡 6) ∞ (f ∘ e₀.symm) e₀.target :=
    hf.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 3) x₀)
  have hf₀_cd : ContDiffOn ℝ ∞ (f ∘ e₀.symm) e₀.target := by
    rwa [contMDiffOn_iff_contDiffOn] at hf₀_md
  have hG_cont : ContinuousOn (fun z => fderiv ℝ (f ∘ e₀.symm) z) e₀.target := by
    have hcd1 : ContDiffOn ℝ 1 (f ∘ e₀.symm) e₀.target := hf₀_cd.of_le (by simp)
    have hfd := hcd1.continuousOn_fderivWithin hT₀_open.uniqueDiffOn (by simp)
    refine hfd.congr ?_
    intro z hz
    exact (fderivWithin_of_isOpen hT₀_open hz).symm
  let G : M → (Space 3 →L[ℝ] Ambient) := fun x => fderiv ℝ (f ∘ e₀.symm) (e₀ x)
  have hG_contM : ContinuousOn G e₀.source :=
    hG_cont.comp (continuousOn_extChartAt (I := 𝓡 3) x₀)
      (fun x hx => (extChartAt (𝓡 3) x₀).map_source hx)
  let num : M → ℝ := fun x => formsM x (fun i => G x (b3 i))
  let den : M → ℝ := fun x => vol0 (Fin.cons (r • ι (u x)) (fun i => G x (b3 i)))
  have hnum_cont : ContinuousOn num e₀.source := by
    have h1 : ContinuousOn (fun x : M => (x, fun i : Fin 3 => G x (b3 i))) e₀.source :=
      continuousOn_id.prodMk (continuousOn_pi.mpr fun i =>
        (ContinuousLinearMap.apply ℝ Ambient (b3 i)).continuous.comp_continuousOn hG_contM)
    exact ho.1.comp_continuousOn h1
  have hden_cont : ContinuousOn den e₀.source := by
    have hcons_cont : ContinuousOn
        (fun x : M => (Fin.cons (r • ι (u x)) (fun i => G x (b3 i)) : Fin 4 → Ambient)) e₀.source := by
      rw [continuousOn_pi]
      intro i
      cases i using Fin.cases with
      | zero =>
        exact (Continuous.const_smul (ι.continuous.comp hu_cont) r).continuousOn
      | succ i =>
        exact (ContinuousLinearMap.apply ℝ Ambient (b3 i)).continuous.comp_continuousOn hG_contM
    exact (continuous_alternating_ambient vol0).comp_continuousOn hcons_cont
  have h_eq_on : Set.EqOn (fun x => α x / β x) (fun x => num x / den x) e₀.source := by
    intro x hx
    let ex := extChartAt (𝓡 3) x
    have hx_ex : x ∈ ex.source := mem_extChartAt_source x
    have h_tr1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e₀ ∘ ex.symm) (ex x) := by
      have hx' : x ∈ (chartAt (Space 3) x₀).source := by simpa [e₀] using hx
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e₀ x := contMDiffAt_extChartAt' (I := 𝓡 3) hx'
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ex.symm (ex x) :=
        (contMDiffOn_extChartAt_symm (I := 𝓡 3) x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      exact h1.comp_of_eq h2 (ex.left_inv hx_ex)
    have h_tr2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ex ∘ e₀.symm) (e₀ x) := by
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ex x := contMDiffAt_extChartAt (I := 𝓡 3) (x := x)
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e₀.symm (e₀ x) :=
        (contMDiffOn_extChartAt_symm (I := 𝓡 3) x₀).contMDiffAt
          (hT₀_open.mem_nhds (e₀.map_source hx))
      exact h1.comp_of_eq h2 (e₀.left_inv hx)
    have hd1 : DifferentiableAt ℝ (e₀ ∘ ex.symm) (ex x) :=
      (contMDiffAt_iff_contDiffAt.mp h_tr1).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (ex ∘ e₀.symm) (e₀ x) :=
      (contMDiffAt_iff_contDiffAt.mp h_tr2).differentiableAt (by simp)
    let Lx : Space 3 →L[ℝ] Space 3 := fderiv ℝ (e₀ ∘ ex.symm) (ex x)
    let Lx' : Space 3 →L[ℝ] Space 3 := fderiv ℝ (ex ∘ e₀.symm) (e₀ x)
    have hex_symm_cont : ContinuousAt ex.symm (ex x) :=
      continuousAt_extChartAt_symm (I := 𝓡 3) x
    have h_src_nhds : ex.symm ⁻¹' e₀.source ∈ 𝓝 (ex x) :=
      hex_symm_cont.preimage_mem_nhds (hU₀_open.mem_nhds (by simpa [ex.left_inv hx_ex] using hx))
    have h_inv_ev : ((ex ∘ e₀.symm) ∘ (e₀ ∘ ex.symm)) =ᶠ[𝓝 (ex x)] id := by
      have h_nhds2 : ex.target ∈ 𝓝 (ex x) :=
        (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
      filter_upwards [h_src_nhds, h_nhds2] with z hz1 hz2
      change ex (e₀.symm (e₀ (ex.symm z))) = z
      rw [e₀.left_inv hz1, ex.right_inv hz2]
    have hL_comp : Lx'.comp Lx = ContinuousLinearMap.id ℝ (Space 3) := by
      have h_eq : (e₀ ∘ ex.symm) (ex x) = e₀ x := by simp [ex.left_inv hx_ex]
      dsimp [Lx, Lx']
      rw [← h_eq, ← fderiv_comp (ex x) (by rwa [h_eq]) hd1, h_inv_ev.fderiv_eq, fderiv_id]
    have hL_det : Lx.toLinearMap.det ≠ 0 := by
      intro h0
      have hdet1 : (Lx'.toLinearMap.comp Lx.toLinearMap).det = 1 := by
        have : Lx'.toLinearMap.comp Lx.toLinearMap = LinearMap.id :=
          congrArg ContinuousLinearMap.toLinearMap hL_comp
        rw [this, LinearMap.det_id]
      rw [LinearMap.det_comp, h0, mul_zero] at hdet1
      norm_num at hdet1
    have hG_diff : DifferentiableAt ℝ (f ∘ e₀.symm) (e₀ x) :=
      (hf₀_cd.contDiffAt (hT₀_open.mem_nhds (e₀.map_source hx))).differentiableAt (by simp)
    have hf_ev : (f ∘ ex.symm) =ᶠ[𝓝 (ex x)] ((f ∘ e₀.symm) ∘ (e₀ ∘ ex.symm)) := by
      filter_upwards [h_src_nhds] with z hz1
      change f (ex.symm z) = f (e₀.symm (e₀ (ex.symm z)))
      rw [e₀.left_inv hz1]
    have hTx_eq : ∀ v : Space 3, mfderiv (𝓡 3) (𝓡 6) f x v = G x (Lx v) := by
      intro v
      have h_eq : (e₀ ∘ ex.symm) (ex x) = e₀ x := by simp [ex.left_inv hx_ex]
      have hG_diff' : DifferentiableAt ℝ (f ∘ e₀.symm) ((e₀ ∘ ex.symm) (ex x)) := by rwa [h_eq]
      have hex_diff : DifferentiableAt ℝ (f ∘ ex.symm) (ex x) :=
        (hf_ev.differentiableAt_iff).mpr (hG_diff'.comp (ex x) hd1)
      have hm1 : mfderiv (𝓡 3) (𝓡 6) f x = fderiv ℝ (f ∘ ex.symm) (ex x) :=
        mfderiv_R3_eq (hf_md x) hex_diff
      have hcomp := fderiv_comp (ex x) hG_diff' hd1
      have hm2 : fderiv ℝ (f ∘ ex.symm) (ex x) =
          (fderiv ℝ (f ∘ e₀.symm) (e₀ x)).comp Lx := by
        rw [hf_ev.fderiv_eq, hcomp, h_eq]
      change (mfderiv (𝓡 3) (𝓡 6) f x) v = G x (Lx v)
      rw [hm1, hm2]
      rfl
    have hα_eq : α x = Lx.toLinearMap.det * num x := by
      rw [hα_def x]
      let eta1 : AlternatingMap ℝ (Space 3) ℝ (Fin 3) := (formsM x).compLinearMap (G x).toLinearMap
      have hcomp := alternating_comp_eq_det_mul eta1 Lx.toLinearMap
      have hfun : (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i)) = fun i => G x (Lx (b3 i)) := by
        ext i; exact hTx_eq (b3 i)
      rw [hfun]
      exact hcomp
    have hβ_eq : β x = Lx.toLinearMap.det * den x := by
      rw [hβ_def x]
      let eta2 : AlternatingMap ℝ (Space 3) ℝ (Fin 3) :=
        (vol0.curryLeft (r • ι (u x))).compLinearMap (G x).toLinearMap
      have hcomp := alternating_comp_eq_det_mul eta2 Lx.toLinearMap
      have hfun : (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i)) = fun i => G x (Lx (b3 i)) := by
        ext i; exact hTx_eq (b3 i)
      rw [hfun]
      change (eta2.compLinearMap Lx.toLinearMap) b3 = Lx.toLinearMap.det * eta2 b3 at hcomp
      change (eta2.compLinearMap Lx.toLinearMap) b3 = Lx.toLinearMap.det * den x
      exact hcomp
    dsimp only
    rw [hα_eq, hβ_eq, mul_div_mul_left _ _ hL_det]
  have hden_ne : ∀ x ∈ e₀.source, den x ≠ 0 := by
    intro x hx h0
    have h1 := h_eq_on hx
    dsimp only at h1
    rw [h0, div_zero] at h1
    have hαne : α x ≠ 0 := by
      rw [hα_def x]
      exact ho.2 x b3 b3.linearIndependent
    exact (div_ne_zero hαne (hβ_ne x)) h1
  have hquot_cont : ContinuousOn (fun x => num x / den x) e₀.source :=
    hnum_cont.div hden_cont hden_ne
  exact (hquot_cont.congr h_eq_on).continuousAt (hU₀_open.mem_nhds hx₀_mem)

end EmbeddingAndForms

theorem solution : OMA.R_mo_480802_R1.H1 := by
  intro M _ _ _ _ f formsM c r ι hr hf ho hrange
  let _ := ballChartedSpace
  have _ := isManifold_ball
  let g : D4 → Ambient := fun u => c + r • ι u.val
  have hg_emb : IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ g := isSmoothEmbedding_g c r hr ι
  let P : Ambient →L[ℝ] Space 4 := ι.toContinuousLinearMap.adjoint
  let vol0 : AmbientForm 4 := b4.det.compLinearMap P.toLinearMap
  let u_of : Ambient → Space 4 := fun y => r⁻¹ • P (y - c)
  let u : M → Space 4 := fun x => u_of (f x)
  have hP_iota : ∀ v : Space 4, P (ι v) = v := adjoint_comp_linearIsometry ι
  have hu_sphere : ∀ x : M, u x ∈ Metric.sphere (0 : Space 4) 1 ∧ f x = c + r • ι (u x) := by
    intro x
    have hx_img : f x ∈ (fun v : Space 4 => c + r • ι v) '' Metric.sphere 0 1 := by
      rw [← hrange]
      exact Set.mem_range_self x
    obtain ⟨v, hv, hfv⟩ := hx_img
    have huv : u x = v := by
      dsimp [u, u_of]
      rw [← hfv, add_sub_cancel_left, map_smul, hP_iota, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [huv]
    exact ⟨hv, hfv.symm⟩
  have hu_norm : ∀ x : M, ‖u x‖ = 1 := fun x => by
    simpa [Metric.mem_sphere, dist_zero_right] using (hu_sphere x).1
  have hu_cont : Continuous u :=
    Continuous.const_smul (P.continuous.comp ((hf.contMDiff.continuous).sub continuous_const)) r⁻¹
  have hTx_inj : ∀ x : M, Function.Injective (mfderiv (𝓡 3) (𝓡 6) f x) :=
    mfderiv_injective_of_isImmersion hf
  let α : M → ℝ := fun x => formsM x (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i))
  let β : M → ℝ := fun x => vol0 (Fin.cons (r • ι (u x)) (fun i => mfderiv (𝓡 3) (𝓡 6) f x (b3 i)))
  let ρ : M → ℝ := fun x => α x / β x
  have hα_ne : ∀ x : M, α x ≠ 0 := fun x => ho.2 x b3 b3.linearIndependent
  have hβ_ne : ∀ x : M, β x ≠ 0 := by
    intro x
    have hu_ne : r • u x ≠ 0 := smul_ne_zero hr.ne' (by intro h0; have := hu_norm x; simp [h0] at this)
    have hPTx_inj : Function.Injective (fun v : Space 3 => P (mfderiv (𝓡 3) (𝓡 6) f x v)) := by
      intro v₁ v₂ hv
      apply hTx_inj x
      have hv' : ι (P (mfderiv (𝓡 3) (𝓡 6) f x v₁)) = ι (P (mfderiv (𝓡 3) (𝓡 6) f x v₂)) :=
        congrArg ι hv
      rw [(tx_range_ortho hf hr hrange x v₁).1, (tx_range_ortho hf hr hrange x v₂).1] at hv'
      exact hv'
    have hPTx_lin : LinearIndependent ℝ (fun i : Fin 3 => P (mfderiv (𝓡 3) (𝓡 6) f x (b3 i))) :=
      b3.linearIndependent.map' (P.toLinearMap.comp (mfderiv (𝓡 3) (𝓡 6) f x).toLinearMap)
        ((LinearMap.ker_eq_bot).mpr hPTx_inj)
    have horth : ∀ i : Fin 3, ⟪r • u x, P (mfderiv (𝓡 3) (𝓡 6) f x (b3 i))⟫ = 0 := by
      intro i
      rw [inner_smul_left, (tx_range_ortho hf hr hrange x (b3 i)).2, mul_zero]
    have hcons_lin : LinearIndependent ℝ
        (Fin.cons (r • u x) (fun i : Fin 3 => P (mfderiv (𝓡 3) (𝓡 6) f x (b3 i)))) :=
      linearIndependent_cons_ortho hu_ne hPTx_lin horth
    have hdet : b4.det (Fin.cons (r • u x) (fun i : Fin 3 => P (mfderiv (𝓡 3) (𝓡 6) f x (b3 i)))) ≠ 0 :=
      det_ne_zero_of_linearIndependent4 hcons_lin
    have hβ_eq : β x = b4.det (Fin.cons (r • u x) (fun i : Fin 3 => P (mfderiv (𝓡 3) (𝓡 6) f x (b3 i)))) := by
      dsimp [β, vol0, AlternatingMap.compLinearMap_apply]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero =>
        change P (r • ι (u x)) = r • u x
        rw [map_smul, hP_iota]
      | succ i => rfl
    rwa [hβ_eq]
  have hρ_ne : ∀ x : M, ρ x ≠ 0 := fun x => div_ne_zero (hα_ne x) (hβ_ne x)
  have hρ_cont : Continuous ρ :=
    rho_continuous hf ho ι u hu_cont vol0 α β (fun _ => rfl) (fun _ => rfl) hβ_ne
  have hM_conn : ConnectedSpace M :=
    connected_of_sphere_homeo hf.isEmbedding hr hrange
  have hρ_sign : (∀ x : M, 0 < ρ x) ∨ (∀ x : M, ρ x < 0) := by
    have _ := hM_conn
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hprec : IsPreconnected (Set.univ : Set M) := isPreconnected_univ
    rcases lt_or_gt_of_ne (hρ_ne x₀) with hneg | hpos
    · right
      intro x
      by_contra! hx
      have hx_pos : 0 < ρ x := lt_of_le_of_ne hx (hρ_ne x).symm
      have hsub : (Set.univ : Set M) ⊆ {y | ρ y < 0} ∪ {y | 0 < ρ y} := by
        intro y _
        rcases lt_or_gt_of_ne (hρ_ne y) with hy | hy
        · exact Or.inl hy
        · exact Or.inr hy
      have hdisj : Disjoint {y : M | ρ y < 0} {y : M | 0 < ρ y} :=
        Set.disjoint_left.mpr fun y h1 h2 => by linarith [Set.mem_ofPred.mp h1, Set.mem_ofPred.mp h2]
      have hopen1 : IsOpen {y : M | ρ y < 0} := isOpen_lt hρ_cont continuous_const
      have hopen2 : IsOpen {y : M | 0 < ρ y} := isOpen_lt continuous_const hρ_cont
      have hconn := hprec.subset_or_subset hopen1 hopen2 hdisj hsub
      rcases hconn with h1 | h2
      · exact (by linarith : ¬ ρ x < 0) (h1 (Set.mem_univ x))
      · exact (by linarith : ¬ 0 < ρ x₀) (h2 (Set.mem_univ x₀))
    · left
      intro x
      by_contra! hx
      have hx_neg : ρ x < 0 := lt_of_le_of_ne hx (hρ_ne x)
      have hsub : (Set.univ : Set M) ⊆ {y | ρ y < 0} ∪ {y | 0 < ρ y} := by
        intro y _
        rcases lt_or_gt_of_ne (hρ_ne y) with hy | hy
        · exact Or.inl hy
        · exact Or.inr hy
      have hdisj : Disjoint {y : M | ρ y < 0} {y : M | 0 < ρ y} :=
        Set.disjoint_left.mpr fun y h1 h2 => by linarith [Set.mem_ofPred.mp h1, Set.mem_ofPred.mp h2]
      have hopen1 : IsOpen {y : M | ρ y < 0} := isOpen_lt hρ_cont continuous_const
      have hopen2 : IsOpen {y : M | 0 < ρ y} := isOpen_lt continuous_const hρ_cont
      have hconn := hprec.subset_or_subset hopen1 hopen2 hdisj hsub
      rcases hconn with h1 | h2
      · exact (by linarith : ¬ ρ x₀ < 0) (h1 (Set.mem_univ x₀))
      · exact (by linarith : ¬ 0 < ρ x) (h2 (Set.mem_univ x))
  have horients : ∀ (σ : ℝ), σ ≠ 0 →
      Orients (fun w => mfderiv (𝓡∂ 4) (𝓡 6) g w) (fun _ => σ • vol0) := by
    intro σ hσ
    refine ⟨((continuous_alternating_ambient vol0).const_smul σ).comp continuous_snd, ?_⟩
    intro w frame hframe
    obtain ⟨L, hL⟩ := (mfderiv_g_props c r hr ι hg_emb w).1
    have hP_frame : (fun i => P (mfderiv (𝓡∂ 4) (𝓡 6) g w (frame i))) =
        fun i => r • (L (frame i)) := by
      funext i
      rw [hL]
      change P (r • ι (L (frame i))) = r • L (frame i)
      rw [map_smul, hP_iota]
    have hL_inj : Function.Injective (fun v : Space 4 => r • L v) :=
      (smul_right_injective (Space 4) hr.ne').comp L.injective
    have hlin : LinearIndependent ℝ (fun i => P (mfderiv (𝓡∂ 4) (𝓡 6) g w (frame i))) := by
      rw [hP_frame]
      exact hframe.map' ((r • L.toContinuousLinearMap).toLinearMap) ((LinearMap.ker_eq_bot).mpr hL_inj)
    have hdet : b4.det (fun i => P (mfderiv (𝓡∂ 4) (𝓡 6) g w (frame i))) ≠ 0 :=
      det_ne_zero_of_linearIndependent4 hlin
    simp only [AlternatingMap.smul_apply, smul_eq_mul, vol0, AlternatingMap.compLinearMap_apply]
    exact mul_ne_zero hσ hdet
  have hagrees : ∀ (σ : ℝ), (∀ x : M, 0 < σ * ρ x) →
      AgreesOnBoundary f g formsM (fun _ => σ • vol0) := by
    intro σ hσpos w hw_bdry x hgx
    obtain ⟨normal, hnorm_neg, hnorm_val⟩ := (mfderiv_g_props c r hr ι hg_emb w).2 hw_bdry
    refine ⟨normal, hnorm_neg, ?_⟩
    have hwu : w.val = u x := by
      have h1 := (hu_sphere x).2
      dsimp only [g] at hgx
      rw [← hgx] at h1
      have h2 : r • ι w.val = r • ι (u x) := add_left_cancel h1
      exact ι.injective ((smul_right_injective Ambient hr.ne') h2)
    rw [hnorm_val, hwu]
    intro frame hframe
    let eta1 : AlternatingMap ℝ (Space 3) ℝ (Fin 3) :=
      (formsM x).compLinearMap (mfderiv (𝓡 3) (𝓡 6) f x).toLinearMap
    let eta2 : AlternatingMap ℝ (Space 3) ℝ (Fin 3) :=
      (vol0.curryLeft (r • ι (u x))).compLinearMap (mfderiv (𝓡 3) (𝓡 6) f x).toLinearMap
    have h1 : formsM x (fun i => mfderiv (𝓡 3) (𝓡 6) f x (frame i)) =
        α x * b3.det frame := alternating_eq_smul_b3 eta1 frame
    have h2 : (σ • vol0) (Fin.cons (r • ι (u x))
        (fun i => mfderiv (𝓡 3) (𝓡 6) f x (frame i))) =
        (σ * β x) * b3.det frame := by
      have h2' := alternating_eq_smul_b3 eta2 frame
      change (vol0 (Fin.cons (r • ι (u x)) (fun i => mfderiv (𝓡 3) (𝓡 6) f x (frame i)))) =
        β x * b3.det frame at h2'
      change σ * vol0 (Fin.cons (r • ι (u x)) (fun i => mfderiv (𝓡 3) (𝓡 6) f x (frame i))) = _
      rw [h2']
      ring
    dsimp only
    rw [h1, h2]
    have hd : b3.det frame ≠ 0 := det_ne_zero_of_linearIndependent3 hframe
    have hprod : 0 < (α x) * (σ * β x) := by
      have hpos := hσpos x
      have hβ2 : 0 < (β x) ^ 2 := sq_pos_of_ne_zero (hβ_ne x)
      have heq : (α x) * (σ * β x) = (σ * ρ x) * (β x) ^ 2 := by
        dsimp [ρ]
        field_simp [hβ_ne x]
      rw [heq]
      exact mul_pos hpos hβ2
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · have h12 : (α x < 0 ↔ σ * β x < 0) := by
        constructor
        · intro ha
          by_contra! hb
          have := mul_nonpos_of_nonpos_of_nonneg ha.le hb
          linarith
        · intro hb
          by_contra! ha
          have := mul_nonpos_of_nonneg_of_nonpos ha hb.le
          linarith
      constructor
      · intro hlt
        have ha : α x < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg (h12.mp ha) hd_neg
      · intro hlt
        have hb : σ * β x < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg (h12.mpr hb) hd_neg
    · have h12 : (0 < α x ↔ 0 < σ * β x) := by
        constructor
        · intro ha
          by_contra! hb
          have := mul_nonpos_of_nonneg_of_nonpos ha.le hb
          linarith
        · intro hb
          by_contra! ha
          have := mul_nonpos_of_nonpos_of_nonneg ha hb.le
          linarith
      constructor
      · intro hlt
        have ha : 0 < α x := by nlinarith
        exact mul_pos (h12.mp ha) hd_pos
      · intro hlt
        have hb : 0 < σ * β x := by nlinarith
        exact mul_pos (h12.mpr hb) hd_pos
  refine ⟨ballChartedSpace, isManifold_ball, boundary_ball, hg_emb, ?_⟩
  rcases hρ_sign with hpos | hneg
  · refine ⟨(1 : ℝ) • vol0, horients 1 one_ne_zero, hagrees 1 (fun x => by simpa using hpos x)⟩
  · refine ⟨(-1 : ℝ) • vol0, horients (-1) (by norm_num),
      hagrees (-1) (fun x => by linarith [hneg x])⟩

end OMA.RoundSphereFilling

theorem OMA.solution : OMA.R_mo_480802_R1.H1 :=
  OMA.RoundSphereFilling.solution
