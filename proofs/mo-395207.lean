import OMAStatements.S_mo_395207
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

open MeasureTheory Set Filter Topology
open scoped BigOperators Real BoundedContinuousFunction

namespace OMA.P_mo_395207

open OMA.S_mo_395207

/-! ### Section 0: Basic 2D calculus helpers -/

private abbrev R2 := Fin 2 → ℝ

private lemma partialDeriv_eq_fderiv_single (i : Fin 2) (f : R2 → ℝ) (x : R2) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := rfl

private lemma fderiv_apply_eq_sum {f : R2 → ℝ} {x : R2} (_hf : DifferentiableAt ℝ f x) (v : R2) :
    fderiv ℝ f x v = partialDeriv 0 f x * v 0 + partialDeriv 1 f x * v 1 := by
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [partialDeriv, mul_comm]

private lemma hasDerivAt_comp_R2 {f : R2 → ℝ} {c : ℝ → R2} {v : R2} {t : ℝ}
    (hf : DifferentiableAt ℝ f (c t)) (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => f (c s)) (partialDeriv 0 f (c t) * v 0 + partialDeriv 1 f (c t) * v 1) t := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt t hc
  rwa [fderiv_apply_eq_sum hf v] at h1

private lemma partialDeriv_congr_nhds {f g : R2 → ℝ} {x : R2} (i : Fin 2)
    (h : f =ᶠ[𝓝 x] g) : partialDeriv i f x = partialDeriv i g x := by
  unfold partialDeriv; rw [h.fderiv_eq]

private lemma partialDeriv_const (i : Fin 2) (c : ℝ) (x : R2) :
    partialDeriv i (fun _ => c) x = 0 := by
  unfold partialDeriv
  rw [show (fun _ : R2 => c) = Function.const R2 c from rfl, fderiv_const]
  simp

private lemma partialDeriv_add {f g : R2 → ℝ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [show (fun y => f y + g y) = f + g from rfl, fderiv_add hf hg]
  rfl

private lemma partialDeriv_mul {f g : R2 → ℝ} {x : R2} (i : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [show (fun y => f y * g y) = f * g from rfl, h]; simp [smul_eq_mul]; ring

private lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι) {F : ι → R2 → ℝ} {x : R2}
    (i : Fin 2) (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) x) :
    partialDeriv i (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, partialDeriv i (F a) x := by
  unfold partialDeriv
  rw [fderiv_fun_sum hF, FunLike.coe_sum, Finset.sum_apply]

private lemma hasDerivAt_neg_id (x : ℝ) : HasDerivAt (fun u : ℝ => -u) (-1) x :=
  (hasDerivAt_id' x).fun_neg

private lemma partialDeriv_contDiff {f : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp h1

private lemma hasDerivAt_coord_0 {f : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f ![t, x 1]) (partialDeriv 0 f x) (x 0) := by
  have hc : HasDerivAt (fun t : ℝ => ![t, x 1]) (Pi.single (0 : Fin 2) (1 : ℝ)) (x 0) := by
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · simpa [Pi.single_apply] using hasDerivAt_id' (x 0)
    · simpa [Pi.single_apply] using hasDerivAt_const (x 0) (x 1)
  have heq : (![x 0, x 1] : R2) = x := by ext j; fin_cases j <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f x) ![x 0, x 1] := heq ▸ hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x 0) hc

private lemma hasDerivAt_coord_1 {f : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f ![x 0, t]) (partialDeriv 1 f x) (x 1) := by
  have hc : HasDerivAt (fun t : ℝ => ![x 0, t]) (Pi.single (1 : Fin 2) (1 : ℝ)) (x 1) := by
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · simpa [Pi.single_apply] using hasDerivAt_const (x 1) (x 0)
    · simpa [Pi.single_apply] using hasDerivAt_id' (x 1)
  have heq : (![x 0, x 1] : R2) = x := by ext j; fin_cases j <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f x) ![x 0, x 1] := heq ▸ hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x 1) hc

private lemma is_const_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f y = f x := by
  have hsub : uIcc x y ⊆ Ioo a b := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hy.2⟩
    · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 hx.2⟩
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc x y)
    (fun u hu => (hf u (hsub hu)).differentiableAt)
    (fun u hu => by rw [(hf u (hsub hu)).deriv, norm_zero])
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

private lemma is_const_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f 0 x) : f b = f a := by
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a b)
    (fun u hu => (hf u hu).differentiableAt)
    (fun u hu => by rw [(hf u hu).deriv, norm_zero])
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-! ### Section 1: Double-twist potential `xTot` and normalized gradient field `V` -/

/-- Smooth 1D radial cutoff equal to `1` on `[-1, 1]` and `0` outside `(-9, 9)`. -/
private noncomputable def bump1 : ContDiffBump (0 : ℝ) :=
  ⟨1, 9, by norm_num, by norm_num⟩

private lemma bump1_eq_one {r : ℝ} (hr : |r| ≤ 1) : bump1 r = 1 :=
  bump1.one_of_mem_closedBall (by simpa [bump1, Metric.mem_closedBall, Real.dist_eq] using hr)

private lemma bump1_eq_zero {r : ℝ} (hr : 9 ≤ |r|) : bump1 r = 0 :=
  bump1.zero_of_le_dist (by simpa [bump1, Real.dist_eq] using hr)

/-- Twist angle `ψ(w) = π (1 - bump1(w₀² + w₁²))`: `0` on `B₁(0)` and `π` outside `B₃(0)`. -/
private noncomputable def psi (w : R2) : ℝ :=
  Real.pi * (1 - bump1 (w 0 ^ 2 + w 1 ^ 2))

private lemma psi_contDiff : ContDiff ℝ (⊤ : ℕ∞) psi := by
  unfold psi
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : R2 => w 0 ^ 2 + w 1 ^ 2) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)
  exact contDiff_const.mul (contDiff_const.sub (bump1.contDiff.comp hr2))

private lemma psi_eq_zero_of_le_one {w : R2} (hw : w 0 ^ 2 + w 1 ^ 2 ≤ 1) : psi w = 0 := by
  unfold psi
  have h1 : |w 0 ^ 2 + w 1 ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact hw
  rw [bump1_eq_one h1, sub_self, mul_zero]

private lemma psi_eq_pi_of_ge_nine {w : R2} (hw : 9 ≤ w 0 ^ 2 + w 1 ^ 2) : psi w = Real.pi := by
  unfold psi
  have h1 : 9 ≤ |w 0 ^ 2 + w 1 ^ 2| := by
    rw [abs_of_nonneg (by positivity)]; exact hw
  rw [bump1_eq_zero h1, sub_zero, mul_one]

private lemma psi_neg (w : R2) : psi (-w) = psi w := by
  simp [psi]

/-- Single-disk twisted coordinate `x1(u, v) = v cos(ψ(u,v)) + u sin(ψ(u,v))`. -/
private noncomputable def x1 (w : R2) : ℝ :=
  w 1 * Real.cos (psi w) + w 0 * Real.sin (psi w)

private lemma x1_contDiff : ContDiff ℝ (⊤ : ℕ∞) x1 := by
  unfold x1
  exact ((contDiff_apply ℝ ℝ (1 : Fin 2)).mul (Real.contDiff_cos.comp psi_contDiff)).add
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).mul (Real.contDiff_sin.comp psi_contDiff))

private lemma x1_neg (w : R2) : x1 (-w) = -x1 w := by
  simp only [x1, Pi.neg_apply, psi_neg]; ring

private lemma x1_eq_v_of_le_one {w : R2} (hw : w 0 ^ 2 + w 1 ^ 2 ≤ 1) : x1 w = w 1 := by
  simp [x1, psi_eq_zero_of_le_one hw]

private lemma x1_eq_neg_v_of_ge_nine {w : R2} (hw : 9 ≤ w 0 ^ 2 + w 1 ^ 2) : x1 w = -w 1 := by
  simp [x1, psi_eq_pi_of_ge_nine hw]

private lemma x1_sq_le (w : R2) : (x1 w) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 := by
  unfold x1
  have hcs := Real.sin_sq_add_cos_sq (psi w)
  have hnn : 0 ≤ (w 1 * Real.sin (psi w) - w 0 * Real.cos (psi w)) ^ 2 := sq_nonneg _
  nlinarith

/-- Explicit gradient norm positivity for `x1` via exact algebraic identity. -/
private lemma x1_grad_sq_pos (w : R2) :
    0 < (partialDeriv 0 x1 w) ^ 2 + (partialDeriv 1 x1 w) ^ 2 := by
  let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
  let a : ℝ := -2 * Real.pi * deriv bump1 r2
  have hpsi_d0 : partialDeriv 0 psi w = a * w 0 := by
    have hd : HasDerivAt (fun t => psi ![t, w 1]) (a * w 0) (w 0) := by
      let b : ℝ → ℝ := fun s => bump1 s
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + w 1 ^ 2) (2 * w 0) (w 0) := by
        simpa using ((hasDerivAt_pow 2 (w 0)).add_const (w 1 ^ 2))
      have hb : HasDerivAt b (deriv b r2) r2 :=
        ((bump1.contDiff : ContDiff ℝ (⊤ : ℕ∞) b).differentiable (by simp) r2).hasDerivAt
      have h2 := hb.comp (w 0) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.pi * (1 - b (t ^ 2 + w 1 ^ 2)))
          (Real.pi * -(deriv b r2 * (2 * w 0))) (w 0) :=
        (h2.const_sub 1).const_mul Real.pi
      have heq : a * w 0 = Real.pi * -(deriv b r2 * (2 * w 0)) := by
        dsimp [a, b]; ring
      rwa [heq]
    exact (hasDerivAt_coord_0 (psi_contDiff.differentiable (by simp) w)).unique hd
  have hpsi_d1 : partialDeriv 1 psi w = a * w 1 := by
    have hd : HasDerivAt (fun t => psi ![w 0, t]) (a * w 1) (w 1) := by
      let b : ℝ → ℝ := fun s => bump1 s
      have h1 : HasDerivAt (fun t : ℝ => w 0 ^ 2 + t ^ 2) (2 * w 1) (w 1) := by
        simpa using ((hasDerivAt_pow 2 (w 1)).const_add (w 0 ^ 2))
      have hb : HasDerivAt b (deriv b r2) r2 :=
        ((bump1.contDiff : ContDiff ℝ (⊤ : ℕ∞) b).differentiable (by simp) r2).hasDerivAt
      have h2 := hb.comp (w 1) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.pi * (1 - b (w 0 ^ 2 + t ^ 2)))
          (Real.pi * -(deriv b r2 * (2 * w 1))) (w 1) :=
        (h2.const_sub 1).const_mul Real.pi
      have heq : a * w 1 = Real.pi * -(deriv b r2 * (2 * w 1)) := by
        dsimp [a, b]; ring
      rwa [heq]
    exact (hasDerivAt_coord_1 (psi_contDiff.differentiable (by simp) w)).unique hd
  let s : ℝ := w 0 * Real.cos (psi w) - w 1 * Real.sin (psi w)
  let t : ℝ := w 1 * Real.cos (psi w) + w 0 * Real.sin (psi w)
  have hx1_d0 : partialDeriv 0 x1 w = Real.sin (psi w) + a * w 0 * s := by
    have hpsi_t : HasDerivAt (fun u => psi ![u, w 1]) (a * w 0) (w 0) :=
      hpsi_d0 ▸ hasDerivAt_coord_0 (psi_contDiff.differentiable (by simp) w)
    have h1 : HasDerivAt (fun u => w 1 * Real.cos (psi ![u, w 1]))
        (w 1 * (-Real.sin (psi w) * (a * w 0))) (w 0) := by
      have hc := (Real.hasDerivAt_cos (psi ![w 0, w 1])).comp (w 0) hpsi_t
      have heq : (![w 0, w 1] : R2) = w := by ext j; fin_cases j <;> rfl
      rw [heq] at hc
      exact hc.const_mul (w 1)
    have h2 : HasDerivAt (fun u => u * Real.sin (psi ![u, w 1]))
        (1 * Real.sin (psi w) + w 0 * (Real.cos (psi w) * (a * w 0))) (w 0) := by
      have hs := (Real.hasDerivAt_sin (psi ![w 0, w 1])).comp (w 0) hpsi_t
      have heq : (![w 0, w 1] : R2) = w := by ext j; fin_cases j <;> rfl
      rw [heq] at hs
      exact (hasDerivAt_id (w 0)).mul hs
    have hsum := h1.add h2
    have huniq := (hasDerivAt_coord_0 (x1_contDiff.differentiable (by simp) w)).unique hsum
    rw [huniq]; dsimp [s]; ring
  have hx1_d1 : partialDeriv 1 x1 w = Real.cos (psi w) + a * w 1 * s := by
    have hpsi_t : HasDerivAt (fun v => psi ![w 0, v]) (a * w 1) (w 1) :=
      hpsi_d1 ▸ hasDerivAt_coord_1 (psi_contDiff.differentiable (by simp) w)
    have h1 : HasDerivAt (fun v => v * Real.cos (psi ![w 0, v]))
        (1 * Real.cos (psi w) + w 1 * (-Real.sin (psi w) * (a * w 1))) (w 1) := by
      have hc := (Real.hasDerivAt_cos (psi ![w 0, w 1])).comp (w 1) hpsi_t
      have heq : (![w 0, w 1] : R2) = w := by ext j; fin_cases j <;> rfl
      rw [heq] at hc
      exact (hasDerivAt_id (w 1)).mul hc
    have h2 : HasDerivAt (fun v => w 0 * Real.sin (psi ![w 0, v]))
        (w 0 * (Real.cos (psi w) * (a * w 1))) (w 1) := by
      have hs := (Real.hasDerivAt_sin (psi ![w 0, w 1])).comp (w 1) hpsi_t
      have heq : (![w 0, w 1] : R2) = w := by ext j; fin_cases j <;> rfl
      rw [heq] at hs
      exact hs.const_mul (w 0)
    have hsum := h1.add h2
    have huniq := (hasDerivAt_coord_1 (x1_contDiff.differentiable (by simp) w)).unique hsum
    rw [huniq]; dsimp [s]; ring
  rw [hx1_d0, hx1_d1]
  have htrig := Real.sin_sq_add_cos_sq (psi w)
  by_cases hr0 : r2 = 0
  · have hu : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hv : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [hu, hv]; simp [htrig]
  · have hr_pos : 0 < r2 := lt_of_le_of_ne (by dsimp [r2]; positivity) (Ne.symm hr0)
    have hst : s ^ 2 + t ^ 2 = r2 := by
      dsimp [s, t, r2]
      nlinarith [htrig]
    have hnorm : (Real.sin (psi w) + a * w 0 * s) ^ 2 + (Real.cos (psi w) + a * w 1 * s) ^ 2 =
        1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2 := by
      dsimp [t, r2]
      nlinarith [htrig]
    rw [hnorm]
    have hA_pos : 0 < 2 + (a * r2) ^ 2 := by positivity
    have hkey : (2 + (a * r2) ^ 2) * (1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2) * r2 - r2 =
        (t + a * r2 * s) ^ 2 + (a * r2 * t + ((a * r2) ^ 2 + 1) * s) ^ 2 := by
      calc (2 + (a * r2) ^ 2) * (1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2) * r2 - r2
          = (2 + (a * r2) ^ 2) * (r2 + 2 * (a * r2) * s * t + (a * r2) ^ 2 * s ^ 2) - r2 := by ring
        _ = (2 + (a * r2) ^ 2) * ((s ^ 2 + t ^ 2) + 2 * (a * r2) * s * t + (a * r2) ^ 2 * s ^ 2) -
              (s ^ 2 + t ^ 2) := by rw [hst]
        _ = (t + a * r2 * s) ^ 2 + (a * r2 * t + ((a * r2) ^ 2 + 1) * s) ^ 2 := by ring
    have hge : r2 ≤ (2 + (a * r2) ^ 2) * (1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2) * r2 := by
      have hnn : 0 ≤ (t + a * r2 * s) ^ 2 + (a * r2 * t + ((a * r2) ^ 2 + 1) * s) ^ 2 := by positivity
      linarith only [hkey, hnn]
    have hge1 : 1 ≤ (2 + (a * r2) ^ 2) * (1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2) := by
      have h1 : 1 * r2 ≤ ((2 + (a * r2) ^ 2) * (1 + 2 * a * s * t + a ^ 2 * r2 * s ^ 2)) * r2 := by
        simpa [one_mul] using hge
      exact le_of_mul_le_mul_right h1 hr_pos
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hge1) hA_pos.le

/-- Reflection + shift map `R(u, v) = (-u, v + 10)` sending disk `B₃(0, -10)` to `B₃(0, 0)`. -/
private def reflShift (w : R2) : R2 := ![-w 0, w 1 + 10]

private lemma reflShift_contDiff : ContDiff ℝ (⊤ : ℕ∞) reflShift := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).neg
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).add contDiff_const

/-- Double-twist potential `xTot(u, v)`:
- equals `x1(u, v)` on `B₃(0, 0)`,
- equals `10 + x1(-u, v + 10)` on `B₃(0, -10)`,
- equals `-v` outside both disks. -/
private noncomputable def xTot (w : R2) : ℝ :=
  -w 1 + (x1 w + w 1) + (x1 (reflShift w) + (w 1 + 10))

private lemma xTot_contDiff : ContDiff ℝ (⊤ : ℕ∞) xTot := by
  unfold xTot
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun w : R2 => w 1) := contDiff_apply ℝ ℝ (1 : Fin 2)
  exact (hv.neg.add (x1_contDiff.add hv)).add
    ((x1_contDiff.comp reflShift_contDiff).add (hv.add contDiff_const))

private lemma xTot_eq_x1_of_lt_five {w : R2} (hw : -5 < w 1) : xTot w = x1 w := by
  have hr2 : 9 ≤ (reflShift w) 0 ^ 2 + (reflShift w) 1 ^ 2 := by
    simp only [reflShift, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (w 0)]
  have hx : x1 (reflShift w) = -(w 1 + 10) := by
    have h := x1_eq_neg_v_of_ge_nine hr2
    have hv : (reflShift w) 1 = w 1 + 10 := rfl
    rwa [hv] at h
  unfold xTot; rw [hx]; ring

private lemma xTot_eq_x2_of_lt_neg_five {w : R2} (hw : w 1 < -5) :
    xTot w = 10 + x1 (reflShift w) := by
  have hr1 : 9 ≤ w 0 ^ 2 + w 1 ^ 2 := by nlinarith [sq_nonneg (w 0)]
  have hx := x1_eq_neg_v_of_ge_nine hr1
  unfold xTot; rw [hx]; ring

private lemma xTot_eq_neg_v_outside {w : R2}
    (h1 : 9 ≤ w 0 ^ 2 + w 1 ^ 2) (h2 : 9 ≤ (-w 0) ^ 2 + (w 1 + 10) ^ 2) :
    xTot w = -w 1 := by
  have hx1 := x1_eq_neg_v_of_ge_nine h1
  have hx2 : x1 (reflShift w) = -(w 1 + 10) := by
    simpa [reflShift] using x1_eq_neg_v_of_ge_nine (w := reflShift w) (by simpa [reflShift] using h2)
  unfold xTot; rw [hx1, hx2]; ring

private lemma xTot_eq_neg_v_of_abs_u_ge_three {w : R2} (hu : 3 ≤ |w 0|) : xTot w = -w 1 := by
  have hu2 : 9 ≤ w 0 ^ 2 := by nlinarith [sq_abs (w 0)]
  exact xTot_eq_neg_v_outside (by nlinarith [sq_nonneg (w 1)]) (by nlinarith [sq_nonneg (w 1 + 10)])

private lemma xTot_eq_neg_v_of_v_ge_three {w : R2} (hv : 3 ≤ w 1) : xTot w = -w 1 :=
  xTot_eq_neg_v_outside (by nlinarith [sq_nonneg (w 0)]) (by nlinarith [sq_nonneg (w 0)])

private lemma xTot_eq_neg_v_of_v_le_neg_thirteen {w : R2} (hv : w 1 ≤ -13) : xTot w = -w 1 :=
  xTot_eq_neg_v_outside (by nlinarith [sq_nonneg (w 0)]) (by nlinarith [sq_nonneg (w 0)])

private lemma xTot_eq_neg_v_of_v_near_neg_five {w : R2} (hlo : -7 ≤ w 1) (hhi : w 1 ≤ -3) :
    xTot w = -w 1 :=
  xTot_eq_neg_v_outside (by nlinarith [sq_nonneg (w 0)]) (by nlinarith [sq_nonneg (w 0)])

private lemma xTot_bounds_v_of_le_neg_five {w : R2} (hx : xTot w ≤ -5) :
    3 ≤ w 1 ∧ xTot w = -w 1 := by
  by_contra h
  have hvlt : w 1 < 3 := by
    by_contra hge
    exact h ⟨not_lt.mp hge, xTot_eq_neg_v_of_v_ge_three (not_lt.mp hge)⟩
  by_cases h1 : w 0 ^ 2 + w 1 ^ 2 < 9
  · have hgt : -5 < w 1 := by nlinarith [sq_nonneg (w 0)]
    rw [xTot_eq_x1_of_lt_five hgt] at hx
    have hsq := x1_sq_le w
    nlinarith
  · by_cases h2 : (-w 0) ^ 2 + (w 1 + 10) ^ 2 < 9
    · have hlt : w 1 < -5 := by nlinarith [sq_nonneg (w 0)]
      rw [xTot_eq_x2_of_lt_neg_five hlt] at hx
      have hsq : (x1 (reflShift w)) ^ 2 ≤ (-w 0) ^ 2 + (w 1 + 10) ^ 2 := by
        simpa [reflShift] using x1_sq_le (reflShift w)
      nlinarith
    · rw [xTot_eq_neg_v_outside (not_lt.mp h1) (not_lt.mp h2)] at hx
      linarith

private lemma xTot_v_le_five_of_ge_neg_five {w : R2} (hx : -5 ≤ xTot w) : w 1 ≤ 5 := by
  by_contra hgt
  have hv : 5 < w 1 := not_le.mp hgt
  rw [xTot_eq_neg_v_of_v_ge_three (by linarith)] at hx
  linarith

private lemma xTot_v_ge_neg_five_of_le_five {w : R2} (hx : xTot w ≤ 5) : -5 ≤ w 1 := by
  by_contra hlt
  have hv : w 1 < -5 := not_le.mp hlt
  rw [xTot_eq_x2_of_lt_neg_five hv] at hx
  by_cases h2 : (-w 0) ^ 2 + (w 1 + 10) ^ 2 < 9
  · have hsq : (x1 (reflShift w)) ^ 2 ≤ (-w 0) ^ 2 + (w 1 + 10) ^ 2 := by
      simpa [reflShift] using x1_sq_le (reflShift w)
    nlinarith
  · have hx2 : x1 (reflShift w) = -(w 1 + 10) := by
      simpa [reflShift] using x1_eq_neg_v_of_ge_nine (w := reflShift w)
        (by simpa [reflShift] using not_lt.mp h2)
    rw [hx2] at hx; linarith

private lemma xTot_v_le_neg_five_of_ge_five {w : R2} (hx : 5 ≤ xTot w) : w 1 ≤ -5 := by
  by_contra hgt
  have hv : -5 < w 1 := not_le.mp hgt
  rw [xTot_eq_x1_of_lt_five hv] at hx
  by_cases h1 : w 0 ^ 2 + w 1 ^ 2 < 9
  · have hsq := x1_sq_le w; nlinarith
  · rw [x1_eq_neg_v_of_ge_nine (not_lt.mp h1)] at hx; linarith

private lemma xTot_v_ge_neg_fifteen_of_le_fifteen {w : R2} (hx : xTot w ≤ 15) : -15 ≤ w 1 := by
  by_contra hlt
  have hv : w 1 < -15 := not_le.mp hlt
  rw [xTot_eq_neg_v_of_v_le_neg_thirteen (by linarith)] at hx
  linarith

private lemma xTot_grad_sq_pos (w : R2) :
    0 < (partialDeriv 0 xTot w) ^ 2 + (partialDeriv 1 xTot w) ^ 2 := by
  by_cases h1 : -5 < w 1
  · have hopen : IsOpen {z : R2 | -5 < z 1} := isOpen_lt continuous_const (continuous_apply 1)
    have hev : xTot =ᶠ[𝓝 w] x1 :=
      Filter.mem_of_superset (hopen.mem_nhds h1) fun _ hz => xTot_eq_x1_of_lt_five hz
    rw [partialDeriv_congr_nhds 0 hev, partialDeriv_congr_nhds 1 hev]
    exact x1_grad_sq_pos w
  · by_cases h2 : w 1 < -5
    · have hopen : IsOpen {z : R2 | z 1 < -5} := isOpen_lt (continuous_apply 1) continuous_const
      have hev : xTot =ᶠ[𝓝 w] fun z => 10 + x1 (reflShift z) :=
        Filter.mem_of_superset (hopen.mem_nhds h2) fun _ hz => xTot_eq_x2_of_lt_neg_five hz
      rw [partialDeriv_congr_nhds 0 hev, partialDeriv_congr_nhds 1 hev]
      have hd0 : partialDeriv 0 (fun z => 10 + x1 (reflShift z)) w =
          -partialDeriv 0 x1 (reflShift w) := by
        have hcomp : HasDerivAt (fun u => 10 + x1 ![-u, w 1 + 10])
            (-partialDeriv 0 x1 (reflShift w)) (w 0) := by
          have hc : HasDerivAt (fun u : ℝ => (![-u, w 1 + 10] : R2)) ![-1, 0] (w 0) := by
            rw [hasDerivAt_pi]; intro j; fin_cases j
            · simpa using hasDerivAt_neg_id (w 0)
            · simpa using hasDerivAt_const (w 0) (w 1 + 10)
          have h := (hasDerivAt_comp_R2 (x1_contDiff.differentiable (by simp) _) hc).const_add 10
          simpa [reflShift] using h
        have hdiff : DifferentiableAt ℝ (fun z => 10 + x1 (reflShift z)) w :=
          (x1_contDiff.comp reflShift_contDiff).differentiable (by simp) w |>.const_add 10
        exact (hasDerivAt_coord_0 hdiff).unique hcomp
      have hd1 : partialDeriv 1 (fun z => 10 + x1 (reflShift z)) w =
          partialDeriv 1 x1 (reflShift w) := by
        have hcomp : HasDerivAt (fun v => 10 + x1 ![-w 0, v + 10])
            (partialDeriv 1 x1 (reflShift w)) (w 1) := by
          have hc : HasDerivAt (fun v : ℝ => (![-w 0, v + 10] : R2)) ![0, 1] (w 1) := by
            rw [hasDerivAt_pi]; intro j; fin_cases j
            · simpa using hasDerivAt_const (w 1) (-w 0)
            · simpa using (hasDerivAt_id (w 1)).add_const 10
          have h := (hasDerivAt_comp_R2 (x1_contDiff.differentiable (by simp) _) hc).const_add 10
          simpa [reflShift] using h
        have hdiff : DifferentiableAt ℝ (fun z => 10 + x1 (reflShift z)) w :=
          (x1_contDiff.comp reflShift_contDiff).differentiable (by simp) w |>.const_add 10
        exact (hasDerivAt_coord_1 hdiff).unique hcomp
      rw [hd0, hd1, neg_sq]
      exact x1_grad_sq_pos (reflShift w)
    · have hw5 : w 1 = -5 := by linarith
      have hopen : IsOpen {z : R2 | -7 < z 1 ∧ z 1 < -3} :=
        (isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const)
      have hev : xTot =ᶠ[𝓝 w] fun z => -z 1 :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨by linarith, by linarith⟩) fun _ hz =>
          xTot_eq_neg_v_of_v_near_neg_five hz.1.le hz.2.le
      rw [partialDeriv_congr_nhds 0 hev, partialDeriv_congr_nhds 1 hev]
      have hd1 : partialDeriv 1 (fun z : R2 => -z 1) w = -1 := by
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 => -z 1) := (contDiff_apply ℝ ℝ (1 : Fin 2)).neg
        have h := hasDerivAt_coord_1 (hcd.differentiable (by simp) w)
        exact h.unique (by simpa using hasDerivAt_neg_id (w 1))
      rw [hd1]; positivity

/-- Normalized gradient vector field `V = ∇ xTot / ‖∇ xTot‖²`. -/
private noncomputable def V (w : R2) : R2 :=
  let g0 := partialDeriv 0 xTot w
  let g1 := partialDeriv 1 xTot w
  let d := g0 ^ 2 + g1 ^ 2
  ![g0 / d, g1 / d]

/-- Normalized gradient vector field `V1 = ∇ x1 / ‖∇ x1‖²` for the single-disk twist. -/
private noncomputable def V1 (w : R2) : R2 :=
  let g0 := partialDeriv 0 x1 w
  let g1 := partialDeriv 1 x1 w
  let d := g0 ^ 2 + g1 ^ 2
  ![g0 / d, g1 / d]

private lemma V_contDiff : ContDiff ℝ (⊤ : ℕ∞) V := by
  have hd0 := partialDeriv_contDiff xTot_contDiff 0
  have hd1 := partialDeriv_contDiff xTot_contDiff 1
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w => partialDeriv 0 xTot w ^ 2 + partialDeriv 1 xTot w ^ 2) :=
    (hd0.pow 2).add (hd1.pow 2)
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hd0.div hden (fun w => (xTot_grad_sq_pos w).ne')
  · exact hd1.div hden (fun w => (xTot_grad_sq_pos w).ne')

private lemma V1_contDiff : ContDiff ℝ (⊤ : ℕ∞) V1 := by
  have hd0 := partialDeriv_contDiff x1_contDiff 0
  have hd1 := partialDeriv_contDiff x1_contDiff 1
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w => partialDeriv 0 x1 w ^ 2 + partialDeriv 1 x1 w ^ 2) :=
    (hd0.pow 2).add (hd1.pow 2)
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hd0.div hden (fun w => (x1_grad_sq_pos w).ne')
  · exact hd1.div hden (fun w => (x1_grad_sq_pos w).ne')

private lemma grad_xTot_dot_V (w : R2) :
    partialDeriv 0 xTot w * V w 0 + partialDeriv 1 xTot w * V w 1 = 1 := by
  have hpos := (xTot_grad_sq_pos w).ne'
  simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpos]

private lemma V_eq_const_outside {w : R2}
    (h1 : 9 < w 0 ^ 2 + w 1 ^ 2) (h2 : 9 < (-w 0) ^ 2 + (w 1 + 10) ^ 2) :
    V w = ![0, -1] := by
  have hopen : IsOpen {z : R2 | 9 < z 0 ^ 2 + z 1 ^ 2 ∧ 9 < (-z 0) ^ 2 + (z 1 + 10) ^ 2} :=
    (isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))).inter
      (isOpen_lt continuous_const ((((continuous_apply 0).neg).pow 2).add
        (((continuous_apply 1).add continuous_const).pow 2)))
  have hev : xTot =ᶠ[𝓝 w] fun z => -z 1 :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) fun _ hz =>
      xTot_eq_neg_v_outside hz.1.le hz.2.le
  have hneg_diff : DifferentiableAt ℝ (fun z : R2 => -z 1) w :=
    ((contDiff_apply ℝ ℝ (1 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).neg).differentiable (by simp) w
  have hd0 : partialDeriv 0 xTot w = 0 := by
    rw [partialDeriv_congr_nhds 0 hev]
    exact (hasDerivAt_coord_0 hneg_diff).unique
      (by simpa using hasDerivAt_const (w 0) (-w 1))
  have hd1 : partialDeriv 1 xTot w = -1 := by
    rw [partialDeriv_congr_nhds 1 hev]
    exact (hasDerivAt_coord_1 hneg_diff).unique
      (by simpa using hasDerivAt_neg_id (w 1))
  ext i; fin_cases i <;> simp [V, hd0, hd1]

private lemma V_eq_up_inside {w : R2} (hw : w 0 ^ 2 + w 1 ^ 2 < 1) : V w = ![0, 1] := by
  have hopen : IsOpen {z : R2 | z 0 ^ 2 + z 1 ^ 2 < 1} :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hev : xTot =ᶠ[𝓝 w] fun z => z 1 :=
    Filter.mem_of_superset (hopen.mem_nhds hw) fun z hz => by
      have hz' : z 0 ^ 2 + z 1 ^ 2 < 1 := hz
      have h5 : -5 < z 1 := by
        have hsq : z 1 ^ 2 < 1 := by linarith [sq_nonneg (z 0)]
        nlinarith
      change xTot z = z 1
      rw [xTot_eq_x1_of_lt_five h5, x1_eq_v_of_le_one hz'.le]
  have hpos_diff : DifferentiableAt ℝ (fun z : R2 => z 1) w :=
    (contDiff_apply ℝ ℝ (1 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp) w
  have hd0 : partialDeriv 0 xTot w = 0 := by
    rw [partialDeriv_congr_nhds 0 hev]
    exact (hasDerivAt_coord_0 hpos_diff).unique
      (by simpa using hasDerivAt_const (w 0) (w 1))
  have hd1 : partialDeriv 1 xTot w = 1 := by
    rw [partialDeriv_congr_nhds 1 hev]
    exact (hasDerivAt_coord_1 hpos_diff).unique
      (by simpa using hasDerivAt_id' (w 1))
  ext i; fin_cases i <;> simp [V, hd0, hd1]

private lemma V_eq_V1_of_gt_neg_five {w : R2} (hw : -5 < w 1) : V w = V1 w := by
  have hopen : IsOpen {z : R2 | -5 < z 1} := isOpen_lt continuous_const (continuous_apply 1)
  have hev : xTot =ᶠ[𝓝 w] x1 :=
    Filter.mem_of_superset (hopen.mem_nhds hw) fun _ hz => xTot_eq_x1_of_lt_five hz
  have hd0 := partialDeriv_congr_nhds 0 hev
  have hd1 := partialDeriv_congr_nhds 1 hev
  ext i; fin_cases i <;> simp [V, V1, hd0, hd1]

private lemma V_eq_refl_V1_of_lt_neg_five {w : R2} (hw : w 1 < -5) :
    V w = ![-(V1 (reflShift w) 0), V1 (reflShift w) 1] := by
  have hopen : IsOpen {z : R2 | z 1 < -5} := isOpen_lt (continuous_apply 1) continuous_const
  have hev : xTot =ᶠ[𝓝 w] fun z => 10 + x1 (reflShift z) :=
    Filter.mem_of_superset (hopen.mem_nhds hw) fun _ hz => xTot_eq_x2_of_lt_neg_five hz
  have hd0 : partialDeriv 0 xTot w = -partialDeriv 0 x1 (reflShift w) := by
    rw [partialDeriv_congr_nhds 0 hev]
    have hcomp : HasDerivAt (fun u => 10 + x1 ![-u, w 1 + 10])
        (-partialDeriv 0 x1 (reflShift w)) (w 0) := by
      have hc : HasDerivAt (fun u : ℝ => (![-u, w 1 + 10] : R2)) ![-1, 0] (w 0) := by
        rw [hasDerivAt_pi]; intro j; fin_cases j
        · simpa using hasDerivAt_neg_id (w 0)
        · simpa using hasDerivAt_const (w 0) (w 1 + 10)
      simpa [reflShift] using (hasDerivAt_comp_R2 (x1_contDiff.differentiable (by simp) _) hc).const_add 10
    have hdiff : DifferentiableAt ℝ (fun z => 10 + x1 (reflShift z)) w :=
      ((x1_contDiff.comp reflShift_contDiff).differentiable (by simp) w).const_add 10
    exact (hasDerivAt_coord_0 hdiff).unique hcomp
  have hd1 : partialDeriv 1 xTot w = partialDeriv 1 x1 (reflShift w) := by
    rw [partialDeriv_congr_nhds 1 hev]
    have hcomp : HasDerivAt (fun v => 10 + x1 ![-w 0, v + 10])
        (partialDeriv 1 x1 (reflShift w)) (w 1) := by
      have hc : HasDerivAt (fun v : ℝ => (![-w 0, v + 10] : R2)) ![0, 1] (w 1) := by
        rw [hasDerivAt_pi]; intro j; fin_cases j
        · simpa using hasDerivAt_const (w 1) (-w 0)
        · simpa using (hasDerivAt_id (w 1)).add_const 10
      simpa [reflShift] using (hasDerivAt_comp_R2 (x1_contDiff.differentiable (by simp) _) hc).const_add 10
    have hdiff : DifferentiableAt ℝ (fun z => 10 + x1 (reflShift z)) w :=
      ((x1_contDiff.comp reflShift_contDiff).differentiable (by simp) w).const_add 10
    exact (hasDerivAt_coord_1 hdiff).unique hcomp
  ext i; fin_cases i <;> simp [V, V1, hd0, hd1, neg_div]

private lemma V1_neg (w : R2) : V1 (-w) = V1 w := by
  have hd : ∀ i : Fin 2, partialDeriv i x1 (-w) = partialDeriv i x1 w := by
    intro i
    have hneg : (fun z : R2 => x1 (-z)) = fun z => -x1 z := funext x1_neg
    have h1 : fderiv ℝ (fun z : R2 => x1 (-z)) w = -(fderiv ℝ x1 (-w)) := by
      have h := (x1_contDiff.differentiable (by simp) (-w)).hasFDerivAt.comp w
        (hasFDerivAt_id w).neg
      simpa [Function.comp_def] using h.fderiv
    have h2 : fderiv ℝ (fun z : R2 => -x1 z) w = -(fderiv ℝ x1 w) :=
      (x1_contDiff.differentiable (by simp) w).hasFDerivAt.neg.fderiv
    have heq : fderiv ℝ x1 (-w) = fderiv ℝ x1 w := by
      have : -(fderiv ℝ x1 (-w)) = -(fderiv ℝ x1 w) := by rw [← h1, hneg, h2]
      exact neg_injective this
    unfold partialDeriv; rw [heq]
  ext i; fin_cases i <;> simp [V1, hd 0, hd 1]

private lemma V_hasCompactSupport_fderiv : HasCompactSupport (fderiv ℝ V) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R2) 20) ?_
  intro w hw
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have h20 : 20 < |w 0| ∨ 20 < |w 1| := by
    by_contra hall
    push Not at hall
    have hle : ‖w‖ ≤ 20 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
      fin_cases i
      · exact hall.1
      · exact hall.2
    linarith
  have h1 : 9 < w 0 ^ 2 + w 1 ^ 2 := by
    rcases h20 with h | h
    · have : 400 < w 0 ^ 2 := by nlinarith [sq_abs (w 0)]
      nlinarith [sq_nonneg (w 1)]
    · have : 400 < w 1 ^ 2 := by nlinarith [sq_abs (w 1)]
      nlinarith [sq_nonneg (w 0)]
  have h2 : 9 < (-w 0) ^ 2 + (w 1 + 10) ^ 2 := by
    rcases h20 with h | h
    · have : 400 < w 0 ^ 2 := by nlinarith [sq_abs (w 0)]
      nlinarith [sq_nonneg (w 1 + 10)]
    · rcases lt_or_ge (w 1) 0 with hn | hp
      · have : w 1 < -20 := by rw [abs_of_neg hn] at h; linarith
        nlinarith [sq_nonneg (w 0)]
      · have : 20 < w 1 := by rw [abs_of_nonneg hp] at h; linarith
        nlinarith [sq_nonneg (w 0)]
  have hopen : IsOpen {z : R2 | 9 < z 0 ^ 2 + z 1 ^ 2 ∧ 9 < (-z 0) ^ 2 + (z 1 + 10) ^ 2} :=
    (isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))).inter
      (isOpen_lt continuous_const ((((continuous_apply 0).neg).pow 2).add
        (((continuous_apply 1).add continuous_const).pow 2)))
  have hev : V =ᶠ[𝓝 w] Function.const R2 ![0, -1] :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) fun _ hz => V_eq_const_outside hz.1 hz.2
  have hfz : fderiv ℝ V w = 0 := by simp [hev.fderiv_eq, fderiv_const]
  exact hw hfz

private lemma V_lipschitz : ∃ L : NNReal, LipschitzWith L V := by
  have hcs := V_hasCompactSupport_fderiv
  have hcont : Continuous (fun w => ‖fderiv ℝ V w‖) :=
    (V_contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hcs.comp_left norm_zero)
  refine ⟨Real.toNNReal (max C 0), ?_⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (V_contDiff.differentiable (by simp)) fun w => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
  have hw := hC w
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hw
  exact hw.trans (le_max_left C 0)

/-! ### Section 2: Global `C^∞` ODE flow of `V` via Nemytskii `C^∞` and Banach IFT -/

private abbrev I01 := Set.Icc (0 : ℝ) 1
private abbrev PathSpace := I01 →ᵇ R2

private lemma hasCompactSupport_fderiv_of_hasCompactSupport_fderiv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : R2 → G} (hcs : HasCompactSupport (fderiv ℝ F)) :
    HasCompactSupport (fderiv ℝ (fderiv ℝ F)) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro w hw
  by_contra hnot
  have hnhds : (tsupport (fderiv ℝ F))ᶜ ∈ 𝓝 w :=
    (isClosed_tsupport (fderiv ℝ F)).isOpen_compl.mem_nhds hnot
  have hev : fderiv ℝ F =ᶠ[𝓝 w] Function.const R2 0 :=
    Filter.mem_of_superset hnhds fun z hz => image_eq_zero_of_notMem_tsupport hz
  have h0 : fderiv ℝ (fderiv ℝ F) w = 0 := by simp [hev.fderiv_eq]
  exact hw h0

/-- Pointwise evaluation bilinear map `(I01 →ᵇ (E →L F)) → ((I01 →ᵇ E) →L (I01 →ᵇ F))`. -/
private noncomputable def pointwiseApplyCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : I01 →ᵇ (R2 →L[ℝ] G)) : PathSpace →L[ℝ] (I01 →ᵇ G) :=
  LinearMap.mkContinuous
    ({ toFun := fun h =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun s => A s (h s), A.continuous.clm_apply h.continuous⟩
       map_add' := fun h₁ h₂ => by ext s; simp
       map_smul' := fun c h => by ext s; simp } : PathSpace →ₗ[ℝ] (I01 →ᵇ G))
    ‖A‖ (fun h => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr fun s => ?_
      exact (ContinuousLinearMap.le_opNorm (A s) (h s)).trans
        (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A s)
          (BoundedContinuousFunction.norm_coe_le_norm h s)
          (norm_nonneg _) (norm_nonneg _)))

private lemma pointwiseApplyCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : I01 →ᵇ (R2 →L[ℝ] G)) (h : PathSpace) (s : I01) :
    pointwiseApplyCLM A h s = A s (h s) := rfl

/-- Nemytskii composition operator `γ ↦ F ∘ γ` on `I01 →ᵇ ℝ²`. -/
private noncomputable def nemytskii {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → G) (hF : Continuous F) (γ : PathSpace) : I01 →ᵇ G :=
  BoundedContinuousFunction.mkOfCompact ⟨fun s => F (γ s), hF.comp γ.continuous⟩

private lemma nemytskii_hasFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : R2 → G} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hcs : HasCompactSupport (fderiv ℝ F)) (γ : PathSpace) :
    HasFDerivAt (nemytskii F hF.continuous)
      (pointwiseApplyCLM (nemytskii (fderiv ℝ F) (hF.continuous_fderiv (by simp)) γ)) γ := by
  have hDF_uc : UniformContinuous (fderiv ℝ F) :=
    hcs.uniformContinuous_of_continuous (hF.continuous_fderiv (by simp))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.uniformContinuous_iff] at hDF_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hDF_uc ε hε
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : PathSpace) hδ_pos) fun h hh => ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  show ‖nemytskii F hF.continuous (γ + h) - nemytskii F hF.continuous γ -
      pointwiseApplyCLM (nemytskii (fderiv ℝ F) (hF.continuous_fderiv (by simp)) γ) h‖ ≤ ε * ‖h‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg h))]
  intro s
  simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
    pointwiseApplyCLM_apply, nemytskii, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk]
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => F (γ s + u • h s)) (fderiv ℝ F (γ s + t • h s) (h s)) t := by
    intro t _
    have hline : HasDerivAt (fun u : ℝ => γ s + u • h s) (h s) t := by
      simpa using ((hasDerivAt_id t).smul_const (h s)).const_add (γ s)
    exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
  have hcont_int : Continuous (fun t : ℝ => fderiv ℝ F (γ s + t • h s) (h s)) :=
    ((hF.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : F (γ s + h s) - F (γ s) = ∫ t in (0 : ℝ)..1, fderiv ℝ F (γ s + t • h s) (h s) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hcont_int.intervalIntegrable 0 1)
    simpa using h1.symm
  have hsub : F (γ s + h s) - F (γ s) - fderiv ℝ F (γ s) (h s) =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ F (γ s + t • h s) - fderiv ℝ F (γ s)) (h s) := by
    rw [hftc]
    have hc : fderiv ℝ F (γ s) (h s) = ∫ _ in (0 : ℝ)..1, fderiv ℝ F (γ s) (h s) := by simp
    rw [hc, ← intervalIntegral.integral_sub (hcont_int.intervalIntegrable 0 1) intervalIntegrable_const]
    rfl
  rw [hsub]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(fderiv ℝ F (γ s + t • h s) - fderiv ℝ F (γ s)) (h s)‖ ≤ ε * ‖h‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hdist : dist (γ s + t • h s) (γ s) < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      calc t * ‖h s‖ ≤ 1 * ‖h‖ := mul_le_mul ht.2 (BoundedContinuousFunction.norm_coe_le_norm h s)
            (norm_nonneg _) (by norm_num)
        _ = ‖h‖ := one_mul _
        _ < δ := hh
    have hDF := (hδ hdist).le
    rw [dist_eq_norm] at hDF
    exact (ContinuousLinearMap.le_opNorm _ (h s)).trans
      (mul_le_mul hDF (BoundedContinuousFunction.norm_coe_le_norm h s) (norm_nonneg _) hε.le)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

private lemma nemytskii_contDiff_nat :
    ∀ (n : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : R2 → G) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (_ : HasCompactSupport (fderiv ℝ F)),
      ContDiff ℝ n (nemytskii F hF.continuous)
  | 0, G, _, _, _, F, hF, hcs => by
    change ContDiff ℝ (0 : WithTop ℕ∞) (nemytskii F hF.continuous)
    rw [contDiff_zero]
    have hcont : Continuous (fun w => ‖fderiv ℝ F w‖) :=
      (hF.continuous_fderiv (by simp)).norm
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hcs.comp_left norm_zero)
    have hlip : LipschitzWith (Real.toNNReal (max C 0)) F :=
      lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp)) fun w => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
        have hw := hC w
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hw
        exact hw.trans (le_max_left C 0)
    have hlip_nem : LipschitzWith (Real.toNNReal (max C 0)) (nemytskii F hF.continuous) := by
      refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_
      rw [BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
      intro s
      exact (hlip.dist_le_mul (γ₁ s) (γ₂ s)).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist s) (NNReal.coe_nonneg _))
    exact hlip_nem.continuous
  | n + 1, G, _, _, _, F, hF, hcs => by
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (nemytskii F hF.continuous)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun γ => (nemytskii_hasFDerivAt hF hcs γ).differentiableAt, by simp, ?_⟩
    have hfd_eq : fderiv ℝ (nemytskii F hF.continuous) =
        fun γ => pointwiseApplyCLM (nemytskii (fderiv ℝ F) (hF.continuous_fderiv (by simp)) γ) := by
      funext γ; exact (nemytskii_hasFDerivAt hF hcs γ).fderiv
    rw [hfd_eq]
    have hih := nemytskii_contDiff_nat n (fderiv ℝ F) (hF.fderiv_right (by simp))
      (hasCompactSupport_fderiv_of_hasCompactSupport_fderiv hcs)
    have hcd_pw : ContDiff ℝ (⊤ : ℕ∞) (fun A : I01 →ᵇ (R2 →L[ℝ] G) => pointwiseApplyCLM A) :=
      IsBoundedLinearMap.contDiff
        { map_add := fun A₁ A₂ => by ext h s; simp [pointwiseApplyCLM_apply]
          map_smul := fun c A => by ext h s; simp [pointwiseApplyCLM_apply]
          bound := ⟨1, zero_lt_one, fun A => by
            rw [one_mul]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun h => ?_
            rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg h))]
            intro s
            rw [pointwiseApplyCLM_apply]
            exact (ContinuousLinearMap.le_opNorm (A s) (h s)).trans
              (mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm A s)
                (BoundedContinuousFunction.norm_coe_le_norm h s)
                (norm_nonneg _) (norm_nonneg _))⟩ }
    exact (hcd_pw.of_le (WithTop.coe_le_coe.mpr le_top)).comp hih

private lemma nemytskii_V_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (nemytskii V V_contDiff.continuous) :=
  contDiff_infty.mpr fun n => nemytskii_contDiff_nat n V V_contDiff V_hasCompactSupport_fderiv

/-- Extend `γ : I01 →ᵇ ℝ²` to `ℝ → ℝ²` by clamping to `[0, 1]`. -/
private def clamp01 (s : ℝ) : I01 :=
  ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma clamp01_continuous : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clamp01_eq_self {s : ℝ} (hs : s ∈ I01) : (clamp01 s : ℝ) = s := by
  simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]

/-- Bounded linear Volterra integration operator `(intCLM γ)(s) = ∫₀ˢ γ(u) du` on `I01 →ᵇ ℝ²`. -/
private noncomputable def intCLM : PathSpace →L[ℝ] PathSpace :=
  LinearMap.mkContinuous
    ({ toFun := fun γ =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun s => ∫ u in (0 : ℝ)..(s : ℝ), γ (clamp01 u), by
            have hc : Continuous (fun r : ℝ => ∫ u in (0 : ℝ)..r, γ (clamp01 u)) :=
              intervalIntegral.continuous_primitive (μ := volume)
                (fun a b => (γ.continuous.comp clamp01_continuous).intervalIntegrable a b) 0
            exact hc.comp continuous_subtype_val⟩
       map_add' := fun γ₁ γ₂ => by
        apply BoundedContinuousFunction.ext; intro s
        exact intervalIntegral.integral_add
          ((γ₁.continuous.comp clamp01_continuous).intervalIntegrable _ _)
          ((γ₂.continuous.comp clamp01_continuous).intervalIntegrable _ _)
       map_smul' := fun c γ => by
        apply BoundedContinuousFunction.ext; intro s
        exact intervalIntegral.integral_smul c (fun u => γ (clamp01 u)) } : PathSpace →ₗ[ℝ] PathSpace)
    1 (fun γ => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg γ)]
      intro s
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (s : ℝ))
        (C := ‖γ‖) (f := fun u => γ (clamp01 u))
        (fun u _ => BoundedContinuousFunction.norm_coe_le_norm γ _)
      calc ‖∫ u in (0 : ℝ)..(s : ℝ), γ (clamp01 u)‖
          ≤ ‖γ‖ * |(s : ℝ) - 0| := hle
        _ ≤ ‖γ‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg γ)
            rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
        _ = ‖γ‖ := mul_one _)

private lemma intCLM_norm_le_one : ‖intCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Fixed Lipschitz constant `LV` for `V` and small time step `δFlow = 1 / (2 (LV + 1))`. -/
private noncomputable def LV : NNReal := Classical.choose V_lipschitz

private lemma V_lip : LipschitzWith LV V := Classical.choose_spec V_lipschitz

private noncomputable def δFlow : ℝ := 1 / (2 * ((LV : ℝ) + 1))

private lemma δFlow_pos : 0 < δFlow := by
  unfold δFlow; positivity

private lemma δFlow_mul_LV_lt_half : δFlow * (LV : ℝ) < 1 / 2 := by
  unfold δFlow
  have hpos : (0 : ℝ) < (LV : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Constant path `s ↦ w` as a bounded linear map `ℝ² →L (I01 →ᵇ ℝ²)`. -/
private noncomputable def constPathCLM : R2 →L[ℝ] PathSpace :=
  LinearMap.mkContinuous
    ({ toFun := fun w => BoundedContinuousFunction.const I01 w
       map_add' := fun _ _ => by ext s; rfl
       map_smul' := fun _ _ => by ext s; rfl } : R2 →ₗ[ℝ] PathSpace)
    1 (fun w => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg w)]
      intro _; exact le_rfl)

/-- Evaluation at `s = 1` as a bounded linear map `(I01 →ᵇ ℝ²) →L ℝ²`. -/
private noncomputable def evalOneCLM : PathSpace →L[ℝ] R2 :=
  LinearMap.mkContinuous
    ({ toFun := fun γ => γ ⟨1, ⟨by norm_num, le_rfl⟩⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : PathSpace →ₗ[ℝ] R2)
    1 (fun γ => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm γ _)

/-- Picard operator `P(t, w)(γ) = const_w + t • intCLM (V ∘ γ)` on `I01 →ᵇ ℝ²`. -/
private noncomputable def picardOp (t : ℝ) (w : R2) (γ : PathSpace) : PathSpace :=
  constPathCLM w + t • intCLM (nemytskii V V_contDiff.continuous γ)

private lemma picardOp_contracting {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) :
    ContractingWith (1 / 2 : NNReal) (picardOp t w) := by
  refine ⟨by norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_
  have hsub_eq : picardOp t w γ₁ - picardOp t w γ₂ =
      t • intCLM (nemytskii V V_contDiff.continuous γ₁ - nemytskii V V_contDiff.continuous γ₂) := by
    rw [map_sub, smul_sub]
    simp only [picardOp, add_sub_add_left_eq_sub]
  rw [dist_eq_norm, dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs]
  have h1 : ‖intCLM (nemytskii V V_contDiff.continuous γ₁ - nemytskii V V_contDiff.continuous γ₂)‖ ≤
      ‖nemytskii V V_contDiff.continuous γ₁ - nemytskii V V_contDiff.continuous γ₂‖ := by
    calc _ ≤ ‖intCLM‖ * _ := intCLM.le_opNorm _
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right intCLM_norm_le_one (norm_nonneg _)
      _ = _ := one_mul _
  have h2 : ‖nemytskii V V_contDiff.continuous γ₁ - nemytskii V V_contDiff.continuous γ₂‖ ≤
      (LV : ℝ) * ‖γ₁ - γ₂‖ := by
    rw [BoundedContinuousFunction.norm_le (mul_nonneg (NNReal.coe_nonneg LV) (norm_nonneg _))]
    intro s
    have hl := V_lip.dist_le_mul (γ₁ s) (γ₂ s)
    rw [dist_eq_norm, dist_eq_norm] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (γ₁ - γ₂) s)
      (NNReal.coe_nonneg LV))
  calc |t| * ‖intCLM (nemytskii V V_contDiff.continuous γ₁ - nemytskii V V_contDiff.continuous γ₂)‖
      ≤ δFlow * ((LV : ℝ) * ‖γ₁ - γ₂‖) :=
        mul_le_mul ht (h1.trans h2) (norm_nonneg _) δFlow_pos.le
    _ = (δFlow * (LV : ℝ)) * ‖γ₁ - γ₂‖ := by ring
    _ ≤ ((1 / 2 : NNReal) : ℝ) * ‖γ₁ - γ₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast δFlow_mul_LV_lt_half.le

/-- Unique fixed point path `γSmall t w ∈ C([0,1], ℝ²)` for `|t| ≤ δFlow`. -/
private noncomputable def γSmall (t : ℝ) (w : R2) : PathSpace :=
  if h : |t| ≤ δFlow then
    (picardOp_contracting h w).fixedPoint (picardOp t w)
  else
    constPathCLM w

private lemma γSmall_fixed {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) :
    picardOp t w (γSmall t w) = γSmall t w := by
  simp only [γSmall, dif_pos ht]
  exact (picardOp_contracting ht w).fixedPoint_isFixedPt

private lemma γSmall_unique {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) {γ : PathSpace}
    (hγ : picardOp t w γ = γ) : γ = γSmall t w := by
  simp only [γSmall, dif_pos ht]
  exact (picardOp_contracting ht w).fixedPoint_unique hγ

/-- Small-time flow map `ΦSmall(t, w) = (γSmall t w)(1)`. -/
private noncomputable def ΦSmall (t : ℝ) (w : R2) : R2 :=
  evalOneCLM (γSmall t w)

/-- Banach-space map `Ψ(t, γ) = (t, γ - t • intCLM (V ∘ γ))` on `ℝ × C([0,1], ℝ²)`. -/
private noncomputable def psiBanach (p : ℝ × PathSpace) : ℝ × PathSpace :=
  (p.1, p.2 - p.1 • intCLM (nemytskii V V_contDiff.continuous p.2))

private lemma psiBanach_contDiff : ContDiff ℝ (⊤ : ℕ∞) psiBanach := by
  refine contDiff_fst.prodMk ?_
  exact contDiff_snd.sub
    (contDiff_fst.smul (intCLM.contDiff.comp (nemytskii_V_contDiff.comp contDiff_snd)))

private lemma psiBanach_γSmall {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) :
    psiBanach (t, γSmall t w) = (t, constPathCLM w) := by
  have hfix : constPathCLM w + t • intCLM (nemytskii V V_contDiff.continuous (γSmall t w)) = γSmall t w :=
    γSmall_fixed ht w
  apply Prod.ext
  · rfl
  · change γSmall t w - t • intCLM (nemytskii V V_contDiff.continuous (γSmall t w)) = constPathCLM w
    exact sub_eq_of_eq_add hfix.symm

private lemma psiBanach_hasFDerivAt_equiv {t₀ : ℝ} (ht₀ : |t₀| < δFlow) (γ₀ : PathSpace) :
    ∃ e : (ℝ × PathSpace) ≃L[ℝ] (ℝ × PathSpace),
      HasFDerivAt psiBanach (e : (ℝ × PathSpace) →L[ℝ] (ℝ × PathSpace)) (t₀, γ₀) := by
  let v₀ : PathSpace := intCLM (nemytskii V V_contDiff.continuous γ₀)
  let A : PathSpace →L[ℝ] PathSpace :=
    intCLM.comp (pointwiseApplyCLM (nemytskii (fderiv ℝ V) (V_contDiff.continuous_fderiv (by simp)) γ₀))
  have hA_norm : ‖t₀ • A‖ < 1 := by
    have hAn : ‖A‖ ≤ (LV : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg LV) fun h => ?_
      change ‖intCLM (pointwiseApplyCLM _ h)‖ ≤ (LV : ℝ) * ‖h‖
      have h1 : ‖intCLM (pointwiseApplyCLM (nemytskii (fderiv ℝ V)
            (V_contDiff.continuous_fderiv (by simp)) γ₀) h)‖ ≤
          ‖pointwiseApplyCLM (nemytskii (fderiv ℝ V)
            (V_contDiff.continuous_fderiv (by simp)) γ₀) h‖ := by
        calc _ ≤ ‖intCLM‖ * _ := intCLM.le_opNorm _
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right intCLM_norm_le_one (norm_nonneg _)
          _ = _ := one_mul _
      have h2 : ‖pointwiseApplyCLM (nemytskii (fderiv ℝ V)
            (V_contDiff.continuous_fderiv (by simp)) γ₀) h‖ ≤ (LV : ℝ) * ‖h‖ := by
        rw [BoundedContinuousFunction.norm_le (mul_nonneg (NNReal.coe_nonneg LV) (norm_nonneg h))]
        intro s
        have hdf : ‖fderiv ℝ V (γ₀ s)‖ ≤ (LV : ℝ) := norm_fderiv_le_of_lipschitz ℝ V_lip
        rw [pointwiseApplyCLM_apply]
        exact (ContinuousLinearMap.le_opNorm _ (h s)).trans
          (mul_le_mul hdf (BoundedContinuousFunction.norm_coe_le_norm h s)
            (norm_nonneg _) (NNReal.coe_nonneg LV))
      exact h1.trans h2
    calc ‖t₀ • A‖ ≤ ‖t₀‖ * ‖A‖ := ContinuousLinearMap.opNorm_smul_le t₀ A
      _ = |t₀| * ‖A‖ := by rw [Real.norm_eq_abs]
      _ ≤ δFlow * (LV : ℝ) := mul_le_mul ht₀.le hAn (norm_nonneg A) δFlow_pos.le
      _ < 1 / 2 := δFlow_mul_LV_lt_half
      _ < 1 := by norm_num
  let u : (PathSpace →L[ℝ] PathSpace)ˣ := Units.oneSub (t₀ • A) hA_norm
  let U : PathSpace →L[ℝ] PathSpace := u.val
  let Uinv : PathSpace →L[ℝ] PathSpace := (u⁻¹).val
  have hU_val : U = ContinuousLinearMap.id ℝ PathSpace - t₀ • A := rfl
  have hU_left : ∀ h : PathSpace, Uinv (U h) = h := fun h => by
    have hmul : Uinv * U = 1 := u.inv_mul
    exact congrFun (congrArg DFunLike.coe hmul) h
  have hU_right : ∀ k : PathSpace, U (Uinv k) = k := fun k => by
    have hmul : U * Uinv = 1 := u.mul_inv
    exact congrFun (congrArg DFunLike.coe hmul) k
  let fwd : (ℝ × PathSpace) →L[ℝ] (ℝ × PathSpace) :=
    (ContinuousLinearMap.fst ℝ ℝ PathSpace).prod
      (((-ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ PathSpace) v₀)) +
        U.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace))
  let bwd : (ℝ × PathSpace) →L[ℝ] (ℝ × PathSpace) :=
    (ContinuousLinearMap.fst ℝ ℝ PathSpace).prod
      (Uinv.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ PathSpace) v₀))
  let e : (ℝ × PathSpace) ≃L[ℝ] (ℝ × PathSpace) :=
    { toLinearEquiv :=
        { toFun := fwd
          invFun := bwd
          map_add' := fwd.map_add
          map_smul' := fwd.map_smul
          left_inv := fun ⟨dt, h⟩ => by
            apply Prod.ext
            · rfl
            · simp only [fwd, bwd, ContinuousLinearMap.prod_apply, add_apply,
                neg_apply, ContinuousLinearMap.smulRight_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd']
              rw [neg_add_cancel_comm, hU_left]
          right_inv := fun ⟨dt, k⟩ => by
            apply Prod.ext
            · rfl
            · simp only [fwd, bwd, ContinuousLinearMap.prod_apply, add_apply,
                neg_apply, ContinuousLinearMap.smulRight_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                ContinuousLinearMap.coe_snd']
              rw [hU_right]; abel }
      continuous_toFun := fwd.continuous
      continuous_invFun := bwd.continuous }
  refine ⟨e, ?_⟩
  have hnem : HasFDerivAt (fun p : ℝ × PathSpace => intCLM (nemytskii V V_contDiff.continuous p.2))
      (A.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace)) (t₀, γ₀) := by
    have h1 := intCLM.hasFDerivAt.comp (t₀, γ₀)
      ((nemytskii_hasFDerivAt V_contDiff V_hasCompactSupport_fderiv γ₀).comp (t₀, γ₀)
        (hasFDerivAt_snd (𝕜 := ℝ)))
    simpa [Function.comp_def, A, ContinuousLinearMap.comp_assoc] using h1
  have hsmul : HasFDerivAt (fun p : ℝ × PathSpace => p.1 • intCLM (nemytskii V V_contDiff.continuous p.2))
      (t₀ • (A.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace)) +
        (ContinuousLinearMap.fst ℝ ℝ PathSpace).smulRight v₀) (t₀, γ₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).smul hnem
  have h2 : HasFDerivAt (fun p : ℝ × PathSpace =>
        p.2 - p.1 • intCLM (nemytskii V V_contDiff.continuous p.2))
      ((ContinuousLinearMap.snd ℝ ℝ PathSpace) -
        (t₀ • (A.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace)) +
          (ContinuousLinearMap.fst ℝ ℝ PathSpace).smulRight v₀)) (t₀, γ₀) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).sub hsmul
  have hprod := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk h2
  have he_eq : (e : (ℝ × PathSpace) →L[ℝ] (ℝ × PathSpace)) =
      (ContinuousLinearMap.fst ℝ ℝ PathSpace).prod
        ((ContinuousLinearMap.snd ℝ ℝ PathSpace) -
          (t₀ • (A.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace)) +
            (ContinuousLinearMap.fst ℝ ℝ PathSpace).smulRight v₀)) := by
    apply ContinuousLinearMap.ext; intro ⟨dt, h⟩
    apply Prod.ext
    · rfl
    · change (fwd (dt, h)).2 =
          ((ContinuousLinearMap.snd ℝ ℝ PathSpace -
            (t₀ • (A.comp (ContinuousLinearMap.snd ℝ ℝ PathSpace)) +
              (ContinuousLinearMap.fst ℝ ℝ PathSpace).smulRight v₀)) (dt, h))
      simp only [fwd, ContinuousLinearMap.prod_apply, add_apply,
        sub_apply, neg_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', hU_val, ContinuousLinearMap.id_apply]
      abel
  rw [he_eq]
  exact hprod

private lemma ΦSmall_contDiffAt {t₀ : ℝ} (ht₀ : |t₀| < δFlow) (w₀ : R2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × R2 => ΦSmall p.1 p.2) (t₀, w₀) := by
  let γ₀ : PathSpace := γSmall t₀ w₀
  obtain ⟨e, he⟩ := psiBanach_hasFDerivAt_equiv ht₀ γ₀
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) psiBanach (t₀, γ₀) := psiBanach_contDiff.contDiffAt
  have hloc := hcd.to_localInverse he (by simp)
  have himg : psiBanach (t₀, γ₀) = (t₀, constPathCLM w₀) := psiBanach_γSmall ht₀.le w₀
  rw [himg] at hloc
  let locInv : (ℝ × PathSpace) → (ℝ × PathSpace) := hcd.localInverse he (by simp)
  have hright : ∀ᶠ q in 𝓝 (t₀, constPathCLM w₀), psiBanach (locInv q) = q := by
    have h := (hcd.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
    rw [himg] at h; exact h
  let emb : (ℝ × R2) → (ℝ × PathSpace) := fun p => (p.1, constPathCLM p.2)
  have hemb_cd : ContDiff ℝ (⊤ : ℕ∞) emb :=
    contDiff_fst.prodMk (constPathCLM.contDiff.comp contDiff_snd)
  have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × R2 => evalOneCLM (locInv (emb p)).2) (t₀, w₀) :=
    evalOneCLM.contDiff.contDiffAt.comp _
      (contDiffAt_snd.comp _ (hloc.comp (t₀, w₀) hemb_cd.contDiffAt))
  have hnhds_t : {p : ℝ × R2 | |p.1| < δFlow} ∈ 𝓝 (t₀, w₀) :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds ht₀
  have hev_eq : (fun p : ℝ × R2 => evalOneCLM (locInv (emb p)).2) =ᶠ[𝓝 (t₀, w₀)]
      (fun p : ℝ × R2 => ΦSmall p.1 p.2) := by
    have hpull : ∀ᶠ p in 𝓝 (t₀, w₀), psiBanach (locInv (emb p)) = emb p :=
      (hemb_cd.continuous.continuousAt (x := (t₀, w₀))).preimage_mem_nhds hright
    filter_upwards [hpull, hnhds_t] with p hp hpt
    have hpsi : psiBanach (locInv (emb p)) = (p.1, constPathCLM p.2) := hp
    have ht_eq : (locInv (emb p)).1 = p.1 := congrArg Prod.fst hpsi
    have hγ_eq : (locInv (emb p)).2 - p.1 • intCLM (nemytskii V V_contDiff.continuous (locInv (emb p)).2) =
        constPathCLM p.2 := by
      have h2 := congrArg Prod.snd hpsi
      simpa [psiBanach, ht_eq] using h2
    have hfix : picardOp p.1 p.2 (locInv (emb p)).2 = (locInv (emb p)).2 := by
      unfold picardOp; rw [← hγ_eq]; abel
    have huniq := γSmall_unique hpt.le p.2 hfix
    simp only [ΦSmall, huniq]
  exact hcomp_cd.congr_of_eventuallyEq hev_eq.symm

/-- For `|t| ≤ δFlow`, `s ↦ γSmall t w s` solves `γ'(s) = t • V(γ(s))` on `[0, 1]`. -/
private lemma γSmall_eval_zero {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) :
    γSmall t w ⟨0, ⟨le_rfl, by norm_num⟩⟩ = w := by
  have hfix := γSmall_fixed ht w
  have h := congrFun (congrArg DFunLike.coe hfix) ⟨0, ⟨le_rfl, by norm_num⟩⟩
  simpa [picardOp, constPathCLM, intCLM] using h.symm

private lemma γSmall_scale {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) {u : ℝ} (hu : u ∈ I01) :
    ∀ s : I01, γSmall (t * u) w s = γSmall t w ⟨u * s.1, ⟨mul_nonneg hu.1 s.2.1,
      mul_le_one₀ hu.2 s.2.1 s.2.2⟩⟩ := by
  have htu : |t * u| ≤ δFlow := by
    rw [abs_mul, abs_of_nonneg hu.1]
    calc |t| * u ≤ δFlow * 1 := mul_le_mul ht hu.2 hu.1 δFlow_pos.le
      _ = δFlow := mul_one _
  let η : PathSpace :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun s => γSmall t w ⟨u * s.1, ⟨mul_nonneg hu.1 s.2.1, mul_le_one₀ hu.2 s.2.1 s.2.2⟩⟩,
        (γSmall t w).continuous.comp (Continuous.subtype_mk
          (continuous_const.mul continuous_subtype_val) _)⟩
  have hfix : picardOp (t * u) w η = η := by
    apply BoundedContinuousFunction.ext; intro s
    have hfix_t := congrFun (congrArg DFunLike.coe (γSmall_fixed ht w))
      ⟨u * s.1, ⟨mul_nonneg hu.1 s.2.1, mul_le_one₀ hu.2 s.2.1 s.2.2⟩⟩
    change w + (t * u) • ∫ r in (0 : ℝ)..(s : ℝ), V (η (clamp01 r)) = η s
    have hsub : u • ∫ r in (0 : ℝ)..(s : ℝ), V (η (clamp01 r)) =
        ∫ v in (0 : ℝ)..(u * s.1), V (γSmall t w (clamp01 v)) := by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have h1 := intervalIntegral.integral_comp_mul_left
          (f := fun v => V (γSmall t w (clamp01 v))) (a := (0 : ℝ)) (b := (s : ℝ)) hu0
        have hsm : u • (∫ r in (0 : ℝ)..(s : ℝ), V (γSmall t w (clamp01 (u * r)))) =
            ∫ v in (0 : ℝ)..(u * s.1), V (γSmall t w (clamp01 v)) := by
          rw [mul_zero] at h1
          have := congrArg (u • ·) h1
          simpa [smul_smul, mul_inv_cancel₀ hu0] using this
        rw [← hsm]
        congr 1
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le s.2.1] at hr
        have hr01 : r ∈ I01 := ⟨hr.1, hr.2.trans s.2.2⟩
        have hcr : (clamp01 r : ℝ) = r := clamp01_eq_self hr01
        have hcur : (clamp01 (u * r) : ℝ) = u * r :=
          clamp01_eq_self ⟨mul_nonneg hu.1 hr01.1, mul_le_one₀ hu.2 hr01.1 hr01.2⟩
        dsimp [η]
        congr 2; ext; simp [hcr, hcur]
    rw [mul_smul, hsub]
    simpa [picardOp, constPathCLM, intCLM, nemytskii, η] using hfix_t
  intro s
  exact congrFun (congrArg DFunLike.coe (γSmall_unique htu w hfix).symm) s

private lemma ΦSmall_eq_γSmall {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) {u : ℝ} (hu : u ∈ I01) :
    ΦSmall (t * u) w = γSmall t w ⟨u, hu⟩ := by
  have h := γSmall_scale ht w hu ⟨1, ⟨by norm_num, le_rfl⟩⟩
  simpa [ΦSmall, evalOneCLM, mul_one] using h

private lemma ΦSmall_zero (w : R2) : ΦSmall 0 w = w := by
  have h := ΦSmall_eq_γSmall (t := 0) (by simp [δFlow_pos.le]) w ⟨le_rfl, by norm_num⟩
  rw [mul_zero] at h
  rw [h, γSmall_eval_zero (by simp [δFlow_pos.le])]

private lemma ΦSmall_integral_eq {t : ℝ} (ht : |t| ≤ δFlow) (w : R2) :
    ΦSmall t w = w + ∫ v in (0 : ℝ)..t, V (ΦSmall v w) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [ΦSmall_zero]
  · rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hmem : (-t / δFlow) ∈ I01 :=
        ⟨div_nonneg (by linarith) δFlow_pos.le,
          (div_le_one δFlow_pos).mpr (by rw [abs_of_neg hneg] at ht; exact ht)⟩
      have hfix := congrFun (congrArg DFunLike.coe
        (γSmall_fixed (t := -δFlow) (by rw [abs_neg, abs_of_pos δFlow_pos]) w)) ⟨-t / δFlow, hmem⟩
      have hlhs : γSmall (-δFlow) w ⟨-t / δFlow, hmem⟩ = ΦSmall t w := by
        have h := ΦSmall_eq_γSmall (t := -δFlow) (by rw [abs_neg, abs_of_pos δFlow_pos]) w hmem
        have heq : -δFlow * (-t / δFlow) = t := by field_simp [δFlow_pos.ne']
        rw [heq] at h; exact h.symm
      rw [hlhs] at hfix
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun v => V (ΦSmall v w)) (a := (0 : ℝ)) (b := -t / δFlow)
        (neg_ne_zero.mpr δFlow_pos.ne')
      have hmul : -δFlow * (-t / δFlow) = t := by field_simp [δFlow_pos.ne']
      rw [mul_zero, hmul] at hsub
      have hsub' : (-δFlow) • ∫ r in (0 : ℝ)..(-t / δFlow), V (ΦSmall (-δFlow * r) w) =
          ∫ v in (0 : ℝ)..t, V (ΦSmall v w) := by
        have := congrArg ((-δFlow) • ·) hsub
        rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr δFlow_pos.ne'), one_smul] at this
        exact this
      rw [← hsub', ← hfix]
      simp only [picardOp, constPathCLM, intCLM, nemytskii, LinearMap.mkContinuous_apply,
        BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply]
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hmem.1] at hr
      have hr01 : r ∈ I01 := ⟨hr.1, hr.2.trans hmem.2⟩
      have hcr : clamp01 r = ⟨r, hr01⟩ := by ext; exact clamp01_eq_self hr01
      rw [hcr, ΦSmall_eq_γSmall (by rw [abs_neg, abs_of_pos δFlow_pos]) w hr01]; rfl
    · have hmem : (t / δFlow) ∈ I01 :=
        ⟨div_nonneg hpos.le δFlow_pos.le,
          (div_le_one δFlow_pos).mpr (by rw [abs_of_pos hpos] at ht; exact ht)⟩
      have hfix := congrFun (congrArg DFunLike.coe
        (γSmall_fixed (t := δFlow) (by rw [abs_of_pos δFlow_pos]) w)) ⟨t / δFlow, hmem⟩
      have hlhs : γSmall δFlow w ⟨t / δFlow, hmem⟩ = ΦSmall t w := by
        have h := ΦSmall_eq_γSmall (t := δFlow) (by rw [abs_of_pos δFlow_pos]) w hmem
        have heq : δFlow * (t / δFlow) = t := by field_simp [δFlow_pos.ne']
        rw [heq] at h; exact h.symm
      rw [hlhs] at hfix
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun v => V (ΦSmall v w)) (a := (0 : ℝ)) (b := t / δFlow) δFlow_pos.ne'
      have hmul : δFlow * (t / δFlow) = t := by field_simp [δFlow_pos.ne']
      rw [mul_zero, hmul] at hsub
      have hsub' : δFlow • ∫ r in (0 : ℝ)..(t / δFlow), V (ΦSmall (δFlow * r) w) =
          ∫ v in (0 : ℝ)..t, V (ΦSmall v w) := by
        have := congrArg (δFlow • ·) hsub
        rw [smul_smul, mul_inv_cancel₀ δFlow_pos.ne', one_smul] at this
        exact this
      rw [← hsub', ← hfix]
      simp only [picardOp, constPathCLM, intCLM, nemytskii, LinearMap.mkContinuous_apply,
        BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply]
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hmem.1] at hr
      have hr01 : r ∈ I01 := ⟨hr.1, hr.2.trans hmem.2⟩
      have hcr : clamp01 r = ⟨r, hr01⟩ := by ext; exact clamp01_eq_self hr01
      rw [hcr, ΦSmall_eq_γSmall (by rw [abs_of_pos δFlow_pos]) w hr01]; rfl

private lemma ΦSmall_hasDerivAt {t : ℝ} (ht : |t| < δFlow) (w : R2) :
    HasDerivAt (fun s => ΦSmall s w) (V (ΦSmall t w)) t := by
  have hcont_on : ContinuousOn (fun s => V (ΦSmall s w)) (Set.Ioo (-δFlow) δFlow) := by
    intro s hs
    have hcd : ContinuousAt (fun r => ΦSmall r w) s :=
      (ΦSmall_contDiffAt (abs_lt.mpr hs) w).continuousAt.comp
        (f := fun r : ℝ => (r, w)) (continuousAt_id.prodMk continuousAt_const)
    exact (V_contDiff.continuous.continuousAt.comp hcd).continuousWithinAt
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-δFlow) δFlow := by
    intro s hs
    rw [mem_uIcc] at hs
    rcases abs_lt.mp ht with ⟨ht1, ht2⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [δFlow_pos], lt_of_le_of_lt h2 ht2⟩
    · exact ⟨lt_of_lt_of_le ht1 h1, by linarith [δFlow_pos]⟩
  have hint_t : IntervalIntegrable (fun s => V (ΦSmall s w)) volume 0 t :=
    (hcont_on.mono hsub).intervalIntegrable
  have hnhds : Set.Ioo (-δFlow) δFlow ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
  have hca : ContinuousAt (fun s => V (ΦSmall s w)) t := hcont_on.continuousAt hnhds
  have hmeas' : StronglyMeasurableAtFilter (fun s => V (ΦSmall s w)) (𝓝 t) volume :=
    hcont_on.stronglyMeasurableAtFilter isOpen_Ioo t (abs_lt.mp ht)
  have hd := (intervalIntegral.integral_hasDerivAt_right hint_t hmeas' hca).const_add w
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with s hs
  exact ΦSmall_integral_eq (abs_lt.mpr hs).le w

/-- Global ODE uniqueness for `γ'(t) = V (γ t)` on any closed interval `[a, b]` with `t₀ ∈ [a, b]`. -/
private lemma ode_V_unique {a b t₀ : ℝ} {γ₁ γ₂ : ℝ → R2} (ht₀ : t₀ ∈ Set.Icc a b)
    (h1d : ∀ t ∈ Set.Icc a b, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2d : ∀ t ∈ Set.Icc a b, HasDerivAt γ₂ (V (γ₂ t)) t)
    (h0 : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ Set.Icc a b, γ₁ t = γ₂ t := by
  have h1c : ContinuousOn γ₁ (Set.Icc a b) := fun s hs => (h1d s hs).continuousAt.continuousWithinAt
  have h2c : ContinuousOn γ₂ (Set.Icc a b) := fun s hs => (h2d s hs).continuousAt.continuousWithinAt
  intro t ht
  rcases eq_or_lt_of_le ht₀.1 with rfl | hlt1
  · exact ODE_solution_unique_of_mem_Icc_right (K := LV) (s := fun _ => Set.univ)
      (v := fun _ x => V x) (fun _ _ => V_lip.lipschitzOnWith)
      h1c (fun s hs => (h1d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => trivial)
      h2c (fun s hs => (h2d s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (fun _ _ => trivial)
      h0 ht
  · rcases eq_or_lt_of_le ht₀.2 with rfl | hlt2
    · exact ODE_solution_unique_of_mem_Icc_left (K := LV) (s := fun _ => Set.univ)
        (v := fun _ x => V x) (fun _ _ => V_lip.lipschitzOnWith)
        h1c (fun s hs => (h1d s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt) (fun _ _ => trivial)
        h2c (fun s hs => (h2d s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt) (fun _ _ => trivial)
        h0 ht
    · exact ODE_solution_unique_of_mem_Icc (K := LV) (s := fun _ => Set.univ)
        (v := fun _ x => V x) (fun _ _ => V_lip.lipschitzOnWith) ⟨hlt1, hlt2⟩
        h1c (fun s hs => h1d s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial)
        h2c (fun s hs => h2d s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial) h0 ht

/-- Number of substeps `N(t)` so that `|t| / N(t) < δFlow / 2`. -/
private noncomputable def flowSteps (t : ℝ) : ℕ :=
  Nat.ceil (|t| / (δFlow / 2)) + 1

private lemma flowSteps_pos (t : ℝ) : 0 < flowSteps t := Nat.succ_pos _

private lemma div_flowSteps_lt (t : ℝ) : |t / (flowSteps t : ℝ)| < δFlow / 2 := by
  have hN_pos : (0 : ℝ) < (flowSteps t : ℝ) := by exact_mod_cast flowSteps_pos t
  have hhalf : 0 < δFlow / 2 := half_pos δFlow_pos
  rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
  have hceil : |t| / (δFlow / 2) ≤ (Nat.ceil (|t| / (δFlow / 2)) : ℝ) := Nat.le_ceil _
  have hN : (Nat.ceil (|t| / (δFlow / 2)) : ℝ) + 1 = (flowSteps t : ℝ) := by
    simp [flowSteps]
  have hlt : |t| / (δFlow / 2) < (flowSteps t : ℝ) := by linarith
  have hmul := (div_lt_iff₀ hhalf).mp hlt
  linarith

/-- Iterated small-time flow `(ΦSmall h)^[n] w`. -/
private noncomputable def ΦIter (n : ℕ) (h : ℝ) (w : R2) : R2 :=
  (ΦSmall h)^[n] w

private lemma ΦIter_contDiffAt (n : ℕ) {h₀ : ℝ} (hh₀ : |h₀| < δFlow) (w₀ : R2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × R2 => ΦIter n p.1 p.2) (h₀, w₀) := by
  induction n generalizing w₀ with
  | zero =>
    simpa [ΦIter] using contDiffAt_snd
  | succ n ih =>
    have hstep : (fun p : ℝ × R2 => ΦIter (n + 1) p.1 p.2) =
        (fun q : ℝ × R2 => ΦSmall q.1 q.2) ∘ (fun p : ℝ × R2 => (p.1, ΦIter n p.1 p.2)) := by
      funext p; simp [ΦIter, Function.iterate_succ_apply']
    rw [hstep]
    exact (ΦSmall_contDiffAt hh₀ (ΦIter n h₀ w₀)).comp (h₀, w₀)
      (contDiffAt_fst.prodMk (ih w₀))

/-- Small-time group law: if `|t₁|, |t₂|, |t₁ + t₂| < δFlow`, `ΦSmall t₁ (ΦSmall t₂ w) = ΦSmall (t₁ + t₂) w`. -/
private lemma ΦSmall_add {t₁ t₂ : ℝ} (h1 : |t₁| < δFlow) (h2 : |t₂| < δFlow)
    (h12 : |t₁ + t₂| < δFlow) (w : R2) :
    ΦSmall t₁ (ΦSmall t₂ w) = ΦSmall (t₁ + t₂) w := by
  let a := min 0 t₁
  let b := max 0 t₁
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht1_mem : t₁ ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub1 : ∀ s ∈ Set.Icc a b, |s| < δFlow := by
    intro s hs
    have h1' := abs_lt.mp h1
    rw [abs_lt]
    exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr δFlow_pos) h1'.1) hs.1,
      lt_of_le_of_lt hs.2 (max_lt δFlow_pos h1'.2)⟩
  have hsub2 : ∀ s ∈ Set.Icc a b, |s + t₂| < δFlow := by
    intro s hs
    have h2' := abs_lt.mp h2
    have h12' := abs_lt.mp h12
    rw [abs_lt]
    have hmin : min t₂ (t₁ + t₂) ≤ s + t₂ := by
      rcases le_total 0 t₁ with hle | hle
      · have : a = 0 := min_eq_left hle; linarith [hs.1, min_le_left t₂ (t₁ + t₂)]
      · have : a = t₁ := min_eq_right hle; linarith [hs.1, min_le_right t₂ (t₁ + t₂)]
    have hmax : s + t₂ ≤ max t₂ (t₁ + t₂) := by
      rcases le_total 0 t₁ with hle | hle
      · have : b = t₁ := max_eq_right hle; linarith [hs.2, le_max_right t₂ (t₁ + t₂)]
      · have : b = 0 := max_eq_left hle; linarith [hs.2, le_max_left t₂ (t₁ + t₂)]
    exact ⟨lt_of_lt_of_le (lt_min h2'.1 h12'.1) hmin, lt_of_le_of_lt hmax (max_lt h2'.2 h12'.2)⟩
  have hd2 : ∀ s ∈ Set.Icc a b, HasDerivAt (fun r => ΦSmall (r + t₂) w) (V (ΦSmall (s + t₂) w)) s := by
    intro s hs
    have hc := (ΦSmall_hasDerivAt (hsub2 s hs) w).scomp s ((hasDerivAt_id' s).add_const t₂)
    simpa [Function.comp_def] using hc
  exact ode_V_unique h0_mem
    (γ₁ := fun s => ΦSmall s (ΦSmall t₂ w))
    (γ₂ := fun s => ΦSmall (s + t₂) w)
    (fun s hs => ΦSmall_hasDerivAt (hsub1 s hs) _)
    hd2
    (by simp [ΦSmall_zero])
    t₁ ht1_mem

private lemma ΦIter_mul_eq {n k : ℕ} (hk : 0 < k) {h : ℝ} (hh : |h| < δFlow) (w : R2) :
    ΦIter (n * k) (h / (k : ℝ)) w = ΦIter n h w := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hstep_small : ∀ (z : R2) (m : ℕ), m ≤ k →
      ΦIter m (h / (k : ℝ)) z = ΦSmall ((m : ℝ) * (h / (k : ℝ))) z := by
    intro z m hm
    induction m with
    | zero => simp [ΦIter, ΦSmall_zero]
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have h1 : |h / (k : ℝ)| < δFlow := by
        rw [abs_div, abs_of_pos hk_pos]
        calc |h| / (k : ℝ) ≤ |h| / 1 := div_le_div_of_nonneg_left (abs_nonneg h) (by norm_num)
              (by exact_mod_cast hk)
          _ = |h| := div_one _
          _ < δFlow := hh
      have h2 : |(m : ℝ) * (h / (k : ℝ))| < δFlow := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_div, abs_of_pos hk_pos]
        have hmk : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hm_le)
        calc (m : ℝ) * (|h| / (k : ℝ)) = ((m : ℝ) / (k : ℝ)) * |h| := by ring
          _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hmk (abs_nonneg h)
          _ = |h| := one_mul _
          _ < δFlow := hh
      have h12 : |h / (k : ℝ) + (m : ℝ) * (h / (k : ℝ))| < δFlow := by
        have heq : h / (k : ℝ) + (m : ℝ) * (h / (k : ℝ)) = ((m + 1 : ℕ) : ℝ) * (h / (k : ℝ)) := by
          push_cast; ring
        rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hk_pos]
        have hmk : ((m + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hm)
        calc ((m + 1 : ℕ) : ℝ) * (|h| / (k : ℝ)) = (((m + 1 : ℕ) : ℝ) / (k : ℝ)) * |h| := by ring
          _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hmk (abs_nonneg h)
          _ = |h| := one_mul _
          _ < δFlow := hh
      simp only [ΦIter, Function.iterate_succ_apply']
      rw [show (ΦSmall (h / ↑k))^[m] z = ΦIter m (h / ↑k) z from rfl, ih hm_le,
        ΦSmall_add h1 h2 h12 z]
      congr 1; push_cast; ring
  have hk_step : ∀ z : R2, ΦIter k (h / (k : ℝ)) z = ΦSmall h z := by
    intro z
    have h1 := hstep_small z k le_rfl
    have heq : (k : ℝ) * (h / (k : ℝ)) = h := mul_div_cancel₀ h hk_pos.ne'
    simpa [heq] using h1
  clear hstep_small
  induction n generalizing w with
  | zero => simp [ΦIter]
  | succ n ih =>
    have hmul : (n + 1) * k = n * k + k := by ring
    rw [hmul]
    simp only [ΦIter, Function.iterate_add_apply]
    change (ΦSmall (h / ↑k))^[n * k] (ΦIter k (h / ↑k) w) = (ΦSmall h)^[n] (ΦSmall h w)
    rw [hk_step w]
    exact ih (ΦSmall h w)

/-- Global flow `Φ t w` of `V` defined for all `(t, w) : ℝ × ℝ²`. -/
private noncomputable def Φ (t : ℝ) (w : R2) : R2 :=
  ΦIter (flowSteps t) (t / (flowSteps t : ℝ)) w

private lemma Φ_eq_ΦIter {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : |t / (n : ℝ)| < δFlow) (w : R2) :
    Φ t w = ΦIter n (t / (n : ℝ)) w := by
  let m := flowSteps t
  have hm : 0 < m := flowSteps_pos t
  have ht_m : |t / (m : ℝ)| < δFlow := (div_flowSteps_lt t).trans (half_lt_self δFlow_pos)
  have h1 := ΦIter_mul_eq (n := m) (k := n) hn ht_m w
  have h2 := ΦIter_mul_eq (n := n) (k := m) hm ht w
  have hdiv : (t / (m : ℝ)) / (n : ℝ) = (t / (n : ℝ)) / (m : ℝ) := by ring
  have hmul : m * n = n * m := Nat.mul_comm m n
  calc Φ t w = ΦIter m (t / (m : ℝ)) w := rfl
    _ = ΦIter (m * n) ((t / (m : ℝ)) / (n : ℝ)) w := h1.symm
    _ = ΦIter (n * m) ((t / (n : ℝ)) / (m : ℝ)) w := by rw [hmul, hdiv]
    _ = ΦIter n (t / (n : ℝ)) w := h2

private lemma Φ_eq_ΦSmall {t : ℝ} (ht : |t| < δFlow) (w : R2) : Φ t w = ΦSmall t w := by
  have h := Φ_eq_ΦIter (n := 1) (by norm_num) (by simpa using ht) w
  simpa [ΦIter] using h

private lemma Φ_zero (w : R2) : Φ 0 w = w := by
  rw [Φ_eq_ΦSmall (by simp [δFlow_pos]), ΦSmall_zero]

private lemma Φ_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × R2 => Φ p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨t₀, w₀⟩
  let n := flowSteps t₀
  have hn : 0 < n := flowSteps_pos t₀
  have ht₀ : |t₀ / (n : ℝ)| < δFlow := (div_flowSteps_lt t₀).trans (half_lt_self δFlow_pos)
  have hnhds : {p : ℝ × R2 | |p.1 / (n : ℝ)| < δFlow} ∈ 𝓝 (t₀, w₀) :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.div_const (n : ℝ))) continuous_const).mem_nhds ht₀
  have hev : (fun p : ℝ × R2 => ΦIter n (p.1 / (n : ℝ)) p.2) =ᶠ[𝓝 (t₀, w₀)]
      (fun p : ℝ × R2 => Φ p.1 p.2) := by
    filter_upwards [hnhds] with p hp
    exact (Φ_eq_ΦIter hn hp p.2).symm
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × R2 => ΦIter n (p.1 / (n : ℝ)) p.2) (t₀, w₀) :=
    (ΦIter_contDiffAt n ht₀ w₀).comp (t₀, w₀)
      ((contDiffAt_fst.div_const (n : ℝ)).prodMk contDiffAt_snd)
  exact hcd.congr_of_eventuallyEq hev.symm

private lemma Φ_add_small {t₁ t₂ : ℝ} (_h1 : |t₁| < δFlow) (w : R2) :
    Φ t₁ (Φ t₂ w) = Φ (t₁ + t₂) w := by
  let N : ℕ := Nat.ceil ((|t₁| + |t₂| + 1) / (δFlow / 2)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hhalf : 0 < δFlow / 2 := half_pos δFlow_pos
  have hbound : |t₁| + |t₂| + 1 < (N : ℝ) * (δFlow / 2) := by
    have hc : (|t₁| + |t₂| + 1) / (δFlow / 2) ≤ (Nat.ceil ((|t₁| + |t₂| + 1) / (δFlow / 2)) : ℝ) :=
      Nat.le_ceil _
    have hlt : (|t₁| + |t₂| + 1) / (δFlow / 2) < (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := (div_lt_iff₀ hhalf).mp hlt
    linarith
  have h1N : |t₁ / (N : ℝ)| < δFlow / 2 := by
    rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]; linarith [abs_nonneg t₂]
  have h2N : |t₂ / (N : ℝ)| < δFlow / 2 := by
    rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]; linarith [abs_nonneg t₁]
  have h12N : |(t₁ + t₂) / (N : ℝ)| < δFlow := by
    rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
    calc |t₁ + t₂| ≤ |t₁| + |t₂| := abs_add_le t₁ t₂
      _ < (N : ℝ) * (δFlow / 2) := by linarith
      _ < δFlow * (N : ℝ) := by nlinarith [δFlow_pos]
  have hcomm : ∀ z : R2, ΦSmall (t₁ / (N : ℝ)) (ΦSmall (t₂ / (N : ℝ)) z) =
      ΦSmall ((t₁ + t₂) / (N : ℝ)) z := fun z => by
    have heq : t₁ / (N : ℝ) + t₂ / (N : ℝ) = (t₁ + t₂) / (N : ℝ) := by ring
    rw [← heq]
    exact ΦSmall_add (h1N.trans (half_lt_self δFlow_pos)) (h2N.trans (half_lt_self δFlow_pos))
      (heq ▸ h12N) z
  have hcomm2 : ∀ z : R2, ΦSmall (t₁ / (N : ℝ)) (ΦSmall (t₂ / (N : ℝ)) z) =
      ΦSmall (t₂ / (N : ℝ)) (ΦSmall (t₁ / (N : ℝ)) z) := fun z => by
    rw [hcomm z]
    have heq : t₂ / (N : ℝ) + t₁ / (N : ℝ) = (t₁ + t₂) / (N : ℝ) := by ring
    rw [← heq]
    exact (ΦSmall_add (h2N.trans (half_lt_self δFlow_pos)) (h1N.trans (half_lt_self δFlow_pos))
      (heq ▸ h12N) z).symm
  have hmove : ∀ (m : ℕ) (y : R2),
      ΦSmall (t₁ / (N : ℝ)) (ΦIter m (t₂ / (N : ℝ)) y) =
      ΦIter m (t₂ / (N : ℝ)) (ΦSmall (t₁ / (N : ℝ)) y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ihm =>
      intro y
      simp only [ΦIter, Function.iterate_succ_apply']
      rw [hcomm2]
      congr 1
      exact ihm y
  have hiter_comm : ∀ (k : ℕ) (z : R2),
      ΦIter k (t₁ / (N : ℝ)) (ΦIter k (t₂ / (N : ℝ)) z) = ΦIter k ((t₁ + t₂) / (N : ℝ)) z := by
    intro k
    induction k with
    | zero => intro z; simp [ΦIter]
    | succ k ih =>
      intro z
      have hcomm12 : ∀ y : R2, ΦSmall (t₁ / (N : ℝ)) (ΦSmall ((t₁ + t₂) / (N : ℝ)) y) =
          ΦSmall ((t₁ + t₂) / (N : ℝ)) (ΦSmall (t₁ / (N : ℝ)) y) := fun y => by
        rw [← hcomm, ← hcomm, hcomm2]
      have hleft : ∀ y : R2,
          ΦIter k (t₁ / (N : ℝ)) (ΦSmall ((t₁ + t₂) / (N : ℝ)) y) =
          ΦSmall ((t₁ + t₂) / (N : ℝ)) (ΦIter k (t₁ / (N : ℝ)) y) := by
        clear ih
        intro y
        induction k generalizing y with
        | zero => rfl
        | succ m ihm =>
          simp only [ΦIter, Function.iterate_succ_apply']
          dsimp only [ΦIter] at ihm
          rw [ihm, hcomm12]
      calc ΦIter (k + 1) (t₁ / (N : ℝ)) (ΦIter (k + 1) (t₂ / (N : ℝ)) z)
          = (ΦSmall (t₁ / (N : ℝ)))^[k] (ΦSmall (t₁ / (N : ℝ))
              (ΦSmall (t₂ / (N : ℝ)) ((ΦSmall (t₂ / (N : ℝ)))^[k] z))) := by
            simp only [ΦIter, Function.iterate_succ_apply', ← Function.iterate_succ_apply]
        _ = ΦIter k (t₁ / (N : ℝ)) (ΦSmall ((t₁ + t₂) / (N : ℝ)) (ΦIter k (t₂ / (N : ℝ)) z)) := by
            rw [hcomm]; rfl
        _ = ΦSmall ((t₁ + t₂) / (N : ℝ)) (ΦIter k (t₁ / (N : ℝ)) (ΦIter k (t₂ / (N : ℝ)) z)) :=
            hleft _
        _ = ΦIter (k + 1) ((t₁ + t₂) / (N : ℝ)) z := by
            rw [ih z]; simp only [ΦIter, Function.iterate_succ_apply']
  rw [Φ_eq_ΦIter (Nat.succ_pos _) (h1N.trans (half_lt_self δFlow_pos)),
    Φ_eq_ΦIter (Nat.succ_pos _) (h2N.trans (half_lt_self δFlow_pos)),
    Φ_eq_ΦIter (Nat.succ_pos _) h12N]
  exact hiter_comm N w

private lemma Φ_add (t₁ t₂ : ℝ) (w : R2) : Φ t₁ (Φ t₂ w) = Φ (t₁ + t₂) w := by
  let N : ℕ := flowSteps t₁
  have hN : 0 < N := flowSteps_pos t₁
  have hstep : |t₁ / (N : ℝ)| < δFlow := (div_flowSteps_lt t₁).trans (half_lt_self δFlow_pos)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Φ_eq_ΦIter hN hstep]
  have hind : ∀ (k : ℕ) (s : ℝ), ΦIter k (t₁ / (N : ℝ)) (Φ s w) = Φ (k * (t₁ / (N : ℝ)) + s) w := by
    intro k
    induction k with
    | zero => intro s; simp [ΦIter]
    | succ k ih =>
      intro s
      simp only [ΦIter, Function.iterate_succ_apply']
      rw [show (ΦSmall (t₁ / ↑N))^[k] (Φ s w) = ΦIter k (t₁ / ↑N) (Φ s w) from rfl,
        ih s, ← Φ_eq_ΦSmall hstep, Φ_add_small hstep]
      congr 1; push_cast; ring
  have h := hind N t₂
  rw [mul_div_cancel₀ t₁ hN_pos.ne'] at h
  exact h

private lemma Φ_hasDerivAt (t : ℝ) (w : R2) :
    HasDerivAt (fun s => Φ s w) (V (Φ t w)) t := by
  have h0 : HasDerivAt (fun h => ΦSmall h (Φ t w)) (V (Φ t w)) (t - t) := by
    rw [sub_self]
    simpa [ΦSmall_zero] using ΦSmall_hasDerivAt (t := 0) (by simp [δFlow_pos]) (Φ t w)
  have h1 : HasDerivAt (fun s => ΦSmall (s - t) (Φ t w)) (V (Φ t w)) t := by
    have hc := HasDerivAt.scomp (h := fun s => s - t) t h0 ((hasDerivAt_id' t).sub_const t)
    simpa [Function.comp_def] using hc
  refine h1.congr_of_eventuallyEq ?_
  have hnhds : {s : ℝ | |s - t| < δFlow} ∈ 𝓝 t :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simp [δFlow_pos])
  filter_upwards [hnhds] with s hs
  rw [← Φ_eq_ΦSmall hs, Φ_add, sub_add_cancel]

/-! ### Section 3: Witness vector field `X`, orthogonality, double-twist cancellation, and closed orbits -/

/-- Witness vector field `X(x, y) = Φ(x + 5, (y, 5))`. -/
private noncomputable def X (p : R2) : R2 :=
  Φ (p 0 + 5) ![p 1, 5]

private lemma X_contDiff : ContDiff ℝ (⊤ : ℕ∞) X := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : R2 => p 0 + 5) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : R2 => (![p 1, 5] : R2)) := by
    rw [contDiff_pi]; intro j; fin_cases j
    · exact contDiff_apply ℝ ℝ (1 : Fin 2)
    · exact contDiff_const
  exact Φ_contDiff.comp (h1.prodMk h2)

private lemma xTot_Φ (t : ℝ) (w : R2) : xTot (Φ t w) = xTot w + t := by
  let f : ℝ → ℝ := fun s => xTot (Φ s w) - s
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    have h1 := hasDerivAt_comp_R2 (xTot_contDiff.differentiable (by simp) (Φ s w)) (Φ_hasDerivAt s w)
    rw [grad_xTot_dot_V (Φ s w)] at h1
    simpa [f] using h1.fun_sub (hasDerivAt_id' s)
  have hconst := is_const_of_hasDerivAt_zero_Ioo
    (a := min 0 t - 1) (b := max 0 t + 1) (x := 0) (y := t)
    (fun s _ => hf s)
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  dsimp [f] at hconst
  rw [Φ_zero, sub_zero] at hconst
  linarith

private lemma xTot_X (p : R2) : xTot (X p) = p 0 := by
  unfold X
  rw [xTot_Φ]
  have h5 : xTot ![p 1, 5] = -5 := by
    have := xTot_eq_neg_v_of_v_ge_three (w := ![p 1, 5]) (by norm_num)
    simpa using this
  rw [h5]; ring

private lemma hasDerivAt_X_coord0 (p : R2) :
    HasDerivAt (fun s => X ![s, p 1]) (V (X p)) (p 0) := by
  have h := (Φ_hasDerivAt (p 0 + 5) ![p 1, 5]).scomp (p 0) ((hasDerivAt_id' (p 0)).add_const 5)
  have heq : (![p 0, p 1] : R2) = p := by ext j; fin_cases j <;> rfl
  simpa [X, Function.comp_def, heq] using h

private lemma partialDeriv_0_X_comp (p : R2) (j : Fin 2) :
    partialDeriv 0 (fun q => X q j) p = V (X p) j := by
  have h1 : HasDerivAt (fun s => X ![s, p 1] j) (V (X p) j) (p 0) :=
    (hasDerivAt_pi.mp (hasDerivAt_X_coord0 p)) j
  have hdiff : DifferentiableAt ℝ (fun q => X q j) p :=
    ((contDiff_apply ℝ ℝ j).comp X_contDiff).differentiable (by simp) p
  exact (hasDerivAt_coord_0 hdiff).unique h1

private lemma X_orthog (p : R2) :
    partialDeriv 0 (fun q => X q 0) p * partialDeriv 1 (fun q => X q 0) p +
    partialDeriv 0 (fun q => X q 1) p * partialDeriv 1 (fun q => X q 1) p = 0 := by
  have hdiff0 : DifferentiableAt ℝ (fun q => X q 0) p :=
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp X_contDiff).differentiable (by simp) p
  have hdiff1 : DifferentiableAt ℝ (fun q => X q 1) p :=
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp X_contDiff).differentiable (by simp) p
  have hc : HasDerivAt (fun y => X ![p 0, y])
      ![partialDeriv 1 (fun q => X q 0) p, partialDeriv 1 (fun q => X q 1) p] (p 1) := by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · simpa using hasDerivAt_coord_1 hdiff0
    · simpa using hasDerivAt_coord_1 hdiff1
  have heq : (![p 0, p 1] : R2) = p := by ext j; fin_cases j <;> rfl
  have hcomp := hasDerivAt_comp_R2 (xTot_contDiff.differentiable (by simp) (X ![p 0, p 1])) hc
  rw [heq] at hcomp
  have hconst : HasDerivAt (fun y => xTot (X ![p 0, y])) 0 (p 1) := by
    have hfun : (fun y : ℝ => xTot (X ![p 0, y])) = fun _ => p 0 := by
      funext y; exact xTot_X ![p 0, y]
    rw [hfun]; exact hasDerivAt_const (p 1) (p 0)
  have horth : partialDeriv 0 xTot (X p) * partialDeriv 1 (fun q => X q 0) p +
      partialDeriv 1 xTot (X p) * partialDeriv 1 (fun q => X q 1) p = 0 := by
    have hu := hcomp.unique hconst
    simpa using hu
  rw [partialDeriv_0_X_comp p 0, partialDeriv_0_X_comp p 1]
  simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one]
  set d := partialDeriv 0 xTot (X p) ^ 2 + partialDeriv 1 xTot (X p) ^ 2
  have hsum : partialDeriv 0 xTot (X p) / d * partialDeriv 1 (fun q => X q 0) p +
      partialDeriv 1 xTot (X p) / d * partialDeriv 1 (fun q => X q 1) p =
      (partialDeriv 0 xTot (X p) * partialDeriv 1 (fun q => X q 0) p +
        partialDeriv 1 xTot (X p) * partialDeriv 1 (fun q => X q 1) p) / d := by ring
  rw [hsum, horth, zero_div]

private lemma xTot_v_eq_five_of_eq_neg_five {w : R2} (hx : xTot w = -5) : w 1 = 5 := by
  have hle : w 1 ≤ 5 := xTot_v_le_five_of_ge_neg_five (by linarith)
  by_contra hne
  have hlt : w 1 < 5 := lt_of_le_of_ne hle hne
  have hge5 : -5 ≤ w 1 := xTot_v_ge_neg_five_of_le_five (by linarith)
  by_cases heq5 : w 1 = -5
  · have := xTot_eq_neg_v_of_v_near_neg_five (w := w) (by linarith) (by linarith)
    linarith
  · have hgt5 : -5 < w 1 := lt_of_le_of_ne hge5 (Ne.symm heq5)
    rw [xTot_eq_x1_of_lt_five hgt5] at hx
    by_cases hball : w 0 ^ 2 + w 1 ^ 2 < 9
    · have hsq := x1_sq_le w; nlinarith
    · rw [x1_eq_neg_v_of_ge_nine (not_lt.mp hball)] at hx; linarith

/-- Global smooth inverse `G(w) = (xTot w, (Φ (-5 - xTot w) w)_0)`. -/
private noncomputable def G (w : R2) : R2 :=
  ![xTot w, (Φ (-5 - xTot w) w) 0]

private lemma G_contDiff : ContDiff ℝ (⊤ : ℕ∞) G := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun w : R2 => Φ (-5 - xTot w) w) :=
    Φ_contDiff.comp ((contDiff_const.sub xTot_contDiff).prodMk contDiff_id)
  rw [contDiff_pi]; intro j; fin_cases j
  · exact xTot_contDiff
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp hΦ

private lemma G_X (p : R2) : G (X p) = p := by
  ext j; fin_cases j
  · simp [G, xTot_X]
  · change (Φ (-5 - xTot (X p)) (X p)) 0 = p 1
    rw [xTot_X]
    dsimp only [X]
    rw [Φ_add, show -5 - p 0 + (p 0 + 5) = 0 by ring, Φ_zero]
    rfl

private lemma X_G (w : R2) : X (G w) = w := by
  let z : R2 := Φ (-5 - xTot w) w
  have hxz : xTot z = -5 := by dsimp [z]; rw [xTot_Φ]; ring
  have hz1 : z 1 = 5 := xTot_v_eq_five_of_eq_neg_five hxz
  have hz_eq : (![z 0, 5] : R2) = z := by ext j; fin_cases j <;> simp [hz1]
  unfold X G
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change Φ (xTot w + 5) ![z 0, 5] = w
  rw [hz_eq]
  dsimp [z]
  rw [Φ_add, show xTot w + 5 + (-5 - xTot w) = 0 by ring, Φ_zero]

/-- The unique zero of `X`. -/
private noncomputable def p₀ : R2 := G 0

private lemma X_p₀ : X p₀ = 0 := X_G 0

private lemma X_eq_zero_iff (p : R2) : X p = 0 ↔ p = p₀ := by
  constructor
  · intro h; rw [← G_X p, h]; rfl
  · intro h; rw [h, X_p₀]

private lemma xTot_zero : xTot 0 = 0 := by
  have h5 : (-5 : ℝ) < (0 : R2) 1 := by simp
  rw [xTot_eq_x1_of_lt_five h5]
  have h1 : (0 : R2) 0 ^ 2 + (0 : R2) 1 ^ 2 ≤ 1 := by simp
  rw [x1_eq_v_of_le_one h1]; rfl

private lemma p₀_0 : p₀ 0 = 0 := by
  simp [p₀, G, xTot_zero]

private lemma V1_eq_const_outside {w : R2} (hw : 9 < w 0 ^ 2 + w 1 ^ 2) : V1 w = ![0, -1] := by
  have hopen : IsOpen {z : R2 | 9 < z 0 ^ 2 + z 1 ^ 2} :=
    isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hev : x1 =ᶠ[𝓝 w] fun z => -z 1 :=
    Filter.mem_of_superset (hopen.mem_nhds hw) fun _ hz => x1_eq_neg_v_of_ge_nine hz.le
  have hneg_diff : DifferentiableAt ℝ (fun z : R2 => -z 1) w :=
    ((contDiff_apply ℝ ℝ (1 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).neg).differentiable (by simp) w
  have hd0 : partialDeriv 0 x1 w = 0 := by
    rw [partialDeriv_congr_nhds 0 hev]
    exact (hasDerivAt_coord_0 hneg_diff).unique (by simpa using hasDerivAt_const (w 0) (-w 1))
  have hd1 : partialDeriv 1 x1 w = -1 := by
    rw [partialDeriv_congr_nhds 1 hev]
    exact (hasDerivAt_coord_1 hneg_diff).unique (by simpa using hasDerivAt_neg_id (w 1))
  ext i; fin_cases i <;> simp [V1, hd0, hd1]

private lemma V_eq_V1_of_ge_neg_five {w : R2} (hw : -5 ≤ w 1) : V w = V1 w := by
  rcases eq_or_lt_of_le hw with h | h
  · have hw1 : w 1 = -5 := h.symm
    have h1 : 9 < w 0 ^ 2 + w 1 ^ 2 := by nlinarith [sq_nonneg (w 0)]
    have h2 : 9 < (-w 0) ^ 2 + (w 1 + 10) ^ 2 := by nlinarith [sq_nonneg (w 0)]
    rw [V_eq_const_outside h1 h2, V1_eq_const_outside h1]
  · exact V_eq_V1_of_gt_neg_five h

private lemma V_eq_refl_V1_of_le_neg_five {w : R2} (hw : w 1 ≤ -5) :
    V w = ![-(V1 (reflShift w) 0), V1 (reflShift w) 1] := by
  rcases eq_or_lt_of_le hw with h | h
  · have h1 : 9 < w 0 ^ 2 + w 1 ^ 2 := by nlinarith [sq_nonneg (w 0)]
    have h2 : 9 < (-w 0) ^ 2 + (w 1 + 10) ^ 2 := by nlinarith [sq_nonneg (w 0)]
    have hr : 9 < (reflShift w) 0 ^ 2 + (reflShift w) 1 ^ 2 := by simpa [reflShift] using h2
    rw [V_eq_const_outside h1 h2, V1_eq_const_outside hr]
    ext i; fin_cases i <;> simp
  · exact V_eq_refl_V1_of_lt_neg_five h

/-- Exact double-twist cancellation: every flow line starting at `(y, 5)` arrives at `(y, -15)` at `t = 20`. -/
private lemma Φ_twenty (y : ℝ) : Φ 20 ![y, 5] = ![y, -15] := by
  let γ : ℝ → R2 := fun t => Φ t ![y, 5]
  have hγ_xTot : ∀ t : ℝ, xTot (γ t) = t - 5 := fun t => by
    dsimp [γ]
    rw [xTot_Φ]
    have h5 : xTot ![y, 5] = -5 := by
      simpa using xTot_eq_neg_v_of_v_ge_three (w := ![y, 5]) (by norm_num)
    linarith
  have hγ10_v : (γ 10) 1 = -5 := by
    have hx := hγ_xTot 10
    have h1 := xTot_v_ge_neg_five_of_le_five (by linarith)
    have h2 := xTot_v_le_neg_five_of_ge_five (by linarith)
    linarith
  let α : ℝ → R2 := fun s => γ (10 + s)
  let β : ℝ → R2 := fun s => ![(γ (10 - s)) 0, -(γ (10 - s)) 1 - 10]
  have hα_d : ∀ s ∈ Set.Icc (0 : ℝ) 10, HasDerivAt α (V (α s)) s := fun s _ => by
    have h := (Φ_hasDerivAt (10 + s) ![y, 5]).scomp s ((hasDerivAt_id' s).const_add 10)
    simpa [α, γ, Function.comp_def] using h
  have hβ_d : ∀ s ∈ Set.Icc (0 : ℝ) 10, HasDerivAt β (V (β s)) s := by
    intro s hs
    have h10s : xTot (γ (10 - s)) = 5 - s := by rw [hγ_xTot]; ring
    have hw_lo : -5 ≤ (γ (10 - s)) 1 := xTot_v_ge_neg_five_of_le_five (by linarith [hs.1, hs.2])
    have hw_hi : (γ (10 - s)) 1 ≤ 5 := xTot_v_le_five_of_ge_neg_five (by linarith [hs.1, hs.2])
    have hβ_le : (β s) 1 ≤ -5 := by simp [β]; linarith
    have hrefl : reflShift (β s) = -(γ (10 - s)) := by
      ext j; fin_cases j <;> (simp [reflShift, β]; try ring)
    have hVβ : V (β s) = ![-(V (γ (10 - s)) 0), V (γ (10 - s)) 1] := by
      rw [V_eq_refl_V1_of_le_neg_five hβ_le, hrefl, V1_neg, ← V_eq_V1_of_ge_neg_five hw_lo]
    rw [hVβ]
    have hγ_rev : HasDerivAt (fun u => γ (10 - u)) ((-1 : ℝ) • V (γ (10 - s))) s := by
      have hsub : HasDerivAt (fun u : ℝ => 10 - u) (-1) s := by
        simpa using (hasDerivAt_id' s).const_sub 10
      exact (Φ_hasDerivAt (10 - s) ![y, 5]).scomp s hsub
    have hc0 := (hasDerivAt_pi.mp hγ_rev) 0
    have hc1 := (hasDerivAt_pi.mp hγ_rev) 1
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · simpa [β, Pi.smul_apply, smul_eq_mul] using hc0
    · simpa [β, Pi.smul_apply, smul_eq_mul] using (hc1.neg).sub_const 10
  have h0 : α 0 = β 0 := by
    ext j; fin_cases j
    · simp [α, β]
    · simp [α, β, hγ10_v]; norm_num
  have huniq := ode_V_unique (a := 0) (b := 10) (t₀ := 0) ⟨le_refl _, by norm_num⟩ hα_d hβ_d h0
    10 ⟨by norm_num, le_refl _⟩
  have h20 : α 10 = Φ 20 ![y, 5] := by simp [α, γ]; norm_num
  have hβ10 : β 10 = ![y, -15] := by
    ext j; fin_cases j <;> (simp [β, γ, Φ_zero]; try norm_num)
  rw [← h20, huniq, hβ10]

private lemma X_eq_rot_of_x_le_neg_five {p : R2} (hx : p 0 ≤ -5) : X p = ![p 1, -p 0] := by
  let t : ℝ := p 0 + 5
  have ht : t ≤ 0 := by dsimp [t]; linarith
  let γ₁ : ℝ → R2 := fun s => Φ s ![p 1, 5]
  let γ₂ : ℝ → R2 := fun s => ![p 1, 5 - s]
  have h1d : ∀ s ∈ Set.Icc t 0, HasDerivAt γ₁ (V (γ₁ s)) s := fun s _ => Φ_hasDerivAt s ![p 1, 5]
  have h2d : ∀ s ∈ Set.Icc t 0, HasDerivAt γ₂ (V (γ₂ s)) s := fun s hs => by
    have hV : V (γ₂ s) = ![0, -1] := V_eq_const_outside
      (by simp [γ₂]; nlinarith [hs.2, sq_nonneg (p 1)])
      (by simp [γ₂]; nlinarith [hs.2, sq_nonneg (p 1)])
    rw [hV, hasDerivAt_pi]; intro j; fin_cases j
    · simpa [γ₂] using hasDerivAt_const s (p 1)
    · simpa [γ₂] using (hasDerivAt_id' s).const_sub 5
  have h0 : γ₁ 0 = γ₂ 0 := by ext j; fin_cases j <;> simp [γ₁, γ₂, Φ_zero]
  have heq := ode_V_unique (a := t) (b := 0) (t₀ := 0) ⟨ht, le_refl _⟩ h1d h2d h0
    t ⟨le_refl _, ht⟩
  simpa [X, γ₁, γ₂, t] using heq

private lemma X_eq_rot_of_x_ge_fifteen {p : R2} (hx : 15 ≤ p 0) : X p = ![p 1, -p 0] := by
  let t : ℝ := p 0 + 5
  have ht : 20 ≤ t := by dsimp [t]; linarith
  let γ₁ : ℝ → R2 := fun s => Φ s ![p 1, 5]
  let γ₂ : ℝ → R2 := fun s => ![p 1, 5 - s]
  have h1d : ∀ s ∈ Set.Icc 20 t, HasDerivAt γ₁ (V (γ₁ s)) s := fun s _ => Φ_hasDerivAt s ![p 1, 5]
  have h2d : ∀ s ∈ Set.Icc 20 t, HasDerivAt γ₂ (V (γ₂ s)) s := fun s hs => by
    have hV : V (γ₂ s) = ![0, -1] := V_eq_const_outside
      (by simp [γ₂]; nlinarith [hs.1, sq_nonneg (p 1)])
      (by simp [γ₂]; nlinarith [hs.1, sq_nonneg (p 1)])
    rw [hV, hasDerivAt_pi]; intro j; fin_cases j
    · simpa [γ₂] using hasDerivAt_const s (p 1)
    · simpa [γ₂] using (hasDerivAt_id' s).const_sub 5
  have h20 : γ₁ 20 = γ₂ 20 := by
    dsimp [γ₁, γ₂]; rw [Φ_twenty]; ext j; fin_cases j <;> norm_num
  have heq := ode_V_unique (a := 20) (b := t) (t₀ := 20) ⟨le_refl _, ht⟩ h1d h2d h20
    t ⟨ht, le_refl _⟩
  simpa [X, γ₁, γ₂, t] using heq

private lemma X_eq_rot_of_abs_y_ge_four {p : R2} (hy : 4 ≤ |p 1|) : X p = ![p 1, -p 0] := by
  let t : ℝ := p 0 + 5
  let γ₁ : ℝ → R2 := fun s => Φ s ![p 1, 5]
  let γ₂ : ℝ → R2 := fun s => ![p 1, 5 - s]
  have hp1_sq : 16 ≤ p 1 ^ 2 := by
    have := sq_abs (p 1)
    nlinarith [abs_nonneg (p 1)]
  have h1d : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), HasDerivAt γ₁ (V (γ₁ s)) s :=
    fun s _ => Φ_hasDerivAt s ![p 1, 5]
  have h2d : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), HasDerivAt γ₂ (V (γ₂ s)) s := fun s _ => by
    have hV : V (γ₂ s) = ![0, -1] := V_eq_const_outside
      (by simp [γ₂]; nlinarith [sq_nonneg (5 - s)])
      (by simp [γ₂]; nlinarith [sq_nonneg (5 - s + 10)])
    rw [hV, hasDerivAt_pi]; intro j; fin_cases j
    · simpa [γ₂] using hasDerivAt_const s (p 1)
    · simpa [γ₂] using (hasDerivAt_id' s).const_sub 5
  have h0 : γ₁ 0 = γ₂ 0 := by ext j; fin_cases j <;> simp [γ₁, γ₂, Φ_zero]
  have heq := ode_V_unique (a := min 0 t) (b := max 0 t) (t₀ := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ h1d h2d h0 t ⟨min_le_right _ _, le_max_right _ _⟩
  simpa [X, γ₁, γ₂, t] using heq

private lemma abs_p₀_1_lt_four : |p₀ 1| < 4 := by
  by_contra hge
  have h4 : 4 ≤ |p₀ 1| := not_lt.mp hge
  have hrot := X_eq_rot_of_abs_y_ge_four h4
  rw [X_p₀] at hrot
  have h0 : p₀ 1 = 0 := by
    have := congrFun hrot 0
    simpa using this.symm
  rw [h0, abs_zero] at h4
  linarith

/-- Jacobian determinant of `X`. -/
private noncomputable def detDX (p : R2) : ℝ :=
  partialDeriv 0 (fun q => X q 0) p * partialDeriv 1 (fun q => X q 1) p -
  partialDeriv 1 (fun q => X q 0) p * partialDeriv 0 (fun q => X q 1) p

private lemma detDX_continuous : Continuous detDX := by
  have h00 := (partialDeriv_contDiff ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp X_contDiff) 0).continuous
  have h01 := (partialDeriv_contDiff ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp X_contDiff) 1).continuous
  have h10 := (partialDeriv_contDiff ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp X_contDiff) 0).continuous
  have h11 := (partialDeriv_contDiff ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp X_contDiff) 1).continuous
  exact (h00.mul h11).sub (h01.mul h10)

private lemma detDX_ne_zero (p : R2) : detDX p ≠ 0 := by
  intro hdet
  have hGX : (fun q => G (X q)) = id := funext G_X
  have hcomp : (fderiv ℝ G (X p)).comp (fderiv ℝ X p) = ContinuousLinearMap.id ℝ R2 := by
    have h1 := ((G_contDiff.differentiable (by simp) (X p)).hasFDerivAt.comp p
      (X_contDiff.differentiable (by simp) p).hasFDerivAt).fderiv
    change fderiv ℝ (fun q => G (X q)) p = _ at h1
    rw [hGX, fderiv_id] at h1
    exact h1.symm
  have hinj : ∀ v : R2, (fderiv ℝ X p) v = 0 → v = 0 := fun v hv => by
    have := congrArg (fun L : R2 →L[ℝ] R2 => L v) hcomp
    simpa [hv] using this.symm
  have happly : ∀ (v : R2) (j : Fin 2), ((fderiv ℝ X p) v) j =
      partialDeriv 0 (fun q => X q j) p * v 0 + partialDeriv 1 (fun q => X q j) p * v 1 := by
    intro v j
    have hX := (X_contDiff.differentiable (by simp) p).hasFDerivAt
    have hj := (ContinuousLinearMap.proj j : R2 →L[ℝ] ℝ).hasFDerivAt.comp p hX
    have hfeq : fderiv ℝ (fun q => X q j) p =
        (ContinuousLinearMap.proj j : R2 →L[ℝ] ℝ).comp (fderiv ℝ X p) := hj.fderiv
    have hsum := fderiv_apply_eq_sum
      (((contDiff_apply ℝ ℝ j).comp X_contDiff).differentiable (by simp) p) v
    change (fderiv ℝ (fun q => X q j) p) v =
        partialDeriv 0 (fun q => X q j) p * v 0 + partialDeriv 1 (fun q => X q j) p * v 1 at hsum
    rw [hfeq] at hsum
    exact hsum
  set a := partialDeriv 0 (fun q => X q 0) p
  set b := partialDeriv 1 (fun q => X q 0) p
  set c := partialDeriv 0 (fun q => X q 1) p
  set d := partialDeriv 1 (fun q => X q 1) p
  have habcd : a * d - b * c = 0 := hdet
  by_cases hab : a = 0 ∧ b = 0
  · have hVne : c ≠ 0 ∨ d ≠ 0 := by
      have h1 := grad_xTot_dot_V (X p)
      have haV : a = V (X p) 0 := partialDeriv_0_X_comp p 0
      have hcV : c = V (X p) 1 := partialDeriv_0_X_comp p 1
      by_contra hcd
      push Not at hcd
      rw [← haV, ← hcV, hab.1, hcd.1] at h1
      linarith
    let v : R2 := ![-d, c]
    have hv0 : (fderiv ℝ X p) v = 0 := by
      ext j; fin_cases j
      · rw [happly]; change a * (-d) + b * c = 0; rw [hab.1, hab.2]; ring
      · rw [happly]; change c * (-d) + d * c = 0; ring
    have hvz := hinj v hv0
    have h0 := congrFun hvz 0
    have h1 := congrFun hvz 1
    simp [v] at h0 h1
    rcases hVne with hc | hd
    · exact hc h1
    · exact hd h0
  · let v : R2 := ![-b, a]
    have hv0 : (fderiv ℝ X p) v = 0 := by
      ext j; fin_cases j
      · rw [happly]; change a * (-b) + b * a = 0; ring
      · rw [happly]; change c * (-b) + d * a = 0; linarith
    have hvz := hinj v hv0
    have h0 := congrFun hvz 0
    have h1 := congrFun hvz 1
    simp [v] at h0 h1
    exact hab ⟨h1, h0⟩

private lemma detDX_neg_six_zero : detDX ![-6, 0] = 1 := by
  have hopen : IsOpen {q : R2 | q 0 < -5} := isOpen_lt (continuous_apply 0) continuous_const
  have hmem : {q : R2 | q 0 < -5} ∈ 𝓝 (![-6, 0] : R2) := hopen.mem_nhds (by norm_num)
  have hev0 : (fun q => X q 0) =ᶠ[𝓝 ![-6, 0]] fun q => q 1 :=
    Filter.mem_of_superset hmem fun q hq => by
      change X q 0 = q 1; rw [X_eq_rot_of_x_le_neg_five hq.le]; rfl
  have hev1 : (fun q => X q 1) =ᶠ[𝓝 ![-6, 0]] fun q => -q 0 :=
    Filter.mem_of_superset hmem fun q hq => by
      change X q 1 = -q 0; rw [X_eq_rot_of_x_le_neg_five hq.le]; rfl
  have h00 : partialDeriv 0 (fun q => X q 0) ![-6, 0] = 0 := by
    rw [partialDeriv_congr_nhds 0 hev0]
    have hd := (contDiff_apply ℝ ℝ (1 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp) ![-6, 0]
    exact (hasDerivAt_coord_0 hd).unique (by simpa using hasDerivAt_const (-6 : ℝ) (0 : ℝ))
  have h01 : partialDeriv 1 (fun q => X q 0) ![-6, 0] = 1 := by
    rw [partialDeriv_congr_nhds 1 hev0]
    have hd := (contDiff_apply ℝ ℝ (1 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp) ![-6, 0]
    exact (hasDerivAt_coord_1 hd).unique (by simpa using hasDerivAt_id' (0 : ℝ))
  have h10 : partialDeriv 0 (fun q => X q 1) ![-6, 0] = -1 := by
    rw [partialDeriv_congr_nhds 0 hev1]
    have hd := ((contDiff_apply ℝ ℝ (0 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).neg).differentiable (by simp) ![-6, 0]
    exact (hasDerivAt_coord_0 hd).unique (by simpa using hasDerivAt_neg_id (-6 : ℝ))
  have h11 : partialDeriv 1 (fun q => X q 1) ![-6, 0] = 0 := by
    rw [partialDeriv_congr_nhds 1 hev1]
    have hd := ((contDiff_apply ℝ ℝ (0 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).neg).differentiable (by simp) ![-6, 0]
    exact (hasDerivAt_coord_1 hd).unique (by simpa using hasDerivAt_const (0 : ℝ) (6 : ℝ))
  simp [detDX, h00, h01, h10, h11]

private lemma detDX_pos (p : R2) : 0 < detDX p := by
  by_contra hle
  have hneg : detDX p < 0 := lt_of_le_of_ne (not_lt.mp hle) (detDX_ne_zero p)
  let seg : ℝ → R2 := fun t => (1 - t) • ![-6, 0] + t • p
  have hcont : ContinuousOn (fun t => detDX (seg t)) (Set.Icc 0 1) :=
    (detDX_continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))).continuousOn
  have h0 : detDX (seg 0) = 1 := by
    have hseg0 : seg 0 = ![-6, 0] := by ext j; fin_cases j <;> simp [seg]
    rw [hseg0, detDX_neg_six_zero]
  have h1 : detDX (seg 1) = detDX p := by
    have hseg1 : seg 1 = p := by dsimp [seg]; rw [sub_self, zero_smul, zero_add, one_smul]
    rw [hseg1]
  have hmem : (0 : ℝ) ∈ Set.Icc (detDX (seg 1)) (detDX (seg 0)) := ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  exact detDX_ne_zero (seg t) ht

/-- Second coordinate of the unique zero `p₀ = ![0, y₀]`. -/
private noncomputable def y₀ : ℝ := p₀ 1

private lemma p₀_eq : p₀ = ![0, y₀] := by
  ext j; fin_cases j
  · exact p₀_0
  · rfl

private lemma abs_y₀_lt_four : |y₀| < 4 := abs_p₀_1_lt_four

/-- Local horizontal profile `g(y) = X(0, y)_0` near `y₀`. -/
private noncomputable def gLocal (y : ℝ) : ℝ := X ![0, y] 0

private lemma gLocal_contDiff : ContDiff ℝ (⊤ : ℕ∞) gLocal := by
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (![0, y] : R2)) := by
    rw [contDiff_pi]; intro j; fin_cases j
    · exact contDiff_const
    · exact contDiff_id
  exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp X_contDiff).comp harg

private lemma gLocal_y₀ : gLocal y₀ = 0 := by
  dsimp [gLocal]; rw [← p₀_eq, X_p₀]; rfl

private lemma exists_local_box :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 2 ∧
      ∀ p : R2, |p 0| ≤ r₁ → |p 1 - y₀| ≤ r₁ → X p = ![gLocal (p 1), p 0] := by
  have hcontX0 : Continuous (fun y : ℝ => X ![0, y] 0 ^ 2 + X ![0, y] 1 ^ 2) := by
    have harg : Continuous (fun y : ℝ => (![0, y] : R2)) := by
      rw [continuous_pi_iff]; intro j; fin_cases j
      · exact continuous_const
      · exact continuous_id
    have hX := X_contDiff.continuous.comp harg
    exact (((continuous_apply 0).comp hX).pow 2).add (((continuous_apply 1).comp hX).pow 2)
  have hval0 : X ![0, y₀] 0 ^ 2 + X ![0, y₀] 1 ^ 2 = 0 := by
    rw [← p₀_eq, X_p₀]; simp
  have hopen : IsOpen {y : ℝ | X ![0, y] 0 ^ 2 + X ![0, y] 1 ^ 2 < 1 / 4} :=
    isOpen_lt hcontX0 continuous_const
  have hnhds : {y : ℝ | X ![0, y] 0 ^ 2 + X ![0, y] 1 ^ 2 < 1 / 4} ∈ 𝓝 y₀ :=
    hopen.mem_nhds (by change X ![0, y₀] 0 ^ 2 + X ![0, y₀] 1 ^ 2 < 1 / 4; rw [hval0]; norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₁ : ℝ := min (δ / 2) (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ_pos) (by norm_num)
  have hr₁_le : r₁ ≤ 1 / 2 := min_le_right _ _
  refine ⟨r₁, hr₁_pos, hr₁_le, fun p hx hy => ?_⟩
  have hy_ball : p 1 ∈ Metric.ball y₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
  have hsq_y : X ![0, p 1] 0 ^ 2 + X ![0, p 1] 1 ^ 2 < 1 / 4 := hδ hy_ball
  have hX0_1 : X ![0, p 1] 1 = 0 := by
    have hx0 : xTot (X ![0, p 1]) = 0 := xTot_X ![0, p 1]
    have h5 : -5 < X ![0, p 1] 1 := by
      have : X ![0, p 1] 1 ^ 2 < 1 / 4 := by linarith [sq_nonneg (X ![0, p 1] 0)]
      nlinarith
    rw [xTot_eq_x1_of_lt_five h5, x1_eq_v_of_le_one (by linarith)] at hx0
    exact hx0
  have hX0_eq : X ![0, p 1] = ![gLocal (p 1), 0] := by
    ext j; fin_cases j
    · rfl
    · exact hX0_1
  let γ₁ : ℝ → R2 := fun s => Φ (s + 5) ![p 1, 5]
  let γ₂ : ℝ → R2 := fun s => ![gLocal (p 1), s]
  have h1d : ∀ s ∈ Set.Icc (min 0 (p 0)) (max 0 (p 0)), HasDerivAt γ₁ (V (γ₁ s)) s := fun s _ => by
    have h := (Φ_hasDerivAt (s + 5) ![p 1, 5]).scomp s ((hasDerivAt_id' s).add_const 5)
    simpa [γ₁, Function.comp_def] using h
  have h2d : ∀ s ∈ Set.Icc (min 0 (p 0)) (max 0 (p 0)), HasDerivAt γ₂ (V (γ₂ s)) s := fun s hs => by
    have hs_abs : |s| ≤ r₁ := by
      rw [abs_le]
      rcases abs_le.mp hx with ⟨hx1, hx2⟩
      constructor
      · exact (le_min (by linarith) hx1).trans hs.1
      · exact hs.2.trans (max_le hr₁_pos.le hx2)
    have hs_sq : s ^ 2 ≤ 1 / 4 := by
      have h1 : |s| ≤ 1 / 2 := hs_abs.trans hr₁_le
      nlinarith [sq_abs s, abs_nonneg s]
    have hg_sq : gLocal (p 1) ^ 2 < 1 / 4 := by
      dsimp [gLocal]; linarith [sq_nonneg (X ![0, p 1] 1)]
    have hV : V (γ₂ s) = ![0, 1] := V_eq_up_inside (by simp [γ₂]; linarith)
    rw [hV, hasDerivAt_pi]; intro j; fin_cases j
    · simpa [γ₂] using hasDerivAt_const s (gLocal (p 1))
    · simpa [γ₂] using hasDerivAt_id' s
  have h0 : γ₁ 0 = γ₂ 0 := by
    change Φ (0 + 5) ![p 1, 5] = ![gLocal (p 1), 0]
    exact hX0_eq
  have heq := ode_V_unique (a := min 0 (p 0)) (b := max 0 (p 0)) (t₀ := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩ h1d h2d h0 (p 0) ⟨min_le_right _ _, le_max_right _ _⟩
  exact heq

private lemma deriv_gLocal_y₀_neg : deriv gLocal y₀ < 0 := by
  obtain ⟨r₁, hr₁_pos, _, hbox⟩ := exists_local_box
  have hopen : IsOpen {p : R2 | |p 0| < r₁ ∧ |p 1 - y₀| < r₁} :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const)
  have hnhds : {p : R2 | |p 0| < r₁ ∧ |p 1 - y₀| < r₁} ∈ 𝓝 p₀ :=
    hopen.mem_nhds ⟨by rw [p₀_0, abs_zero]; exact hr₁_pos, by simp [y₀, hr₁_pos]⟩
  have hev0 : (fun q => X q 0) =ᶠ[𝓝 p₀] fun q => gLocal (q 1) :=
    Filter.mem_of_superset hnhds fun q hq => by
      change X q 0 = gLocal (q 1); rw [hbox q hq.1.le hq.2.le]; rfl
  have hev1 : (fun q => X q 1) =ᶠ[𝓝 p₀] fun q => q 0 :=
    Filter.mem_of_superset hnhds fun q hq => by
      change X q 1 = q 0; rw [hbox q hq.1.le hq.2.le]; rfl
  have h00 : partialDeriv 0 (fun q => X q 0) p₀ = 0 := by
    rw [partialDeriv_congr_nhds 0 hev0]
    have hd := (gLocal_contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).differentiable (by simp) p₀
    exact (hasDerivAt_coord_0 hd).unique (by simpa using hasDerivAt_const (p₀ 0) (gLocal (p₀ 1)))
  have h01 : partialDeriv 1 (fun q => X q 0) p₀ = deriv gLocal y₀ := by
    rw [partialDeriv_congr_nhds 1 hev0]
    have hd := (gLocal_contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).differentiable (by simp) p₀
    have hg := (gLocal_contDiff.differentiable (by simp) y₀).hasDerivAt
    exact (hasDerivAt_coord_1 hd).unique (by simpa [y₀] using hg)
  have h10 : partialDeriv 0 (fun q => X q 1) p₀ = 1 := by
    rw [partialDeriv_congr_nhds 0 hev1]
    have hd := (contDiff_apply ℝ ℝ (0 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp) p₀
    exact (hasDerivAt_coord_0 hd).unique (by simpa using hasDerivAt_id' (p₀ 0))
  have h11 : partialDeriv 1 (fun q => X q 1) p₀ = 0 := by
    rw [partialDeriv_congr_nhds 1 hev1]
    have hd := (contDiff_apply ℝ ℝ (0 : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp) p₀
    exact (hasDerivAt_coord_1 hd).unique (by simpa using hasDerivAt_const (p₀ 1) (p₀ 0))
  have hpos := detDX_pos p₀
  unfold detDX at hpos
  rw [h00, h01, h10, h11] at hpos
  linarith

/-- Existence of a small CCW closed orbit `C₁` around `p₀` positively aligned with `X`. -/
private lemma exists_inner_orbit :
    ∃ (ε : ℝ) (C₁ C₁' : ℝ → R2) (lam₁ : ℝ → ℝ),
      0 < ε ∧
      C₁ (2 * Real.pi) = C₁ 0 ∧
      (∀ θ : ℝ, HasDerivAt C₁ (C₁' θ) θ) ∧
      Continuous C₁' ∧
      (∀ θ : ℝ, 0 < lam₁ θ) ∧
      (∀ θ : ℝ, C₁' θ = lam₁ θ • X (C₁ θ)) ∧
      (∀ θ : ℝ, C₁ θ 0 = ε * Real.cos θ) ∧
      (∀ θ : ℝ, Real.sin θ = 1 → y₀ < C₁ θ 1) ∧
      (∀ θ : ℝ, Real.sin θ = -1 → C₁ θ 1 < y₀) := by
  obtain ⟨r₁, hr₁_pos, _, hbox⟩ := exists_local_box
  have hg'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv gLocal) := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ gLocal) := gLocal_contDiff.fderiv_right (by simp)
    have hdeq : deriv gLocal = fun y => fderiv ℝ gLocal y 1 := rfl
    rw [hdeq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
  let F : ℝ → ℝ := fun y => -∫ t in y₀..y, gLocal t
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (-gLocal y) y := fun y => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (gLocal_contDiff.continuous.intervalIntegrable y₀ y)
      (gLocal_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
      gLocal_contDiff.continuous.continuousAt
    exact h1.neg
  let q : ℝ → ℝ := fun y =>
    2 * ∫ t in (0 : ℝ)..1, (1 - t) * (-deriv gLocal (y₀ + t * (y - y₀)))
  have hq_cont : Continuous q := by
    have hunc : Continuous (fun p : ℝ × ℝ => (1 - p.2) * (-deriv gLocal (y₀ + p.2 * (p.1 - y₀)))) :=
      (continuous_const.sub continuous_snd).mul
        ((hg'_cd.continuous.comp (continuous_const.add
          (continuous_snd.mul (continuous_fst.sub continuous_const)))).neg)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 1)
  have hq_y₀ : q y₀ = -deriv gLocal y₀ := by
    dsimp [q]
    simp only [sub_self, mul_zero, add_zero]
    rw [intervalIntegral.integral_mul_const]
    have hint : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t - t ^ 2 / 2) (f' := fun t : ℝ => 1 - t)
        (fun t _ => by
          have hd := (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
          rw [show (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t by norm_num] at hd
          exact hd)
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
      linarith
    rw [hint]; ring
  have hq_y₀_pos : 0 < q y₀ := by rw [hq_y₀]; linarith [deriv_gLocal_y₀_neg]
  let u₁ : ℝ → ℝ := fun y => (y - y₀) * Real.sqrt (q y)
  have hu₁_cont : Continuous u₁ := (continuous_id.sub continuous_const).mul (Real.continuous_sqrt.comp hq_cont)
  have hu₁_y₀ : u₁ y₀ = 0 := by simp [u₁]
  have hq_id : ∀ y : ℝ, (y - y₀) ^ 2 * q y = 2 * F y := by
    intro y
    let h : ℝ → ℝ := fun t => (1 - t) * (-gLocal (y₀ + t * (y - y₀)))
    have hh_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt h
          (gLocal (y₀ + t * (y - y₀)) +
            (1 - t) * (-deriv gLocal (y₀ + t * (y - y₀))) * (y - y₀)) t := by
      intro t _
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub 1
      have harg : HasDerivAt (fun s : ℝ => y₀ + s * (y - y₀)) (y - y₀) t := by
        simpa using ((hasDerivAt_id' t).mul_const (y - y₀)).const_add y₀
      have hg : HasDerivAt (fun s : ℝ => -gLocal (y₀ + s * (y - y₀)))
          (-(deriv gLocal (y₀ + t * (y - y₀)) * (y - y₀))) t :=
        (((gLocal_contDiff.differentiable (by simp) _).hasDerivAt).comp t harg).neg
      have hmul := ha.mul hg
      rw [show (-1 : ℝ) * -gLocal (y₀ + t * (y - y₀)) +
          (1 - t) * -(deriv gLocal (y₀ + t * (y - y₀)) * (y - y₀)) =
          gLocal (y₀ + t * (y - y₀)) +
            (1 - t) * -deriv gLocal (y₀ + t * (y - y₀)) * (y - y₀) by ring] at hmul
      exact hmul
    have hc1 : Continuous (fun t : ℝ => gLocal (y₀ + t * (y - y₀))) :=
      gLocal_contDiff.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
    have hc2 : Continuous (fun t : ℝ => (1 - t) * (-deriv gLocal (y₀ + t * (y - y₀))) * (y - y₀)) :=
      ((continuous_const.sub continuous_id).mul
        ((hg'_cd.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).neg)).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_d
      ((hc1.add hc2).intervalIntegrable 0 1)
    have hh0 : h 0 = 0 := by simp [h, gLocal_y₀]
    have hh1 : h 1 = 0 := by simp [h]
    rw [hh1, hh0, sub_self,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const] at hftc
    have hsub_int : (y - y₀) * ∫ t in (0 : ℝ)..1, gLocal (y₀ + t * (y - y₀)) =
        ∫ u in y₀..y, gLocal u := by
      by_cases hy : y = y₀
      · subst hy; simp
      · have hne : y - y₀ ≠ 0 := sub_ne_zero.mpr hy
        have hcomp1 := intervalIntegral.integral_comp_mul_left
          (f := fun u => gLocal (y₀ + u)) (a := (0 : ℝ)) (b := 1) hne
        simp only [mul_zero, mul_one] at hcomp1
        have hcomp2 := intervalIntegral.integral_comp_add_left (f := gLocal) (a := (0 : ℝ)) (b := y - y₀) y₀
        simp only [add_zero, add_sub_cancel] at hcomp2
        rw [hcomp2] at hcomp1
        have hcongr : ∫ t in (0 : ℝ)..1, gLocal (y₀ + (y - y₀) * t) =
            ∫ t in (0 : ℝ)..1, gLocal (y₀ + t * (y - y₀)) :=
          intervalIntegral.integral_congr fun t _ => by rw [mul_comm]
        rw [hcongr] at hcomp1
        have hmul := congrArg ((y - y₀) * ·) hcomp1
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
        exact hmul
    dsimp [q, F]
    have hmul_ftc : (y - y₀) * (∫ t in (0 : ℝ)..1, gLocal (y₀ + t * (y - y₀))) +
        (y - y₀) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * -deriv gLocal (y₀ + t * (y - y₀)) = 0 := by
      have := congrArg ((y - y₀) * ·) hftc
      linarith
    linarith
  have hopen_δ : IsOpen {y : ℝ | 0 < q y ∧ deriv gLocal y < 0} :=
    (isOpen_lt continuous_const hq_cont).inter (isOpen_lt hg'_cd.continuous continuous_const)
  have hnhds_δ : {y : ℝ | 0 < q y ∧ deriv gLocal y < 0} ∈ 𝓝 y₀ :=
    hopen_δ.mem_nhds ⟨hq_y₀_pos, deriv_gLocal_y₀_neg⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hnhds_δ
  let δ : ℝ := min (δ₀ / 2) r₁
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hr₁_pos
  have hδ_le_r₁ : δ ≤ r₁ := min_le_right _ _
  have hδ_prop : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), 0 < q y ∧ deriv gLocal y < 0 := fun y hy => by
    apply hδ₀
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hu₁_sq : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), u₁ y ^ 2 = 2 * F y := fun y hy => by
    dsimp [u₁]
    rw [mul_pow, Real.sq_sqrt (hδ_prop y hy).1.le, hq_id y]
  have hg_anti : StrictAntiOn gLocal (Set.Icc (y₀ - δ) (y₀ + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) gLocal_contDiff.continuous.continuousOn
      (fun y hy => ?_)
    rw [interior_Icc] at hy
    exact (hδ_prop y (Set.Ioo_subset_Icc_self hy)).2
  let u₁' : ℝ → ℝ := fun y => if y = y₀ then Real.sqrt (q y₀) else -gLocal y / u₁ y
  have hu₁'_pos : ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), 0 < u₁' y := by
    intro y hy
    have hyc : y ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self hy
    have hy₀c : y₀ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    dsimp [u₁']
    split_ifs with heq
    · exact Real.sqrt_pos.mpr hq_y₀_pos
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hgpos : 0 < gLocal y := by rw [← gLocal_y₀]; exact hg_anti hyc hy₀c hlt
        have huneg : u₁ y < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (Real.sqrt_pos.mpr (hδ_prop y hyc).1)
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hgpos) huneg
      · have hgneg : gLocal y < 0 := by rw [← gLocal_y₀]; exact hg_anti hy₀c hyc hgt
        have hupos : 0 < u₁ y := mul_pos (sub_pos.mpr hgt) (Real.sqrt_pos.mpr (hδ_prop y hyc).1)
        exact div_pos (neg_pos.mpr hgneg) hupos
  have hu₁_deriv : ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), HasDerivAt u₁ (u₁' y) y := by
    intro y hy
    have hyc : y ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self hy
    dsimp [u₁']
    split_ifs with heq
    · subst heq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun t : ℝ => t⁻¹ • (u₁ (y₀ + t) - u₁ y₀)) =ᶠ[𝓝[≠] 0] fun t => Real.sqrt (q (y₀ + t)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        simp [u₁, hu₁_y₀, smul_eq_mul, inv_mul_cancel_left₀ ht0]
      have htend : Tendsto (fun t : ℝ => Real.sqrt (q (y₀ + t))) (𝓝[≠] 0) (𝓝 (Real.sqrt (q y₀))) :=
        ((Real.continuous_sqrt.comp (hq_cont.comp (continuous_const.add continuous_id))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).trans (by simp)
      exact htend.congr' hev.symm
    · have h2F_pos : 0 < 2 * F y := by
        rw [← hu₁_sq y hyc]
        have hune : u₁ y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr heq) (Real.sqrt_pos.mpr (hδ_prop y hyc).1).ne'
        exact sq_pos_of_ne_zero hune
      have h2F_d : HasDerivAt (fun z => 2 * F z) (-2 * gLocal y) y := by
        simpa [mul_neg] using (hF_deriv y).const_mul 2
      have hsqrt_d : HasDerivAt (fun z => Real.sqrt (2 * F z))
          ((-2 * gLocal y) / (2 * Real.sqrt (2 * F y))) y :=
        h2F_d.sqrt h2F_pos.ne'
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hnhds : Set.Ioo (y₀ - δ) y₀ ∈ 𝓝 y := isOpen_Ioo.mem_nhds ⟨hy.1, hlt⟩
        have hev : (fun z => -Real.sqrt (2 * F z)) =ᶠ[𝓝 y] u₁ := by
          filter_upwards [hnhds] with z hz
          have hzc : z ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨hz.1.le, by linarith [hz.2]⟩
          have huneg : u₁ z ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2.le) (Real.sqrt_nonneg _)
          rw [← hu₁_sq z hzc, Real.sqrt_sq_eq_abs, abs_of_nonpos huneg, neg_neg]
        have hsqrt_eq : Real.sqrt (2 * F y) = -u₁ y := by
          have huneg : u₁ y ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (Real.sqrt_nonneg _)
          rw [← hu₁_sq y hyc, Real.sqrt_sq_eq_abs, abs_of_nonpos huneg]
        have hd := hsqrt_d.neg.congr_of_eventuallyEq hev.symm
        rw [hsqrt_eq] at hd
        have hne : u₁ y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr heq) (Real.sqrt_pos.mpr (hδ_prop y hyc).1).ne'
        have hval : -((-2 * gLocal y) / (2 * -u₁ y)) = -gLocal y / u₁ y := by field_simp [hne]
        rwa [hval] at hd
      · have hnhds : Set.Ioo y₀ (y₀ + δ) ∈ 𝓝 y := isOpen_Ioo.mem_nhds ⟨hgt, hy.2⟩
        have hev : (fun z => Real.sqrt (2 * F z)) =ᶠ[𝓝 y] u₁ := by
          filter_upwards [hnhds] with z hz
          have hzc : z ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith [hz.1], hz.2.le⟩
          have hupos : 0 ≤ u₁ z :=
            mul_nonneg (sub_nonneg.mpr hz.1.le) (Real.sqrt_nonneg _)
          rw [← hu₁_sq z hzc, Real.sqrt_sq hupos]
        have hsqrt_eq : Real.sqrt (2 * F y) = u₁ y := by
          have hupos : 0 ≤ u₁ y :=
            mul_nonneg (sub_nonneg.mpr hgt.le) (Real.sqrt_nonneg _)
          rw [← hu₁_sq y hyc, Real.sqrt_sq hupos]
        have hd := hsqrt_d.congr_of_eventuallyEq hev.symm
        rw [hsqrt_eq] at hd
        have hne : u₁ y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr heq) (Real.sqrt_pos.mpr (hδ_prop y hyc).1).ne'
        have hval : (-2 * gLocal y) / (2 * u₁ y) = -gLocal y / u₁ y := by field_simp [hne]
        rwa [hval] at hd
  have hu₁'_cont : ContinuousOn u₁' (Set.Ioo (y₀ - δ) (y₀ + δ)) := by
    intro y hy
    by_cases heq : y = y₀
    · subst heq
      refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds]
      have hslope : Tendsto (fun z : ℝ => (gLocal z - gLocal y₀) / (z - y₀)) (𝓝[≠] y₀)
          (𝓝 (deriv gLocal y₀)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp ((gLocal_contDiff.differentiable (by simp) y₀).hasDerivAt)
        have hseq : slope gLocal y₀ = fun z => (gLocal z - gLocal y₀) / (z - y₀) :=
          funext fun z => slope_def_field gLocal y₀ z
        rwa [hseq] at h
      have hsqt : Tendsto (fun z : ℝ => Real.sqrt (q z)) (𝓝[≠] y₀) (𝓝 (Real.sqrt (q y₀))) :=
        (Real.continuous_sqrt.comp hq_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun z : ℝ => -((gLocal z - gLocal y₀) / (z - y₀)) / Real.sqrt (q z))
          (𝓝[≠] y₀) (𝓝 (-deriv gLocal y₀ / Real.sqrt (q y₀))) :=
        (hslope.neg).div hsqt (Real.sqrt_pos.mpr hq_y₀_pos).ne'
      have hval : -deriv gLocal y₀ / Real.sqrt (q y₀) = u₁' y₀ := by
        simp only [u₁', if_pos rfl]
        rw [← hq_y₀]
        have hsq : Real.sqrt (q y₀) ^ 2 = q y₀ := Real.sq_sqrt hq_y₀_pos.le
        field_simp [(Real.sqrt_pos.mpr hq_y₀_pos).ne']
        exact hsq.symm
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzne : z ≠ y₀ := hz
      simp only [u₁', if_neg hzne, u₁, gLocal_y₀, sub_zero]
      rw [← neg_div, div_div]
    · refine ContinuousAt.continuousWithinAt ?_
      have hnhds : {z : ℝ | z ≠ y₀} ∈ 𝓝 y := isOpen_ne.mem_nhds heq
      have hune : u₁ y ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr heq) (Real.sqrt_pos.mpr (hδ_prop y (Set.Ioo_subset_Icc_self hy)).1).ne'
      have hc : ContinuousAt (fun z => -gLocal z / u₁ z) y :=
        (gLocal_contDiff.continuous.neg.continuousAt).div hu₁_cont.continuousAt hune
      refine hc.congr ?_
      filter_upwards [hnhds] with z hz
      simp [u₁', hz]
  have hu₁_mono : StrictMonoOn u₁ (Set.Icc (y₀ - δ) (y₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hu₁_cont.continuousOn (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hu₁_deriv y hy).deriv]
    exact hu₁'_pos y hy
  have hu₁_g : ∀ y ∈ Set.Ioo (y₀ - δ) (y₀ + δ), gLocal y = -(u₁ y * u₁' y) := by
    intro y hy
    dsimp [u₁']
    split_ifs with heq
    · subst heq; simp [gLocal_y₀, hu₁_y₀]
    · have hune : u₁ y ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr heq) (Real.sqrt_pos.mpr (hδ_prop y (Set.Ioo_subset_Icc_self hy)).1).ne'
      field_simp [hune]
  let a : ℝ := u₁ (y₀ - δ / 2)
  let b : ℝ := u₁ (y₀ + δ / 2)
  have ha_neg : a < 0 := by
    rw [← hu₁_y₀]
    exact hu₁_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hb_pos : 0 < b := by
    rw [← hu₁_y₀]
    exact hu₁_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hex_inv : ∀ z ∈ Set.Icc a b, ∃ y ∈ Set.Icc (y₀ - δ / 2) (y₀ + δ / 2), u₁ y = z := fun z hz =>
    intermediate_value_Icc (by linarith : y₀ - δ / 2 ≤ y₀ + δ / 2) hu₁_cont.continuousOn hz
  let φ : ℝ → ℝ := fun z => if hz : z ∈ Set.Icc a b then Classical.choose (hex_inv z hz) else y₀
  have hφ_mem : ∀ z ∈ Set.Icc a b, φ z ∈ Set.Icc (y₀ - δ / 2) (y₀ + δ / 2) := fun z hz => by
    simp only [φ, dif_pos hz]; exact (Classical.choose_spec (hex_inv z hz)).1
  have hφ_inv : ∀ z ∈ Set.Icc a b, u₁ (φ z) = z := fun z hz => by
    simp only [φ, dif_pos hz]; exact (Classical.choose_spec (hex_inv z hz)).2
  have hφ_Ioo : ∀ z ∈ Set.Icc a b, φ z ∈ Set.Ioo (y₀ - δ) (y₀ + δ) := fun z hz => by
    have hm := hφ_mem z hz
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hφ_cont : ∀ z ∈ Set.Ioo a b, ContinuousAt φ z := by
    intro z hz
    rw [Metric.continuousAt_iff]
    intro η hη
    let η' : ℝ := min η (δ / 4)
    have hη'_pos : 0 < η' := lt_min hη (by linarith)
    have hzm := hφ_mem z (Set.Ioo_subset_Icc_self hz)
    have hlo_mem : φ z - η' ∈ Set.Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by linarith [hzm.1, min_le_right η (δ / 4)], by linarith [hzm.2]⟩
    have hhi_mem : φ z + η' ∈ Set.Icc (y₀ - δ) (y₀ + δ) :=
      ⟨by linarith [hzm.1], by linarith [hzm.2, min_le_right η (δ / 4)]⟩
    have hφz_mem : φ z ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self (hφ_Ioo z (Set.Ioo_subset_Icc_self hz))
    have hz1 : u₁ (φ z - η') < z :=
      calc u₁ (φ z - η') < u₁ (φ z) := hu₁_mono hlo_mem hφz_mem (by linarith)
        _ = z := hφ_inv z (Set.Ioo_subset_Icc_self hz)
    have hz2 : z < u₁ (φ z + η') :=
      calc z = u₁ (φ z) := (hφ_inv z (Set.Ioo_subset_Icc_self hz)).symm
        _ < u₁ (φ z + η') := hu₁_mono hφz_mem hhi_mem (by linarith)
    let ρ : ℝ := min (min (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)) (min (z - a) (b - z))
    have hρ_pos : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hz.1]) (by linarith [hz.2]))
    refine ⟨ρ, hρ_pos, fun w hw => ?_⟩
    rw [Real.dist_eq, abs_lt] at hw ⊢
    have hw_ab : w ∈ Set.Icc a b :=
      ⟨by linarith [min_le_right (min (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)) (min (z - a) (b - z)),
        min_le_left (z - a) (b - z)],
       by linarith [min_le_right (min (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)) (min (z - a) (b - z)),
        min_le_right (z - a) (b - z)]⟩
    have hφw_mem : φ w ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self (hφ_Ioo w hw_ab)
    have hlt1 : u₁ (φ z - η') < u₁ (φ w) := by
      rw [hφ_inv w hw_ab]
      linarith [min_le_left (min (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)) (min (z - a) (b - z)),
        min_le_left (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)]
    have hlt2 : u₁ (φ w) < u₁ (φ z + η') := by
      rw [hφ_inv w hw_ab]
      linarith [min_le_left (min (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)) (min (z - a) (b - z)),
        min_le_right (z - u₁ (φ z - η')) (u₁ (φ z + η') - z)]
    have h1 : φ z - η' < φ w := by
      by_contra hle
      exact not_lt_of_ge (hu₁_mono.monotoneOn hφw_mem hlo_mem (not_lt.mp hle)) hlt1
    have h2 : φ w < φ z + η' := by
      by_contra hle
      exact not_lt_of_ge (hu₁_mono.monotoneOn hhi_mem hφw_mem (not_lt.mp hle)) hlt2
    exact ⟨by linarith [min_le_left η (δ / 4)], by linarith [min_le_left η (δ / 4)]⟩
  have hφ_deriv : ∀ z ∈ Set.Ioo a b, HasDerivAt φ (u₁' (φ z))⁻¹ z := fun z hz => by
    have hIoo := hφ_Ioo z (Set.Ioo_subset_Icc_self hz)
    refine HasDerivAt.of_local_left_inverse (hφ_cont z hz) (hu₁_deriv (φ z) hIoo)
      (hu₁'_pos (φ z) hIoo).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact hφ_inv w (Set.Ioo_subset_Icc_self hw)
  let ε : ℝ := min (min (-a / 2) (b / 2)) r₁
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) hr₁_pos
  have hε_ab : ∀ θ : ℝ, ε * Real.sin θ ∈ Set.Ioo a b := fun θ => by
    have h1 : |ε * Real.sin θ| ≤ ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact mul_le_of_le_one_right hε_pos.le (Real.abs_sin_le_one θ)
    rcases abs_le.mp h1 with ⟨hl, hr⟩
    have ha_le : ε ≤ -a / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hb_le : ε ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  let C₁ : ℝ → R2 := fun θ => ![ε * Real.cos θ, φ (ε * Real.sin θ)]
  let C₁' : ℝ → R2 := fun θ => ![-ε * Real.sin θ, (u₁' (φ (ε * Real.sin θ)))⁻¹ * (ε * Real.cos θ)]
  let lam₁ : ℝ → ℝ := fun θ => (u₁' (φ (ε * Real.sin θ)))⁻¹
  refine ⟨ε, C₁, C₁', lam₁, hε_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [C₁]
  · intro θ
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · simpa [C₁, C₁', mul_neg] using (Real.hasDerivAt_cos θ).const_mul ε
    · have h1 := HasDerivAt.comp θ (hφ_deriv (ε * Real.sin θ) (hε_ab θ)) ((Real.hasDerivAt_sin θ).const_mul ε)
      exact h1
  · rw [continuous_pi_iff]; intro j; fin_cases j
    · exact continuous_const.mul Real.continuous_sin
    · have hφ_c : Continuous (fun θ => φ (ε * Real.sin θ)) :=
        continuous_iff_continuousAt.mpr fun θ =>
          (hφ_cont (ε * Real.sin θ) (hε_ab θ)).comp (f := fun t => ε * Real.sin t)
            (continuous_const.mul Real.continuous_sin).continuousAt
      have hu'_c : Continuous (fun θ => u₁' (φ (ε * Real.sin θ))) :=
        hu₁'_cont.comp_continuous hφ_c fun θ => hφ_Ioo _ (Set.Ioo_subset_Icc_self (hε_ab θ))
      have hne : ∀ θ, u₁' (φ (ε * Real.sin θ)) ≠ 0 :=
        fun θ => (hu₁'_pos _ (hφ_Ioo _ (Set.Ioo_subset_Icc_self (hε_ab θ)))).ne'
      exact (hu'_c.inv₀ hne).mul (continuous_const.mul Real.continuous_cos)
  · intro θ
    exact inv_pos.mpr (hu₁'_pos _ (hφ_Ioo _ (Set.Ioo_subset_Icc_self (hε_ab θ))))
  · intro θ
    have hx_le : |C₁ θ 0| ≤ r₁ := by
      simp only [C₁, Matrix.cons_val_zero, abs_mul, abs_of_pos hε_pos]
      exact (mul_le_of_le_one_right hε_pos.le (Real.abs_cos_le_one θ)).trans (min_le_right _ _)
    have hy_mem := hφ_mem (ε * Real.sin θ) (Set.Ioo_subset_Icc_self (hε_ab θ))
    have hy_le : |C₁ θ 1 - y₀| ≤ r₁ := by
      simp only [C₁, Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
      exact ⟨by linarith [hy_mem.1, hδ_le_r₁, hδ_pos], by linarith [hy_mem.2, hδ_le_r₁, hδ_pos]⟩
    have hXeq := hbox (C₁ θ) hx_le hy_le
    rw [hXeq]
    have hIoo := hφ_Ioo _ (Set.Ioo_subset_Icc_self (hε_ab θ))
    have hg := hu₁_g _ hIoo
    have hu_eq : u₁ (φ (ε * Real.sin θ)) = ε * Real.sin θ :=
      hφ_inv _ (Set.Ioo_subset_Icc_self (hε_ab θ))
    have hu'_ne : u₁' (φ (ε * Real.sin θ)) ≠ 0 := (hu₁'_pos _ hIoo).ne'
    ext j; fin_cases j
    · change -ε * Real.sin θ = (u₁' (φ (ε * Real.sin θ)))⁻¹ * gLocal (φ (ε * Real.sin θ))
      rw [hg, hu_eq]; field_simp [hu'_ne]
    · change (u₁' (φ (ε * Real.sin θ)))⁻¹ * (ε * Real.cos θ) =
        (u₁' (φ (ε * Real.sin θ)))⁻¹ * (ε * Real.cos θ)
      rfl
  · intro θ; rfl
  · intro θ hsin
    simp only [C₁, Matrix.cons_val_one, hsin, mul_one]
    have hε_mem : ε ∈ Set.Icc a b := by
      have := hε_ab θ; rw [hsin, mul_one] at this; exact Set.Ioo_subset_Icc_self this
    have hφ_c : φ ε ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self (hφ_Ioo ε hε_mem)
    have hy₀_c : y₀ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    by_contra hle
    have h1 := hu₁_mono.monotoneOn hφ_c hy₀_c (not_lt.mp hle)
    rw [hφ_inv ε hε_mem, hu₁_y₀] at h1
    linarith
  · intro θ hsin
    simp only [C₁, Matrix.cons_val_one, hsin, mul_neg, mul_one]
    have hε_mem : -ε ∈ Set.Icc a b := by
      have := hε_ab θ; rw [hsin, mul_neg, mul_one] at this; exact Set.Ioo_subset_Icc_self this
    have hφ_c : φ (-ε) ∈ Set.Icc (y₀ - δ) (y₀ + δ) := Set.Ioo_subset_Icc_self (hφ_Ioo (-ε) hε_mem)
    have hy₀_c : y₀ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
    by_contra hle
    have h1 := hu₁_mono.monotoneOn hy₀_c hφ_c (not_lt.mp hle)
    rw [hφ_inv (-ε) hε_mem, hu₁_y₀] at h1
    linarith

/-- Outer circle of radius 20 (parametrized CCW, opposite to `X`). -/
private noncomputable def C₂ (θ : ℝ) : R2 := ![20 * Real.cos θ, 20 * Real.sin θ]
private noncomputable def C₂' (θ : ℝ) : R2 := ![-20 * Real.sin θ, 20 * Real.cos θ]

private lemma C₂_hasDerivAt (θ : ℝ) : HasDerivAt C₂ (C₂' θ) θ := by
  rw [hasDerivAt_pi]; intro j; fin_cases j
  · simpa [C₂, C₂', mul_neg] using (Real.hasDerivAt_cos θ).const_mul 20
  · simpa [C₂, C₂'] using (Real.hasDerivAt_sin θ).const_mul 20

private lemma C₂'_continuous : Continuous C₂' := by
  rw [continuous_pi_iff]; intro j; fin_cases j
  · exact continuous_const.mul Real.continuous_sin
  · exact continuous_const.mul Real.continuous_cos

private lemma C₂_periodic : C₂ (2 * Real.pi) = C₂ 0 := by
  ext j; fin_cases j <;> simp [C₂]

private lemma C₂'_eq_neg_X (θ : ℝ) : C₂' θ = -X (C₂ θ) := by
  have hsq : C₂ θ 0 ^ 2 + C₂ θ 1 ^ 2 = 400 := by
    simp only [C₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hout : C₂ θ 0 ≤ -5 ∨ 15 ≤ C₂ θ 0 ∨ 4 ≤ |C₂ θ 1| := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    have hxsq : C₂ θ 0 ^ 2 < 225 := by nlinarith
    have hysq : C₂ θ 1 ^ 2 < 16 := by nlinarith [sq_abs (C₂ θ 1), abs_nonneg (C₂ θ 1)]
    linarith
  have hrot : X (C₂ θ) = ![C₂ θ 1, -(C₂ θ 0)] := by
    rcases hout with h | h | h
    · exact X_eq_rot_of_x_le_neg_five h
    · exact X_eq_rot_of_x_ge_fifteen h
    · exact X_eq_rot_of_abs_y_ge_four h
  rw [hrot]
  ext j; fin_cases j <;> simp [C₂, C₂']

/-! ### Section 4: 2D Sullivan obstruction and non-geodesibility of `X` -/

/-- Domain where `X` is non-vanishing. -/
private def Ω : Set R2 := {p : R2 | X p ≠ 0}

private lemma isOpen_Ω : IsOpen Ω := isOpen_ne.preimage X_contDiff.continuous

private lemma mem_Ω_iff (p : R2) : p ∈ Ω ↔ p ≠ p₀ := by
  change X p ≠ 0 ↔ p ≠ p₀
  exact not_congr (X_eq_zero_iff p)

private lemma contDiffAt_deriv_one_of_two {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 2 f s) :
    ContDiffAt ℝ 1 (deriv f) s := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (by norm_num)
  have hdeq : deriv f = fun u => fderiv ℝ f u 1 := rfl
  rw [hdeq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s hfd

private lemma exists_local_traj {x₀ : R2} (hx₀ : x₀ ∈ Ω) :
    ∃ (γ : ℝ → R2) (η : ℝ),
      0 < η ∧ γ 0 = x₀ ∧
      (∀ t ∈ Set.Ioo (-η) η, γ t ∈ Ω) ∧
      (∀ t ∈ Set.Ioo (-η) η, HasDerivAt γ (X (γ t)) t) := by
  have hX1 : ContDiffAt ℝ 1 X x₀ := (X_contDiff.of_le (by simp)).contDiffAt
  obtain ⟨γ, hγ0, ε₁, hε₁, hγ_d⟩ :=
    hX1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ_d' : ∀ t ∈ Set.Ioo (-ε₁) ε₁, HasDerivAt γ (X (γ t)) t := by
    intro t ht; exact hγ_d t (by simpa using ht)
  have hγ_cont0 : ContinuousAt γ 0 := (hγ_d' 0 ⟨neg_lt_zero.mpr hε₁, hε₁⟩).continuousAt
  have hpre : γ ⁻¹' Ω ∈ 𝓝 (0 : ℝ) := hγ_cont0.preimage_mem_nhds (isOpen_Ω.mem_nhds (by rwa [hγ0]))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpre
  let η : ℝ := min ε₁ δ
  have hη_pos : 0 < η := lt_min hε₁ hδ_pos
  refine ⟨γ, η, hη_pos, hγ0, fun t ht => ?_, fun t ht => ?_⟩
  · apply hδ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  · exact hγ_d' t ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩

section MetricData

variable (g : R2 → Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def quadForm (x : R2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, g x i j * X x i * X x j

private noncomputable def lam (x : R2) : ℝ :=
  Real.sqrt (quadForm g x)

private noncomputable def Uvec (x : R2) (i : Fin 2) : ℝ :=
  (lam g x)⁻¹ * X x i

private noncomputable def omega (x : R2) (k : Fin 2) : ℝ :=
  ∑ j : Fin 2, g x k j * Uvec g x j

private lemma g_contDiffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y i j) x :=
  (hg.1 i j).contDiffAt (isOpen_Ω.mem_nhds hx)

private lemma g_diffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (i j : Fin 2) : DifferentiableAt ℝ (fun y => g y i j) x :=
  (g_contDiffAt g hg hx i j).differentiableAt (by simp)

private lemma X_comp_contDiff (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => X x i) :=
  (contDiff_apply ℝ ℝ i).comp X_contDiff

private lemma quadForm_pos (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    0 < quadForm g x :=
  hg.2.2 x hx (X x) hx

private lemma lam_pos (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    0 < lam g x :=
  Real.sqrt_pos.mpr (quadForm_pos g hg hx)

private lemma quadForm_contDiffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (quadForm g) x := by
  unfold quadForm
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((g_contDiffAt g hg hx i j).mul (X_comp_contDiff i).contDiffAt).mul
    (X_comp_contDiff j).contDiffAt

private lemma lam_contDiffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) (lam g) x :=
  ContDiffAt.sqrt (quadForm_contDiffAt g hg hx) (quadForm_pos g hg hx).ne'

private lemma Uvec_contDiffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (i : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Uvec g y i) x :=
  ((lam_contDiffAt g hg hx).inv (lam_pos g hg hx).ne').mul (X_comp_contDiff i).contDiffAt

private lemma Uvec_diffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (i : Fin 2) : DifferentiableAt ℝ (fun y => Uvec g y i) x :=
  (Uvec_contDiffAt g hg hx i).differentiableAt (by simp)

private lemma omega_contDiffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (k : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => omega g y k) x := by
  unfold omega
  exact ContDiffAt.sum fun j _ => (g_contDiffAt g hg hx k j).mul (Uvec_contDiffAt g hg hx j)

private lemma omega_diffAt (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω)
    (k : Fin 2) : DifferentiableAt ℝ (fun y => omega g y k) x :=
  (omega_contDiffAt g hg hx k).differentiableAt (by simp)

private lemma omega_contDiffOn (hg : IsSmoothRiemannianMetricOn Ω g) (k : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => omega g y k) Ω :=
  fun _ hx => (omega_contDiffAt g hg hx k).contDiffWithinAt

private lemma partialDeriv_omega_continuousOn (hg : IsSmoothRiemannianMetricOn Ω g) (j k : Fin 2) :
    ContinuousOn (fun y => partialDeriv j (fun z => omega g z k) y) Ω := by
  intro x hx
  have hf : ContinuousAt (fderiv ℝ (fun z => omega g z k)) x :=
    ((omega_contDiffAt g hg hx k).fderiv_right (m := (0 : ℕ)) (by simp)).continuousAt
  let ej : R2 := Pi.single j (1 : ℝ)
  have hEval : Continuous (fun L : R2 →L[ℝ] ℝ => L ej) :=
    (ContinuousLinearMap.apply ℝ ℝ ej : (R2 →L[ℝ] ℝ) →L[ℝ] ℝ).continuous
  exact (hEval.continuousAt.comp hf).continuousWithinAt

private lemma g_Uvec_sq_eq_one (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    ∑ i : Fin 2, ∑ j : Fin 2, g x i j * Uvec g x i * Uvec g x j = 1 := by
  have hlam_sq : (lam g x) ^ 2 = quadForm g x := Real.sq_sqrt (quadForm_pos g hg hx).le
  have hfactor : ∑ i : Fin 2, ∑ j : Fin 2, g x i j * Uvec g x i * Uvec g x j =
      ((lam g x) ^ 2)⁻¹ * quadForm g x := by
    unfold Uvec quadForm
    simp only [Fin.sum_univ_two]; ring
  rw [hfactor, hlam_sq, inv_mul_cancel₀ (quadForm_pos g hg hx).ne']

private lemma omega_dot_Uvec_eq_one (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    ∑ j : Fin 2, omega g x j * Uvec g x j = 1 := by
  have h1 := g_Uvec_sq_eq_one g hg hx
  rw [← h1]; unfold omega; simp only [Fin.sum_univ_two]; ring

private lemma omega_dot_X_eq_lam (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2} (hx : x ∈ Ω) :
    omega g x 0 * X x 0 + omega g x 1 * X x 1 = lam g x := by
  have h1 := omega_dot_Uvec_eq_one g hg hx
  have hlam_ne : lam g x ≠ 0 := (lam_pos g hg hx).ne'
  have h2 : omega g x 0 * X x 0 + omega g x 1 * X x 1 =
      lam g x * ∑ j : Fin 2, omega g x j * Uvec g x j := by
    unfold Uvec; simp only [Fin.sum_univ_two]; field_simp [hlam_ne]
  rw [h2, h1, mul_one]

private lemma partialDeriv_omega_dot_Uvec (hg : IsSmoothRiemannianMetricOn Ω g) {x : R2}
    (hx : x ∈ Ω) (k : Fin 2) :
    ∑ j : Fin 2, partialDeriv k (fun y => omega g y j) x * Uvec g x j =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j := by
  have hsymm := hg.2.1 x hx
  have hconst1 : (fun y => ∑ i : Fin 2, ∑ j : Fin 2, g y i j * Uvec g y i * Uvec g y j) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_Ω.mem_nhds hx) fun y hy => g_Uvec_sq_eq_one g hg hy
  have hd1_zero : partialDeriv k
      (fun y => ∑ i : Fin 2, ∑ j : Fin 2, g y i j * Uvec g y i * Uvec g y j) x = 0 := by
    rw [partialDeriv_congr_nhds k hconst1, partialDeriv_const]
  have hd1_exp : partialDeriv k
      (fun y => ∑ i : Fin 2, ∑ j : Fin 2, g y i j * Uvec g y i * Uvec g y j) x =
      (∑ i : Fin 2, ∑ j : Fin 2, partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j) +
      2 * (∑ i : Fin 2, ∑ j : Fin 2, g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
    have hdiff_i : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        DifferentiableAt ℝ (fun y => ∑ j : Fin 2, g y i j * Uvec g y i * Uvec g y j) x :=
      fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)).fun_mul (Uvec_diffAt g hg hx j)
    rw [partialDeriv_finset_sum Finset.univ k hdiff_i]
    have hinner : ∀ i : Fin 2,
        partialDeriv k (fun y => ∑ j : Fin 2, g y i j * Uvec g y i * Uvec g y j) x =
        ∑ j : Fin 2, (partialDeriv k (fun y => g y i j) x * Uvec g x i * Uvec g x j +
          g x i j * partialDeriv k (fun y => Uvec g y i) x * Uvec g x j +
          g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
      intro i
      rw [partialDeriv_finset_sum Finset.univ k (fun j _ =>
        ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)).fun_mul (Uvec_diffAt g hg hx j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul k ((g_diffAt g hg hx i j).fun_mul (Uvec_diffAt g hg hx i)) (Uvec_diffAt g hg hx j),
        partialDeriv_mul k (g_diffAt g hg hx i j) (Uvec_diffAt g hg hx i)]
      ring
    simp_rw [hinner, Fin.sum_univ_two]
    have h01 := hsymm 0 1
    rw [h01]; ring
  have hconst2 : (fun y => ∑ j : Fin 2, omega g y j * Uvec g y j) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_Ω.mem_nhds hx) fun y hy => omega_dot_Uvec_eq_one g hg hy
  have hd2_zero : partialDeriv k (fun y => ∑ j : Fin 2, omega g y j * Uvec g y j) x = 0 := by
    rw [partialDeriv_congr_nhds k hconst2, partialDeriv_const]
  have hd2_exp : partialDeriv k (fun y => ∑ j : Fin 2, omega g y j * Uvec g y j) x =
      (∑ j : Fin 2, partialDeriv k (fun y => omega g y j) x * Uvec g x j) +
      (∑ i : Fin 2, ∑ j : Fin 2, g x i j * Uvec g x i * partialDeriv k (fun y => Uvec g y j) x) := by
    have hdiff_j : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        DifferentiableAt ℝ (fun y => omega g y j * Uvec g y j) x :=
      fun j _ => (omega_diffAt g hg hx j).fun_mul (Uvec_diffAt g hg hx j)
    rw [partialDeriv_finset_sum Finset.univ k hdiff_j]
    have hterm : ∀ j : Fin 2,
        partialDeriv k (fun y => omega g y j * Uvec g y j) x =
        partialDeriv k (fun y => omega g y j) x * Uvec g x j +
        omega g x j * partialDeriv k (fun y => Uvec g y j) x :=
      fun j => partialDeriv_mul k (omega_diffAt g hg hx j) (Uvec_diffAt g hg hx j)
    simp_rw [hterm, omega, Fin.sum_univ_two]
    have h01 := hsymm 0 1
    rw [h01]; ring
  linarith

private lemma interior_prod_domega_eq_zero (hg : IsSmoothRiemannianMetricOn Ω g)
    (hgeod : ∀ (γ : ℝ → R2) (a b : ℝ),
      a < b →
      (∀ t ∈ Set.Ioo a b, γ t ∈ Ω) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt γ (X (γ t)) t) →
      ∀ t₀ ∈ Set.Ioo a b, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧ ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧ τ 0 = t₀ ∧
        (∀ s ∈ Set.Ioo (-ε) ε, τ s ∈ Set.Ioo a b) ∧
        (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn Ω g (γ ∘ τ) (Set.Ioo (-ε) ε))
    {x₀ : R2} (hx₀ : x₀ ∈ Ω) (k : Fin 2) :
    ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ * X x₀ j =
      ∑ j : Fin 2, partialDeriv k (fun y => omega g y j) x₀ * X x₀ j := by
  obtain ⟨γ, η, hη, hγ0, hγ_Ω, hγ_d⟩ := exists_local_traj hx₀
  obtain ⟨ε, τ, hε, hτ_cd, hτ0, hτ_mem, hτ'_ne, hc_geod⟩ :=
    hgeod γ (-η) η (by linarith) hγ_Ω hγ_d 0 ⟨neg_lt_zero.mpr hη, hη⟩
  let I : Set ℝ := Set.Ioo (-ε) ε
  let c : ℝ → R2 := γ ∘ τ
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε, hε⟩
  have hc0 : c 0 = x₀ := by simp [c, hτ0, hγ0]
  have hτ_diff : ∀ s ∈ I, DifferentiableAt ℝ τ s := fun s hs =>
    (hτ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hτ'_cont : ContinuousOn (deriv τ) I := fun s hs =>
    (contDiffAt_deriv_one_of_two (hτ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs))).continuousAt.continuousWithinAt
  have hc_hasDeriv : ∀ s ∈ I, HasDerivAt c (deriv τ s • X (c s)) s := fun s hs =>
    (hγ_d (τ s) (hτ_mem s hs)).scomp s (hτ_diff s hs).hasDerivAt
  have hc_comp_deriv : ∀ s ∈ I, ∀ j : Fin 2,
      deriv (fun u => c u j) s = deriv τ s * X (c s) j := by
    intro s hs j
    have hpi := (hasDerivAt_pi.mp (hc_hasDeriv s hs)) j
    simpa [Pi.smul_apply, smul_eq_mul] using hpi.deriv
  have hc_comp_hasDeriv2 : ∀ s ∈ I, ∀ j : Fin 2,
      HasDerivAt (fun u => deriv (fun v => c v j) u) (iteratedDeriv 2 (fun u => c u j) s) s := by
    intro s hs j
    have hcd2 : ContDiffAt ℝ 2 (fun u => c u j) s :=
      ((contDiff_apply ℝ ℝ j).contDiffAt.comp s (hc_geod.1.contDiffAt (isOpen_Ioo.mem_nhds hs)))
    have hd_cd1 : ContDiffAt ℝ 1 (deriv (fun u => c u j)) s := contDiffAt_deriv_one_of_two hcd2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd_cd1.differentiableAt (by norm_num)).hasDerivAt
  let p : Fin 2 → ℝ → ℝ := fun m s => ∑ j : Fin 2, g (c s) m j * deriv (fun u => c u j) s
  have hp_hasDeriv : ∀ s ∈ I, ∀ m : Fin 2,
      HasDerivAt (p m)
        ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv m (fun y => g y i j) (c s) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s) s := by
    intro s hs m
    have hcs_Ω : c s ∈ Ω := hc_geod.2.1 s hs
    have hterm : ∀ j : Fin 2,
        HasDerivAt (fun u => g (c u) m j * deriv (fun v => c v j) u)
          ((∑ i : Fin 2, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s) *
              deriv (fun u => c u j) s +
            g (c s) m j * iteratedDeriv 2 (fun u => c u j) s) s := by
      intro j
      have h1 : HasDerivAt (fun u => g (c u) m j)
          (∑ i : Fin 2, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s) s := by
        have hr := hasDerivAt_comp_R2 (g_diffAt g hg hcs_Ω m j) (hc_hasDeriv s hs)
        have heq : partialDeriv 0 (fun y => g y m j) (c s) * (deriv τ s • X (c s)) 0 +
            partialDeriv 1 (fun y => g y m j) (c s) * (deriv τ s • X (c s)) 1 =
            ∑ i : Fin 2, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s := by
          simp only [Fin.sum_univ_two, hc_comp_deriv s hs, Pi.smul_apply, smul_eq_mul]
        rwa [heq] at hr
      exact h1.mul (hc_comp_hasDeriv2 s hs j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have hgeod_eq := hc_geod.2.2 s hs m
    have hval : (∑ j : Fin 2,
        ((∑ i : Fin 2, partialDeriv i (fun y => g y m j) (c s) * deriv (fun u => c u i) s) *
            deriv (fun u => c u j) s +
          g (c s) m j * iteratedDeriv 2 (fun u => c u j) s)) =
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv m (fun y => g y i j) (c s) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s := by
      unfold christoffelLower at hgeod_eq
      simp only [Fin.sum_univ_two] at hgeod_eq ⊢
      linarith
    rwa [hval] at hsum
  let E : ℝ → ℝ := fun s => ∑ m : Fin 2, p m s * deriv (fun u => c u m) s
  have hE_hasDeriv : ∀ s ∈ I, HasDerivAt E 0 s := by
    intro s hs
    have hcs_Ω : c s ∈ Ω := hc_geod.2.1 s hs
    have hsymm := hg.2.1 (c s) hcs_Ω
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (hp_hasDeriv s hs m).mul (hc_comp_hasDeriv2 s hs m)
    have hgeod0 := hc_geod.2.2 s hs 0
    have hgeod1 := hc_geod.2.2 s hs 1
    have hgsymm_d : ∀ m i j : Fin 2,
        partialDeriv m (fun y => g y i j) (c s) = partialDeriv m (fun y => g y j i) (c s) := by
      intro m i j
      have hev : (fun y => g y i j) =ᶠ[𝓝 (c s)] fun y => g y j i :=
        Filter.mem_of_superset (isOpen_Ω.mem_nhds hcs_Ω) fun y hy => hg.2.1 y hy i j
      exact partialDeriv_congr_nhds m hev
    have hval : (∑ m : Fin 2,
        (((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
            partialDeriv m (fun y => g y i j) (c s) *
              deriv (fun u => c u i) s * deriv (fun u => c u j) s) *
            deriv (fun u => c u m) s +
          p m s * iteratedDeriv 2 (fun u => c u m) s)) = 0 := by
      unfold christoffelLower at hgeod0 hgeod1
      dsimp only [p, c] at hgeod0 hgeod1 ⊢
      simp only [Fin.sum_univ_two] at hgeod0 hgeod1 ⊢
      have h01 : g ((γ ∘ τ) s) 0 1 = g ((γ ∘ τ) s) 1 0 := hsymm 0 1
      have hd01 : ∀ m, partialDeriv m (fun y => g y 0 1) ((γ ∘ τ) s) =
          partialDeriv m (fun y => g y 1 0) ((γ ∘ τ) s) := fun m => hgsymm_d m 0 1
      simp only [h01, hd01 0, hd01 1] at hgeod0 hgeod1 ⊢
      linear_combination
        deriv (fun u => (γ ∘ τ) u 0) s * hgeod0 +
        deriv (fun u => (γ ∘ τ) u 1) s * hgeod1
    rwa [hval] at hsum
  have hE_eq : ∀ s ∈ I, E s = (deriv τ s) ^ 2 * (lam g (c s)) ^ 2 := by
    intro s hs
    have hcs_Ω : c s ∈ Ω := hc_geod.2.1 s hs
    dsimp only [E, p, lam]
    rw [Real.sq_sqrt (quadForm_pos g hg hcs_Ω).le]
    dsimp only [quadForm]
    simp_rw [hc_comp_deriv s hs]
    simp only [Fin.sum_univ_two]; ring
  have hE_const : ∀ s ∈ I, E s = E 0 := fun s hs =>
    is_const_of_hasDerivAt_zero_Ioo hE_hasDeriv h0I hs
  have hE0_pos : 0 < E 0 := by
    rw [hE_eq 0 h0I, hc0]
    exact mul_pos (sq_pos_of_ne_zero (hτ'_ne 0 h0I)) (pow_pos (lam_pos g hg hx₀) 2)
  let α : ℝ := Real.sqrt (E 0)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hE0_pos
  let σ : ℝ := if 0 < deriv τ 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos : ∀ s ∈ I, 0 < σ * deriv τ s := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ I := by
      intro u hu; rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le h0I.1 h1, lt_of_le_of_lt h2 hs.2⟩
      · exact ⟨lt_of_lt_of_le hs.1 h1, lt_of_le_of_lt h2 h0I.2⟩
    have hcont : ContinuousOn (deriv τ) (Set.uIcc 0 s) := hτ'_cont.mono hsub
    dsimp only [σ]
    split_ifs with h0pos
    · rw [one_mul]
      by_contra hle
      have hneg : deriv τ s < 0 := lt_of_le_of_ne (not_lt.mp hle) (hτ'_ne s hs)
      have h0mem : (0 : ℝ) ∈ Set.uIcc (deriv τ 0) (deriv τ s) := by
        rw [Set.mem_uIcc]; exact Or.inr ⟨hneg.le, h0pos.le⟩
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hcont h0mem
      exact hτ'_ne u (hsub hu) hu0
    · rw [neg_one_mul, neg_pos]
      have h0neg : deriv τ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0pos) (hτ'_ne 0 h0I)
      by_contra hge
      have hpos : 0 < deriv τ s := lt_of_le_of_ne (not_lt.mp hge) (hτ'_ne s hs).symm
      have h0mem : (0 : ℝ) ∈ Set.uIcc (deriv τ 0) (deriv τ s) := by
        rw [Set.mem_uIcc]; exact Or.inl ⟨h0neg.le, hpos.le⟩
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hcont h0mem
      exact hτ'_ne u (hsub hu) hu0
  have hτ'_eq : ∀ s ∈ I, deriv τ s = (σ * α) * (lam g (c s))⁻¹ := by
    intro s hs
    have hcs_Ω : c s ∈ Ω := hc_geod.2.1 s hs
    have hlam_pos := lam_pos g hg hcs_Ω
    have hsq : (σ * deriv τ s * lam g (c s)) ^ 2 = α ^ 2 := by
      rw [Real.sq_sqrt hE0_pos.le, ← hE_const s hs, hE_eq s hs]
      calc (σ * deriv τ s * lam g (c s)) ^ 2 = σ ^ 2 * (deriv τ s ^ 2 * lam g (c s) ^ 2) := by ring
        _ = 1 * (deriv τ s ^ 2 * lam g (c s) ^ 2) := by rw [hσ_sq]
        _ = deriv τ s ^ 2 * lam g (c s) ^ 2 := one_mul _
    have hpos_lhs : 0 < σ * deriv τ s * lam g (c s) := mul_pos (hσ_pos s hs) hlam_pos
    have heq : σ * deriv τ s * lam g (c s) = α := by nlinarith
    have hmul : deriv τ s = σ * (σ * deriv τ s) := by
      calc deriv τ s = 1 * deriv τ s := (one_mul _).symm
        _ = σ ^ 2 * deriv τ s := by rw [hσ_sq]
        _ = σ * (σ * deriv τ s) := by ring
    rw [hmul]
    have hdiv : σ * deriv τ s = α * (lam g (c s))⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hlam_pos.ne').mpr heq
    rw [hdiv]; ring
  have hp_eq_omega : p k =ᶠ[𝓝 0] fun s => (σ * α) * omega g (c s) k := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds h0I) fun s hs => ?_
    show p k s = (σ * α) * omega g (c s) k
    dsimp only [p, omega, Uvec]
    simp_rw [hc_comp_deriv s hs, hτ'_eq s hs]
    simp only [Fin.sum_univ_two]; ring
  have h1 := hp_hasDeriv 0 h0I k
  have h2 : HasDerivAt (fun s => (σ * α) * omega g (c s) k)
      ((σ * α) * ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ *
        ((σ * α) * Uvec g x₀ j)) 0 := by
    have hcd0 : HasDerivAt c ((σ * α) • Uvec g x₀) 0 := by
      have hraw := hc_hasDeriv 0 h0I
      rw [hc0, hτ'_eq 0 h0I, hc0] at hraw
      convert hraw using 1
      ext j; simp [Uvec, Pi.smul_apply, smul_eq_mul]; ring
    have hω_d : DifferentiableAt ℝ (fun y => omega g y k) (c 0) := by
      rw [hc0]; exact omega_diffAt g hg hx₀ k
    have hcomp := hasDerivAt_comp_R2 hω_d hcd0
    rw [hc0] at hcomp
    have heq : partialDeriv 0 (fun y => omega g y k) x₀ * ((σ * α) • Uvec g x₀) 0 +
        partialDeriv 1 (fun y => omega g y k) x₀ * ((σ * α) • Uvec g x₀) 1 =
        ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ * ((σ * α) * Uvec g x₀ j) := by
      simp [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rw [heq] at hcomp
    exact hcomp.const_mul (σ * α)
  have h1' := h2.congr_of_eventuallyEq hp_eq_omega
  have hder_eq := h1.unique h1'
  rw [hc0] at hder_eq
  have hσα_sq : (σ * α) ^ 2 = α ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
  have hLHS_eq : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv k (fun y => g y i j) x₀ *
        deriv (fun u => c u i) 0 * deriv (fun u => c u j) 0 =
      α ^ 2 * ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv k (fun y => g y i j) x₀ * Uvec g x₀ i * Uvec g x₀ j) := by
    simp_rw [hc_comp_deriv 0 h0I, hτ'_eq 0 h0I, hc0]
    unfold Uvec; simp only [Fin.sum_univ_two]; rw [← hσα_sq]; ring
  have hRHS_eq : (σ * α) * ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ *
        ((σ * α) * Uvec g x₀ j) =
      α ^ 2 * ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j := by
    simp only [Fin.sum_univ_two]; rw [← hσα_sq]; ring
  rw [hLHS_eq, hRHS_eq] at hder_eq
  have hcancel : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv k (fun y => g y i j) x₀ * Uvec g x₀ i * Uvec g x₀ j =
      ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j :=
    mul_left_cancel₀ (pow_pos hα_pos 2).ne' hder_eq
  have hU_eq : ∑ j : Fin 2, partialDeriv j (fun y => omega g y k) x₀ * Uvec g x₀ j =
      ∑ j : Fin 2, partialDeriv k (fun y => omega g y j) x₀ * Uvec g x₀ j := by
    rw [← hcancel, partialDeriv_omega_dot_Uvec g hg hx₀ k]
  have hlam_ne : lam g x₀ ≠ 0 := (lam_pos g hg hx₀).ne'
  have hconv : ∀ (f : Fin 2 → ℝ),
      ∑ j : Fin 2, f j * X x₀ j = lam g x₀ * ∑ j : Fin 2, f j * Uvec g x₀ j := fun f => by
    unfold Uvec; simp only [Fin.sum_univ_two]; field_simp [hlam_ne]
  rw [hconv, hconv, hU_eq]

/-- In dimension 2, `ι_X dω = 0` with `X ≠ 0` forces `dω = 0`, i.e., `∂_0 ω_1 = ∂_1 ω_0` on `Ω`. -/
private lemma curl_omega_eq_zero (hg : IsSmoothRiemannianMetricOn Ω g)
    (hgeod : ∀ (γ : ℝ → R2) (a b : ℝ),
      a < b →
      (∀ t ∈ Set.Ioo a b, γ t ∈ Ω) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt γ (X (γ t)) t) →
      ∀ t₀ ∈ Set.Ioo a b, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧ ContDiffOn ℝ 2 τ (Set.Ioo (-ε) ε) ∧ τ 0 = t₀ ∧
        (∀ s ∈ Set.Ioo (-ε) ε, τ s ∈ Set.Ioo a b) ∧
        (∀ s ∈ Set.Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn Ω g (γ ∘ τ) (Set.Ioo (-ε) ε))
    {x₀ : R2} (hx₀ : x₀ ∈ Ω) :
    partialDeriv 0 (fun y => omega g y 1) x₀ = partialDeriv 1 (fun y => omega g y 0) x₀ := by
  have h0 := interior_prod_domega_eq_zero g hg hgeod hx₀ 0
  have h1 := interior_prod_domega_eq_zero g hg hgeod hx₀ 1
  simp only [Fin.sum_univ_two] at h0 h1
  have hmul0 : (partialDeriv 0 (fun y => omega g y 1) x₀ -
      partialDeriv 1 (fun y => omega g y 0) x₀) * X x₀ 1 = 0 := by linarith
  have hmul1 : (partialDeriv 0 (fun y => omega g y 1) x₀ -
      partialDeriv 1 (fun y => omega g y 0) x₀) * X x₀ 0 = 0 := by linarith
  have hXne : X x₀ 0 ≠ 0 ∨ X x₀ 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx₀
    ext j; fin_cases j <;> simp [hall.1, hall.2]
  rcases hXne with hne0 | hne1
  · linarith [(mul_eq_zero.mp hmul1).resolve_right hne0]
  · linarith [(mul_eq_zero.mp hmul0).resolve_right hne1]

end MetricData

/-- `X` is not geodesible on `Ω = ℝ² \ {p₀}` via homotopy invariance of `∮ ω`. -/
private lemma not_isGeodesibleOn_X : ¬ IsGeodesibleOn Ω X := by
  rintro ⟨g, hg, hgeod⟩
  have hcurl : ∀ x ∈ Ω,
      partialDeriv 0 (fun y => omega g y 1) x = partialDeriv 1 (fun y => omega g y 0) x :=
    fun _ hx => curl_omega_eq_zero g hg hgeod hx
  obtain ⟨ε, C₁, C₁', lam₁, hε_pos, hC₁_per, hC₁_d, hC₁'_c, hlam₁_pos, hC₁'_eq,
    hC₁_0, hC₁_top, hC₁_bot⟩ := exists_inner_orbit
  have hC₁_c : Continuous C₁ := continuous_iff_continuousAt.mpr fun θ => (hC₁_d θ).continuousAt
  have hC₂_c : Continuous C₂ := continuous_iff_continuousAt.mpr fun θ => (C₂_hasDerivAt θ).continuousAt
  let H : ℝ → ℝ → R2 := fun s θ => (1 - s) • C₁ θ + s • C₂ θ
  let H_θ : ℝ → ℝ → R2 := fun s θ => (1 - s) • C₁' θ + s • C₂' θ
  let H_s : ℝ → R2 := fun θ => C₂ θ - C₁ θ
  have hH_Ω : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, H s θ ∈ Ω := by
    intro s hs θ
    rw [mem_Ω_iff]
    intro heq
    have h0 : (1 - s) * (ε * Real.cos θ) + s * (20 * Real.cos θ) = 0 := by
      have h := congrFun heq 0
      change (1 - s) * C₁ θ 0 + s * (20 * Real.cos θ) = p₀ 0 at h
      rwa [hC₁_0, p₀_0] at h
    have h1 : (1 - s) * C₁ θ 1 + s * (20 * Real.sin θ) = y₀ := by
      have h := congrFun heq 1
      change (1 - s) * C₁ θ 1 + s * (20 * Real.sin θ) = y₀ at h
      exact h
    have hpos : 0 < (1 - s) * ε + s * 20 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hsp
      · linarith [hε_pos]
      · nlinarith [hs.2, hε_pos]
    have hcos : Real.cos θ = 0 := by
      have hfac : ((1 - s) * ε + s * 20) * Real.cos θ = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'
    have hsin_sq : Real.sin θ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos] at this; linarith
    have hsin_pm : Real.sin θ = 1 ∨ Real.sin θ = -1 := by
      have hfac : (Real.sin θ - 1) * (Real.sin θ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases abs_lt.mp abs_y₀_lt_four with ⟨hy_lo, hy_hi⟩
    rcases hsin_pm with hsin | hsin
    · have htop := hC₁_top θ hsin
      rw [hsin, mul_one] at h1
      have hpos1 : 0 < (1 - s) * (C₁ θ 1 - y₀) + s * (20 - y₀) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hsp
        · linarith
        · nlinarith [hs.2, htop, hy_hi]
      linarith
    · have hbot := hC₁_bot θ hsin
      rw [hsin] at h1
      have hpos1 : 0 < (1 - s) * (y₀ - C₁ θ 1) + s * (y₀ + 20) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hsp
        · linarith
        · nlinarith [hs.2, hbot, hy_lo]
      linarith
  let F : ℝ → ℝ → ℝ := fun s θ =>
    omega g (H s θ) 0 * H_θ s θ 0 + omega g (H s θ) 1 * H_θ s θ 1
  let J : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ
  have hH_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul (hC₁_c.comp continuous_snd)).add
      (continuous_fst.smul (hC₂_c.comp continuous_snd))
  have hH_θ_cont : Continuous (fun p : ℝ × ℝ => H_θ p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul (hC₁'_c.comp continuous_snd)).add
      (continuous_fst.smul (C₂'_continuous.comp continuous_snd))
  have hJ_cont : ContinuousOn J (Set.Icc 0 1) := by
    let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ s : ℝ, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hF_cl_c : Continuous (fun p : ℝ × ℝ => F (cl p.1) p.2) := by
      have hmap : Continuous (fun p : ℝ × ℝ => H (cl p.1) p.2) :=
        hH_cont.comp ((hcl_c.comp continuous_fst).prodMk continuous_snd)
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap
        fun p => hH_Ω (cl p.1) (hcl_mem p.1) p.2
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap
        fun p => hH_Ω (cl p.1) (hcl_mem p.1) p.2
      have hθmap : Continuous (fun p : ℝ × ℝ => H_θ (cl p.1) p.2) :=
        hH_θ_cont.comp ((hcl_c.comp continuous_fst).prodMk continuous_snd)
      exact (hω0.mul ((continuous_apply 0).comp hθmap)).add
        (hω1.mul ((continuous_apply 1).comp hθmap))
    have hJc : Continuous (fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), F (cl s) θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cl_c 0 (2 * Real.pi)
    refine hJc.continuousOn.congr fun s hs => ?_
    have hcl_eq : cl s = s := by
      dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
    simp [J, hcl_eq]
  have hJ_deriv : ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt J 0 s₀ := by
    intro s₀ hs₀
    let r : ℝ := min s₀ (1 - s₀) / 2
    have hr_pos : 0 < r := half_pos (lt_min hs₀.1 (by linarith [hs₀.2]))
    let S : Set ℝ := Set.Icc (s₀ - r) (s₀ + r)
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => by
      dsimp only [S, r] at hs
      exact ⟨by linarith [hs.1, hs₀.1, min_le_left s₀ (1 - s₀)],
        by linarith [hs.2, hs₀.2, min_le_right s₀ (1 - s₀)]⟩
    have hS_nhds : S ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
    let F' : ℝ → ℝ → ℝ := fun s θ =>
      (partialDeriv 0 (fun y => omega g y 0) (H s θ) * H_s θ 0 +
        partialDeriv 1 (fun y => omega g y 0) (H s θ) * H_s θ 1) * H_θ s θ 0 +
      omega g (H s θ) 0 * (C₂' θ 0 - C₁' θ 0) +
      ((partialDeriv 0 (fun y => omega g y 1) (H s θ) * H_s θ 0 +
        partialDeriv 1 (fun y => omega g y 1) (H s θ) * H_s θ 1) * H_θ s θ 1 +
      omega g (H s θ) 1 * (C₂' θ 1 - C₁' θ 1))
    have hF_d : ∀ s ∈ S, ∀ θ : ℝ, HasDerivAt (fun u => F u θ) (F' s θ) s := by
      intro s hs θ
      have hmem := hH_Ω s (hS_sub hs) θ
      have hH_ds : HasDerivAt (fun u => H u θ) (H_s θ) s := by
        have h1 := ((hasDerivAt_id' s).const_sub 1).smul_const (C₁ θ)
        have h2 := (hasDerivAt_id' s).smul_const (C₂ θ)
        have h3 := h1.fun_add h2
        have hval : (-1 : ℝ) • C₁ θ + (1 : ℝ) • C₂ θ = H_s θ := by
          dsimp [H_s]; rw [neg_one_smul, one_smul, add_comm, ← sub_eq_add_neg]
        rwa [hval] at h3
      have hω0_ds := hasDerivAt_comp_R2 (c := fun u => H u θ) (omega_diffAt g hg hmem 0) hH_ds
      have hω1_ds := hasDerivAt_comp_R2 (c := fun u => H u θ) (omega_diffAt g hg hmem 1) hH_ds
      have hHθ0_ds : HasDerivAt (fun u => H_θ u θ 0) (C₂' θ 0 - C₁' θ 0) s := by
        have h := (((hasDerivAt_id' s).const_sub 1).mul_const (C₁' θ 0)).fun_add
          ((hasDerivAt_id' s).mul_const (C₂' θ 0))
        rw [show (-1 : ℝ) * C₁' θ 0 + 1 * C₂' θ 0 = C₂' θ 0 - C₁' θ 0 by ring] at h
        exact h
      have hHθ1_ds : HasDerivAt (fun u => H_θ u θ 1) (C₂' θ 1 - C₁' θ 1) s := by
        have h := (((hasDerivAt_id' s).const_sub 1).mul_const (C₁' θ 1)).fun_add
          ((hasDerivAt_id' s).mul_const (C₂' θ 1))
        rw [show (-1 : ℝ) * C₁' θ 1 + 1 * C₂' θ 1 = C₂' θ 1 - C₁' θ 1 by ring] at h
        exact h
      exact (hω0_ds.fun_mul hHθ0_ds).fun_add (hω1_ds.fun_mul hHθ1_ds)
    have hF_cont : ∀ s ∈ S, Continuous (F s) := fun s hs => by
      have hmap : Continuous (fun θ => H s θ) :=
        hH_cont.comp (continuous_const.prodMk continuous_id)
      have hθmap : Continuous (fun θ => H_θ s θ) :=
        hH_θ_cont.comp (continuous_const.prodMk continuous_id)
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap
        fun θ => hH_Ω s (hS_sub hs) θ
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap
        fun θ => hH_Ω s (hS_sub hs) θ
      exact (hω0.mul ((continuous_apply 0).comp hθmap)).add
        (hω1.mul ((continuous_apply 1).comp hθmap))
    have hF'_contOn : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hmem_rect : MapsTo (fun p : ℝ × ℝ => H p.1 p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)) Ω :=
        fun p hp => hH_Ω p.1 (hS_sub hp.1) p.2
      have h00 := (partialDeriv_omega_continuousOn g hg 0 0).comp hH_cont.continuousOn hmem_rect
      have h10 := (partialDeriv_omega_continuousOn g hg 1 0).comp hH_cont.continuousOn hmem_rect
      have h01 := (partialDeriv_omega_continuousOn g hg 0 1).comp hH_cont.continuousOn hmem_rect
      have h11 := (partialDeriv_omega_continuousOn g hg 1 1).comp hH_cont.continuousOn hmem_rect
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp hH_cont.continuousOn hmem_rect
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp hH_cont.continuousOn hmem_rect
      have hHs_c : Continuous (fun p : ℝ × ℝ => H_s p.2) :=
        (hC₂_c.sub hC₁_c).comp continuous_snd
      let R : Set (ℝ × ℝ) := S ×ˢ Set.Icc 0 (2 * Real.pi)
      have hHs0 : ContinuousOn (fun p : ℝ × ℝ => H_s p.2 0) R :=
        ((continuous_apply 0).comp hHs_c).continuousOn
      have hHs1 : ContinuousOn (fun p : ℝ × ℝ => H_s p.2 1) R :=
        ((continuous_apply 1).comp hHs_c).continuousOn
      have hHθ0 : ContinuousOn (fun p : ℝ × ℝ => H_θ p.1 p.2 0) R :=
        ((continuous_apply 0).comp hH_θ_cont).continuousOn
      have hHθ1 : ContinuousOn (fun p : ℝ × ℝ => H_θ p.1 p.2 1) R :=
        ((continuous_apply 1).comp hH_θ_cont).continuousOn
      have hd0 : ContinuousOn (fun p : ℝ × ℝ => (C₂' p.2 - C₁' p.2) 0) R :=
        ((continuous_apply 0).comp ((C₂'_continuous.sub hC₁'_c).comp continuous_snd)).continuousOn
      have hd1 : ContinuousOn (fun p : ℝ × ℝ => (C₂' p.2 - C₁' p.2) 1) R :=
        ((continuous_apply 1).comp ((C₂'_continuous.sub hC₁'_c).comp continuous_snd)).continuousOn
      exact ((((h00.mul hHs0).add (h10.mul hHs1)).mul hHθ0).add (hω0.mul hd0)).add
        ((((h01.mul hHs0).add (h11.mul hHs1)).mul hHθ1).add (hω1.mul hd1))
    have hF'_cont_s0 : Continuous (F' s₀) := by
      have hs0_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs₀
      have hmap : Continuous (fun θ => H s₀ θ) :=
        hH_cont.comp (continuous_const.prodMk continuous_id)
      have hθmap : Continuous (fun θ => H_θ s₀ θ) :=
        hH_θ_cont.comp (continuous_const.prodMk continuous_id)
      have h00 := (partialDeriv_omega_continuousOn g hg 0 0).comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have h10 := (partialDeriv_omega_continuousOn g hg 1 0).comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have h01 := (partialDeriv_omega_continuousOn g hg 0 1).comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have h11 := (partialDeriv_omega_continuousOn g hg 1 1).comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap fun θ => hH_Ω s₀ hs0_mem θ
      have hHs_c : Continuous H_s := hC₂_c.sub hC₁_c
      exact ((((h00.mul ((continuous_apply 0).comp hHs_c)).add
          (h10.mul ((continuous_apply 1).comp hHs_c))).mul ((continuous_apply 0).comp hθmap)).add
          (hω0.mul ((continuous_apply 0).comp (C₂'_continuous.sub hC₁'_c)))).add
        ((((h01.mul ((continuous_apply 0).comp hHs_c)).add
          (h11.mul ((continuous_apply 1).comp hHs_c))).mul ((continuous_apply 1).comp hθmap)).add
          (hω1.mul ((continuous_apply 1).comp (C₂'_continuous.sub hC₁'_c))))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_contOn
    have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := F) (F' := F') (bound := fun _ => M)
      hS_nhds
      (Filter.mem_of_superset hS_nhds fun s hs => (hF_cont s hs).aestronglyMeasurable)
      ((hF_cont s₀ ⟨by linarith, by linarith⟩).intervalIntegrable 0 (2 * Real.pi))
      hF'_cont_s0.aestronglyMeasurable
      (Eventually.of_forall fun θ hθ s hs => by
        rw [Set.uIoc_of_le (by positivity)] at hθ
        exact hM (s, θ) ⟨hs, Set.Ioc_subset_Icc_self hθ⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ s hs => hF_d s hs θ)
    let A : ℝ → ℝ := fun θ => omega g (H s₀ θ) 0 * H_s θ 0 + omega g (H s₀ θ) 1 * H_s θ 1
    have hA_d : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt A (F' s₀ θ) θ := by
      intro θ _
      have hmem := hH_Ω s₀ (Set.Ioo_subset_Icc_self hs₀) θ
      have hH_dθ : HasDerivAt (fun u => H s₀ u) (H_θ s₀ θ) θ := by
        have h1 := (hC₁_d θ).const_smul (1 - s₀)
        have h2 := (C₂_hasDerivAt θ).const_smul s₀
        exact h1.fun_add h2
      have hω0_dθ := hasDerivAt_comp_R2 (omega_diffAt g hg hmem 0) hH_dθ
      have hω1_dθ := hasDerivAt_comp_R2 (omega_diffAt g hg hmem 1) hH_dθ
      have hHs_dθ : HasDerivAt H_s (C₂' θ - C₁' θ) θ := (C₂_hasDerivAt θ).fun_sub (hC₁_d θ)
      have hHs0_dθ : HasDerivAt (fun x => H_s x 0) (C₂' θ 0 - C₁' θ 0) θ :=
        (hasDerivAt_pi.mp hHs_dθ) 0
      have hHs1_dθ : HasDerivAt (fun x => H_s x 1) (C₂' θ 1 - C₁' θ 1) θ :=
        (hasDerivAt_pi.mp hHs_dθ) 1
      have hsum := (hω0_dθ.fun_mul hHs0_dθ).fun_add (hω1_dθ.fun_mul hHs1_dθ)
      have hcurl_eq := hcurl (H s₀ θ) hmem
      have hval :
          (partialDeriv 0 (fun y => omega g y 0) (H s₀ θ) * H_θ s₀ θ 0 +
            partialDeriv 1 (fun y => omega g y 0) (H s₀ θ) * H_θ s₀ θ 1) * H_s θ 0 +
            omega g (H s₀ θ) 0 * (C₂' θ 0 - C₁' θ 0) +
          ((partialDeriv 0 (fun y => omega g y 1) (H s₀ θ) * H_θ s₀ θ 0 +
            partialDeriv 1 (fun y => omega g y 1) (H s₀ θ) * H_θ s₀ θ 1) * H_s θ 1 +
            omega g (H s₀ θ) 1 * (C₂' θ 1 - C₁' θ 1)) = F' s₀ θ := by
        dsimp only [F']
        rw [hcurl_eq]; ring
      rwa [hval] at hsum
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' s₀ θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA_d (hF'_cont_s0.intervalIntegrable 0 (2 * Real.pi))]
      have hH2pi : H s₀ (2 * Real.pi) = H s₀ 0 := by simp [H, hC₁_per, C₂_periodic]
      have hHs2pi : H_s (2 * Real.pi) = H_s 0 := by simp [H_s, hC₁_per, C₂_periodic]
      simp [A, hH2pi, hHs2pi]
    simpa [J, hint0] using hleib.2
  have hJ_eq : J 1 = J 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope J (fun _ => 0) (by norm_num : (0 : ℝ) < 1)
      hJ_cont hJ_deriv
    linarith
  have hJ0_pos : 0 < J 0 := by
    have hF0_eq : ∀ θ : ℝ, F 0 θ = lam₁ θ * lam g (C₁ θ) := fun θ => by
      have hH0 : H 0 θ = C₁ θ := by simp [H]
      have hHθ0 : H_θ 0 θ = C₁' θ := by simp [H_θ]
      have hmem : C₁ θ ∈ Ω := by rw [← hH0]; exact hH_Ω 0 ⟨le_refl _, by norm_num⟩ θ
      dsimp only [F]
      rw [hH0, hHθ0, hC₁'_eq θ]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hdot := omega_dot_X_eq_lam g hg hmem
      rw [← hdot]; ring
    have hF0_cont : Continuous (F 0) := by
      have hmap : Continuous (fun θ => H 0 θ) := hH_cont.comp (continuous_const.prodMk continuous_id)
      have hθmap : Continuous (fun θ => H_θ 0 θ) := hH_θ_cont.comp (continuous_const.prodMk continuous_id)
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap
        fun θ => hH_Ω 0 ⟨le_refl _, by norm_num⟩ θ
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap
        fun θ => hH_Ω 0 ⟨le_refl _, by norm_num⟩ θ
      exact (hω0.mul ((continuous_apply 0).comp hθmap)).add
        (hω1.mul ((continuous_apply 1).comp hθmap))
    exact intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      hF0_cont.continuousOn
      (fun θ _ => by
        rw [hF0_eq θ]
        have hmem : C₁ θ ∈ Ω := by
          have := hH_Ω 0 ⟨le_refl _, by norm_num⟩ θ; simpa [H] using this
        exact (mul_pos (hlam₁_pos θ) (lam_pos g hg hmem)).le)
      ⟨0, ⟨le_refl _, by positivity⟩, by
        rw [hF0_eq 0]
        have hmem : C₁ 0 ∈ Ω := by
          have := hH_Ω 0 ⟨le_refl _, by norm_num⟩ 0; simpa [H] using this
        exact mul_pos (hlam₁_pos 0) (lam_pos g hg hmem)⟩
  have hJ1_neg : J 1 < 0 := by
    have hF1_eq : ∀ θ : ℝ, F 1 θ = -lam g (C₂ θ) := fun θ => by
      have hH1 : H 1 θ = C₂ θ := by simp [H]
      have hHθ1 : H_θ 1 θ = C₂' θ := by simp [H_θ]
      have hmem : C₂ θ ∈ Ω := by rw [← hH1]; exact hH_Ω 1 ⟨by norm_num, le_refl _⟩ θ
      dsimp only [F]
      rw [hH1, hHθ1, C₂'_eq_neg_X θ]
      simp only [Pi.neg_apply]
      have hdot := omega_dot_X_eq_lam g hg hmem
      rw [← hdot]; ring
    have hF1_cont : Continuous (fun θ => -F 1 θ) := by
      have hmap : Continuous (fun θ => H 1 θ) := hH_cont.comp (continuous_const.prodMk continuous_id)
      have hθmap : Continuous (fun θ => H_θ 1 θ) := hH_θ_cont.comp (continuous_const.prodMk continuous_id)
      have hω0 := (omega_contDiffOn g hg 0).continuousOn.comp_continuous hmap
        fun θ => hH_Ω 1 ⟨by norm_num, le_refl _⟩ θ
      have hω1 := (omega_contDiffOn g hg 1).continuousOn.comp_continuous hmap
        fun θ => hH_Ω 1 ⟨by norm_num, le_refl _⟩ θ
      exact ((hω0.mul ((continuous_apply 0).comp hθmap)).add
        (hω1.mul ((continuous_apply 1).comp hθmap))).neg
    have hneg_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (-F 1 θ) :=
      intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
        hF1_cont.continuousOn
        (fun θ _ => by
          rw [hF1_eq θ, neg_neg]
          have hmem : C₂ θ ∈ Ω := by
            have := hH_Ω 1 ⟨by norm_num, le_refl _⟩ θ; simpa [H] using this
          exact (lam_pos g hg hmem).le)
        ⟨0, ⟨le_refl _, by positivity⟩, by
          rw [hF1_eq 0, neg_neg]
          have hmem : C₂ 0 ∈ Ω := by
            have := hH_Ω 1 ⟨by norm_num, le_refl _⟩ 0; simpa [H] using this
          exact lam_pos g hg hmem⟩
    rw [intervalIntegral.integral_neg] at hneg_pos
    linarith
  linarith

end OMA.P_mo_395207

theorem OMA.solution : type_of% @OMA.S_mo_395207.main :=
  ⟨OMA.P_mo_395207.X,
   OMA.P_mo_395207.X_contDiff,
   OMA.P_mo_395207.X_orthog,
   OMA.P_mo_395207.not_isGeodesibleOn_X⟩
