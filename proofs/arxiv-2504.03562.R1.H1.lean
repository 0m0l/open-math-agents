import OMAReductions.R_arxiv_2504_03562_R1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# L² existence for the ∂̄-Neumann problem on bounded pseudoconvex domains of DF index one

Proves `OMA.R_arxiv_2504_03562_R1.H1`: on a bounded connected open domain `Ω ⊆ ℂⁿ` with
Diederich-Fornaess index one, every square-integrable `(0,q)`-form `f` (`1 ≤ q ≤ n`) admits
a variational ∂̄-Neumann solution `u`.

The proof follows Hormander's weighted `L²` method:
1. Complex calculus on `E n`, integration by parts, Levi-form Hessian identity, and the
   Bochner-Hormander-Kohn-Morrey identity for compactly supported smooth forms.
2. Smooth plurisubharmonic exhaustion `Φ` constructed from `dfIndexOne Ω`, compactly supported
   smooth cutoffs `η_k`, and the three-weight Hormander system `(ψ_m, φ_m)`.
3. Radial smooth mollifiers, Friedrichs mollification via the zero-commutator adjoint identity,
   and cutoff truncation establishing the weighted Hormander basic estimate on `Dom(T*) ∩ Dom(S)`.
4. Weighted `L²` existence for ∂̄ via Hahn-Banach and Riesz representation, followed by a
   Banach-Alaoglu (`WeakDual.isCompact_closedBall`) limit as `m → ∞` yielding unweighted `L²`
   ∂̄-solutions with uniform norm bound `√2 * exp(R² / 2)`.
5. Distributional `∂̄² = 0`, orthogonal decomposition on `ker(∂̄)`, the fundamental graph a priori
   bound `‖u‖² ≤ C² (‖∂̄ u‖² + ‖∂̄* u‖²)`, completeness of the graph subspace in `PairL2 Ω`,
   and Riesz representation producing the ∂̄-Neumann solution `u`.
-/

namespace OMA.P_arxiv_2504_03562_R1_H1

namespace S12
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical

open OMA.S_arxiv_2504_03562

/- ## Section 1: Real/Complex calculus on `E n`, IBP, and Levi identities -/

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private noncomputable def eVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℂ)
private noncomputable def fVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (Complex.I : ℂ)

private noncomputable def delCoeff {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) : ℂ :=
  (fderiv ℝ φ z (eVec j) - Complex.I * fderiv ℝ φ z (fVec j)) / 2

private lemma dbarCoeff_eq {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) :
    dbarCoeff j φ z = (fderiv ℝ φ z (eVec j) + Complex.I * fderiv ℝ φ z (fVec j)) / 2 := rfl

private lemma fderiv_conj_apply {n : ℕ} {φ : E n → ℂ} {z : E n} (hφ : DifferentiableAt ℝ φ z) (v : E n) :
    fderiv ℝ (fun x => conj (φ x)) z v = conj (fderiv ℝ φ z v) := by
  have h : HasFDerivAt (fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ z)) z :=
    (Complex.conjCLE.hasFDerivAt).comp z hφ.hasFDerivAt
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) h.fderiv

private lemma conj_dbarCoeff {n : ℕ} {φ : E n → ℂ} {z : E n} (j : Fin n) (hφ : DifferentiableAt ℝ φ z) :
    conj (dbarCoeff j φ z) = delCoeff j (fun x => conj (φ x)) z := by
  simp only [dbarCoeff_eq, delCoeff, map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat,
    fderiv_conj_apply hφ]
  ring

private lemma conj_delCoeff {n : ℕ} {φ : E n → ℂ} {z : E n} (j : Fin n) (hφ : DifferentiableAt ℝ φ z) :
    conj (delCoeff j φ z) = dbarCoeff j (fun x => conj (φ x)) z := by
  simp only [dbarCoeff_eq, delCoeff, map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat,
    fderiv_conj_apply hφ]
  ring

private lemma dbarCoeff_add {n : ℕ} {g h : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dbarCoeff j (fun x => g x + h x) z = dbarCoeff j g z + dbarCoeff j h z := by
  simp only [dbarCoeff_eq, fderiv_fun_add hg hh, FunLike.coe_add, Pi.add_apply]
  ring

private lemma delCoeff_add {n : ℕ} {g h : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    delCoeff j (fun x => g x + h x) z = delCoeff j g z + delCoeff j h z := by
  simp only [delCoeff, fderiv_fun_add hg hh, FunLike.coe_add, Pi.add_apply]
  ring

private lemma fderiv_const_mul_apply {n : ℕ} (c : ℂ) {g : E n → ℂ} {z : E n}
    (hg : DifferentiableAt ℝ g z) (v : E n) :
    fderiv ℝ (fun x => c * g x) z v = c * fderiv ℝ g z v := by
  have h : HasFDerivAt (fun x => ((ContinuousLinearMap.mul ℝ ℂ c) (g x)))
      ((ContinuousLinearMap.mul ℝ ℂ c).comp (fderiv ℝ g z)) z :=
    (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.comp z hg.hasFDerivAt
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) h.fderiv

private lemma dbarCoeff_const_mul {n : ℕ} (c : ℂ) {g : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) :
    dbarCoeff j (fun x => c * g x) z = c * dbarCoeff j g z := by
  simp only [dbarCoeff_eq, fderiv_const_mul_apply c hg]
  ring

private lemma delCoeff_const_mul {n : ℕ} (c : ℂ) {g : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) :
    delCoeff j (fun x => c * g x) z = c * delCoeff j g z := by
  simp only [delCoeff, fderiv_const_mul_apply c hg]
  ring

private lemma fderiv_mul_apply {n : ℕ} {g h : E n → ℂ} {z : E n}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) (v : E n) :
    fderiv ℝ (fun x => g x * h x) z v = g z * fderiv ℝ h z v + h z * fderiv ℝ g z v := by
  have hm : HasFDerivAt (fun x => g x * h x) (g z • fderiv ℝ h z + h z • fderiv ℝ g z) z :=
    hg.hasFDerivAt.mul hh.hasFDerivAt
  have he := congrArg (fun L => L v) hm.fderiv
  simpa [smul_eq_mul] using he

private lemma dbarCoeff_mul {n : ℕ} {g h : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dbarCoeff j (fun x => g x * h x) z = dbarCoeff j g z * h z + g z * dbarCoeff j h z := by
  simp only [dbarCoeff_eq, fderiv_mul_apply hg hh]
  ring

private lemma delCoeff_mul {n : ℕ} {g h : E n → ℂ} {z : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    delCoeff j (fun x => g x * h x) z = delCoeff j g z * h z + g z * delCoeff j h z := by
  simp only [delCoeff, fderiv_mul_apply hg hh]
  ring

private lemma fderiv_ofReal_apply {n : ℕ} {φ : E n → ℝ} {z : E n} (hφ : DifferentiableAt ℝ φ z) (v : E n) :
    fderiv ℝ (fun x => (φ x : ℂ)) z v = ((fderiv ℝ φ z v : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun x => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (φ x))
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ φ z)) z :=
    (Complex.ofRealCLM.hasFDerivAt).comp z hφ.hasFDerivAt
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) h.fderiv

private lemma delCoeff_real_exp_neg {n : ℕ} {φ : E n → ℝ} {z : E n} (j : Fin n)
    (hφ : DifferentiableAt ℝ φ z) :
    delCoeff j (fun x : E n => (Real.exp (-φ x) : ℂ)) z =
      -delCoeff j (fun x : E n => (φ x : ℂ)) z * (Real.exp (-φ z) : ℂ) := by
  have h1 : HasFDerivAt (fun x : E n => -φ x) (-(fderiv ℝ φ z)) z := hφ.hasFDerivAt.neg
  have hexp : HasFDerivAt (fun x : E n => Real.exp (-φ x))
      ((Real.exp (-φ z)) • (-(fderiv ℝ φ z))) z := h1.exp
  have hv : ∀ v : E n, fderiv ℝ (fun x : E n => (Real.exp (-φ x) : ℂ)) z v =
      -((fderiv ℝ φ z v : ℝ) : ℂ) * (Real.exp (-φ z) : ℂ) := by
    intro v
    rw [fderiv_ofReal_apply hexp.differentiableAt v, hexp.fderiv]
    simp [mul_comm]
  simp only [delCoeff, hv, fderiv_ofReal_apply hφ]
  ring

-- Symmetry of mixed directional derivatives for C^2 functions
private lemma fderiv_fderiv_comm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E n → F} {z : E n} (hg : ContDiffAt ℝ 2 g z) (u v : E n) :
    fderiv ℝ (fun x => fderiv ℝ g x v) z u = fderiv ℝ (fun x => fderiv ℝ g x u) z v := by
  have hsym := hg.isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun x => fderiv ℝ g x v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
    have hev : HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ g x))
        ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hfd.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L u) hev.fderiv
  have h2 : fderiv ℝ (fun x => fderiv ℝ g x u) z v = fderiv ℝ (fderiv ℝ g) z v u := by
    have hev : HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ F u) (fderiv ℝ g x))
        ((ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp z hfd.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hev.fderiv
  rw [h1, h2]
  exact hsym.eq u v

private lemma dbarCoeff_comm {n : ℕ} {g : E n → ℂ} {z : E n} (hg : ContDiffAt ℝ 2 g z) (j k : Fin n) :
    dbarCoeff j (dbarCoeff k g) z = dbarCoeff k (dbarCoeff j g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdv : ∀ v : E n, DifferentiableAt ℝ (fun x => fderiv ℝ g x v) z := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hd
  have expand : ∀ a b : Fin n,
      dbarCoeff a (dbarCoeff b g) z =
        (fderiv ℝ (fun x => fderiv ℝ g x (eVec b)) z (eVec a) +
          Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec b)) z (eVec a) +
          Complex.I * (fderiv ℝ (fun x => fderiv ℝ g x (eVec b)) z (fVec a) +
            Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec b)) z (fVec a))) / 4 := by
    intro a b
    have hadd : DifferentiableAt ℝ (fun x => fderiv ℝ g x (eVec b) + Complex.I * fderiv ℝ g x (fVec b)) z :=
      (hdv (eVec b)).add ((hdv (fVec b)).const_mul Complex.I)
    have hdb : dbarCoeff b g = fun x => (2 : ℂ)⁻¹ * (fderiv ℝ g x (eVec b) + Complex.I * fderiv ℝ g x (fVec b)) := by
      funext x; simp [dbarCoeff_eq, div_eq_inv_mul]
    rw [hdb, dbarCoeff_const_mul _ a hadd, dbarCoeff_add a (hdv (eVec b)) ((hdv (fVec b)).const_mul Complex.I),
      dbarCoeff_const_mul _ a (hdv (fVec b))]
    simp only [dbarCoeff_eq]
    ring
  rw [expand j k, expand k j,
    fderiv_fderiv_comm hg (eVec j) (eVec k),
    fderiv_fderiv_comm hg (eVec j) (fVec k),
    fderiv_fderiv_comm hg (fVec j) (eVec k),
    fderiv_fderiv_comm hg (fVec j) (fVec k)]
  ring

private lemma delCoeff_dbarCoeff_comm {n : ℕ} {g : E n → ℂ} {z : E n} (hg : ContDiffAt ℝ 2 g z) (j k : Fin n) :
    delCoeff j (dbarCoeff k g) z = dbarCoeff k (delCoeff j g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdv : ∀ v : E n, DifferentiableAt ℝ (fun x => fderiv ℝ g x v) z := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hd
  have h1 : delCoeff j (dbarCoeff k g) z =
      (fderiv ℝ (fun x => fderiv ℝ g x (eVec k)) z (eVec j) +
        Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec k)) z (eVec j) -
        Complex.I * (fderiv ℝ (fun x => fderiv ℝ g x (eVec k)) z (fVec j) +
          Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec k)) z (fVec j))) / 4 := by
    have hdb : dbarCoeff k g = fun x => (2 : ℂ)⁻¹ * (fderiv ℝ g x (eVec k) + Complex.I * fderiv ℝ g x (fVec k)) := by
      funext x; simp [dbarCoeff_eq, div_eq_inv_mul]
    have hadd : DifferentiableAt ℝ (fun x => fderiv ℝ g x (eVec k) + Complex.I * fderiv ℝ g x (fVec k)) z :=
      (hdv (eVec k)).add ((hdv (fVec k)).const_mul Complex.I)
    rw [hdb, delCoeff_const_mul _ j hadd, delCoeff_add j (hdv (eVec k)) ((hdv (fVec k)).const_mul Complex.I),
      delCoeff_const_mul _ j (hdv (fVec k))]
    simp only [delCoeff]
    ring
  have h2 : dbarCoeff k (delCoeff j g) z =
      (fderiv ℝ (fun x => fderiv ℝ g x (eVec j)) z (eVec k) -
        Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec j)) z (eVec k) +
        Complex.I * (fderiv ℝ (fun x => fderiv ℝ g x (eVec j)) z (fVec k) -
          Complex.I * fderiv ℝ (fun x => fderiv ℝ g x (fVec j)) z (fVec k))) / 4 := by
    have hsub : DifferentiableAt ℝ (fun x => fderiv ℝ g x (eVec j) + (-Complex.I) * fderiv ℝ g x (fVec j)) z :=
      (hdv (eVec j)).add ((hdv (fVec j)).const_mul (-Complex.I))
    have hdl2 : delCoeff j g = fun x => (2 : ℂ)⁻¹ * (fderiv ℝ g x (eVec j) + (-Complex.I) * fderiv ℝ g x (fVec j)) := by
      funext x; simp [delCoeff, div_eq_inv_mul]; ring
    rw [hdl2, dbarCoeff_const_mul _ k hsub, dbarCoeff_add k (hdv (eVec j)) ((hdv (fVec j)).const_mul (-Complex.I)),
      dbarCoeff_const_mul _ k (hdv (fVec j))]
    simp only [dbarCoeff_eq]
    ring
  rw [h1, h2,
    fderiv_fderiv_comm hg (eVec j) (eVec k),
    fderiv_fderiv_comm hg (eVec j) (fVec k),
    fderiv_fderiv_comm hg (fVec j) (eVec k),
    fderiv_fderiv_comm hg (fVec j) (fVec k)]
  ring

-- Directional IBP on E n via Haar translation invariance + Dominated Convergence!
private lemma integral_fderiv_apply_eq_zero {n : ℕ} {g : E n → ℂ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (v : E n) :
    ∫ z : E n, fderiv ℝ g z v = 0 := by
  have hcont_fd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hsupp_fd : HasCompactSupport (fderiv ℝ g) := hsupp.fderiv ℝ
  obtain ⟨M, hM⟩ := hcont_fd.bounded_above_of_compact_support hsupp_fd
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : E n)
  let B : Set (E n) := Metric.closedBall 0 (R + ‖v‖ + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  let seq : ℕ → E n → ℂ := fun m z => ((m + 1 : ℝ)) • (g (z + ((m + 1 : ℝ)⁻¹) • v) - g z)
  have hseq_int : ∀ m : ℕ, ∫ z : E n, seq m z = 0 := by
    intro m
    have hint_g : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsupp
    have hint_tr : Integrable (fun z => g (z + ((m + 1 : ℝ)⁻¹) • v)) :=
      hint_g.comp_add_right _
    simp only [seq, integral_smul, integral_sub hint_tr hint_g, integral_add_right_eq_self,
      sub_self, smul_zero]
  have htend : ∀ z : E n, Tendsto (fun m : ℕ => seq m z) atTop (𝓝 (fderiv ℝ g z v)) := by
    intro z
    have hderiv : HasDerivAt (fun t : ℝ => g (z + t • v)) (fderiv ℝ g z v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
      have h2 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
        simpa using (hg.differentiable one_ne_zero z).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hlim := hderiv.tendsto_slope_zero_right
    have hinv : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun m => inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)⟩
    have hcomp := hlim.comp hinv
    refine hcomp.congr fun m => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, inv_inv, seq]
  have hbound : ∀ m : ℕ, ∀ z : E n, ‖seq m z‖ ≤ B.indicator (fun _ => M * ‖v‖) z := by
    intro m z
    let t : ℝ := (m + 1 : ℝ)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hM x) convex_univ (mem_univ z) (mem_univ (z + t • v))
      have hdiff : z + t • v - z = t • v := by abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le] at hmv
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      calc ‖seq m z‖ = ((m : ℝ) + 1) * ‖g (z + t • v) - g z‖ := by
              rw [show seq m z = ((m : ℝ) + 1) • (g (z + t • v) - g z) from rfl,
                norm_smul, Real.norm_of_nonneg hm_pos]
        _ ≤ ((m : ℝ) + 1) * (M * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hmv hm_pos
        _ = M * ‖v‖ := by dsimp [t]; field_simp
    · rw [Set.indicator_of_notMem hz]
      have hz_gt : R + ‖v‖ + 1 < ‖z‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
      have hgz : g z = 0 := by
        by_contra hne
        have hmem : z ∈ Metric.closedBall (0 : E n) R := hR (subset_tsupport g hne)
        simp only [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith [norm_nonneg v]
      have hgt : g (z + t • v) = 0 := by
        by_contra hne
        have hmem : z + t • v ∈ Metric.closedBall (0 : E n) R := hR (subset_tsupport g hne)
        simp only [Metric.mem_closedBall, dist_zero_right] at hmem
        have htri : ‖z‖ - t * ‖v‖ ≤ ‖z + t • v‖ := by
          have h1 : ‖z‖ ≤ ‖z + t • v‖ + ‖-(t • v)‖ := by simpa using norm_add_le (z + t • v) (-(t • v))
          rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
          linarith
        have htv : t * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) ht_le
        linarith
      simp [seq, t, hgz, hgt]
  have hlim_int : Tendsto (fun m : ℕ => ∫ z : E n, seq m z) atTop (𝓝 (∫ z : E n, fderiv ℝ g z v)) := by
    refine tendsto_integral_of_dominated_convergence (B.indicator (fun _ => M * ‖v‖)) ?_ ?_ ?_ ?_
    · intro m
      have hcm : Continuous (seq m) := by
        dsimp [seq]
        exact Continuous.const_smul ((hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous) ((m : ℝ) + 1)
      exact hcm.aestronglyMeasurable
    · exact (integrableOn_const (C := M * ‖v‖) (hs := hB_fin.ne)).integrable_indicator hB_meas
    · intro m; exact Eventually.of_forall (hbound m)
    · exact Eventually.of_forall htend
  have h0 : Tendsto (fun m : ℕ => ∫ z : E n, seq m z) atTop (𝓝 (0 : ℂ)) := by
    simp [hseq_int]
  exact tendsto_nhds_unique hlim_int h0

private lemma hasCompactSupport_fderiv_apply {n : ℕ} {g : E n → ℂ}
    (hsupp : HasCompactSupport g) (v : E n) :
    HasCompactSupport (fun z => fderiv ℝ g z v) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun z hz => ?_
  by_contra hnot
  have hzero : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ g z = 0 := by rw [hzero.fderiv_eq]; simp
  exact hz (by simp [hfd])

private lemma integral_dbarCoeff_eq_zero {n : ℕ} {g : E n → ℂ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (j : Fin n) :
    ∫ z : E n, dbarCoeff j g z = 0 := by
  have hsupp_e : HasCompactSupport (fun z => fderiv ℝ g z (eVec j)) :=
    hasCompactSupport_fderiv_apply hsupp (eVec j)
  have hsupp_f : HasCompactSupport (fun z => fderiv ℝ g z (fVec j)) :=
    hasCompactSupport_fderiv_apply hsupp (fVec j)
  have hint_e : Integrable (fun z => fderiv ℝ g z (eVec j)) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_e
  have hint_f : Integrable (fun z => fderiv ℝ g z (fVec j)) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_f
  have hrew : (fun z => dbarCoeff j g z) = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z (eVec j) + Complex.I * fderiv ℝ g z (fVec j)) := by
    funext z; simp [dbarCoeff_eq, div_eq_inv_mul]
  rw [hrew, integral_const_mul, integral_add hint_e (hint_f.const_mul Complex.I),
    integral_const_mul, integral_fderiv_apply_eq_zero hg hsupp (eVec j),
    integral_fderiv_apply_eq_zero hg hsupp (fVec j)]
  simp

private lemma integral_delCoeff_eq_zero {n : ℕ} {g : E n → ℂ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (j : Fin n) :
    ∫ z : E n, delCoeff j g z = 0 := by
  have hsupp_e : HasCompactSupport (fun z => fderiv ℝ g z (eVec j)) :=
    hasCompactSupport_fderiv_apply hsupp (eVec j)
  have hsupp_f : HasCompactSupport (fun z => fderiv ℝ g z (fVec j)) :=
    hasCompactSupport_fderiv_apply hsupp (fVec j)
  have hint_e : Integrable (fun z => fderiv ℝ g z (eVec j)) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_e
  have hint_f : Integrable (fun z => fderiv ℝ g z (fVec j)) :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hsupp_f
  have hrew : (fun z => delCoeff j g z) = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z (eVec j) - Complex.I * fderiv ℝ g z (fVec j)) := by
    funext z; simp [delCoeff, div_eq_inv_mul]
  rw [hrew, integral_const_mul, integral_sub hint_e (hint_f.const_mul Complex.I),
    integral_const_mul, integral_fderiv_apply_eq_zero hg hsupp (eVec j),
    integral_fderiv_apply_eq_zero hg hsupp (fVec j)]
  simp

private lemma integral_dbarCoeff_mul_eq {n : ℕ} {g h : E n → ℂ} (j : Fin n)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport (fun z => g z * h z))
    (hsupp_g : HasCompactSupport (fun z => dbarCoeff j g z * h z))
    (hsupp_h : HasCompactSupport (fun z => g z * dbarCoeff j h z)) :
    ∫ z : E n, dbarCoeff j g z * h z = -∫ z : E n, g z * dbarCoeff j h z := by
  have hcont_db : ∀ {u : E n → ℂ}, ContDiff ℝ 1 u → Continuous (dbarCoeff j u) := fun hu => by
    have he := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := eVec j))
    have hf := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := fVec j))
    exact (he.add (continuous_const.mul hf)).div_const 2
  have h1 : Integrable (fun z => dbarCoeff j g z * h z) :=
    ((hcont_db hg).mul hh.continuous).integrable_of_hasCompactSupport hsupp_g
  have h2 : Integrable (fun z => g z * dbarCoeff j h z) :=
    (hg.continuous.mul (hcont_db hh)).integrable_of_hasCompactSupport hsupp_h
  have h0 : ∫ z : E n, dbarCoeff j (fun x => g x * h x) z = 0 :=
    integral_dbarCoeff_eq_zero (hg.mul hh) hsupp j
  have hprod : (fun z => dbarCoeff j (fun x => g x * h x) z) =
      fun z => dbarCoeff j g z * h z + g z * dbarCoeff j h z := by
    funext z; exact dbarCoeff_mul j (hg.differentiable one_ne_zero z) (hh.differentiable one_ne_zero z)
  rw [hprod, integral_add h1 h2] at h0
  exact eq_neg_of_add_eq_zero_left h0

-- Levi identity for C^2 real functions on open Ω
private lemma levi_eq_complex_hessian {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {z : E n} (hz : z ∈ Ω) (w : Fin n → ℂ) :
    ∑ j : Fin n, ∑ k : Fin n,
      dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * w j * conj (w k) =
      ((levi φ z (∑ j : Fin n, w j • eVec j) / 4 : ℝ) : ℂ) := by
  have hφ_at : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  have hφc_at : ContDiffAt ℝ 2 (fun x => (φ x : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ_at
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdv : ∀ u : E n, DifferentiableAt ℝ (fun x => fderiv ℝ φ x u) z := fun u =>
    (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z hd
  have h2_eval : ∀ u v : E n,
      fderiv ℝ (fun x => fderiv ℝ φ x u) z v = fderiv ℝ (fderiv ℝ φ) z v u := by
    intro u v
    have hev : HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ ℝ u) (fderiv ℝ φ x))
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hev.fderiv
  have h2_c : ∀ u v : E n,
      fderiv ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x u) z v =
        ((fderiv ℝ (fderiv ℝ φ) z v u : ℝ) : ℂ) := by
    intro u v
    have heq : (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x u) =ᶠ[𝓝 z]
        (fun x => ((fderiv ℝ φ x u : ℝ) : ℂ)) := by
      filter_upwards [hΩ.mem_nhds hz] with x hx
      exact fderiv_ofReal_apply ((hφ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)) u
    rw [heq.fderiv_eq, fderiv_ofReal_apply (hdv u) v, h2_eval u v]
  let H : E n →L[ℝ] E n →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ) z
  have hHsym : ∀ u v : E n, H u v = H v u := fun u v => (hφ_at.isSymmSndFDerivAt (by simp)).eq u v
  have hdb_dl : ∀ j k : Fin n,
      dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z =
        (((H (eVec k) (eVec j) + H (fVec k) (fVec j) : ℝ) : ℂ) +
          Complex.I * ((H (fVec k) (eVec j) - H (eVec k) (fVec j) : ℝ) : ℂ)) / 4 := by
    intro j k
    have hdc : DifferentiableAt ℝ (fderiv ℝ (fun y => (φ y : ℂ))) z :=
      (hφc_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hdvc : ∀ u : E n, DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x u) z := fun u =>
      (ContinuousLinearMap.apply ℝ ℂ u).differentiableAt.comp z hdc
    have hdl2 : delCoeff j (fun y => (φ y : ℂ)) =
        fun x => (2 : ℂ)⁻¹ * (fderiv ℝ (fun y => (φ y : ℂ)) x (eVec j) +
          (-Complex.I) * fderiv ℝ (fun y => (φ y : ℂ)) x (fVec j)) := by
      funext x; simp [delCoeff, div_eq_inv_mul]; ring
    have hsub : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x (eVec j) +
        (-Complex.I) * fderiv ℝ (fun y => (φ y : ℂ)) x (fVec j)) z :=
      (hdvc (eVec j)).add ((hdvc (fVec j)).const_mul (-Complex.I))
    rw [hdl2, dbarCoeff_const_mul _ k hsub,
      dbarCoeff_add k (hdvc (eVec j)) ((hdvc (fVec j)).const_mul (-Complex.I)),
      dbarCoeff_const_mul _ k (hdvc (fVec j))]
    simp only [dbarCoeff_eq, h2_c]
    push_cast [H]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hI_e : ∀ j : Fin n, Complex.I • eVec j = fVec j := fun j => by
    ext i
    simp only [eVec, fVec, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have hI_f : ∀ j : Fin n, Complex.I • fVec j = -(eVec j) := fun j => by
    ext i
    simp only [eVec, fVec, PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  let v : E n := ∑ j : Fin n, w j • eVec j
  have hv_real : v = ∑ j : Fin n, ((w j).re • eVec j + (w j).im • fVec j) := by
    dsimp [v]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : w j = ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I := (Complex.re_add_im (w j)).symm
    conv_lhs => rw [hw]
    rw [add_smul, mul_smul, hI_e j]
    simp only [Complex.coe_smul]
  have hiv_real : Complex.I • v = ∑ j : Fin n, (-(w j).im • eVec j + (w j).re • fVec j) := by
    rw [hv_real, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_add, smul_comm Complex.I ((w j).re) (eVec j), smul_comm Complex.I ((w j).im) (fVec j),
      hI_e j, hI_f j, smul_neg, neg_smul, add_comm]
  have hlevi_H : levi φ z v = H v v + H (Complex.I • v) (Complex.I • v) := by
    simp only [levi, h2_eval, H]
  have hH_expand : ∀ a b : Fin n → ℝ,
      H (∑ j, (a j • eVec j + b j • fVec j)) (∑ k, (a k • eVec k + b k • fVec k)) =
        ∑ j, ∑ k, (a j * a k * H (eVec j) (eVec k) + a j * b k * H (eVec j) (fVec k) +
          b j * a k * H (fVec j) (eVec k) + b j * b k * H (fVec j) (fVec k)) := by
    intro a b
    simp only [map_sum, map_add, map_smul, sum_apply, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hHsym (eVec k) (eVec j), hHsym (fVec k) (eVec j), hHsym (eVec k) (fVec j), hHsym (fVec k) (fVec j)]
    ring
  rw [hlevi_H, hiv_real, hv_real, hH_expand, hH_expand]
  simp_rw [hdb_dl]
  have hpair : ∀ j k : Fin n,
      ((((H (eVec k) (eVec j) + H (fVec k) (fVec j) : ℝ) : ℂ) +
        Complex.I * ((H (fVec k) (eVec j) - H (eVec k) (fVec j) : ℝ) : ℂ)) / 4) * w j * conj (w k) +
      ((((H (eVec j) (eVec k) + H (fVec j) (fVec k) : ℝ) : ℂ) +
        Complex.I * ((H (fVec j) (eVec k) - H (eVec j) (fVec k) : ℝ) : ℂ)) / 4) * w k * conj (w j) =
      ((((w j).re * (w k).re + (w j).im * (w k).im) * (H (eVec j) (eVec k) + H (fVec j) (fVec k)) +
        ((w j).im * (w k).re - (w j).re * (w k).im) * (H (fVec j) (eVec k) - H (eVec j) (fVec k)) : ℝ) : ℂ) / 2 := by
    intro j k
    rw [hHsym (eVec k) (eVec j), hHsym (fVec k) (fVec j), hHsym (fVec k) (eVec j), hHsym (eVec k) (fVec j)]
    apply Complex.ext <;> simp <;> ring
  have htwice : 2 * (∑ j : Fin n, ∑ k : Fin n,
      ((((H (eVec k) (eVec j) + H (fVec k) (fVec j) : ℝ) : ℂ) +
        Complex.I * ((H (fVec k) (eVec j) - H (eVec k) (fVec j) : ℝ) : ℂ)) / 4) * w j * conj (w k)) =
      2 * ((((∑ j, ∑ k, ((w j).re * (w k).re * H (eVec j) (eVec k) + (w j).re * (w k).im * H (eVec j) (fVec k) +
          (w j).im * (w k).re * H (fVec j) (eVec k) + (w j).im * (w k).im * H (fVec j) (fVec k)) +
        ∑ j, ∑ k, ((-(w j).im) * (-(w k).im) * H (eVec j) (eVec k) + (-(w j).im) * (w k).re * H (eVec j) (fVec k) +
          (w j).re * (-(w k).im) * H (fVec j) (eVec k) + (w j).re * (w k).re * H (fVec j) (fVec k))) / 4 : ℝ) : ℂ)) := by
    have hL : 2 * (∑ j : Fin n, ∑ k : Fin n,
        ((((H (eVec k) (eVec j) + H (fVec k) (fVec j) : ℝ) : ℂ) +
          Complex.I * ((H (fVec k) (eVec j) - H (eVec k) (fVec j) : ℝ) : ℂ)) / 4) * w j * conj (w k)) =
        ∑ j : Fin n, ∑ k : Fin n,
          (((((H (eVec k) (eVec j) + H (fVec k) (fVec j) : ℝ) : ℂ) +
            Complex.I * ((H (fVec k) (eVec j) - H (eVec k) (fVec j) : ℝ) : ℂ)) / 4) * w j * conj (w k) +
          ((((H (eVec j) (eVec k) + H (fVec j) (fVec k) : ℝ) : ℂ) +
            Complex.I * ((H (fVec j) (eVec k) - H (eVec j) (fVec k) : ℝ) : ℂ)) / 4) * w k * conj (w j)) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_add_distrib]
    rw [hL]
    simp_rw [hpair]
    push_cast
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) htwice

-- Levi form of ‖z‖^2 is 4 * ‖v‖^2
private lemma levi_norm_sq {n : ℕ} (z v : E n) :
    levi (fun x : E n => ‖x‖ ^ 2) z v = 4 * ‖v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ (E n) := InnerProductSpace.rclikeToReal ℂ (E n)
  have h1 : ∀ w : E n, fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w = (2 : ℝ) • innerSL ℝ w := by
    intro w
    have hd : HasFDerivAt (fun x : E n => @inner ℝ (E n) _ x x) ((2 : ℝ) • innerSL ℝ w) w := by
      have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
      exact h.congr_fderiv (by ext u; simp [two_mul, real_inner_comm])
    have hsq : (fun x : E n => ‖x‖ ^ 2) = fun x : E n => @inner ℝ (E n) _ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [hsq, hd.fderiv]
  have h2 : ∀ u : E n, fderiv ℝ (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w u) z u = 2 * ‖u‖ ^ 2 := by
    intro u
    have hfun : (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w u) =
        fun w : E n => ((2 : ℝ) • innerSL ℝ u) w := by
      funext w; rw [h1 w]; simp [real_inner_comm]
    rw [hfun, ContinuousLinearMap.fderiv]
    simp
  rw [levi, h2 v, h2 (Complex.I • v), norm_smul, Complex.norm_I, one_mul]
  ring

-- Levi form chain rule for h ∘ ψ
private lemma levi_comp {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {ψ : E n → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {z : E n} (hz : z ∈ Ω) (v : E n) :
    levi (h ∘ ψ) z v = deriv h (ψ z) * levi ψ z v +
      deriv (deriv h) (ψ z) * ((fderiv ℝ ψ z v) ^ 2 + (fderiv ℝ ψ z (Complex.I • v)) ^ 2) := by
  have hdir : ∀ u : E n,
      fderiv ℝ (fun w => fderiv ℝ (h ∘ ψ) w u) z u =
        deriv h (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w u) z u +
          deriv (deriv h) (ψ z) * (fderiv ℝ ψ z u) ^ 2 := by
    intro u
    have heq : (fun w => fderiv ℝ (h ∘ ψ) w u) =ᶠ[𝓝 z]
        (fun w => deriv h (ψ w) * fderiv ℝ ψ w u) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hψw : DifferentiableAt ℝ ψ w := (hψ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
      have hhc : HasFDerivAt (h ∘ ψ) ((deriv h (ψ w)) • fderiv ℝ ψ w) w :=
        (hh.differentiable (by decide) (ψ w)).hasDerivAt.comp_hasFDerivAt w hψw.hasFDerivAt
      simpa [smul_eq_mul] using congrArg (fun L => L u) hhc.fderiv
    rw [heq.fderiv_eq]
    have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
    have hψd : DifferentiableAt ℝ ψ z := hψz.differentiableAt (by decide)
    have hdh : DifferentiableAt ℝ (deriv h) (ψ z) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by decide)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (ψ z)
        (hfd.differentiable one_ne_zero (ψ z))
    have h1 : HasFDerivAt (fun w => deriv h (ψ w)) ((deriv (deriv h) (ψ z)) • fderiv ℝ ψ z) z :=
      hdh.hasDerivAt.comp_hasFDerivAt z hψd.hasFDerivAt
    have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ ψ w u) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z
        ((hψz.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    have hm : HasFDerivAt (fun w => deriv h (ψ w) * fderiv ℝ ψ w u)
        (deriv h (ψ z) • fderiv ℝ (fun w => fderiv ℝ ψ w u) z +
          fderiv ℝ ψ z u • ((deriv (deriv h) (ψ z)) • fderiv ℝ ψ z)) z :=
      h1.mul h2.hasFDerivAt
    have hres := congrArg (fun L => L u) hm.fderiv
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hres
    rw [hres]
    ring
  rw [levi, hdir v, hdir (Complex.I • v), levi]
  ring

/- ## Section 2: Sign algebra, `dbar^2 = 0`, and Bochner-Kodaira-Hormander identity -/

private def sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ (J.filter (fun k => k < j)).card

private lemma sgn_sq {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : sgn j J * sgn j J = 1 := by
  simp only [sgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma conj_sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : conj (sgn j J) = sgn j J := by
  simp [sgn]

private lemma sgn_erase_flip {n : ℕ} {L : Finset (Fin n)} {j k : Fin n}
    (hj : j ∈ L) (hk : k ∈ L) (hne : j ≠ k) :
    sgn j L * sgn k (L.erase j) = -(sgn k L * sgn j (L.erase k)) := by
  have hcard_lt : ∀ a b : Fin n, a ∈ L → b ∈ L → a < b →
      ((L.erase b).filter (· < a)).card = (L.filter (· < a)).card ∧
      (L.filter (· < b)).card = ((L.erase a).filter (· < b)).card + 1 := by
    intro a b ha hb hab
    constructor
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hxa⟩ => ⟨hx, hxa⟩, fun ⟨hx, hxa⟩ => ⟨⟨ne_of_lt (lt_trans hxa hab), hx⟩, hxa⟩⟩
    · have h1 : L.filter (· < b) = insert a ((L.erase a).filter (· < b)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [ha, hab]
        · simp [hxa]
      rw [h1, Finset.card_insert_of_notMem]
      simp
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · obtain ⟨h1, h2⟩ := hcard_lt j k hj hk hjk
    simp only [sgn, h1, h2, pow_succ]
    ring
  · obtain ⟨h1, h2⟩ := hcard_lt k j hk hj hkj
    simp only [sgn, h1, h2, pow_succ]
    ring

private lemma sgn_insert_flip {n : ℕ} {M : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ M) (hk : k ∉ M) (hne : j ≠ k) :
    sgn j (insert j (insert k M)) * sgn k (insert j (insert k M)) =
      -(sgn j (insert j M) * sgn k (insert k M)) := by
  have hL : insert j (insert k M) = insert k (insert j M) := Finset.insert_comm j k M
  have h1 : (insert j (insert k M)).erase j = insert k M := by
    rw [Finset.erase_insert (by simp [hne, hj])]
  have h2 : (insert j (insert k M)).erase k = insert j M := by
    rw [hL, Finset.erase_insert (by simp [hne.symm, hk])]
  have hf := sgn_erase_flip (L := insert j (insert k M)) (j := j) (k := k)
    (by simp) (by simp) hne
  rw [h1, h2] at hf
  have hmul : sgn j (insert j (insert k M)) * sgn k (insert j (insert k M)) =
      (sgn j (insert j (insert k M)) * sgn k (insert k M)) *
      (sgn k (insert j (insert k M)) * sgn j (insert j M)) *
      (sgn j (insert j M) * sgn k (insert k M)) := by
    calc sgn j (insert j (insert k M)) * sgn k (insert j (insert k M))
        = sgn j (insert j (insert k M)) * sgn k (insert j (insert k M)) *
            (sgn j (insert j M) * sgn j (insert j M)) * (sgn k (insert k M) * sgn k (insert k M)) := by
            rw [sgn_sq, sgn_sq]; ring
      _ = _ := by ring
  rw [hmul, hf]
  have hsq : (sgn k (insert j (insert k M)) * sgn j (insert j M)) *
      (sgn k (insert j (insert k M)) * sgn j (insert j M)) = 1 := by
    calc _ = (sgn k (insert j (insert k M)) * sgn k (insert j (insert k M))) *
              (sgn j (insert j M) * sgn j (insert j M)) := by ring
      _ = 1 := by rw [sgn_sq, sgn_sq, mul_one]
  calc -(sgn k (insert j (insert k M)) * sgn j (insert j M)) *
        (sgn k (insert j (insert k M)) * sgn j (insert j M)) *
        (sgn j (insert j M) * sgn k (insert k M))
      = -((sgn k (insert j (insert k M)) * sgn j (insert j M)) *
          (sgn k (insert j (insert k M)) * sgn j (insert j M))) *
        (sgn j (insert j M) * sgn k (insert k M)) := by ring
    _ = -(sgn j (insert j M) * sgn k (insert k M)) := by rw [hsq]; ring

-- dbar^2 = 0 in the distributional sense
private lemma dbar_sq_zero {n : ℕ} {Ω : Set (E n)} {q : ℕ} (hq : 1 ≤ q)
    {w g : Form n} (hd : dbarGraph Ω (q - 1) w g) :
    dbarGraph Ω q g (fun _ _ => 0) := by
  have hq' : q - 1 + 1 = q := by omega
  refine ⟨hq' ▸ hd.2.1, ⟨fun _ => MemLp.zero, fun _ _ => Eventually.of_forall fun _ => rfl⟩, ?_⟩
  intro L hL φ hφ hsupp htsupp
  simp only [zero_mul, integral_zero]
  have hdbar_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (dbarCoeff j φ) := fun j => by
    have he : ContDiff ℝ ∞ (fun z => fderiv ℝ φ z (eVec j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (eVec j)).contDiff.comp (hφ.fderiv_right (by simp))
    have hf : ContDiff ℝ ∞ (fun z => fderiv ℝ φ z (fVec j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (fVec j)).contDiff.comp (hφ.fderiv_right (by simp))
    exact (he.add (contDiff_const.mul hf)).div_const 2
  have hdbar_tsupp : ∀ j : Fin n, tsupport (dbarCoeff j φ) ⊆ tsupport φ := fun j => by
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ φ z = 0 := by rw [hzero.fderiv_eq]; simp
    exact hz (by simp [dbarCoeff_eq, hfd])
  have hdbar_supp : ∀ j : Fin n, HasCompactSupport (dbarCoeff j φ) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hsupp (subset_trans (subset_tsupport _) (hdbar_tsupp j))
  have hstep : ∀ j ∈ L,
      ∫ z in Ω, g (L.erase j) z * dbarCoeff j φ z =
        -(∑ k ∈ L.erase j, sgn k (L.erase j) *
          ∫ z in Ω, w ((L.erase j).erase k) z * dbarCoeff k (dbarCoeff j φ) z) := by
    intro j hj
    have hcard : (L.erase j).card = q - 1 + 1 := by rw [Finset.card_erase_of_mem hj, hL]; omega
    exact hd.2.2 (L.erase j) hcard (dbarCoeff j φ) (hdbar_smooth j) (hdbar_supp j)
      (subset_trans (hdbar_tsupp j) htsupp)
  have hsum : ∑ j ∈ L, sgn j L * ∫ z in Ω, g (L.erase j) z * dbarCoeff j φ z = 0 := by
    have hrw : ∑ j ∈ L, sgn j L * ∫ z in Ω, g (L.erase j) z * dbarCoeff j φ z =
        -(∑ j ∈ L, ∑ k ∈ L.erase j,
          sgn j L * sgn k (L.erase j) *
            ∫ z in Ω, w ((L.erase j).erase k) z * dbarCoeff k (dbarCoeff j φ) z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hstep j hj, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrw, neg_eq_zero]
    let F : Fin n → Fin n → ℂ := fun j k =>
      if h : j ∈ L ∧ k ∈ L ∧ j ≠ k then
        sgn j L * sgn k (L.erase j) *
          ∫ z in Ω, w ((L.erase j).erase k) z * dbarCoeff k (dbarCoeff j φ) z
      else 0
    have hF_sum : (∑ j ∈ L, ∑ k ∈ L.erase j,
        sgn j L * sgn k (L.erase j) *
          ∫ z in Ω, w ((L.erase j).erase k) z * dbarCoeff k (dbarCoeff j φ) z) =
        ∑ j ∈ L, ∑ k ∈ L, F j k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_erase_add L (fun k => F j k) hj]
      have hdiag : F j j = 0 := by simp [F]
      rw [hdiag, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hkL : k ∈ L := (Finset.mem_erase.mp hk).2
      simp [F, hj, hkL, hne]
    have hF_anti : ∀ j k : Fin n, F j k = -F k j := by
      intro j k
      by_cases h : j ∈ L ∧ k ∈ L ∧ j ≠ k
      · rcases h with ⟨hj, hk, hne⟩
        have h0 : j ∈ L ∧ k ∈ L ∧ j ≠ k := ⟨hj, hk, hne⟩
        have h1 : k ∈ L ∧ j ∈ L ∧ k ≠ j := ⟨hk, hj, hne.symm⟩
        simp only [F, dif_pos h0, dif_pos h1]
        rw [sgn_erase_flip hj hk hne, Finset.erase_right_comm]
        have hcomm : (fun z => w ((L.erase k).erase j) z * dbarCoeff k (dbarCoeff j φ) z) =
            fun z => w ((L.erase k).erase j) z * dbarCoeff j (dbarCoeff k φ) z := by
          funext z; rw [dbarCoeff_comm (hφ.contDiffAt.of_le two_le_infty) k j]
        rw [hcomm]; ring
      · have h' : ¬(k ∈ L ∧ j ∈ L ∧ k ≠ j) := fun ⟨hk, hj, hne⟩ => h ⟨hj, hk, hne.symm⟩
        simp [F, h, h']
    rw [hF_sum]
    have h2 : (∑ j ∈ L, ∑ k ∈ L, F j k) + (∑ j ∈ L, ∑ k ∈ L, F j k) = 0 := by
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ => by rw [hF_anti j k]; ring
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [two_mul, h2, mul_zero])
  unfold sgn at hsum
  rw [hsum, neg_zero]

-- Weighted formal operators and Bochner-Kodaira-Hormander identity on C^infty_c(Omega)
private noncomputable def deltaOp {n : ℕ} (φ : E n → ℝ) (j : Fin n) (f : E n → ℂ) (z : E n) : ℂ :=
  delCoeff j f z - delCoeff j (fun x => (φ x : ℂ)) z * f z

private noncomputable def dbarSmooth {n : ℕ} (q : ℕ) (u : Form n) : Form n :=
  fun L z => if L.card = q + 1 then ∑ j ∈ L, sgn j L * dbarCoeff j (u (L.erase j)) z else 0

private noncomputable def dbarStarSmooth {n : ℕ} (φ : E n → ℝ) (q : ℕ) (u : Form n) : Form n :=
  fun M z => if M.card = q - 1 then
    -(∑ j ∈ Finset.univ.filter (fun j => j ∉ M), sgn j (insert j M) * deltaOp φ j (u (insert j M)) z)
  else 0

-- Weighted IBP for deltaOp and dbarCoeff on compactly supported smooth functions in Ω
private lemma integral_deltaOp_mul_conj {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {A g : E n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hAsupp : HasCompactSupport A) (hAtsupp : tsupport A ⊆ Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (j : Fin n) :
    ∫ z in Ω, deltaOp φ j A z * conj (g z) * (Real.exp (-φ z) : ℂ) =
      -(∫ z in Ω, A z * conj (dbarCoeff j g z) * (Real.exp (-φ z) : ℂ)) := by
  let F : E n → ℂ := fun z => if z ∈ Ω then A z * conj (g z) * (Real.exp (-φ z) : ℂ) else 0
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hAsupp fun z hz => by
      by_contra hnot
      have hAz : A z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by simp [F, hAz])
  have hF_smooth : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : F =ᶠ[𝓝 z] fun x => A x * conj (g x) * (Real.exp (-φ x) : ℂ) := by
        filter_upwards [hΩ.mem_nhds hz] with x hx; simp [F, hx]
      have hφ1 : ContDiffAt ℝ 1 φ z := (hφ.contDiffAt (hΩ.mem_nhds hz)).of_le (by decide)
      have hg1 : ContDiffAt ℝ 1 g z := hg.contDiffAt (hΩ.mem_nhds hz)
      have hA1 : ContDiffAt ℝ 1 A z := (hA.contDiffAt).of_le one_le_infty
      have hexp : ContDiffAt ℝ 1 (fun x => (Real.exp (-φ x) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ1.neg.exp)
      exact ((hA1.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hg1)).mul hexp).congr_of_eventuallyEq heq
    · have hnot : z ∉ tsupport A := fun hm => hz (hAtsupp hm)
      have hzero : A =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have heq : F =ᶠ[𝓝 z] 0 := by
        filter_upwards [hzero] with x hx; simp [F, hx]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have h0 : ∫ z : E n, delCoeff j F z = 0 := integral_delCoeff_eq_zero hF_smooth hF_supp j
  have hF_del_eq : ∀ z : E n,
      delCoeff j F z =
        (if z ∈ Ω then deltaOp φ j A z * conj (g z) * (Real.exp (-φ z) : ℂ) else 0) +
        (if z ∈ Ω then A z * conj (dbarCoeff j g z) * (Real.exp (-φ z) : ℂ) else 0) := by
    intro z
    by_cases hz : z ∈ Ω
    · simp only [hz, ↓reduceIte]
      have heq : F =ᶠ[𝓝 z] fun x => (A x * (Real.exp (-φ x) : ℂ)) * conj (g x) := by
        filter_upwards [hΩ.mem_nhds hz] with x hx; simp [F, hx]; ring
      have hdel_eq : delCoeff j F z = delCoeff j (fun x => (A x * (Real.exp (-φ x) : ℂ)) * conj (g x)) z := by
        simp only [delCoeff, heq.fderiv_eq]
      rw [hdel_eq]
      have hAd : DifferentiableAt ℝ A z := hA.differentiable (by simp) z
      have hφd : DifferentiableAt ℝ φ z := (hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by decide)
      have hexpd : DifferentiableAt ℝ (fun x => (Real.exp (-φ x) : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z (hφd.neg.exp)
      have hgd : DifferentiableAt ℝ g z := (hg.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
      have hgc : DifferentiableAt ℝ (fun x => conj (g x)) z :=
        Complex.conjCLE.differentiableAt.comp z hgd
      have hAe : DifferentiableAt ℝ (fun x => A x * (Real.exp (-φ x) : ℂ)) z := hAd.mul hexpd
      rw [delCoeff_mul j hAe hgc, delCoeff_mul j hAd hexpd,
        delCoeff_real_exp_neg j hφd, ← conj_dbarCoeff j hgd]
      simp only [deltaOp]
      ring
    · simp only [hz, ↓reduceIte, add_zero]
      have hnot : z ∉ tsupport A := fun hm => hz (hAtsupp hm)
      have hzero : A =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have heq : F =ᶠ[𝓝 z] 0 := by
        filter_upwards [hzero] with x hx; simp [F, hx]
      simp [delCoeff, heq.fderiv_eq]
  have hcont1 : Continuous (fun z => if z ∈ Ω then deltaOp φ j A z * conj (g z) * (Real.exp (-φ z) : ℂ) else 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : (fun x => if x ∈ Ω then deltaOp φ j A x * conj (g x) * (Real.exp (-φ x) : ℂ) else 0) =ᶠ[𝓝 z]
          fun x => deltaOp φ j A x * conj (g x) * (Real.exp (-φ x) : ℂ) := by
        filter_upwards [hΩ.mem_nhds hz] with x hx; simp [hx]
      rw [continuousAt_congr heq]
      have hφc : ContinuousAt (delCoeff j (fun x => (φ x : ℂ))) z := by
        have h1 := ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))).fderiv_right (m := 1) (by decide)).continuousAt
        exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).sub
          (continuousAt_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
      have hAc : ContinuousAt (delCoeff j A) z := by
        have h1 : ContinuousAt (fderiv ℝ A) z :=
          ((hA.contDiffAt (x := z)).of_le one_le_infty).continuousAt_fderiv one_ne_zero
        exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).sub
          (continuousAt_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
      have hgc : ContinuousAt (fun x => conj (g x)) z :=
        Complex.conjCLE.continuous.continuousAt.comp (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt
      have hexpc : ContinuousAt (fun x => (Real.exp (-φ x) : ℂ)) z :=
        Complex.ofRealCLM.continuous.continuousAt.comp (Real.continuous_exp.continuousAt.comp (hφ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)
      exact ((hAc.sub (hφc.mul hA.continuous.continuousAt)).mul hgc).mul hexpc
    · have hnot : z ∉ tsupport A := fun hm => hz (hAtsupp hm)
      have hzero : A =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have heq : (fun x => if x ∈ Ω then deltaOp φ j A x * conj (g x) * (Real.exp (-φ x) : ℂ) else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hzero.eventually_nhds] with x hx
        have hxeq : A =ᶠ[𝓝 x] 0 := hx
        have hfd : fderiv ℝ A x = 0 := by rw [hxeq.fderiv_eq]; simp
        by_cases hxΩ : x ∈ Ω
        · simp [hxΩ, deltaOp, delCoeff, hfd, hxeq.self_of_nhds]
        · simp [hxΩ]
      rw [continuousAt_congr heq]; exact continuousAt_const
  have hcont2 : Continuous (fun z => if z ∈ Ω then A z * conj (dbarCoeff j g z) * (Real.exp (-φ z) : ℂ) else 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : (fun x => if x ∈ Ω then A x * conj (dbarCoeff j g x) * (Real.exp (-φ x) : ℂ) else 0) =ᶠ[𝓝 z]
          fun x => A x * conj (dbarCoeff j g x) * (Real.exp (-φ x) : ℂ) := by
        filter_upwards [hΩ.mem_nhds hz] with x hx; simp [hx]
      rw [continuousAt_congr heq]
      have h1 := (hg.contDiffAt (hΩ.mem_nhds hz)).continuousAt_fderiv one_ne_zero
      have hdb : ContinuousAt (dbarCoeff j g) z :=
        (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.continuousAt.comp h1).add
          (continuousAt_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.continuousAt.comp h1))).div_const 2
      have hexpc : ContinuousAt (fun x => (Real.exp (-φ x) : ℂ)) z :=
        Complex.ofRealCLM.continuous.continuousAt.comp (Real.continuous_exp.continuousAt.comp (hφ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)
      exact (hA.continuous.continuousAt.mul (Complex.conjCLE.continuous.continuousAt.comp hdb)).mul hexpc
    · have hnot : z ∉ tsupport A := fun hm => hz (hAtsupp hm)
      have hzero : A =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have heq : (fun x => if x ∈ Ω then A x * conj (dbarCoeff j g x) * (Real.exp (-φ x) : ℂ) else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hzero] with x hx; simp [hx]
      rw [continuousAt_congr heq]; exact continuousAt_const
  have hsupp1 : HasCompactSupport (fun z => if z ∈ Ω then deltaOp φ j A z * conj (g z) * (Real.exp (-φ z) : ℂ) else 0) :=
    HasCompactSupport.of_support_subset_isCompact hAsupp fun z hz => by
      by_contra hnot
      have hzero : A =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ A z = 0 := by rw [hzero.fderiv_eq]; simp
      exact hz (by by_cases h : z ∈ Ω <;> simp [h, deltaOp, delCoeff, hfd, hzero.self_of_nhds])
  have hsupp2 : HasCompactSupport (fun z => if z ∈ Ω then A z * conj (dbarCoeff j g z) * (Real.exp (-φ z) : ℂ) else 0) :=
    HasCompactSupport.of_support_subset_isCompact hAsupp fun z hz => by
      by_contra hnot
      have hAz : A z = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hz (by simp [hAz])
  have hint1 : Integrable _ (volume : Measure (E n)) := hcont1.integrable_of_hasCompactSupport hsupp1
  have hint2 : Integrable _ (volume : Measure (E n)) := hcont2.integrable_of_hasCompactSupport hsupp2
  have hsplit : ∫ z : E n, delCoeff j F z =
      (∫ z in Ω, deltaOp φ j A z * conj (g z) * (Real.exp (-φ z) : ℂ)) +
      (∫ z in Ω, A z * conj (dbarCoeff j g z) * (Real.exp (-φ z) : ℂ)) := by
    simp_rw [hF_del_eq]
    rw [integral_add hint1 hint2]
    simp only [← integral_indicator hΩ.measurableSet, Set.indicator]
  rw [hsplit] at h0
  exact eq_neg_of_add_eq_zero_left h0

-- Second weighted IBP when g is also compactly supported in Ω (3-line conjugate of first!)
private lemma integral_dbarCoeff_mul_conj {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {A g : E n → ℂ}
    (hA : ContDiffOn ℝ 1 A Ω) (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g)
    (hgtsupp : tsupport g ⊆ Ω) (k : Fin n) :
    ∫ z in Ω, dbarCoeff k A z * conj (g z) * (Real.exp (-φ z) : ℂ) =
      -(∫ z in Ω, A z * conj (deltaOp φ k g z) * (Real.exp (-φ z) : ℂ)) := by
  have h1 := integral_deltaOp_mul_conj hΩ hφ hg hgsupp hgtsupp hA k
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_neg, ← integral_conj, ← integral_conj] at h2
  have hL : (fun z => conj (deltaOp φ k g z * conj (A z) * (Real.exp (-φ z) : ℂ))) =
      fun z => A z * conj (deltaOp φ k g z) * (Real.exp (-φ z) : ℂ) := by
    funext z; simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hR : (fun z => conj (g z * conj (dbarCoeff k A z) * (Real.exp (-φ z) : ℂ))) =
      fun z => dbarCoeff k A z * conj (g z) * (Real.exp (-φ z) : ℂ) := by
    funext z; simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  rw [hL, hR] at h2
  exact (neg_eq_iff_eq_neg.mpr h2).symm

-- Core 2-function commutator integral identity on C^infty_c(Ω)
private lemma commutator_integral_eq {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {A B : E n → ℂ}
    (hA : ContDiff ℝ ∞ A) (hAsupp : HasCompactSupport A) (hAtsupp : tsupport A ⊆ Ω)
    (hB : ContDiff ℝ ∞ B) (hBsupp : HasCompactSupport B) (hBtsupp : tsupport B ⊆ Ω)
    (j k : Fin n) :
    (∫ z in Ω, deltaOp φ j A z * conj (deltaOp φ k B z) * (Real.exp (-φ z) : ℂ)) -
      (∫ z in Ω, dbarCoeff k A z * conj (dbarCoeff j B z) * (Real.exp (-φ z) : ℂ)) =
      ∫ z in Ω, dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * A z * conj (B z) * (Real.exp (-φ z) : ℂ) := by
  have hdelB_smooth : ContDiffOn ℝ 1 (deltaOp φ k B) Ω := by
    have hB1 : ContDiffOn ℝ 1 (delCoeff k B) Ω := by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ B) Ω :=
        ((hB.of_le two_le_infty).fderiv_right (m := 1) (by decide)).contDiffOn
      have he := (ContinuousLinearMap.apply ℝ ℂ (eVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      have hf := (ContinuousLinearMap.apply ℝ ℂ (fVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      exact (he.sub (contDiffOn_const.mul hf)).div_const 2
    have hφ1 : ContDiffOn ℝ 1 (delCoeff k (fun x => (φ x : ℂ))) Ω := by
      have hφc : ContDiffOn ℝ 2 (fun x => (φ x : ℂ)) Ω :=
        Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun x => (φ x : ℂ))) Ω :=
        hφc.fderiv_of_isOpen hΩ (m := 1) (by decide)
      have he := (ContinuousLinearMap.apply ℝ ℂ (eVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      have hf := (ContinuousLinearMap.apply ℝ ℂ (fVec k)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
      exact (he.sub (contDiffOn_const.mul hf)).div_const 2
    exact hB1.sub (hφ1.mul (hB.of_le one_le_infty).contDiffOn)
  have hdbB_smooth : ContDiff ℝ ∞ (dbarCoeff j B) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
    have he := (ContinuousLinearMap.apply ℝ ℂ (eVec j)).contDiff.comp hfd
    have hf := (ContinuousLinearMap.apply ℝ ℂ (fVec j)).contDiff.comp hfd
    exact (he.add (contDiff_const.mul hf)).div_const 2
  have hdbB_tsupp : tsupport (dbarCoeff j B) ⊆ Ω := by
    refine subset_trans (closure_minimal (fun z hz => ?_) isClosed_closure) hBtsupp
    by_contra hnot
    have hzero : B =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ B z = 0 := by rw [hzero.fderiv_eq]; simp
    exact hz (by simp [dbarCoeff_eq, hfd])
  have hdbB_supp : HasCompactSupport (dbarCoeff j B) :=
    HasCompactSupport.of_support_subset_isCompact hBsupp fun z hz => by
      by_contra hnot
      have hzero : B =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ B z = 0 := by rw [hzero.fderiv_eq]; simp
      exact hz (by simp [dbarCoeff_eq, hfd])
  have hI1 := integral_deltaOp_mul_conj hΩ hφ hA hAsupp hAtsupp hdelB_smooth j
  have hI2 := integral_dbarCoeff_mul_conj hΩ hφ (hA.of_le one_le_infty).contDiffOn hdbB_smooth hdbB_supp hdbB_tsupp k
  rw [hI1, hI2, sub_neg_eq_add]
  have hpt : ∀ z ∈ Ω,
      deltaOp φ k (dbarCoeff j B) z - dbarCoeff j (deltaOp φ k B) z =
        dbarCoeff j (delCoeff k (fun x => (φ x : ℂ))) z * B z := by
    intro z hz
    have hφ2 : ContDiffAt ℝ 2 (fun x => (φ x : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))
    have hφ_dl_d : DifferentiableAt ℝ (delCoeff k (fun x => (φ x : ℂ))) z := by
      have hfd : DifferentiableAt ℝ (fderiv ℝ (fun x => (φ x : ℂ))) z :=
        (hφ2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      have he : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x (eVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x (fVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew : delCoeff k (fun x => (φ x : ℂ)) =
          fun x => (fderiv ℝ (fun y => (φ y : ℂ)) x (eVec k) - Complex.I * fderiv ℝ (fun y => (φ y : ℂ)) x (fVec k)) * (2 : ℂ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [hrew]
      exact (he.sub ((differentiableAt_const Complex.I).mul hf)).mul (differentiableAt_const (2 : ℂ)⁻¹)
    have hB_dl_d : DifferentiableAt ℝ (delCoeff k B) z := by
      have hfd : DifferentiableAt ℝ (fderiv ℝ B) z :=
        ((hB.contDiffAt.of_le two_le_infty).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      have he : DifferentiableAt ℝ (fun x => fderiv ℝ B x (eVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf : DifferentiableAt ℝ (fun x => fderiv ℝ B x (fVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew : delCoeff k B =
          fun x => (fderiv ℝ B x (eVec k) - Complex.I * fderiv ℝ B x (fVec k)) * (2 : ℂ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [hrew]
      exact (he.sub ((differentiableAt_const Complex.I).mul hf)).mul (differentiableAt_const (2 : ℂ)⁻¹)
    have hBd : DifferentiableAt ℝ B z := hB.differentiable (by simp) z
    have hsub_d : dbarCoeff j (deltaOp φ k B) z =
        dbarCoeff j (delCoeff k B) z -
          (dbarCoeff j (delCoeff k (fun x => (φ x : ℂ))) z * B z +
            delCoeff k (fun x => (φ x : ℂ)) z * dbarCoeff j B z) := by
      have hrew : deltaOp φ k B = fun x => delCoeff k B x + (-1 : ℂ) * (delCoeff k (fun y => (φ y : ℂ)) x * B x) := by
        funext x; simp [deltaOp]; ring
      have hmuld : DifferentiableAt ℝ (fun x => delCoeff k (fun y => (φ y : ℂ)) x * B x) z := hφ_dl_d.mul hBd
      have hnegd : DifferentiableAt ℝ (fun x => (-1 : ℂ) * (delCoeff k (fun y => (φ y : ℂ)) x * B x)) z :=
        (differentiableAt_const (-1 : ℂ)).mul hmuld
      rw [hrew, dbarCoeff_add j hB_dl_d hnegd, dbarCoeff_const_mul (-1) j hmuld, dbarCoeff_mul j hφ_dl_d hBd]
      ring
    simp only [deltaOp, hsub_d, delCoeff_dbarCoeff_comm (hB.contDiffAt.of_le two_le_infty) k j]
    ring
  have hconj_hess : ∀ z ∈ Ω,
      conj (dbarCoeff j (delCoeff k (fun x => (φ x : ℂ))) z) =
        dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z := by
    intro z hz
    have hφ2 : ContDiffAt ℝ 2 (fun x => (φ x : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ.contDiffAt (hΩ.mem_nhds hz))
    have hφ_dl_d : DifferentiableAt ℝ (delCoeff k (fun x => (φ x : ℂ))) z := by
      have hfd : DifferentiableAt ℝ (fderiv ℝ (fun x => (φ x : ℂ))) z :=
        (hφ2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      have he : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x (eVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (eVec k)).differentiableAt.comp z hfd
      have hf : DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => (φ y : ℂ)) x (fVec k)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (fVec k)).differentiableAt.comp z hfd
      have hrew : delCoeff k (fun x => (φ x : ℂ)) =
          fun x => (fderiv ℝ (fun y => (φ y : ℂ)) x (eVec k) - Complex.I * fderiv ℝ (fun y => (φ y : ℂ)) x (fVec k)) * (2 : ℂ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [hrew]
      exact (he.sub ((differentiableAt_const Complex.I).mul hf)).mul (differentiableAt_const (2 : ℂ)⁻¹)
    rw [conj_dbarCoeff j hφ_dl_d]
    have hce : (fun x => conj (delCoeff k (fun y => (φ y : ℂ)) x)) =ᶠ[𝓝 z]
        dbarCoeff k (fun y => (φ y : ℂ)) := by
      filter_upwards [hΩ.mem_nhds hz] with x hx
      have hd : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x :=
        Complex.ofRealCLM.differentiableAt.comp x ((hφ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide))
      rw [conj_delCoeff k hd]
      congr 1; funext y; exact Complex.conj_ofReal (φ y)
    have hdel_eq : delCoeff j (fun x => conj (delCoeff k (fun y => (φ y : ℂ)) x)) z =
        delCoeff j (dbarCoeff k (fun y => (φ y : ℂ))) z := by
      rw [delCoeff, delCoeff, hce.fderiv_eq]
    rw [hdel_eq, delCoeff_dbarCoeff_comm hφ2 j k]
  -- Combine integrals on Ω
  have hint_fn : ∀ {F : E n → ℂ}, ContinuousOn F Ω → (∀ z ∈ Ω, z ∉ tsupport A → F z = 0) →
      IntegrableOn F Ω volume := by
    intro F hF hzero
    have hK : IsCompact (tsupport A) := hAsupp
    have hF_ext : Continuous (fun z => if z ∈ Ω then F z else 0) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z ∈ Ω
      · have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] F := by
          filter_upwards [hΩ.mem_nhds hz] with x hx; simp [hx]
        rw [continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
      · have hnot : z ∉ tsupport A := fun hm => hz (hAtsupp hm)
        have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds hnot] with x hx
          by_cases hxΩ : x ∈ Ω
          · simp [hxΩ, hzero x hxΩ hx]
          · simp [hxΩ]
        rw [continuousAt_congr heq]; exact continuousAt_const
    have hsuppF : HasCompactSupport (fun z => if z ∈ Ω then F z else 0) :=
      HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
        by_contra hnot
        refine hz ?_
        by_cases hx : z ∈ Ω
        · simp [hx, hzero z hx hnot]
        · simp [hx]
    exact (hF_ext.integrable_of_hasCompactSupport hsuppF).integrableOn.congr_fun
      (fun z hz => by simp [hz]) hΩ.measurableSet
  have hcont_exp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) Ω :=
    Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have hcont_dbar_delB : ContinuousOn (dbarCoeff j (deltaOp φ k B)) Ω := by
    have hfd := hdelB_smooth.continuousOn_fderiv_of_isOpen hΩ le_rfl
    have he := (ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd
    have hf := (ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd
    exact (he.add (continuousOn_const.mul hf)).div_const 2
  have hcont_del_dbarB : ContinuousOn (deltaOp φ k (dbarCoeff j B)) Ω := by
    have hfdB : ContinuousOn (fderiv ℝ (dbarCoeff j B)) Ω := (hdbB_smooth.continuous_fderiv (by simp)).continuousOn
    have h1 : ContinuousOn (delCoeff k (dbarCoeff j B)) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec k)).continuous.comp_continuousOn hfdB).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec k)).continuous.comp_continuousOn hfdB))).div_const 2
    have hφc : ContDiffOn ℝ 2 (fun x => (φ x : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
    have hfdφ := hφc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have h2 : ContinuousOn (delCoeff k (fun x => (φ x : ℂ))) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec k)).continuous.comp_continuousOn hfdφ).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec k)).continuous.comp_continuousOn hfdφ))).div_const 2
    exact h1.sub (h2.mul hdbB_smooth.continuous.continuousOn)
  have hi1 : IntegrableOn (fun z => A z * conj (dbarCoeff j (deltaOp φ k B) z) * (Real.exp (-φ z) : ℂ)) Ω volume :=
    hint_fn ((hA.continuous.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn hcont_dbar_delB)).mul hcont_exp)
      fun z _ hnot => by simp [image_eq_zero_of_notMem_tsupport hnot]
  have hi2 : IntegrableOn (fun z => A z * conj (deltaOp φ k (dbarCoeff j B) z) * (Real.exp (-φ z) : ℂ)) Ω volume :=
    hint_fn ((hA.continuous.continuousOn.mul (Complex.conjCLE.continuous.comp_continuousOn hcont_del_dbarB)).mul hcont_exp)
      fun z _ hnot => by simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [neg_add_eq_sub, ← integral_sub hi2 hi1]
  refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
  have hptz := hpt z hz
  have hcz := hconj_hess z hz
  calc A z * conj (deltaOp φ k (dbarCoeff j B) z) * (Real.exp (-φ z) : ℂ) -
        A z * conj (dbarCoeff j (deltaOp φ k B) z) * (Real.exp (-φ z) : ℂ)
      = A z * conj (deltaOp φ k (dbarCoeff j B) z - dbarCoeff j (deltaOp φ k B) z) * (Real.exp (-φ z) : ℂ) := by
          rw [map_sub]; ring
    _ = A z * conj (dbarCoeff j (delCoeff k (fun x => (φ x : ℂ))) z * B z) * (Real.exp (-φ z) : ℂ) := by
          rw [hptz]
    _ = dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * A z * conj (B z) * (Real.exp (-φ z) : ℂ) := by
          rw [map_mul, hcz]; ring

-- Bochner-Kodaira-Hormander identity on C^infty_c(Ω) for (0,q)-forms (1 ≤ q ≤ n)
private noncomputable def leviVec {n : ℕ} (u : Form n) (M : Finset (Fin n)) (z : E n) : E n :=
  ∑ j : Fin n, (if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0) • eVec j

private lemma norm_sq_leviVec {n : ℕ} (u : Form n) (M : Finset (Fin n)) (z : E n) :
    ‖leviVec u M z‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 := by
  let c : Fin n → ℂ := fun j => if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0
  have hcoord : ∀ i : Fin n, (leviVec u M z) i = c i := by
    intro i
    simp only [leviVec, eVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [c]
    · intro b _ hbi; simp [hbi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hcoord, c]
  have hite : ∀ j : Fin n,
      ‖if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0‖ ^ 2 =
        if j ∉ M then ‖u (insert j M) z‖ ^ 2 else 0 := by
    intro j
    by_cases hj : j ∉ M
    · simp only [if_pos hj, norm_mul]
      have hs : ‖sgn j (insert j M)‖ = 1 := by simp [sgn]
      rw [hs, one_mul]
    · simp only [if_neg hj, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  simp_rw [hite]
  exact (Finset.sum_filter (fun j => j ∉ M) (fun j => ‖u (insert j M) z‖ ^ 2)).symm

private lemma sum_norm_sq_leviVec {n : ℕ} {q : ℕ} (hq : 1 ≤ q) (u : Form n) (z : E n) :
    ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1), ‖leviVec u M z‖ ^ 2 =
      (q : ℝ) * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q), ‖u J z‖ ^ 2 := by
  simp_rw [norm_sq_leviVec]
  -- Bijection between (M, j) with |M|=q-1, j ∉ M and (J, j) with |J|=q, j ∈ J
  have hbij : (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ J, ‖u J z‖ ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1]; omega, Finset.mem_insert_self _ _⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1_ins : insert p1.2 p1.1 = insert p2.2 p2.1 := by simpa using congrArg Sigma.fst heq
      have h1 : p1.1 = p2.1 := by
        have := congrArg (fun S => S.erase p1.2) h1_ins
        rw [Finset.erase_insert hp1.2, h2, Finset.erase_insert hp2.2] at this
        exact this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1.erase r.2, r.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_erase_of_mem hr.2, hr.1], Finset.notMem_erase _ _⟩
      · exact Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hcard : J.card = q := (Finset.mem_filter.mp hJ).2
  simp [hcard]

private lemma bochner_hormander_identity {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {q : ℕ} (hq : 1 ≤ q)
    {u : Form n} (hu_smooth : ∀ J, ContDiff ℝ ∞ (u J))
    (hu_supp : ∀ J, HasCompactSupport (u J)) (hu_tsupp : ∀ J, tsupport (u J) ⊆ Ω) :
    (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
        ∫ z in Ω, ‖dbarSmooth q u L z‖ ^ 2 * Real.exp (-φ z)) +
    (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∫ z in Ω, ‖dbarStarSmooth φ q u M z‖ ^ 2 * Real.exp (-φ z)) =
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j : Fin n, ∫ z in Ω, ‖dbarCoeff j (u J) z‖ ^ 2 * Real.exp (-φ z)) +
    (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∫ z in Ω, (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z)) := by
  -- Work in ℂ via Complex.ofReal_injective so we can directly apply commutator_integral_eq
  apply Complex.ofReal_injective
  push_cast
  have hnorm_mul : ∀ (f : E n → ℂ),
      (↑(∫ z in Ω, ‖f z‖ ^ 2 * Real.exp (-φ z)) : ℂ) =
        ∫ z in Ω, f z * conj (f z) * (Real.exp (-φ z) : ℂ) := by
    intro f
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  simp_rw [hnorm_mul]
  -- Helper: integrability on Ω of any product of continuous-on-Ω functions vanishing off a finite union of tsupports
  have hU_compact : IsCompact (⋃ J : Finset (Fin n), tsupport (u J)) :=
    isCompact_iUnion fun J => hu_supp J
  have hU_sub : (⋃ J : Finset (Fin n), tsupport (u J)) ⊆ Ω :=
    iUnion_subset hu_tsupp
  have hint_U : ∀ {F : E n → ℂ}, ContinuousOn F Ω →
      (∀ z ∈ Ω, z ∉ (⋃ J : Finset (Fin n), tsupport (u J)) → F z = 0) →
      IntegrableOn F Ω volume := by
    intro F hF hzero
    have hF_ext : Continuous (fun z => if z ∈ Ω then F z else 0) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z ∈ Ω
      · have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] F := by
          filter_upwards [hΩ.mem_nhds hz] with x hx; simp [hx]
        rw [continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
      · have hnot : z ∉ (⋃ J : Finset (Fin n), tsupport (u J)) := fun hm => hz (hU_sub hm)
        have hopen : IsOpen (⋃ J : Finset (Fin n), tsupport (u J))ᶜ :=
          (isClosed_iUnion_of_finite fun J => isClosed_closure).isOpen_compl
        have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hopen.mem_nhds hnot] with x hx
          by_cases hxΩ : x ∈ Ω
          · simp [hxΩ, hzero x hxΩ hx]
          · simp [hxΩ]
        rw [continuousAt_congr heq]; exact continuousAt_const
    have hsuppF : HasCompactSupport (fun z => if z ∈ Ω then F z else 0) :=
      HasCompactSupport.of_support_subset_isCompact hU_compact fun z hz => by
        by_contra hnot
        refine hz ?_
        by_cases hx : z ∈ Ω
        · simp [hx, hzero z hx hnot]
        · simp [hx]
    exact (hF_ext.integrable_of_hasCompactSupport hsuppF).integrableOn.congr_fun
      (fun z hz => by simp [hz]) hΩ.measurableSet
  have hcont_exp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) Ω :=
    Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have hdb_cont : ∀ (J : Finset (Fin n)) (j : Fin n), Continuous (dbarCoeff j (u J)) := fun J j => by
    have hfd := (hu_smooth J).continuous_fderiv (by simp)
    exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp hfd).add
      (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp hfd))).div_const 2
  have hdl_cont : ∀ (J : Finset (Fin n)) (j : Fin n), ContinuousOn (deltaOp φ j (u J)) Ω := fun J j => by
    have hfd : ContinuousOn (fderiv ℝ (u J)) Ω := ((hu_smooth J).continuous_fderiv (by simp)).continuousOn
    have h1 : ContinuousOn (delCoeff j (u J)) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
    have hφc : ContDiffOn ℝ 2 (fun x => (φ x : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
    have hfdφ := hφc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have h2 : ContinuousOn (delCoeff j (fun x => (φ x : ℂ))) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfdφ).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfdφ))).div_const 2
    exact h1.sub (h2.mul (hu_smooth J).continuous.continuousOn)
  have hdb_zero : ∀ (J : Finset (Fin n)) (j : Fin n) (z : E n),
      z ∉ (⋃ K : Finset (Fin n), tsupport (u K)) → dbarCoeff j (u J) z = 0 := by
    intro J j z hnot
    have hnotJ : z ∉ tsupport (u J) := fun hm => hnot (mem_iUnion.mpr ⟨J, hm⟩)
    have hzero : u J =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotJ
    have hfd : fderiv ℝ (u J) z = 0 := by rw [hzero.fderiv_eq]; simp
    simp [dbarCoeff_eq, hfd]
  have hdl_zero : ∀ (J : Finset (Fin n)) (j : Fin n) (z : E n),
      z ∉ (⋃ K : Finset (Fin n), tsupport (u K)) → deltaOp φ j (u J) z = 0 := by
    intro J j z hnot
    have hnotJ : z ∉ tsupport (u J) := fun hm => hnot (mem_iUnion.mpr ⟨J, hm⟩)
    have hzero : u J =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotJ
    have hfd : fderiv ℝ (u J) z = 0 := by rw [hzero.fderiv_eq]; simp
    simp [deltaOp, delCoeff, hfd, hzero.self_of_nhds]
  -- 1. Expand ‖dbarSmooth q u‖^2
  have hdbar_expand :
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
        ∫ z in Ω, dbarSmooth q u L z * conj (dbarSmooth q u L z) * (Real.exp (-φ z) : ℂ)) =
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
        ∑ j ∈ L, ∑ k ∈ L, sgn j L * sgn k L *
          ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) := by
    refine Finset.sum_congr rfl fun L hL => ?_
    have hcard : L.card = q + 1 := (Finset.mem_filter.mp hL).2
    have hpt : ∀ z : E n,
        dbarSmooth q u L z * conj (dbarSmooth q u L z) * (Real.exp (-φ z) : ℂ) =
          ∑ j ∈ L, ∑ k ∈ L, sgn j L * sgn k L *
            (dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) := by
      intro z
      simp only [dbarSmooth, hcard, ↓reduceIte, map_sum, map_mul, conj_sgn]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]
      · intro k _
        exact (hint_U (((hdb_cont _ j).continuousOn.mul
          (Complex.conjCLE.continuous.comp_continuousOn (hdb_cont _ k).continuousOn)).mul hcont_exp)
          fun z _ hnot => by simp [hdb_zero _ j z hnot]).const_mul _
    · intro j _
      exact integrable_finsetSum L fun k _ =>
        (hint_U (((hdb_cont _ j).continuousOn.mul
          (Complex.conjCLE.continuous.comp_continuousOn (hdb_cont _ k).continuousOn)).mul hcont_exp)
          fun z _ hnot => by simp [hdb_zero _ j z hnot]).const_mul _
  -- Split dbarSmooth sum into diagonal (j = k) and off-diagonal (j ≠ k)
  have hdbar_split :
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
        ∑ j ∈ L, ∑ k ∈ L, sgn j L * sgn k L *
          ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ J),
          ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) -
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ (Finset.univ.filter (fun k => k ∉ M)).erase j,
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) := by
    -- Split inner k-sum at k = j
    have hsplit_inner : ∀ L : Finset (Fin n),
        (∑ j ∈ L, ∑ k ∈ L, sgn j L * sgn k L *
          ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) =
        (∑ j ∈ L, ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff j (u (L.erase j)) z) * (Real.exp (-φ z) : ℂ)) +
        (∑ j ∈ L, ∑ k ∈ L.erase j, sgn j L * sgn k L *
          ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) := by
      intro L
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.add_sum_erase L _ hj, sgn_sq, one_mul]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hdiag :
        (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
          ∑ j ∈ L, ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff j (u (L.erase j)) z) * (Real.exp (-φ z) : ℂ)) =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ J),
            ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1]; omega, Finset.notMem_erase _ _⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
        have h1e : p1.1.erase p1.2 = p2.1.erase p2.2 := by simpa using congrArg Sigma.fst heq
        have h1 : p1.1 = p2.1 := by
          have := congrArg (fun S => insert p1.2 S) h1e
          rw [Finset.insert_erase hp1.2, h2, Finset.insert_erase hp2.2] at this
          exact this
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨⟨insert r.2 r.1, r.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [Finset.card_insert_of_notMem hr.2, hr.1], Finset.mem_insert_self _ _⟩
        · exact Sigma.ext (Finset.erase_insert hr.2) (heq_of_eq rfl)
      · intro _ _; rfl
    have hoff :
        (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = q + 1),
          ∑ j ∈ L, ∑ k ∈ L.erase j, sgn j L * sgn k L *
            ∫ z in Ω, dbarCoeff j (u (L.erase j)) z * conj (dbarCoeff k (u (L.erase k)) z) * (Real.exp (-φ z) : ℂ)) =
        -(∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            ∑ k ∈ (Finset.univ.filter (fun k => k ∉ M)).erase j,
              sgn j (insert j M) * sgn k (insert k M) *
                ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      -- Bijection (L, (k', j')) with |L|=q+1, k' ∈ L, j' ∈ L.erase k'
      --   <-> (M, (j', k')) with |M|=q-1, j' ∉ M, k' ∈ (univ.filter (∉ M)).erase j'
      -- via M = (L.erase k').erase j', and reverse L = insert j' (insert k' M)
      rw [Finset.sum_sigma', Finset.sum_sigma']
      symm
      rw [Finset.sum_sigma', Finset.sum_sigma']
      symm
      -- Map p = ⟨⟨L, k⟩, j⟩ (so p.1.1 = L, p.1.2 = k, p.2 = j) to r = ⟨⟨(L.erase k).erase j, j⟩, k⟩
      refine Finset.sum_nbij (fun p => ⟨⟨(p.1.1.erase p.1.2).erase p.2, p.2⟩, p.1.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
        rcases hp with ⟨⟨hLcard, hkL⟩, ⟨hjk, hjL⟩⟩
        have hj_in : p.2 ∈ p.1.1.erase p.1.2 := Finset.mem_erase.mpr ⟨hjk, hjL⟩
        refine ⟨⟨?_, by simp⟩, ⟨hjk.symm, by simp⟩⟩
        rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hkL, hLcard]; omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp1 hp2
        have hk : p1.1.2 = p2.1.2 := by simpa using congrArg Sigma.snd heq
        have hf1 : (⟨(p1.1.1.erase p1.1.2).erase p1.2, p1.2⟩ : Σ _ : Finset (Fin n), Fin n) =
            ⟨(p2.1.1.erase p2.1.2).erase p2.2, p2.2⟩ := by simpa using congrArg Sigma.fst heq
        have hj : p1.2 = p2.2 := by simpa using congrArg Sigma.snd hf1
        have hM : (p1.1.1.erase p1.1.2).erase p1.2 = (p2.1.1.erase p2.1.2).erase p2.2 := by
          simpa using congrArg Sigma.fst hf1
        have hL : p1.1.1 = p2.1.1 := by
          have hj1 : p1.2 ∈ p1.1.1.erase p1.1.2 := Finset.mem_erase.mpr hp1.2
          have hj2 : p2.2 ∈ p2.1.1.erase p2.1.2 := Finset.mem_erase.mpr hp2.2
          have h1 := congrArg (fun S => insert p1.1.2 (insert p1.2 S)) hM
          rw [Finset.insert_erase hj1, Finset.insert_erase hp1.1.2, hj, Finset.insert_erase hj2,
            hk, Finset.insert_erase hp2.1.2] at h1
          exact h1
        exact Sigma.ext (Sigma.ext hL (heq_of_eq hk)) (heq_of_eq hj)
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr
        rcases hr with ⟨⟨hMcard, hjM⟩, ⟨hkj, hkM⟩⟩
        let L := insert r.1.2 (insert r.2 r.1.1)
        refine ⟨⟨⟨L, r.2⟩, r.1.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          have hj_not : r.1.2 ∉ insert r.2 r.1.1 := by simp [hkj.symm, hjM]
          refine ⟨⟨?_, by simp [L]⟩, ⟨hkj.symm, by simp [L]⟩⟩
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hkM, hMcard]; omega
        · have h1 : L.erase r.2 = insert r.1.2 r.1.1 := by
            rw [show L = insert r.2 (insert r.1.2 r.1.1) from Finset.insert_comm _ _ _,
              Finset.erase_insert (by simp [hkj, hkM])]
          have h2 : (L.erase r.2).erase r.1.2 = r.1.1 := by
            rw [h1, Finset.erase_insert hjM]
          exact Sigma.ext (Sigma.ext h2 (heq_of_eq rfl)) (heq_of_eq rfl)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp
        rcases hp with ⟨⟨_, hkL⟩, ⟨hjk, hjL⟩⟩
        set M := (p.1.1.erase p.1.2).erase p.2
        have hjM : p.2 ∉ M := Finset.notMem_erase _ _
        have hkM : p.1.2 ∉ M := by simp [M]
        have h_ins_j : insert p.2 M = p.1.1.erase p.1.2 :=
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk, hjL⟩)
        have h_ins_k : insert p.1.2 M = p.1.1.erase p.2 := by
          rw [show M = (p.1.1.erase p.2).erase p.1.2 from Finset.erase_right_comm]
          exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hjk.symm, hkL⟩)
        have hL_eq : insert p.2 (insert p.1.2 M) = p.1.1 := by
          rw [h_ins_k, Finset.insert_erase hjL]
        have hflip := sgn_insert_flip hjM hkM hjk
        rw [hL_eq] at hflip
        rw [h_ins_j, h_ins_k]
        calc sgn p.1.2 p.1.1 * sgn p.2 p.1.1 *
              ∫ z in Ω, dbarCoeff p.1.2 (u (p.1.1.erase p.1.2)) z * conj (dbarCoeff p.2 (u (p.1.1.erase p.2)) z) * (Real.exp (-φ z) : ℂ)
            = (sgn p.2 p.1.1 * sgn p.1.2 p.1.1) *
              ∫ z in Ω, dbarCoeff p.1.2 (u (p.1.1.erase p.1.2)) z * conj (dbarCoeff p.2 (u (p.1.1.erase p.2)) z) * (Real.exp (-φ z) : ℂ) := by ring
          _ = -(sgn p.2 (p.1.1.erase p.1.2) * sgn p.1.2 (p.1.1.erase p.2) *
              ∫ z in Ω, dbarCoeff p.1.2 (u (p.1.1.erase p.1.2)) z * conj (dbarCoeff p.2 (u (p.1.1.erase p.2)) z) * (Real.exp (-φ z) : ℂ)) := by
              rw [hflip, h_ins_j, h_ins_k]; ring
    rw [hdiag, hoff, sub_eq_add_neg]
  -- 2. Expand ‖dbarStarSmooth φ q u‖^2
  have hdbarStar_expand :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∫ z in Ω, dbarStarSmooth φ q u M z * conj (dbarStarSmooth φ q u M z) * (Real.exp (-φ z) : ℂ)) =
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, deltaOp φ j (u (insert j M)) z * conj (deltaOp φ k (u (insert k M)) z) * (Real.exp (-φ z) : ℂ) := by
    refine Finset.sum_congr rfl fun M hM => ?_
    have hcard : M.card = q - 1 := (Finset.mem_filter.mp hM).2
    have hpt : ∀ z : E n,
        dbarStarSmooth φ q u M z * conj (dbarStarSmooth φ q u M z) * (Real.exp (-φ z) : ℂ) =
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
              sgn j (insert j M) * sgn k (insert k M) *
                (deltaOp φ j (u (insert j M)) z * conj (deltaOp φ k (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) := by
      intro z
      simp only [dbarStarSmooth, hcard, ↓reduceIte, map_neg, neg_mul, mul_neg, neg_neg,
        map_sum, map_mul, conj_sgn]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]
      · intro k _
        exact (hint_U (((hdl_cont _ j).mul
          (Complex.conjCLE.continuous.comp_continuousOn (hdl_cont _ k))).mul hcont_exp)
          fun z _ hnot => by simp [hdl_zero _ j z hnot]).const_mul _
    · intro j _
      exact integrable_finsetSum _ fun k _ =>
        (hint_U (((hdl_cont _ j).mul
          (Complex.conjCLE.continuous.comp_continuousOn (hdl_cont _ k))).mul hcont_exp)
          fun z _ hnot => by simp [hdl_zero _ j z hnot]).const_mul _
  -- 3. Combine missing diagonal (j ∈ J) with (j ∉ J) to get full ∑ j : Fin n
  have hdiag_in :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∫ z in Ω, dbarCoeff j (u (insert j M)) z * conj (dbarCoeff j (u (insert j M)) z) * (Real.exp (-φ z) : ℂ)) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ J, ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1]; omega, Finset.mem_insert_self _ _⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1i : insert p1.2 p1.1 = insert p2.2 p2.1 := by simpa using congrArg Sigma.fst heq
      have h1 : p1.1 = p2.1 := by
        have := congrArg (fun S => S.erase p1.2) h1i
        rw [Finset.erase_insert hp1.2, h2, Finset.erase_insert hp2.2] at this
        exact this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1.erase r.2, r.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_erase_of_mem hr.2, hr.1], Finset.notMem_erase _ _⟩
      · exact Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl)
    · intro _ _; rfl
  -- 4. Compute commutator sum for each M and identify with levi φ z (leviVec u M z) / 4
  have hcomm_M : ∀ M : Finset (Fin n),
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
          sgn j (insert j M) * sgn k (insert k M) *
            ∫ z in Ω, deltaOp φ j (u (insert j M)) z * conj (deltaOp φ k (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) -
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
          sgn j (insert j M) * sgn k (insert k M) *
            ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) =
      ∫ z in Ω, ((levi φ z (leviVec u M z) / 4 : ℝ) : ℂ) * (Real.exp (-φ z) : ℂ) := by
    intro M
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ j ∈ Finset.univ.filter (fun j => j ∉ M),
        (∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
          sgn j (insert j M) * sgn k (insert k M) *
            ∫ z in Ω, deltaOp φ j (u (insert j M)) z * conj (deltaOp φ k (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) -
        (∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
          sgn j (insert j M) * sgn k (insert k M) *
            ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) =
        ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
          ∫ z in Ω, sgn j (insert j M) * sgn k (insert k M) *
            (dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * u (insert j M) z *
              conj (u (insert k M) z) * (Real.exp (-φ z) : ℂ)) := by
      intro j _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, commutator_integral_eq hΩ hφ (hu_smooth _) (hu_supp _) (hu_tsupp _)
        (hu_smooth _) (hu_supp _) (hu_tsupp _) j k, ← integral_const_mul]
    rw [Finset.sum_congr rfl hstep]
    have hcont_hess : ∀ j k : Fin n,
        ContinuousOn (fun z => dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z) Ω := by
      intro j k
      have hφc : ContDiffOn ℝ 2 (fun x => (φ x : ℂ)) Ω :=
        Complex.ofRealCLM.contDiff.contDiffOn.comp hφ (mapsTo_univ _ _)
      have hdel1 : ContDiffOn ℝ 1 (delCoeff j (fun x => (φ x : ℂ))) Ω := by
        have hfd := hφc.fderiv_of_isOpen hΩ (m := 1) (by decide)
        have he := (ContinuousLinearMap.apply ℝ ℂ (eVec j)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
        have hf := (ContinuousLinearMap.apply ℝ ℂ (fVec j)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
        exact (he.sub (contDiffOn_const.mul hf)).div_const 2
      have hfd2 := hdel1.continuousOn_fderiv_of_isOpen hΩ le_rfl
      exact (((ContinuousLinearMap.apply ℝ ℂ (eVec k)).continuous.comp_continuousOn hfd2).add
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec k)).continuous.comp_continuousOn hfd2))).div_const 2
    have hint_term : ∀ j k : Fin n,
        IntegrableOn (fun z => sgn j (insert j M) * sgn k (insert k M) *
          (dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * u (insert j M) z *
            conj (u (insert k M) z) * (Real.exp (-φ z) : ℂ))) Ω volume := fun j k =>
      (hint_U ((((hcont_hess j k).mul (hu_smooth _).continuous.continuousOn).mul
        (Complex.conjCLE.continuous.comp_continuousOn (hu_smooth _).continuous.continuousOn)).mul hcont_exp)
        fun z _ hnot => by
          have hnotJ : z ∉ tsupport (u (insert j M)) := fun hm => hnot (mem_iUnion.mpr ⟨insert j M, hm⟩)
          simp [image_eq_zero_of_notMem_tsupport hnotJ]).const_mul _
    simp_rw [← integral_finsetSum _ fun k _ => hint_term _ k]
    rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint_term j k]
    refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
    let w : Fin n → ℂ := fun j => if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0
    have hdiv : ((levi φ z (leviVec u M z) / 4 : ℝ) : ℂ) =
        ∑ j : Fin n, ∑ k : Fin n, dbarCoeff k (delCoeff j (fun x => (φ x : ℂ))) z * w j * conj (w k) :=
      (levi_eq_complex_hessian hΩ hφ hz w).symm
    rw [hdiv, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.filter_subset (fun j => j ∉ M) Finset.univ)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j ∉ M := (Finset.mem_filter.mp hj).2
      rw [Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.filter_subset (fun k => k ∉ M) Finset.univ)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkM : k ∉ M := (Finset.mem_filter.mp hk).2
        simp only [w, if_pos hjM, if_pos hkM, map_mul, conj_sgn]
        ring
      · intro k _ hk
        have hk' : k ∈ M := by simpa [Finset.mem_filter] using hk
        simp [w, hk']
    · intro j _ hj
      have hj' : j ∈ M := by simpa [Finset.mem_filter] using hj
      simp [w, hj']
  -- 5. Put everything together!
  rw [hdbar_expand, hdbar_split, hdbarStar_expand]
  have hsum_full :
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j : Fin n, ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ J),
          ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) +
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ J, ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hpart : (∑ j : Fin n, ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) =
        (∑ j ∈ Finset.univ.filter (fun j => j ∈ J), ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) +
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ J), ∫ z in Ω, dbarCoeff j (u J) z * conj (dbarCoeff j (u J) z) * (Real.exp (-φ z) : ℂ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ J) _).symm
    rw [hpart, add_comm]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp
  have hoff_add_diag :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) =
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∫ z in Ω, dbarCoeff j (u (insert j M)) z * conj (dbarCoeff j (u (insert j M)) z) * (Real.exp (-φ z) : ℂ)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ (Finset.univ.filter (fun k => k ∉ M)).erase j,
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.add_sum_erase _ _ hj, sgn_sq, one_mul]
  have hR_levi :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∫ z in Ω, ((levi φ z (leviVec u M z) / 4 : ℝ) : ℂ) * (Real.exp (-φ z) : ℂ)) =
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, deltaOp φ j (u (insert j M)) z * conj (deltaOp φ k (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) -
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∑ k ∈ Finset.univ.filter (fun k => k ∉ M),
            sgn j (insert j M) * sgn k (insert k M) *
              ∫ z in Ω, dbarCoeff k (u (insert j M)) z * conj (dbarCoeff j (u (insert k M)) z) * (Real.exp (-φ z) : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun M _ => (hcomm_M M).symm
  have hcast_levi : ∀ M : Finset (Fin n),
      (↑(∫ z in Ω, levi φ z (leviVec u M z) / 4 * Real.exp (-φ z)) : ℂ) =
        ∫ z in Ω, ((levi φ z (leviVec u M z) / 4 : ℝ) : ℂ) * (Real.exp (-φ z) : ℂ) := by
    intro M; rw [← integral_complex_ofReal]; congr 1; funext z; push_cast; rfl
  simp_rw [hcast_levi]
  rw [hsum_full, ← hdiag_in, hR_levi, hoff_add_diag]
  ring

end S12

namespace S3
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical

open OMA.S_arxiv_2504_03562

private noncomputable def eVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℂ)
private noncomputable def fVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (Complex.I : ℂ)

private noncomputable def delCoeff {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) : ℂ :=
  (fderiv ℝ φ z (eVec j) - Complex.I * fderiv ℝ φ z (fVec j)) / 2

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

-- Local Levi chain rule (works for h only C^2 near ψ z, e.g., -log(-t))
private lemma levi_comp_at {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {ψ : E n → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) {h : ℝ → ℝ}
    {z : E n} (hz : z ∈ Ω) (hh : ContDiffAt ℝ 2 h (ψ z)) (v : E n) :
    levi (h ∘ ψ) z v = deriv h (ψ z) * levi ψ z v +
      deriv (deriv h) (ψ z) * ((fderiv ℝ ψ z v) ^ 2 + (fderiv ℝ ψ z (Complex.I • v)) ^ 2) := by
  have hdir : ∀ u : E n,
      fderiv ℝ (fun w => fderiv ℝ (h ∘ ψ) w u) z u =
        deriv h (ψ z) * fderiv ℝ (fun w => fderiv ℝ ψ w u) z u +
          deriv (deriv h) (ψ z) * (fderiv ℝ ψ z u) ^ 2 := by
    intro u
    have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ.mem_nhds hz)
    have hψd : DifferentiableAt ℝ ψ z := hψz.differentiableAt (by decide)
    have hhh_ev : ∀ᶠ y in 𝓝 (ψ z), DifferentiableAt ℝ h y :=
      hh.eventually (by decide) |>.mono fun y hy => hy.differentiableAt (by decide)
    have heq : (fun w => fderiv ℝ (h ∘ ψ) w u) =ᶠ[𝓝 z]
        (fun w => deriv h (ψ w) * fderiv ℝ ψ w u) := by
      filter_upwards [hΩ.mem_nhds hz, hψz.continuousAt.eventually hhh_ev] with w hw hhdw
      have hψw : DifferentiableAt ℝ ψ w := (hψ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
      have hhc : HasFDerivAt (h ∘ ψ) ((deriv h (ψ w)) • fderiv ℝ ψ w) w :=
        hhdw.hasDerivAt.comp_hasFDerivAt w hψw.hasFDerivAt
      simpa [smul_eq_mul] using congrArg (fun L => L u) hhc.fderiv
    rw [heq.fderiv_eq]
    have hdh : DifferentiableAt ℝ (deriv h) (ψ z) := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ h) (ψ z) := hh.fderiv_right (m := 1) (by decide)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (ψ z)
        (hfd.differentiableAt one_ne_zero)
    have h1 : HasFDerivAt (fun w => deriv h (ψ w)) ((deriv (deriv h) (ψ z)) • fderiv ℝ ψ z) z :=
      hdh.hasDerivAt.comp_hasFDerivAt z hψd.hasFDerivAt
    have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ ψ w u) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z
        ((hψz.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    have hm : HasFDerivAt (fun w => deriv h (ψ w) * fderiv ℝ ψ w u)
        (deriv h (ψ z) • fderiv ℝ (fun w => fderiv ℝ ψ w u) z +
          fderiv ℝ ψ z u • ((deriv (deriv h) (ψ z)) • fderiv ℝ ψ z)) z :=
      h1.mul h2.hasFDerivAt
    have hres := congrArg (fun L => L u) hm.fderiv
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hres
    rw [hres]
    ring
  rw [levi, hdir v, hdir (Complex.I • v), levi]
  ring

private lemma levi_add {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {φ₁ φ₂ : E n → ℝ} (h1 : ContDiffOn ℝ 2 φ₁ Ω) (h2 : ContDiffOn ℝ 2 φ₂ Ω)
    {z : E n} (hz : z ∈ Ω) (v : E n) :
    levi (fun w => φ₁ w + φ₂ w) z v = levi φ₁ z v + levi φ₂ z v := by
  have hdir : ∀ u : E n,
      fderiv ℝ (fun w => fderiv ℝ (fun x => φ₁ x + φ₂ x) w u) z u =
        fderiv ℝ (fun w => fderiv ℝ φ₁ w u) z u + fderiv ℝ (fun w => fderiv ℝ φ₂ w u) z u := by
    intro u
    have heq : (fun w => fderiv ℝ (fun x => φ₁ x + φ₂ x) w u) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ φ₁ w u + fderiv ℝ φ₂ w u) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hd1 : DifferentiableAt ℝ φ₁ w := (h1.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
      have hd2 : DifferentiableAt ℝ φ₂ w := (h2.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
      simp [fderiv_fun_add hd1 hd2]
    rw [heq.fderiv_eq]
    have h1u : DifferentiableAt ℝ (fun w => fderiv ℝ φ₁ w u) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z
        (((h1.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    have h2u : DifferentiableAt ℝ (fun w => fderiv ℝ φ₂ w u) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z
        (((h2.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    simp [fderiv_fun_add h1u h2u]
  rw [levi, hdir v, hdir (Complex.I • v), levi, levi]
  ring

private lemma levi_const_mul {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (c : ℝ) {φ : E n → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {z : E n} (hz : z ∈ Ω) (v : E n) :
    levi (fun w => c * φ w) z v = c * levi φ z v := by
  have hdir : ∀ u : E n,
      fderiv ℝ (fun w => fderiv ℝ (fun x => c * φ x) w u) z u =
        c * fderiv ℝ (fun w => fderiv ℝ φ w u) z u := by
    intro u
    have heq : (fun w => fderiv ℝ (fun x => c * φ x) w u) =ᶠ[𝓝 z]
        (fun w => c * fderiv ℝ φ w u) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hd : DifferentiableAt ℝ φ w := (hφ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by decide)
      simpa [smul_eq_mul] using congrArg (fun L => L u) (hd.hasFDerivAt.const_mul c).fderiv
    rw [heq.fderiv_eq]
    have hu : DifferentiableAt ℝ (fun w => fderiv ℝ φ w u) z :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp z
        (((hφ.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    simpa [smul_eq_mul] using congrArg (fun L => L u) (hu.hasFDerivAt.const_mul c).fderiv
  rw [levi, hdir v, hdir (Complex.I • v), levi]
  ring

/- ## Section 3: Smooth convex builder, exhaustion, cutoffs, and 3-weight system -/

/-- Smooth convex increasing function vanishing on (-∞, 0] with h(t) = t^2 * exp(-1/t) for t > 0. -/
private noncomputable def hConvex (t : ℝ) : ℝ := t ^ 2 * expNegInvGlue t

private lemma contDiff_hConvex : ContDiff ℝ ∞ hConvex :=
  (contDiff_id.pow 2).mul expNegInvGlue.contDiff

private lemma hConvex_eq_zero {t : ℝ} (ht : t ≤ 0) : hConvex t = 0 := by
  simp [hConvex, expNegInvGlue.zero_of_nonpos ht]

private lemma hConvex_eq_pos {t : ℝ} (ht : 0 < t) : hConvex t = t ^ 2 * Real.exp (-t⁻¹) := by
  simp [hConvex, expNegInvGlue, not_le.mpr ht]

private lemma hConvex_nonneg (t : ℝ) : 0 ≤ hConvex t :=
  mul_nonneg (sq_nonneg t) (expNegInvGlue.nonneg t)

private lemma deriv_hConvex_pos {t : ℝ} (ht : 0 < t) :
    deriv hConvex t = (2 * t + 1) * Real.exp (-t⁻¹) := by
  have heq : hConvex =ᶠ[𝓝 t] fun s => s ^ 2 * Real.exp (-s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hConvex_eq_pos hs
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
      simpa using (hasDerivAt_inv ht.ne').fun_neg
    exact hinv.exp
  have hm := h1.fun_mul h2
  rw [hm.deriv]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  field_simp [ht2]

private lemma deriv2_hConvex_pos {t : ℝ} (ht : 0 < t) :
    deriv (deriv hConvex) t = (2 + 2 * t⁻¹ + (t ^ 2)⁻¹) * Real.exp (-t⁻¹) := by
  have heq : deriv hConvex =ᶠ[𝓝 t] fun s => (2 * s + 1) * Real.exp (-s⁻¹) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_hConvex_pos hs
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => 2 * s + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ 2)⁻¹ t := by
      simpa using (hasDerivAt_inv ht.ne').fun_neg
    exact hinv.exp
  have hm := h1.fun_mul h2
  rw [hm.deriv]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  field_simp [ht.ne', ht2]
  ring

private lemma deriv_hConvex_nonpos {t : ℝ} (ht : t ≤ 0) : deriv hConvex t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have heq : hConvex =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact hConvex_eq_zero hs.le
    rw [heq.deriv_eq]; simp
  · have hc : Continuous (deriv hConvex) := contDiff_hConvex.continuous_deriv (by simp)
    have hlim : Tendsto (deriv hConvex) (𝓝[<] (0 : ℝ)) (𝓝 (deriv hConvex 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (deriv hConvex) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have heq : hConvex =ᶠ[𝓝 s] 0 := by
        filter_upwards [Iio_mem_nhds hs] with y hy
        exact hConvex_eq_zero hy.le
      rw [heq.deriv_eq]; simp
    exact tendsto_nhds_unique hlim h0

private lemma deriv2_hConvex_nonpos {t : ℝ} (ht : t ≤ 0) : deriv (deriv hConvex) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have heq : deriv hConvex =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact deriv_hConvex_nonpos hs.le
    rw [heq.deriv_eq]; simp
  · have hc : Continuous (deriv (deriv hConvex)) := by
      have h1 : ContDiff ℝ ∞ (deriv hConvex) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_hConvex.fderiv_right (by simp))
      exact h1.continuous_deriv (by simp)
    have hlim : Tendsto (deriv (deriv hConvex)) (𝓝[<] (0 : ℝ)) (𝓝 (deriv (deriv hConvex) 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (deriv (deriv hConvex)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have heq : deriv hConvex =ᶠ[𝓝 s] 0 := by
        filter_upwards [Iio_mem_nhds hs] with y hy
        exact deriv_hConvex_nonpos hy.le
      rw [heq.deriv_eq]; simp
    exact tendsto_nhds_unique hlim h0

private lemma deriv_hConvex_nonneg (t : ℝ) : 0 ≤ deriv hConvex t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [deriv_hConvex_nonpos ht]
  · rw [deriv_hConvex_pos ht]; positivity

private lemma deriv2_hConvex_nonneg (t : ℝ) : 0 ≤ deriv (deriv hConvex) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [deriv2_hConvex_nonpos ht]
  · rw [deriv2_hConvex_pos ht]; positivity

private lemma hConvex_ge_of_ge_one {t : ℝ} (ht : 1 ≤ t) : Real.exp (-1) * t ≤ hConvex t := by
  have ht0 : 0 < t := by linarith
  rw [hConvex_eq_pos ht0]
  have hexp : Real.exp (-1) ≤ Real.exp (-t⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  calc Real.exp (-1) * t ≤ Real.exp (-t⁻¹) * t := mul_le_mul_of_nonneg_right hexp ht0.le
    _ ≤ Real.exp (-t⁻¹) * t ^ 2 := mul_le_mul_of_nonneg_left ht2 (Real.exp_pos _).le
    _ = t ^ 2 * Real.exp (-t⁻¹) := mul_comm _ _

private lemma hConvex_ge_exp_neg_one {t : ℝ} (ht : 1 ≤ t) : Real.exp (-1) ≤ hConvex t :=
  calc Real.exp (-1) = Real.exp (-1) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-1) * t := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ ≤ hConvex t := hConvex_ge_of_ge_one ht

private lemma deriv_hConvex_ge_exp_neg_one {t : ℝ} (ht : 1 ≤ t) : Real.exp (-1) ≤ deriv hConvex t := by
  have ht0 : 0 < t := by linarith
  rw [deriv_hConvex_pos ht0]
  have hexp : Real.exp (-1) ≤ Real.exp (-t⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    linarith
  have hfac : 1 ≤ 2 * t + 1 := by linarith
  calc Real.exp (-1) = 1 * Real.exp (-1) := (one_mul _).symm
    _ ≤ (2 * t + 1) * Real.exp (-t⁻¹) := mul_le_mul hfac hexp (Real.exp_pos _).le (by linarith)

/-- Locally finite smooth convex increasing function supported on [a, ∞). -/
private noncomputable def mkConvex (a : ℝ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.ceil (max 0 (t - a)) + 1), c j * hConvex (t - (a + (j : ℝ)))

private lemma mkConvex_eq_sum (a : ℝ) (c : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t ≤ a + (N : ℝ)) :
    mkConvex a c t = ∑ j ∈ Finset.range N, c j * hConvex (t - (a + (j : ℝ))) := by
  unfold mkConvex
  set M := Nat.ceil (max 0 (t - a)) + 1
  have h1 : ∀ j, N ≤ j → c j * hConvex (t - (a + (j : ℝ))) = 0 := fun j hj => by
    have hle : t - (a + (j : ℝ)) ≤ 0 := by
      have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith
    rw [hConvex_eq_zero hle, mul_zero]
  have h2 : ∀ j, M ≤ j → c j * hConvex (t - (a + (j : ℝ))) = 0 := fun j hj => by
    have hle : t - (a + (j : ℝ)) ≤ 0 := by
      have hceil : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) :=
        le_trans (le_max_right _ _) (Nat.le_ceil _)
      have : (Nat.ceil (max 0 (t - a)) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast hj
      linarith
    rw [hConvex_eq_zero hle, mul_zero]
  have hsub1 : (∑ j ∈ Finset.range M, c j * hConvex (t - (a + (j : ℝ)))) =
      ∑ j ∈ Finset.range (max M N), c j * hConvex (t - (a + (j : ℝ))) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left M N)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    exact h2 j hj
  have hsub2 : (∑ j ∈ Finset.range N, c j * hConvex (t - (a + (j : ℝ)))) =
      ∑ j ∈ Finset.range (max M N), c j * hConvex (t - (a + (j : ℝ))) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right M N)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    exact h1 j hj
  rw [hsub1, hsub2]

private lemma contDiff_mkConvex (a : ℝ) (c : ℕ → ℝ) : ContDiff ℝ ∞ (mkConvex a c) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  let N : ℕ := Nat.ceil (max 0 (t - a)) + 2
  have htN : t < a + (N : ℝ) := by
    have h1 : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    push_cast [N]
    linarith
  have heq : mkConvex a c =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.range N, c j * hConvex (s - (a + (j : ℝ))) := by
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact mkConvex_eq_sum a c hs.le
  have hsm : ContDiff ℝ ∞ (fun s => ∑ j ∈ Finset.range N, c j * hConvex (s - (a + (j : ℝ)))) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_hConvex.comp (contDiff_id.sub contDiff_const))
  exact hsm.contDiffAt.congr_of_eventuallyEq heq

private lemma mkConvex_eq_zero {a : ℝ} (c : ℕ → ℝ) {t : ℝ} (ht : t ≤ a) :
    mkConvex a c t = 0 := by
  rw [mkConvex_eq_sum a c (N := 0) (by simpa using ht)]
  simp

private lemma mkConvex_nonneg (a : ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (t : ℝ) :
    0 ≤ mkConvex a c t := by
  unfold mkConvex
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hConvex_nonneg _)

private lemma mkConvex_ge_term (a : ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : ℕ) {t : ℝ}
    (ht : a + (j : ℝ) + 1 ≤ t) : c j * Real.exp (-1) ≤ mkConvex a c t := by
  let N : ℕ := max (j + 1) (Nat.ceil (max 0 (t - a)) + 1)
  have htN : t ≤ a + (N : ℝ) := by
    have h1 : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 (t - a)) + 1 : ℕ) ≤ N := le_max_right _ _
    have h3 : ((Nat.ceil (max 0 (t - a)) : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  rw [mkConvex_eq_sum a c htN]
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _))
  calc c j * Real.exp (-1)
      ≤ c j * hConvex (t - (a + (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hConvex_ge_exp_neg_one (by linarith)) (hc j)
    _ ≤ ∑ i ∈ Finset.range N, c i * hConvex (t - (a + (i : ℝ))) :=
        Finset.single_le_sum (f := fun i => c i * hConvex (t - (a + (i : ℝ))))
          (fun i _ => mul_nonneg (hc i) (hConvex_nonneg _)) hjN

private lemma deriv_mkConvex_eq (a : ℝ) (c : ℕ → ℝ) {N : ℕ} {t : ℝ} (ht : t < a + (N : ℝ)) :
    deriv (mkConvex a c) t = ∑ j ∈ Finset.range N, c j * deriv hConvex (t - (a + (j : ℝ))) := by
  have heq : mkConvex a c =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.range N, c j * hConvex (s - (a + (j : ℝ))) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact mkConvex_eq_sum a c hs.le
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun s => ∑ j ∈ Finset.range N, c j * hConvex (s - (a + (j : ℝ))))
      (∑ j ∈ Finset.range N, c j * deriv hConvex (t - (a + (j : ℝ)))) t := by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun s => c j * hConvex (s - (a + (j : ℝ))))
          (c j * deriv hConvex (t - (a + (j : ℝ)))) t := fun j _ => by
      have hs : HasDerivAt (fun s => s - (a + (j : ℝ))) 1 t := by simpa using (hasDerivAt_id t).sub_const (a + (j : ℝ))
      have hc1 : HasDerivAt hConvex (deriv hConvex (t - (a + (j : ℝ)))) (t - (a + (j : ℝ))) :=
        (contDiff_hConvex.differentiable (by simp) _).hasDerivAt
      simpa using (hc1.comp t hs).const_mul (c j)
    simpa using HasDerivAt.fun_sum hterm
  exact hd.deriv

private lemma deriv_mkConvex_nonneg (a : ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (t : ℝ) :
    0 ≤ deriv (mkConvex a c) t := by
  let N : ℕ := Nat.ceil (max 0 (t - a)) + 2
  have htN : t < a + (N : ℝ) := by
    have h1 : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    push_cast [N]; linarith
  rw [deriv_mkConvex_eq a c htN]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (deriv_hConvex_nonneg _)

private lemma deriv_mkConvex_ge_term (a : ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (j : ℕ) {t : ℝ}
    (ht : a + (j : ℝ) + 1 ≤ t) : c j * Real.exp (-1) ≤ deriv (mkConvex a c) t := by
  let N : ℕ := max (j + 1) (Nat.ceil (max 0 (t - a)) + 2)
  have htN : t < a + (N : ℝ) := by
    have h1 : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 (t - a)) + 2 : ℕ) ≤ N := le_max_right _ _
    have h3 : ((Nat.ceil (max 0 (t - a)) : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  rw [deriv_mkConvex_eq a c htN]
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _))
  calc c j * Real.exp (-1)
      ≤ c j * deriv hConvex (t - (a + (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (deriv_hConvex_ge_exp_neg_one (by linarith)) (hc j)
    _ ≤ ∑ i ∈ Finset.range N, c i * deriv hConvex (t - (a + (i : ℝ))) :=
        Finset.single_le_sum (f := fun i => c i * deriv hConvex (t - (a + (i : ℝ))))
          (fun i _ => mul_nonneg (hc i) (deriv_hConvex_nonneg _)) hjN

private lemma deriv2_mkConvex_nonneg (a : ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (t : ℝ) :
    0 ≤ deriv (deriv (mkConvex a c)) t := by
  let N : ℕ := Nat.ceil (max 0 (t - a)) + 2
  have htN : t < a + (N : ℝ) := by
    have h1 : t - a ≤ (Nat.ceil (max 0 (t - a)) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    push_cast [N]; linarith
  have heq : deriv (mkConvex a c) =ᶠ[𝓝 t] fun s => ∑ j ∈ Finset.range N, c j * deriv hConvex (s - (a + (j : ℝ))) := by
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact deriv_mkConvex_eq a c hs
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun s => ∑ j ∈ Finset.range N, c j * deriv hConvex (s - (a + (j : ℝ))))
      (∑ j ∈ Finset.range N, c j * deriv (deriv hConvex) (t - (a + (j : ℝ)))) t := by
    have hdh1 : ContDiff ℝ ∞ (deriv hConvex) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (contDiff_hConvex.fderiv_right (by simp))
    have hdh : Differentiable ℝ (deriv hConvex) := hdh1.differentiable (by simp)
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun s => c j * deriv hConvex (s - (a + (j : ℝ))))
          (c j * deriv (deriv hConvex) (t - (a + (j : ℝ)))) t := fun j _ => by
      have hs : HasDerivAt (fun s => s - (a + (j : ℝ))) 1 t := by simpa using (hasDerivAt_id t).sub_const (a + (j : ℝ))
      simpa using ((hdh _).hasDerivAt.comp t hs).const_mul (c j)
    simpa using HasDerivAt.fun_sum hterm
  rw [hd.deriv]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (deriv2_hConvex_nonneg _)

/-- Smooth plurisubharmonic exhaustion Φ on Ω from dfIndexOne Ω. -/
private lemma exists_psh_exhaustion {n : ℕ} {Ω : Set (E n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hdf : dfIndexOne Ω) :
    ∃ Φ : E n → ℝ,
      ContDiffOn ℝ ∞ Φ Ω ∧
      (∀ z ∈ Ω, ∀ v : E n, 0 ≤ levi Φ z v) ∧
      (∀ M : ℝ, IsCompact {z ∈ Ω | Φ z ≤ M}) := by
  obtain ⟨η, hη_gt, hη_lt, r, ⟨U, hU, hclU, hr_sm, hΩ_eq, _⟩, hlevi⟩ :=
    hdf (1 / 2) (by norm_num) (by norm_num)
  have hη_pos : 0 < η := by linarith
  let ψ : E n → ℝ := fun w => -((-r w) ^ η)
  let Φ : E n → ℝ := fun w => -Real.log (-ψ w)
  have hr_neg : ∀ z ∈ Ω, r z < 0 := fun z hz => by
    rw [hΩ_eq] at hz; exact hz.2
  have hψ_neg : ∀ z ∈ Ω, ψ z < 0 := fun z hz => by
    have hpos : 0 < -r z := neg_pos.mpr (hr_neg z hz)
    simp only [ψ]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos hpos η)
  have hψ_sm : ContDiffOn ℝ ∞ ψ Ω := by
    have hrΩ : ContDiffOn ℝ ∞ r Ω := hr_sm.mono (subset_trans subset_closure hclU)
    refine ContDiffOn.neg ?_
    refine fun z hz => (ContDiffAt.rpow_const_of_ne (hrΩ.contDiffAt (hΩ.mem_nhds hz)).neg
      (neg_ne_zero.mpr (hr_neg z hz).ne)).contDiffWithinAt
  have hΦ_sm : ContDiffOn ℝ ∞ Φ Ω := by
    refine ContDiffOn.neg ?_
    refine fun z hz => ((hψ_sm.contDiffAt (hΩ.mem_nhds hz)).neg.log
      (neg_ne_zero.mpr (hψ_neg z hz).ne)).contDiffWithinAt
  have hΦ_levi : ∀ z ∈ Ω, ∀ v : E n, 0 ≤ levi Φ z v := by
    intro z hz v
    let g : ℝ → ℝ := fun t => -Real.log (-t)
    have htz : ψ z < 0 := hψ_neg z hz
    have hnt : -ψ z ≠ 0 := neg_ne_zero.mpr htz.ne
    have hgat : ContDiffAt ℝ 2 g (ψ z) :=
      (contDiffAt_id.neg.log hnt).neg.of_le two_le_infty
    have hg1 : deriv g (ψ z) = -(ψ z)⁻¹ := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) (ψ z) := (hasDerivAt_id (ψ z)).fun_neg
      have h2 : HasDerivAt (fun t : ℝ => Real.log (-t)) ((-1) / (-ψ z)) (ψ z) := h1.log hnt
      have h3 : HasDerivAt g (-((-1) / (-ψ z))) (ψ z) := h2.fun_neg
      rw [h3.deriv]
      field_simp [htz.ne]
    have hg2 : deriv (deriv g) (ψ z) = (ψ z)⁻¹ ^ 2 := by
      have heq : deriv g =ᶠ[𝓝 (ψ z)] fun t => -t⁻¹ := by
        filter_upwards [Iio_mem_nhds htz] with t ht
        have ht0 : t < 0 := mem_Iio.mp ht
        have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).fun_neg
        have h2 : HasDerivAt g (-((-1) / (-t))) t := (h1.log (neg_ne_zero.mpr ht0.ne)).fun_neg
        rw [h2.deriv]; field_simp [ht0.ne]
      rw [heq.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => -t⁻¹) ((ψ z ^ 2)⁻¹) (ψ z) := by
        simpa using (hasDerivAt_inv htz.ne).fun_neg
      rw [hd.deriv]; ring
    have hcomp := levi_comp_at hΩ (hψ_sm.of_le two_le_infty) hz hgat v
    change levi (g ∘ ψ) z v ≥ 0
    rw [hcomp, hg1, hg2]
    have h1 : 0 ≤ -(ψ z)⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr htz.le)
    have h2 : 0 ≤ levi ψ z v := hlevi z hz v
    have h3 : 0 ≤ (ψ z)⁻¹ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (fderiv ℝ ψ z v) ^ 2 + (fderiv ℝ ψ z (Complex.I • v)) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg h3 h4)
  have hΦ_cpt : ∀ M : ℝ, IsCompact {z ∈ Ω | Φ z ≤ M} := by
    intro M
    let c : ℝ := Real.exp (-M / η)
    have hc_pos : 0 < c := Real.exp_pos _
    have heq_set : {z ∈ Ω | Φ z ≤ M} = closure Ω ∩ {z | r z ≤ -c} := by
      ext z
      constructor
      · rintro ⟨hzΩ, hle⟩
        refine ⟨subset_closure hzΩ, ?_⟩
        have hpos : 0 < -r z := neg_pos.mpr (hr_neg z hzΩ)
        have hlog : Real.log ((-r z) ^ η) ≥ -M := by
          simp only [Φ, ψ, neg_neg] at hle; linarith
        rw [Real.log_rpow hpos] at hlog
        have hlog2 : -M / η ≤ Real.log (-r z) := by
          rw [div_le_iff₀ hη_pos]; linarith
        have hexp : c ≤ -r z := by
          have h := Real.exp_le_exp.mpr hlog2
          rw [Real.exp_log hpos] at h
          exact h
        show r z ≤ -c
        linarith
      · rintro ⟨hzcl, hle⟩
        simp only [Set.mem_ofPred_eq] at hle
        have hzU : z ∈ U := hclU hzcl
        have hrz_neg : r z < 0 := by linarith
        have hzΩ : z ∈ Ω := by rw [hΩ_eq]; exact ⟨hzU, hrz_neg⟩
        refine ⟨hzΩ, ?_⟩
        have hpos : 0 < -r z := neg_pos.mpr hrz_neg
        have hc_le : c ≤ -r z := by linarith
        have hlog2 : -M / η ≤ Real.log (-r z) := by
          have := Real.log_le_log hc_pos hc_le
          simpa [c, Real.log_exp] using this
        have hlog : -M ≤ η * Real.log (-r z) := by
          have := (div_le_iff₀ hη_pos).mp hlog2
          linarith
        simp only [Φ, ψ, neg_neg]
        rw [Real.log_rpow hpos]
        linarith
    rw [heq_set]
    have hcl_cpt : IsCompact (closure Ω) := hb.isCompact_closure
    refine hcl_cpt.of_isClosed_subset ?_ inter_subset_left
    -- closure Ω ∩ {z | r z ≤ -c} is closed because closure Ω is closed and r is continuous on U ⊇ closure Ω
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    by_cases hzc : z ∈ closure Ω
    · have hgt : -c < r z := by
        by_contra hle; push Not at hle; exact hz ⟨hzc, hle⟩
      have hrc : ContinuousAt r z := hr_sm.continuousOn.continuousAt (hU.mem_nhds (hclU hzc))
      filter_upwards [hrc.eventually (Ioi_mem_nhds hgt)] with w hw hmem
      exact not_le_of_gt hw hmem.2
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw hmem
      exact hw hmem.1
  exact ⟨Φ, hΦ_sm, hΦ_levi, hΦ_cpt⟩

/-- Cutoff function η_k ∈ C^∞_c(Ω): equals 1 on {Φ ≤ k} and 0 on {Φ ≥ k + 1}. -/
private noncomputable def cutoffFn {n : ℕ} (Ω : Set (E n)) (Φ : E n → ℝ) (k : ℕ) (z : E n) : ℝ :=
  if z ∈ Ω then 1 - Real.smoothTransition (Φ z - (k : ℝ)) else 0

private lemma cutoffFn_props {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {Φ : E n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΦ_cpt : ∀ M : ℝ, IsCompact {z ∈ Ω | Φ z ≤ M}) (k : ℕ) :
    ContDiff ℝ ∞ (cutoffFn Ω Φ k) ∧
    HasCompactSupport (cutoffFn Ω Φ k) ∧
    tsupport (cutoffFn Ω Φ k) ⊆ Ω ∧
    (∀ z, 0 ≤ cutoffFn Ω Φ k z ∧ cutoffFn Ω Φ k z ≤ 1) ∧
    (∀ z ∈ Ω, Φ z ≤ (k : ℝ) → cutoffFn Ω Φ k z = 1) ∧
    (∀ z ∈ Ω, (k : ℝ) + 1 ≤ Φ z → cutoffFn Ω Φ k z = 0) := by
  let K := {z ∈ Ω | Φ z ≤ (k : ℝ) + 1}
  have hK_cpt : IsCompact K := hΦ_cpt ((k : ℝ) + 1)
  have hK_closed : IsClosed K := hK_cpt.isClosed
  have hK_sub : K ⊆ Ω := fun _ hz => hz.1
  have hzero_off : ∀ z, z ∉ K → cutoffFn Ω Φ k z = 0 := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · have hgt : (k : ℝ) + 1 < Φ z := by
        by_contra hle; push Not at hle; exact hz ⟨hzΩ, hle⟩
      have h1 : Real.smoothTransition (Φ z - (k : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp [cutoffFn, hzΩ, h1]
    · simp [cutoffFn, hzΩ]
  have htsupp : tsupport (cutoffFn Ω Φ k) ⊆ K :=
    closure_minimal (fun z hz => by by_contra hnot; exact hz (hzero_off z hnot)) hK_closed
  have hsm : ContDiff ℝ ∞ (cutoffFn Ω Φ k) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : cutoffFn Ω Φ k =ᶠ[𝓝 z] fun w => 1 - Real.smoothTransition (Φ w - (k : ℝ)) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw; simp [cutoffFn, hw]
      have h1 : ContDiffAt ℝ ∞ (fun w => 1 - Real.smoothTransition (Φ w - (k : ℝ))) z :=
        contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp z
          ((hΦ.contDiffAt (hΩ.mem_nhds hz)).sub contDiffAt_const))
      exact h1.congr_of_eventuallyEq heq
    · have hnotK : z ∉ K := fun hm => hz (hK_sub hm)
      have heq : cutoffFn Ω Φ k =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hnotK] with w hw
        exact hzero_off w hw
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨hsm, HasCompactSupport.of_support_subset_isCompact hK_cpt (subset_trans (subset_tsupport _) htsupp),
    subset_trans htsupp hK_sub, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ Ω
    · simp only [cutoffFn, hz, ↓reduceIte]
      have h0 := Real.smoothTransition.nonneg (x := Φ z - (k : ℝ))
      have h1 := Real.smoothTransition.le_one (x := Φ z - (k : ℝ))
      constructor <;> linarith
    · simp [cutoffFn, hz]
  · intro z hz hle
    simp only [cutoffFn, hz, ↓reduceIte]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · intro z hz hge
    simp only [cutoffFn, hz, ↓reduceIte]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Helper: continuous real function on a compact subset of Ω has a nonnegative upper bound. -/
private lemma exists_nonneg_bound_on_compact {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    {f : E n → ℝ} (hf : ContinuousOn f K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, f z ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
  · obtain ⟨z0, _, hmax⟩ := hK.exists_isMaxOn hne hf
    exact ⟨max 0 (f z0), le_max_left _ _, fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩

/-- The complete Hormander 3-weight system (ψ_m, φ_m) for fixed m ∈ ℕ on Ω ⊆ closedBall 0 R. -/
private lemma exists_hormander_weights {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : ∀ z ∈ Ω, ‖z‖ ≤ R)
    {Φ : E n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΦ_levi : ∀ z ∈ Ω, ∀ v : E n, 0 ≤ levi Φ z v)
    (hΦ_cpt : ∀ M : ℝ, IsCompact {z ∈ Ω | Φ z ≤ M}) (m : ℕ) :
    ∃ ψ φ : E n → ℝ,
      ContDiffOn ℝ ∞ ψ Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧
      (∀ z ∈ Ω, 0 ≤ ψ z) ∧
      (∀ z ∈ Ω, Φ z ≤ (m : ℝ) → ψ z = 0 ∧ φ z = ‖z‖ ^ 2) ∧
      (∀ z ∈ Ω, ‖z‖ ^ 2 + 2 * ψ z ≤ φ z) ∧
      (∀ k : ℕ, m + 2 ≤ k → ∀ z ∈ Ω,
        (∑ j : Fin n, ‖dbarCoeff j (fun w => (cutoffFn Ω Φ k w : ℂ)) z‖ ^ 2) ≤ Real.exp (ψ z)) ∧
      (∀ z ∈ Ω, ∀ v : E n,
        (1 + 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖v‖ ^ 2 ≤ levi φ z v / 4) := by
  -- Step 1: Bound |dbar η_k|^2 on compact K_{k+1} = {z ∈ Ω | Φ z ≤ k + 1}
  have hdbar_cont : ∀ k : ℕ, Continuous (fun z => ∑ j : Fin n, ‖dbarCoeff j (fun w => (cutoffFn Ω Φ k w : ℂ)) z‖ ^ 2) := by
    intro k
    have hsm : ContDiff ℝ ∞ (fun w => (cutoffFn Ω Φ k w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (cutoffFn_props hΩ hΦ hΦ_cpt k).1
    have hfd : Continuous (fderiv ℝ (fun w => (cutoffFn Ω Φ k w : ℂ))) := hsm.continuous_fderiv (by simp)
    refine continuous_finsetSum _ fun j _ => ?_
    have hj : Continuous (dbarCoeff j (fun w => (cutoffFn Ω Φ k w : ℂ))) :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp hfd).add
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp hfd))).div_const 2
    exact hj.norm.pow 2
  have hBk_ex : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ {w ∈ Ω | Φ w ≤ (m + 2 + j : ℕ) + 1},
        (∑ i : Fin n, ‖dbarCoeff i (fun w => (cutoffFn Ω Φ (m + 2 + j) w : ℂ)) z‖ ^ 2) ≤ B :=
    fun j => exists_nonneg_bound_on_compact (hΦ_cpt _) (hdbar_cont _).continuousOn
  choose B hB_nn hB_le using hBk_ex
  -- Define ψ(z) = μ(Φ(z)) with μ = mkConvex (m + 1) cψ
  let cψ : ℕ → ℝ := fun j => Real.exp 1 * Real.log (B j + 1)
  have hcψ_nn : ∀ j, 0 ≤ cψ j := fun j =>
    mul_nonneg (Real.exp_pos 1).le (Real.log_nonneg (by linarith [hB_nn j]))
  let μ : ℝ → ℝ := mkConvex ((m : ℝ) + 1) cψ
  let ψ : E n → ℝ := fun z => μ (Φ z)
  have hψ_sm : ContDiffOn ℝ ∞ ψ Ω := (contDiff_mkConvex _ _).comp_contDiffOn hΦ
  have hψ_nn : ∀ z ∈ Ω, 0 ≤ ψ z := fun z _ => mkConvex_nonneg _ hcψ_nn _
  have hψ_zero : ∀ z ∈ Ω, Φ z ≤ (m : ℝ) + 1 → ψ z = 0 := fun z _ hle =>
    mkConvex_eq_zero cψ hle
  have hψ_dbar : ∀ k : ℕ, m + 2 ≤ k → ∀ z ∈ Ω,
      (∑ i : Fin n, ‖dbarCoeff i (fun w => (cutoffFn Ω Φ k w : ℂ)) z‖ ^ 2) ≤ Real.exp (ψ z) := by
    intro k hk z hz
    have hprops := cutoffFn_props hΩ hΦ hΦ_cpt k
    by_cases hlt : Φ z < (k : ℝ)
    · -- η_k ≡ 1 near z, so dbar η_k = 0
      have hev : (fun w => (cutoffFn Ω Φ k w : ℂ)) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
        filter_upwards [hΩ.mem_nhds hz, (hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Iio_mem_nhds hlt)] with w hw hΦw
        simp [hprops.2.2.2.2.1 w hw hΦw.le]
      have hfd : fderiv ℝ (fun w => (cutoffFn Ω Φ k w : ℂ)) z = 0 := by
        rw [hev.fderiv_eq]; simp
      have hsum0 : (∑ i : Fin n, ‖dbarCoeff i (fun w => (cutoffFn Ω Φ k w : ℂ)) z‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [dbarCoeff, hfd]
      rw [hsum0]; exact (Real.exp_pos _).le
    · push Not at hlt
      by_cases hgt : (k : ℝ) + 1 < Φ z
      · have hev : (fun w => (cutoffFn Ω Φ k w : ℂ)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
          filter_upwards [hΩ.mem_nhds hz, (hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Ioi_mem_nhds hgt)] with w hw hΦw
          simp [hprops.2.2.2.2.2 w hw hΦw.le]
        have hfd : fderiv ℝ (fun w => (cutoffFn Ω Φ k w : ℂ)) z = 0 := by
          rw [hev.fderiv_eq]; simp
        have hsum0 : (∑ i : Fin n, ‖dbarCoeff i (fun w => (cutoffFn Ω Φ k w : ℂ)) z‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [dbarCoeff, hfd]
        rw [hsum0]; exact (Real.exp_pos _).le
      · push Not at hgt
        let j : ℕ := k - (m + 2)
        have hkj : k = m + 2 + j := by omega
        have hbound := hB_le j z ⟨hz, by rw [← hkj]; exact hgt⟩
        have hkj_real : ((m : ℝ) + 1) + (j : ℝ) + 1 ≤ Φ z := by
          have : ((m + 2 + j : ℕ) : ℝ) = (m : ℝ) + 1 + (j : ℝ) + 1 := by push_cast; ring
          rw [← this, ← hkj]; exact hlt
        have hμ_ge : Real.log (B j + 1) ≤ ψ z := by
          have h1 := mkConvex_ge_term ((m : ℝ) + 1) hcψ_nn j hkj_real
          have h2 : cψ j * Real.exp (-1) = Real.log (B j + 1) := by
            simp only [cψ]
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
        have hexp_ge : B j + 1 ≤ Real.exp (ψ z) := by
          have hpos : 0 < B j + 1 := by linarith [hB_nn j]
          simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hμ_ge
        rw [hkj]
        linarith
  -- Step 2: Define G(z) = (R^2 + 1) * e * hConvex(Φ z - m) + ‖z‖^2
  let aR : ℝ := R ^ 2 + 1
  have haR_pos : 0 < aR := by positivity
  let Φm : E n → ℝ := fun z => (aR * Real.exp 1) * hConvex (Φ z - (m : ℝ))
  let G : E n → ℝ := fun z => Φm z + ‖z‖ ^ 2
  have hnorm_sm : ContDiff ℝ ∞ (fun z : E n => ‖z‖ ^ 2) := by
    let _ : InnerProductSpace ℝ (E n) := InnerProductSpace.rclikeToReal ℂ (E n)
    have hsq : (fun z : E n => ‖z‖ ^ 2) = fun z => @inner ℝ (E n) _ z z := by
      funext z; exact (real_inner_self_eq_norm_sq z).symm
    rw [hsq]
    exact contDiff_id.inner ℝ contDiff_id
  have hΦm_sm : ContDiffOn ℝ ∞ Φm Ω :=
    contDiffOn_const.mul (contDiff_hConvex.comp_contDiffOn (hΦ.sub contDiffOn_const))
  have hG_sm : ContDiffOn ℝ ∞ G Ω := hΦm_sm.add hnorm_sm.contDiffOn
  have hG_le_R2 : ∀ z ∈ Ω, Φ z ≤ (m : ℝ) → G z ≤ R ^ 2 := by
    intro z hz hle
    have h0 : hConvex (Φ z - (m : ℝ)) = 0 := hConvex_eq_zero (by linarith)
    have hnorm : ‖z‖ ^ 2 ≤ R ^ 2 := by
      have hRnn : 0 ≤ R := le_trans (norm_nonneg z) (hR z hz)
      exact sq_le_sq' (by linarith [norm_nonneg z]) (hR z hz)
    simp only [G, Φm, h0, mul_zero, zero_add]
    exact hnorm
  have hG_ge_aR : ∀ z ∈ Ω, (m : ℝ) + 1 ≤ Φ z → aR ≤ G z := by
    intro z _ hge
    have h1 : Real.exp (-1) ≤ hConvex (Φ z - (m : ℝ)) := hConvex_ge_exp_neg_one (by linarith)
    have h2 : aR ≤ Φm z := by
      calc aR = (aR * Real.exp 1) * Real.exp (-1) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (aR * Real.exp 1) * hConvex (Φ z - (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    dsimp only [G]; linarith
  have hG_cpt : ∀ T : ℝ, IsCompact {z ∈ Ω | G z ≤ T} := by
    intro T
    let M : ℝ := (m : ℝ) + max 1 (max 0 T / aR)
    have hsub : {z ∈ Ω | G z ≤ T} = {z ∈ {w ∈ Ω | Φ w ≤ M} | G z ≤ T} := by
      ext z
      constructor
      · rintro ⟨hzΩ, hGT⟩
        refine ⟨⟨hzΩ, ?_⟩, hGT⟩
        by_cases h1 : Φ z - (m : ℝ) ≤ 1
        · have : 1 ≤ max 1 (max 0 T / aR) := le_max_left _ _
          linarith
        · push Not at h1
          have hlin : Real.exp (-1) * (Φ z - (m : ℝ)) ≤ hConvex (Φ z - (m : ℝ)) :=
            hConvex_ge_of_ge_one h1.le
          have hΦm_le : Φm z ≤ T := by dsimp [G] at hGT; linarith [sq_nonneg ‖z‖]
          have hmul : aR * (Φ z - (m : ℝ)) ≤ Φm z := by
            calc aR * (Φ z - (m : ℝ))
                = (aR * Real.exp 1) * (Real.exp (-1) * (Φ z - (m : ℝ))) := by
                    rw [← mul_assoc, mul_assoc aR, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
              _ ≤ (aR * Real.exp 1) * hConvex (Φ z - (m : ℝ)) :=
                    mul_le_mul_of_nonneg_left hlin (by positivity)
          have hdiv : Φ z - (m : ℝ) ≤ max 0 T / aR := by
            rw [le_div_iff₀ haR_pos]
            have : T ≤ max 0 T := le_max_right _ _
            linarith
          have : max 0 T / aR ≤ max 1 (max 0 T / aR) := le_max_right _ _
          linarith
      · rintro ⟨⟨hzΩ, _⟩, hGT⟩; exact ⟨hzΩ, hGT⟩
    rw [hsub]
    have hKcpt := hΦ_cpt M
    refine hKcpt.of_isClosed_subset ?_ (fun _ hz => hz.1)
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    by_cases hzK : z ∈ {w ∈ Ω | Φ w ≤ M}
    · have hgt : T < G z := by by_contra hle; push Not at hle; exact hz ⟨hzK, hle⟩
      have hGc : ContinuousAt G z := hG_sm.continuousOn.continuousAt (hΩ.mem_nhds hzK.1)
      filter_upwards [hGc.eventually (Ioi_mem_nhds hgt)] with w hw hmem
      exact not_le_of_gt hw hmem.2
    · filter_upwards [hKcpt.isClosed.isOpen_compl.mem_nhds hzK] with w hw hmem
      exact hw hmem.1
  -- Step 3: Bound max(2 ψ, 2 ∑ |∂_j ψ|^2) on compact {z ∈ Ω | G z ≤ R^2 + j + 2}
  have hdelψ_cont : ContinuousOn (fun z => max (2 * ψ z) (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2)) Ω := by
    have hψc : ContDiffOn ℝ 2 (fun w => (ψ w : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp (hψ_sm.of_le two_le_infty) (mapsTo_univ _ _)
    have hfd := hψc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have hsum : ContinuousOn (fun z => ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) Ω := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      have hj : ContinuousOn (delCoeff j (fun w => (ψ w : ℂ))) Ω :=
        (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
          (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
      exact hj.norm.pow 2
    have h1 : ContinuousOn (fun z => 2 * ψ z) Ω := continuousOn_const.mul hψ_sm.continuousOn
    have h2 : ContinuousOn (fun z => 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) Ω :=
      continuousOn_const.mul hsum
    exact h1.sup h2
  have hDj_ex : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ z ∈ {w ∈ Ω | G w ≤ R ^ 2 + (j : ℝ) + 2},
        max (2 * ψ z) (2 * ∑ i : Fin n, ‖delCoeff i (fun w => (ψ w : ℂ)) z‖ ^ 2) ≤ D :=
    fun j => exists_nonneg_bound_on_compact (hG_cpt _) (hdelψ_cont.mono fun _ hz => hz.1)
  choose D hD_nn hD_le using hDj_ex
  -- Define χ = mkConvex (R^2) cχ and φ(z) = ‖z‖^2 + χ(G z)
  let cχ : ℕ → ℝ := fun j => Real.exp 1 * D j
  have hcχ_nn : ∀ j, 0 ≤ cχ j := fun j => mul_nonneg (Real.exp_pos 1).le (hD_nn j)
  let χ : ℝ → ℝ := mkConvex (R ^ 2) cχ
  let φ : E n → ℝ := fun z => ‖z‖ ^ 2 + χ (G z)
  have hφ_sm : ContDiffOn ℝ ∞ φ Ω :=
    hnorm_sm.contDiffOn.add ((contDiff_mkConvex _ _).comp_contDiffOn hG_sm)
  -- Check Levi form of G: levi G z v ≥ 4 * ‖v‖^2
  have hlevi_norm : ∀ z v : E n, levi (fun x : E n => ‖x‖ ^ 2) z v = 4 * ‖v‖ ^ 2 := by
    intro z v
    let _ : InnerProductSpace ℝ (E n) := InnerProductSpace.rclikeToReal ℂ (E n)
    have h1 : ∀ w : E n, fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w = (2 : ℝ) • innerSL ℝ w := by
      intro w
      have hd : HasFDerivAt (fun x : E n => @inner ℝ (E n) _ x x) ((2 : ℝ) • innerSL ℝ w) w := by
        have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
        exact h.congr_fderiv (by ext u; simp [two_mul, real_inner_comm])
      have hsq : (fun x : E n => ‖x‖ ^ 2) = fun x : E n => @inner ℝ (E n) _ x x := by
        funext x; exact (real_inner_self_eq_norm_sq x).symm
      rw [hsq, hd.fderiv]
    have h2 : ∀ u : E n, fderiv ℝ (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w u) z u = 2 * ‖u‖ ^ 2 := by
      intro u
      have hfun : (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w u) =
          fun w : E n => ((2 : ℝ) • innerSL ℝ u) w := by
        funext w; rw [h1 w]; simp [real_inner_comm]
      rw [hfun, ContinuousLinearMap.fderiv]
      simp
    rw [levi, h2 v, h2 (Complex.I • v), norm_smul, Complex.norm_I, one_mul]
    ring
  have hlevi_G : ∀ z ∈ Ω, ∀ v : E n, 4 * ‖v‖ ^ 2 ≤ levi G z v := by
    intro z hz v
    have h1 : levi G z v = levi Φm z v + levi (fun x : E n => ‖x‖ ^ 2) z v :=
      levi_add hΩ (hΦm_sm.of_le two_le_infty) (hnorm_sm.of_le two_le_infty).contDiffOn hz v
    have h2 : levi Φm z v = (aR * Real.exp 1) * levi (fun w => hConvex (Φ w - (m : ℝ))) z v :=
      levi_const_mul hΩ (aR * Real.exp 1)
        ((contDiff_hConvex.of_le two_le_infty).comp_contDiffOn ((hΦ.of_le two_le_infty).sub contDiffOn_const)) hz v
    have h3 : 0 ≤ levi (fun w => hConvex (Φ w - (m : ℝ))) z v := by
      have hΦsub_sm : ContDiffOn ℝ 2 (fun w => Φ w - (m : ℝ)) Ω :=
        (hΦ.of_le two_le_infty).sub contDiffOn_const
      have hcomp := levi_comp_at hΩ hΦsub_sm hz
        (contDiff_hConvex.contDiffAt.of_le two_le_infty) v
      have hΦsub_levi : levi (fun w => Φ w - (m : ℝ)) z v = levi Φ z v := by
        have hrew : (fun w => Φ w - (m : ℝ)) = fun w => Φ w + (-(m : ℝ)) := by funext w; ring
        rw [hrew, levi_add hΩ (hΦ.of_le two_le_infty) contDiffOn_const hz v]
        have hc0 : levi (fun _ : E n => -(m : ℝ)) z v = 0 := by simp [levi]
        rw [hc0, add_zero]
      change 0 ≤ levi (hConvex ∘ fun w => Φ w - (m : ℝ)) z v
      rw [hcomp, hΦsub_levi]
      exact add_nonneg (mul_nonneg (deriv_hConvex_nonneg _) (hΦ_levi z hz v))
        (mul_nonneg (deriv2_hConvex_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [h1, h2, hlevi_norm z v]
    have hΦm_nn : 0 ≤ (aR * Real.exp 1) * levi (fun w => hConvex (Φ w - (m : ℝ))) z v :=
      mul_nonneg (by positivity) h3
    linarith
  -- Assemble all required properties of (ψ, φ)!
  refine ⟨ψ, φ, hψ_sm, hφ_sm, hψ_nn, ?_, ?_, hψ_dbar, ?_⟩
  · -- ψ = 0 and φ = ‖z‖^2 on {Φ ≤ m}
    intro z hz hle
    refine ⟨hψ_zero z hz (by linarith), ?_⟩
    have hχ0 : χ (G z) = 0 := mkConvex_eq_zero cχ (hG_le_R2 z hz hle)
    simp [φ, hχ0]
  · -- ‖z‖^2 + 2 ψ ≤ φ on Ω
    intro z hz
    dsimp only [φ]
    by_cases hle : Φ z ≤ (m : ℝ) + 1
    · rw [hψ_zero z hz hle, mul_zero, add_zero]
      linarith [mkConvex_nonneg (R ^ 2) hcχ_nn (G z)]
    · push Not at hle
      have hGaR : R ^ 2 + 1 ≤ G z := hG_ge_aR z hz hle.le
      let j : ℕ := Nat.floor (G z - (R ^ 2 + 1))
      have hj_le : (j : ℝ) ≤ G z - (R ^ 2 + 1) := Nat.floor_le (by linarith)
      have hj_gt : G z - (R ^ 2 + 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hG_bound : G z ≤ R ^ 2 + (j : ℝ) + 2 := by linarith
      have hD_bound : 2 * ψ z ≤ D j := le_trans (le_max_left _ _) (hD_le j z ⟨hz, hG_bound⟩)
      have hχ_ge : D j ≤ χ (G z) := by
        have h1 := mkConvex_ge_term (R ^ 2) hcχ_nn j (t := G z) (by linarith)
        have h2 : cχ j * Real.exp (-1) = D j := by
          simp only [cχ]
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      linarith
  · -- Levi lower bound: (1 + 2 ∑ |∂_i ψ|^2) ‖v‖^2 ≤ levi φ z v / 4
    intro z hz v
    have h1 : levi φ z v = levi (fun x : E n => ‖x‖ ^ 2) z v + levi (χ ∘ G) z v :=
      levi_add hΩ (hnorm_sm.of_le two_le_infty).contDiffOn
        (((contDiff_mkConvex _ _).of_le two_le_infty).comp_contDiffOn (hG_sm.of_le two_le_infty)) hz v
    have h2 : levi (χ ∘ G) z v = deriv χ (G z) * levi G z v +
        deriv (deriv χ) (G z) * ((fderiv ℝ G z v) ^ 2 + (fderiv ℝ G z (Complex.I • v)) ^ 2) :=
      levi_comp_at hΩ (hG_sm.of_le two_le_infty) hz ((contDiff_mkConvex _ _).contDiffAt.of_le two_le_infty) v
    have hlevi_lb : (1 + deriv χ (G z)) * ‖v‖ ^ 2 ≤ levi φ z v / 4 := by
      rw [h1, hlevi_norm z v, h2]
      have hχ1 : 0 ≤ deriv χ (G z) := deriv_mkConvex_nonneg _ hcχ_nn _
      have hχ2 : 0 ≤ deriv (deriv χ) (G z) := deriv2_mkConvex_nonneg _ hcχ_nn _
      have hsq : 0 ≤ (fderiv ℝ G z v) ^ 2 + (fderiv ℝ G z (Complex.I • v)) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hG4 := hlevi_G z hz v
      have hmul : deriv χ (G z) * (4 * ‖v‖ ^ 2) ≤ deriv χ (G z) * levi G z v :=
        mul_le_mul_of_nonneg_left hG4 hχ1
      have hterm2 : 0 ≤ deriv (deriv χ) (G z) * ((fderiv ℝ G z v) ^ 2 + (fderiv ℝ G z (Complex.I • v)) ^ 2) :=
        mul_nonneg hχ2 hsq
      linarith
    have hderiv_ge : 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2 ≤ deriv χ (G z) := by
      by_cases hle : Φ z ≤ (m : ℝ) + 1
      · -- μ'(t) = 0 for t ≤ m + 1, so fderiv ℝ ψ z = 0!
        have hμ'_zero : deriv μ (Φ z) = 0 := by
          have h1 : deriv μ (Φ z) =
              ∑ j ∈ Finset.range 1, cψ j * deriv hConvex (Φ z - (((m : ℝ) + 1) + (j : ℝ))) :=
            deriv_mkConvex_eq ((m : ℝ) + 1) cψ (N := 1) (by push_cast; linarith)
          rw [h1]
          simp [deriv_hConvex_nonpos (by linarith : Φ z - ((m : ℝ) + 1) ≤ 0)]
        have hψ_fderiv : fderiv ℝ (fun w => (ψ w : ℂ)) z = 0 := by
          have hΦd : DifferentiableAt ℝ Φ z := (hΦ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
          have hμd : HasDerivAt μ 0 (Φ z) := by
            rw [← hμ'_zero]
            exact ((contDiff_mkConvex _ _).differentiable (by simp) _).hasDerivAt
          have hcomp : HasFDerivAt ψ ((0 : ℝ) • fderiv ℝ Φ z) z := hμd.comp_hasFDerivAt z hΦd.hasFDerivAt
          have hcomp0 : HasFDerivAt ψ (0 : E n →L[ℝ] ℝ) z := by simpa using hcomp
          have hc : HasFDerivAt (fun w => (ψ w : ℂ)) (Complex.ofRealCLM.comp (0 : E n →L[ℝ] ℝ)) z :=
            Complex.ofRealCLM.hasFDerivAt.comp z hcomp0
          simpa using hc.fderiv
        have hsum0 : (∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [delCoeff, hψ_fderiv]
        rw [hsum0, mul_zero]
        exact deriv_mkConvex_nonneg _ hcχ_nn _
      · push Not at hle
        have hGaR : R ^ 2 + 1 ≤ G z := hG_ge_aR z hz hle.le
        let j : ℕ := Nat.floor (G z - (R ^ 2 + 1))
        have hj_le : (j : ℝ) ≤ G z - (R ^ 2 + 1) := Nat.floor_le (by linarith)
        have hj_gt : G z - (R ^ 2 + 1) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hG_bound : G z ≤ R ^ 2 + (j : ℝ) + 2 := by linarith
        have hD_bound : 2 * ∑ i : Fin n, ‖delCoeff i (fun w => (ψ w : ℂ)) z‖ ^ 2 ≤ D j :=
          le_trans (le_max_right _ _) (hD_le j z ⟨hz, hG_bound⟩)
        have hχ'_ge : D j ≤ deriv χ (G z) := by
          have h1 := deriv_mkConvex_ge_term (R ^ 2) hcχ_nn j (t := G z) (by linarith)
          have h2 : cχ j * Real.exp (-1) = D j := by
            simp only [cχ]
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
        linarith
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)) hlevi_lb

end S3

namespace S4
open Set MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate BigOperators Classical Convolution Pointwise

open OMA.S_arxiv_2504_03562

private noncomputable def eVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℂ)
private noncomputable def fVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (Complex.I : ℂ)

private noncomputable def delCoeff {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) : ℂ :=
  (fderiv ℝ φ z (eVec j) - Complex.I * fderiv ℝ φ z (fVec j)) / 2

private lemma dbarCoeff_eq {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) :
    dbarCoeff j φ z = (fderiv ℝ φ z (eVec j) + Complex.I * fderiv ℝ φ z (fVec j)) / 2 := rfl

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/- ## Section 4A: Normalized smooth mollifiers on `E n` and $L^2$ convergence -/

/-- Explicit smooth radial bump supported in `closedBall 0 ε` and equal to `1` on `closedBall 0 (ε/2)`. -/
private noncomputable def rawBump {n : ℕ} (ε : ℝ) (x : E n) : ℝ :=
  1 - Real.smoothTransition (4 * ‖x‖ ^ 2 / ε ^ 2 - 1)

private lemma contDiff_norm_sq_En {n : ℕ} : ContDiff ℝ ∞ (fun x : E n => ‖x‖ ^ 2) := by
  let _ : InnerProductSpace ℝ (E n) := InnerProductSpace.rclikeToReal ℂ (E n)
  have hsq : (fun x : E n => ‖x‖ ^ 2) = fun x => @inner ℝ (E n) _ x x := by
    funext x; exact (real_inner_self_eq_norm_sq x).symm
  rw [hsq]
  exact contDiff_id.inner ℝ contDiff_id

private lemma rawBump_contDiff {n : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (rawBump (n := n) ε) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_norm_sq_En).div_const (ε ^ 2)).sub contDiff_const))

private lemma rawBump_nonneg {n : ℕ} (ε : ℝ) (x : E n) : 0 ≤ rawBump ε x := by
  dsimp only [rawBump]
  linarith [Real.smoothTransition.le_one (x := 4 * ‖x‖ ^ 2 / ε ^ 2 - 1)]

private lemma rawBump_eq_one_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : E n} (hx : ‖x‖ ≤ ε / 2) :
    rawBump ε x = 1 := by
  dsimp only [rawBump]
  have h1 : 4 * ‖x‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 4 * ‖x‖ ^ 2 / ε ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma rawBump_eq_zero_of_ge {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : E n} (hx : ε ≤ ‖x‖) :
    rawBump ε x = 0 := by
  dsimp only [rawBump]
  have h1 : 2 * ε ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
  have h2 : 2 ≤ 4 * ‖x‖ ^ 2 / ε ^ 2 := (le_div_iff₀ (by positivity)).mpr h1
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma rawBump_tsupport_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (rawBump (n := n) ε) ⊆ Metric.closedBall (0 : E n) ε := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (rawBump_eq_zero_of_ge hε hgt.le)

private lemma rawBump_hasCompactSupport {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (rawBump (n := n) ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) ε)
    (subset_trans (subset_tsupport _) (rawBump_tsupport_subset hε))

private lemma rawBump_integral_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ x : E n, rawBump ε x := by
  have hint : Integrable (rawBump (n := n) ε) (volume : Measure (E n)) :=
    (rawBump_contDiff ε).continuous.integrable_of_hasCompactSupport (rawBump_hasCompactSupport hε)
  let B : Set (E n) := Metric.ball (0 : E n) (ε / 2)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_ball_self (half_pos hε)⟩
  have hB_pos : 0 < volume.real B := by
    have h1 : volume B ≠ 0 := (hB_open.measure_pos volume hB_ne).ne'
    have h2 : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top).ne
    exact ENNReal.toReal_pos h1 h2
  have hB_int : Integrable (B.indicator (fun _ => (1 : ℝ))) (volume : Measure (E n)) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      measure_closedBall_lt_top).ne)).integrable_indicator hB_open.measurableSet
  have hle : ∀ x : E n, B.indicator (fun _ => (1 : ℝ)) x ≤ rawBump ε x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      simp only [B, Metric.mem_ball, dist_zero_right] at hx
      rw [rawBump_eq_one_of_le hε hx.le]
    · rw [Set.indicator_of_notMem hx]; exact rawBump_nonneg ε x
  calc (0 : ℝ) < volume.real B := hB_pos
    _ = ∫ x : E n, B.indicator (fun _ => (1 : ℝ)) x := by
        rw [integral_indicator hB_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x : E n, rawBump ε x := integral_mono hB_int hint hle

private noncomputable def mollKernel {n : ℕ} {ε : ℝ} (_hε : 0 < ε) (x : E n) : ℝ :=
  rawBump ε x / ∫ y : E n, rawBump ε y

private lemma mollKernel_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : E n) :
    0 ≤ mollKernel (n := n) hε x :=
  div_nonneg (rawBump_nonneg ε x) (rawBump_integral_pos hε).le

private lemma mollKernel_integral {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E n, mollKernel (n := n) hε x = 1 := by
  simp only [mollKernel, integral_div]
  exact div_self (rawBump_integral_pos hε).ne'

private lemma mollKernel_contDiff {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollKernel (n := n) hε) :=
  (rawBump_contDiff ε).div_const _

private lemma mollKernel_hasCompactSupport {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollKernel (n := n) hε) :=
  HasCompactSupport.of_support_subset_isCompact (rawBump_hasCompactSupport hε) fun x hx =>
    subset_tsupport _ fun h0 => hx (by simp [mollKernel, h0])

private lemma mollKernel_tsupport_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollKernel (n := n) hε) ⊆ Metric.closedBall (0 : E n) ε := by
  refine subset_trans (closure_mono fun x hx => ?_) (rawBump_tsupport_subset hε)
  exact fun h0 => hx (by simp [mollKernel, h0])

private lemma mollKernel_eq_zero_of_gt {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : E n} (hx : ε < ‖x‖) :
    mollKernel hε x = 0 := by
  by_contra hne
  have hmem : x ∈ Metric.closedBall (0 : E n) ε :=
    mollKernel_tsupport_subset hε (subset_tsupport _ hne)
  simp only [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

private lemma mollKernel_integrable {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollKernel hε) (volume : Measure (E n)) :=
  (mollKernel_contDiff hε).continuous.integrable_of_hasCompactSupport (mollKernel_hasCompactSupport hε)

/-- Smooth mollification of `f : E n → ℂ` with radius `ε > 0`. -/
private noncomputable def mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) (f : E n → ℂ) : E n → ℂ :=
  (mollKernel hε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure (E n))] f

private lemma mollify_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε) (f : E n → ℂ) (x : E n) :
    mollify hε f x = ∫ t : E n, (mollKernel hε t : ℂ) * f (x - t) := by
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

private lemma mollify_apply_swap {n : ℕ} {ε : ℝ} (hε : 0 < ε) (f : E n → ℂ) (x : E n) :
    mollify hε f x = ∫ t : E n, (mollKernel hε (x - t) : ℂ) * f t := by
  simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

private lemma mollify_sub {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f g : E n → ℂ}
    (hf : MemLp f 2 (volume : Measure (E n))) (hg : MemLp g 2 (volume : Measure (E n))) (x : E n) :
    mollify hε (fun y => f y - g y) x = mollify hε f x - mollify hε g x := by
  have hρL2 : MemLp (fun t => (mollKernel hε t : ℂ)) 2 (volume : Measure (E n)) :=
    (Complex.ofRealCLM.continuous.comp (mollKernel_contDiff hε).continuous).memLp_of_hasCompactSupport
      (mollKernel_hasCompactSupport hε |>.comp_left Complex.ofReal_zero)
  have htr : ∀ {u : E n → ℂ}, MemLp u 2 (volume : Measure (E n)) →
      Integrable (fun t => (mollKernel hε t : ℂ) * u (x - t)) (volume : Measure (E n)) := by
    intro u hu
    have hu_shift : MemLp (fun t => u (x - t)) 2 (volume : Measure (E n)) :=
      hu.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure (E n)) x)
    exact hρL2.integrable_mul hu_shift
  simp only [mollify_apply, mul_sub]
  exact integral_sub (htr hf) (htr hg)

private lemma contDiff_mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ}
    (hf : LocallyIntegrable f (volume : Measure (E n))) :
    ContDiff ℝ ∞ (mollify hε f) :=
  (mollKernel_hasCompactSupport hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollKernel_contDiff hε) hf

private lemma fderiv_mollify_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ}
    (hf : LocallyIntegrable f (volume : Measure (E n))) (x v : E n) :
    fderiv ℝ (mollify hε f) x v =
      ∫ t : E n, ((fderiv ℝ (mollKernel hε) (x - t) v : ℝ) : ℂ) * f t := by
  have hfd := (mollKernel_hasCompactSupport hε).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((mollKernel_contDiff hε).of_le one_le_infty) hf x
  have hev := congrArg (fun L => L v) hfd.fderiv
  unfold mollify
  rw [hev, convolution_eq_swap]
  have hint : Integrable (fun t : E n =>
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (E n)
        (fderiv ℝ (mollKernel hε) (x - t))) (f t)) (volume : Measure (E n)) := by
    have hce : ConvolutionExistsAt (fderiv ℝ (mollKernel hε)) f x
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (E n)) volume := by
      have hsupp : HasCompactSupport (fderiv ℝ (mollKernel (n := n) hε)) :=
        HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport (n := n) hε) fun z hz => by
          by_contra hnot
          have hzero : mollKernel (n := n) hε =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          exact hz (by rw [hzero.fderiv_eq]; simp)
      exact hsupp.convolutionExists_left _ ((mollKernel_contDiff hε).continuous_fderiv (by simp)) hf x
    exact hce.integrable_swap
  have hcomm := (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hint
  change (ContinuousLinearMap.apply ℝ ℂ v)
    (∫ t : E n, ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL (E n)
      (fderiv ℝ (mollKernel hε) (x - t))) (f t)) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ContinuousLinearMap.precompL_apply, Complex.real_smul]

private lemma dbarCoeff_mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ}
    (hf : LocallyIntegrable f (volume : Measure (E n))) (j : Fin n) (x : E n) :
    dbarCoeff j (mollify hε f) x =
      ∫ t : E n, dbarCoeff j (fun y => (mollKernel hε y : ℂ)) (x - t) * f t := by
  have hsupp_dir : ∀ v : E n, HasCompactSupport (fun y => ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ)) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport hε) fun z hz => by
      by_contra hnot
      have hzero : mollKernel hε =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ (mollKernel hε) z = 0 := by rw [hzero.fderiv_eq]; simp
      exact hz (by simp [hfd])
  have hcont_dir : ∀ v : E n, Continuous (fun y => ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ)) := fun v =>
    Complex.ofRealCLM.continuous.comp
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp ((mollKernel_contDiff hε).continuous_fderiv (by simp)))
  have hint_dir : ∀ v : E n,
      Integrable (fun t : E n => ((fderiv ℝ (mollKernel hε) (x - t) v : ℝ) : ℂ) * f t) (volume : Measure (E n)) := fun v => by
    have hce := (hsupp_dir v).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) (hcont_dir v) hf x
    simpa [ContinuousLinearMap.mul_apply'] using hce.integrable_swap
  have hfderiv_c : ∀ y v : E n,
      fderiv ℝ (fun z => (mollKernel hε z : ℂ)) y v = ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ) := fun y v => by
    have h := Complex.ofRealCLM.hasFDerivAt.comp y ((mollKernel_contDiff hε).differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ mollKernel hε) y v = _
    rw [h.fderiv]; rfl
  rw [dbarCoeff_eq, fderiv_mollify_apply hε hf x (eVec j), fderiv_mollify_apply hε hf x (fVec j),
    ← integral_const_mul, ← integral_add (hint_dir (eVec j)) ((hint_dir (fVec j)).const_mul _),
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [dbarCoeff_eq, hfderiv_c]
  ring

private lemma delCoeff_mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ}
    (hf : LocallyIntegrable f (volume : Measure (E n))) (j : Fin n) (x : E n) :
    delCoeff j (mollify hε f) x =
      ∫ t : E n, delCoeff j (fun y => (mollKernel hε y : ℂ)) (x - t) * f t := by
  have hsupp_dir : ∀ v : E n, HasCompactSupport (fun y => ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ)) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport hε) fun z hz => by
      by_contra hnot
      have hzero : mollKernel hε =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ (mollKernel hε) z = 0 := by rw [hzero.fderiv_eq]; simp
      exact hz (by simp [hfd])
  have hcont_dir : ∀ v : E n, Continuous (fun y => ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ)) := fun v =>
    Complex.ofRealCLM.continuous.comp
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp ((mollKernel_contDiff hε).continuous_fderiv (by simp)))
  have hint_dir : ∀ v : E n,
      Integrable (fun t : E n => ((fderiv ℝ (mollKernel hε) (x - t) v : ℝ) : ℂ) * f t) (volume : Measure (E n)) := fun v => by
    have hce := (hsupp_dir v).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) (hcont_dir v) hf x
    simpa [ContinuousLinearMap.mul_apply'] using hce.integrable_swap
  have hfderiv_c : ∀ y v : E n,
      fderiv ℝ (fun z => (mollKernel hε z : ℂ)) y v = ((fderiv ℝ (mollKernel hε) y v : ℝ) : ℂ) := fun y v => by
    have h := Complex.ofRealCLM.hasFDerivAt.comp y ((mollKernel_contDiff hε).differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ mollKernel hε) y v = _
    rw [h.fderiv]; rfl
  rw [delCoeff, fderiv_mollify_apply hε hf x (eVec j), fderiv_mollify_apply hε hf x (fVec j),
    ← integral_const_mul, ← integral_sub (hint_dir (eVec j)) ((hint_dir (fVec j)).const_mul _),
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [delCoeff, hfderiv_c]
  ring

/-- Young's L² inequality for mollification: ∫ ‖mollify ε f‖² ≤ ∫ ‖f‖². -/
private lemma young_L2_mollify {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : E n → ℂ}
    (hf : MemLp f 2 (volume : Measure (E n))) :
    Integrable (fun x : E n => ‖mollify hε f x‖ ^ 2) (volume : Measure (E n)) ∧
    (∫ x : E n, ‖mollify hε f x‖ ^ 2) ≤ ∫ x : E n, ‖f x‖ ^ 2 := by
  have hρ_nn : ∀ t : E n, 0 ≤ mollKernel hε t := mollKernel_nonneg hε
  have hρ_int : Integrable (mollKernel hε) (volume : Measure (E n)) := mollKernel_integrable hε
  have hf2_int : Integrable (fun x : E n => ‖f x‖ ^ 2) (volume : Measure (E n)) := hf.norm.integrable_sq
  -- Pointwise Jensen / Cauchy-Schwarz bound: ‖(ρ ⋆ f) x‖^2 ≤ ∫ t, ρ t * ‖f (x - t)‖^2
  have hpt : ∀ x : E n, ‖mollify hε f x‖ ^ 2 ≤ ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2 := by
    intro x
    have hf_shift : MemLp (fun t => f (x - t)) 2 (volume : Measure (E n)) :=
      hf.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure (E n)) x)
    have hρ_bdd : ∃ C : ℝ, ∀ t : E n, mollKernel (n := n) hε t ≤ C := by
      obtain ⟨C, hC⟩ := (mollKernel_contDiff (n := n) hε).continuous.bounded_above_of_compact_support
        (mollKernel_hasCompactSupport (n := n) hε)
      exact ⟨C, fun t => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC t)⟩
    obtain ⟨C, hC⟩ := hρ_bdd
    have hprod_int : Integrable (fun t => mollKernel hε t * ‖f (x - t)‖ ^ 2) (volume : Measure (E n)) := by
      refine hf_shift.norm.integrable_sq.const_mul (max 0 C) |>.mono'
        ((hρ_int.aestronglyMeasurable).mul hf_shift.norm.integrable_sq.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_trans (hC t) (le_max_right _ _)) (sq_nonneg _)
    have hA_L2 : MemLp (fun t : E n => Real.sqrt (mollKernel hε t)) 2 (volume : Measure (E n)) := by
      refine ⟨(Real.continuous_sqrt.comp (mollKernel_contDiff hε).continuous).aestronglyMeasurable, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have heq : (fun t : E n => ‖Real.sqrt (mollKernel hε t)‖ₑ ^ ENNReal.toReal (2 : ENNReal)) =
          fun t : E n => ENNReal.ofReal (mollKernel hε t) := by
        funext t
        rw [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hρ_nn t)]
      rw [heq]
      simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρ_nn)] using hρ_int.hasFiniteIntegral
    have hB_L2 : MemLp (fun t : E n => Real.sqrt (mollKernel hε t) * ‖f (x - t)‖) 2 (volume : Measure (E n)) := by
      refine ⟨(Real.continuous_sqrt.comp (mollKernel_contDiff hε).continuous).aestronglyMeasurable.mul
        hf_shift.aestronglyMeasurable.norm, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have heq : (fun t : E n => ‖Real.sqrt (mollKernel hε t) * ‖f (x - t)‖‖ₑ ^ ENNReal.toReal (2 : ENNReal)) =
          fun t : E n => ENNReal.ofReal (mollKernel hε t * ‖f (x - t)‖ ^ 2) := by
        funext t
        have hnn : 0 ≤ Real.sqrt (mollKernel hε t) * ‖f (x - t)‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        rw [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal hnn, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow hnn, mul_pow, Real.sq_sqrt (hρ_nn t)]
      rw [heq]
      simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => mul_nonneg (hρ_nn t) (sq_nonneg _))]
        using hprod_int.hasFiniteIntegral
    have hcs : (∫ t : E n, mollKernel hε t * ‖f (x - t)‖) ^ 2 ≤
        (∫ t : E n, mollKernel hε t) * (∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2) := by
      -- Prove via quadratic discriminant: for all s : ℝ, 0 ≤ ∫ (s * √ρ - √ρ * ‖f‖)^2
      have hquad : ∀ s : ℝ,
          0 ≤ s ^ 2 * (∫ t : E n, mollKernel hε t) -
              2 * s * (∫ t : E n, mollKernel hε t * ‖f (x - t)‖) +
              (∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2) := by
        intro s
        have hmid_int : Integrable (fun t => mollKernel hε t * ‖f (x - t)‖) (volume : Measure (E n)) := by
          have := hA_L2.integrable_mul hB_L2
          refine this.congr (Eventually.of_forall fun t => ?_)
          dsimp only [Pi.mul_apply]
          rw [← mul_assoc, Real.mul_self_sqrt (hρ_nn t)]
        have hcomb : (fun t => (s * Real.sqrt (mollKernel hε t) - Real.sqrt (mollKernel hε t) * ‖f (x - t)‖) ^ 2) =
            fun t => s ^ 2 * mollKernel hε t - 2 * s * (mollKernel hε t * ‖f (x - t)‖) +
              mollKernel hε t * ‖f (x - t)‖ ^ 2 := by
          funext t
          have hsq : Real.sqrt (mollKernel hε t) ^ 2 = mollKernel hε t := Real.sq_sqrt (hρ_nn t)
          calc (s * Real.sqrt (mollKernel hε t) - Real.sqrt (mollKernel hε t) * ‖f (x - t)‖) ^ 2
              = s ^ 2 * Real.sqrt (mollKernel hε t) ^ 2 -
                  2 * s * (Real.sqrt (mollKernel hε t) ^ 2 * ‖f (x - t)‖) +
                  Real.sqrt (mollKernel hε t) ^ 2 * ‖f (x - t)‖ ^ 2 := by ring
            _ = _ := by rw [hsq]
        have hnn : 0 ≤ ∫ t : E n, (s * Real.sqrt (mollKernel hε t) - Real.sqrt (mollKernel hε t) * ‖f (x - t)‖) ^ 2 :=
          integral_nonneg fun t => sq_nonneg _
        have h12 : Integrable (fun t : E n => s ^ 2 * mollKernel hε t - 2 * s * (mollKernel hε t * ‖f (x - t)‖)) volume :=
          (hρ_int.const_mul (s ^ 2)).sub (hmid_int.const_mul (2 * s))
        rw [hcomb, integral_add h12 hprod_int,
          integral_sub (hρ_int.const_mul (s ^ 2)) (hmid_int.const_mul (2 * s)),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      have h1 := hquad (∫ t : E n, mollKernel hε t * ‖f (x - t)‖)
      rw [mollKernel_integral hε] at h1 ⊢
      nlinarith
    rw [mollKernel_integral hε, one_mul] at hcs
    have hnorm_le : ‖mollify hε f x‖ ≤ ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ := by
      rw [mollify_apply]
      calc ‖∫ t : E n, (mollKernel hε t : ℂ) * f (x - t)‖
          ≤ ∫ t : E n, ‖(mollKernel hε t : ℂ) * f (x - t)‖ := norm_integral_le_integral_norm _
        _ = ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_nn t)]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcs
  -- Integrate RHS directly via Integrable.integrable_convolution + integral_convolution!
  have hRHS_eq : (fun x : E n => ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2) =
      (mollKernel hε) ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure (E n))] (fun y : E n => ‖f y‖ ^ 2) := by
    funext x; simp [convolution_def]
  have hRHS_int : Integrable (fun x : E n => ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2) (volume : Measure (E n)) := by
    rw [hRHS_eq]
    exact hρ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf2_int
  have hLHS_int : Integrable (fun x : E n => ‖mollify hε f x‖ ^ 2) (volume : Measure (E n)) := by
    have hcont : Continuous (mollify hε f) := (contDiff_mollify hε (hf.locallyIntegrable (by norm_num))).continuous
    refine hRHS_int.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hLHS_int, ?_⟩
  calc ∫ x : E n, ‖mollify hε f x‖ ^ 2
      ≤ ∫ x : E n, ∫ t : E n, mollKernel hε t * ‖f (x - t)‖ ^ 2 :=
        integral_mono hLHS_int hRHS_int hpt
    _ = ∫ x : E n, ((mollKernel hε) ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure (E n))] (fun y : E n => ‖f y‖ ^ 2)) x := by
        rw [hRHS_eq]
    _ = (∫ t : E n, mollKernel hε t) * (∫ x : E n, ‖f x‖ ^ 2) := by
        simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hρ_int hf2_int
    _ = ∫ x : E n, ‖f x‖ ^ 2 := by rw [mollKernel_integral hε, one_mul]

/-- L² convergence of mollification as radius ε → 0 along any positive sequence tending to 0. -/
private lemma tendsto_mollify_L2 {n : ℕ} {f : E n → ℂ} (hf : MemLp f 2 (volume : Measure (E n)))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x : E n, ‖mollify (hε_pos k) f x - f x‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Approximate f in L² by continuous compactly supported g
  have hf_rpow : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume : Measure (E n)) := by simpa using hf
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    hf_rpow.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (ε := δ / 18) (by positivity)
  have hg_L2 : MemLp g 2 (volume : Measure (E n)) := by simpa using hg_mem
  have hg_sq : (∫ x : E n, ‖f x - g x‖ ^ 2) ≤ δ / 18 := by
    simpa [Real.rpow_two] using hg_dist
  -- g is uniformly continuous and supported in closedBall 0 R
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : E n)
  let B : Set (E n) := Metric.closedBall (0 : E n) (R + 1)
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  let V : ℝ := volume.real B
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hη_pos : 0 < Real.sqrt (δ / (6 * (V + 1))) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hη_pos
  -- Choose N so ε k < min 1 r for k ≥ N
  have hmin_pos : 0 < min 1 r := lt_min one_pos hr_pos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim (min 1 r) hmin_pos
  refine ⟨N, fun k hk => ?_⟩
  have hεk_lt : ε k < min 1 r := by
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at this
    exact this
  have hεk_le1 : ε k ≤ 1 := le_of_lt (lt_of_lt_of_le hεk_lt (min_le_left _ _))
  have hεk_ltr : ε k < r := lt_of_lt_of_le hεk_lt (min_le_right _ _)
  -- Bound ‖mollify g - g‖^2 ≤ δ / 6
  have hg_moll_pt : ∀ x : E n, ‖mollify (hε_pos k) g x - g x‖ ≤ Real.sqrt (δ / (6 * (V + 1))) := by
    intro x
    have hgx : g x = ∫ t : E n, (mollKernel (hε_pos k) t : ℂ) * g x := by
      rw [integral_mul_const, integral_complex_ofReal, mollKernel_integral (hε_pos k), Complex.ofReal_one, one_mul]
    rw [mollify_apply, hgx, ← integral_sub]
    · calc ‖∫ t : E n, ((mollKernel (hε_pos k) t : ℂ) * g (x - t) - (mollKernel (hε_pos k) t : ℂ) * g x)‖
          ≤ ∫ t : E n, ‖(mollKernel (hε_pos k) t : ℂ) * (g (x - t) - g x)‖ := by
            simpa [mul_sub] using norm_integral_le_integral_norm
              (fun t => (mollKernel (hε_pos k) t : ℂ) * (g (x - t) - g x))
        _ ≤ ∫ t : E n, mollKernel (hε_pos k) t * Real.sqrt (δ / (6 * (V + 1))) := by
            refine integral_mono ?_ ((mollKernel_integrable (hε_pos k)).mul_const _) fun t => ?_
            · have hcont_t : Continuous (fun t => ‖(mollKernel (hε_pos k) t : ℂ) * (g (x - t) - g x)‖) :=
                ((Complex.ofRealCLM.continuous.comp (mollKernel_contDiff (hε_pos k)).continuous).mul
                  ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
              refine hcont_t.integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport (hε_pos k)) fun t ht => by
                  by_contra hnot; exact ht (by simp [image_eq_zero_of_notMem_tsupport hnot]))
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollKernel_nonneg (hε_pos k) t)]
              by_cases ht : ‖t‖ ≤ ε k
              · have hd : dist (x - t) x < r := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
                have hdist : ‖g (x - t) - g x‖ ≤ Real.sqrt (δ / (6 * (V + 1))) := by
                  rw [← dist_eq_norm]; exact (hr_uc hd).le
                exact mul_le_mul_of_nonneg_left hdist (mollKernel_nonneg (hε_pos k) t)
              · push Not at ht
                rw [mollKernel_eq_zero_of_gt (hε_pos k) ht, zero_mul, zero_mul]
        _ = Real.sqrt (δ / (6 * (V + 1))) := by
            rw [integral_mul_const, mollKernel_integral (hε_pos k), one_mul]
    · have hcont_t : Continuous (fun t => (mollKernel (hε_pos k) t : ℂ) * g (x - t)) :=
        (Complex.ofRealCLM.continuous.comp (mollKernel_contDiff (hε_pos k)).continuous).mul
          (hg_cont.comp (continuous_const.sub continuous_id))
      exact hcont_t.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (mollKernel_hasCompactSupport (hε_pos k)) fun t ht => by
          by_contra hnot; exact ht (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    · exact (Complex.ofRealCLM.integrable_comp (mollKernel_integrable (hε_pos k))).mul_const _
  have hg_moll_zero_off : ∀ x : E n, x ∉ B → mollify (hε_pos k) g x - g x = 0 := by
    intro x hx
    have hx_gt : R + 1 < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    have hgx : g x = 0 := by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : E n) R := hR (subset_tsupport g hne)
      simp only [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
    have hmg : mollify (hε_pos k) g x = 0 := by
      rw [mollify_apply]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : ‖t‖ ≤ ε k
      · have hgxt : g (x - t) = 0 := by
          by_contra hne
          have hmem : x - t ∈ Metric.closedBall (0 : E n) R := hR (subset_tsupport g hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem
          have htri : ‖x‖ - ‖t‖ ≤ ‖x - t‖ := by
            have := norm_add_le (x - t) t; simpa using this
          linarith
        simp [hgxt]
      · push Not at ht
        simp [mollKernel_eq_zero_of_gt (hε_pos k) ht]
    simp [hgx, hmg]
  have hg_moll_int : (∫ x : E n, ‖mollify (hε_pos k) g x - g x‖ ^ 2) ≤ δ / 6 := by
    let C0 : ℝ := δ / (6 * (V + 1))
    have hC0_nn : 0 ≤ C0 := by positivity
    have hdom : Integrable (B.indicator (fun _ => C0)) (volume : Measure (E n)) :=
      (integrableOn_const (C := C0) (hs := hB_fin.ne)).integrable_indicator Metric.isClosed_closedBall.measurableSet
    have hle : ∀ x : E n, ‖mollify (hε_pos k) g x - g x‖ ^ 2 ≤ B.indicator (fun _ => C0) x := by
      intro x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have h1 := hg_moll_pt x
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [Real.sq_sqrt hC0_nn] at h2
      · rw [Set.indicator_of_notMem hx, hg_moll_zero_off x hx, norm_zero, zero_pow (by norm_num)]
    have hcont_mg : Continuous (fun x => ‖mollify (hε_pos k) g x - g x‖ ^ 2) :=
      (((contDiff_mollify (hε_pos k) (hg_L2.locallyIntegrable (by norm_num))).continuous.sub hg_cont).norm).pow 2
    have hint_mg : Integrable (fun x => ‖mollify (hε_pos k) g x - g x‖ ^ 2) (volume : Measure (E n)) :=
      hdom.mono' hcont_mg.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    calc ∫ x : E n, ‖mollify (hε_pos k) g x - g x‖ ^ 2
        ≤ ∫ x : E n, B.indicator (fun _ => C0) x := integral_mono hint_mg hdom hle
      _ = V * C0 := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
      _ ≤ (V + 1) * C0 := mul_le_mul_of_nonneg_right (by linarith) hC0_nn
      _ = δ / 6 := by dsimp [C0]; field_simp [show V + 1 ≠ 0 by linarith]
  -- Combine via ‖a + b + c‖^2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) + Young L² on (f - g)
  have hY := young_L2_mollify (hε_pos k) (hf.sub hg_L2)
  have h1_int : Integrable (fun x : E n => ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2) volume := hY.1
  have h2_int : Integrable (fun x : E n => ‖mollify (hε_pos k) g x - g x‖ ^ 2) volume := by
    have hcont_mg : Continuous (fun x => ‖mollify (hε_pos k) g x - g x‖ ^ 2) :=
      (((contDiff_mollify (hε_pos k) (hg_L2.locallyIntegrable (by norm_num))).continuous.sub hg_cont).norm).pow 2
    have hsupp_mg : HasCompactSupport (fun x => ‖mollify (hε_pos k) g x - g x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun x hx => by
        by_contra hnot; exact hx (by simp [hg_moll_zero_off x hnot])
    exact hcont_mg.integrable_of_hasCompactSupport hsupp_mg
  have h3_int : Integrable (fun x : E n => ‖f x - g x‖ ^ 2) volume := (hf.sub hg_L2).norm.integrable_sq
  have hpt3 : ∀ x : E n,
      ‖mollify (hε_pos k) f x - f x‖ ^ 2 ≤
        3 * ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2 +
        3 * ‖mollify (hε_pos k) g x - g x‖ ^ 2 +
        3 * ‖f x - g x‖ ^ 2 := by
    intro x
    have hdecomp : mollify (hε_pos k) f x - f x =
        mollify (hε_pos k) (fun y => f y - g y) x + (mollify (hε_pos k) g x - g x) - (f x - g x) := by
      rw [mollify_sub (hε_pos k) hf hg_L2 x]; ring
    rw [hdecomp]
    have htri : ‖mollify (hε_pos k) (fun y => f y - g y) x + (mollify (hε_pos k) g x - g x) - (f x - g x)‖ ≤
        ‖mollify (hε_pos k) (fun y => f y - g y) x‖ + ‖mollify (hε_pos k) g x - g x‖ + ‖f x - g x‖ := by
      calc _ ≤ ‖mollify (hε_pos k) (fun y => f y - g y) x + (mollify (hε_pos k) g x - g x)‖ + ‖f x - g x‖ :=
              norm_sub_le _ _
        _ ≤ _ := by linarith [norm_add_le (mollify (hε_pos k) (fun y => f y - g y) x) (mollify (hε_pos k) g x - g x)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖mollify (hε_pos k) (fun y => f y - g y) x‖ - ‖mollify (hε_pos k) g x - g x‖),
      sq_nonneg (‖mollify (hε_pos k) (fun y => f y - g y) x‖ - ‖f x - g x‖),
      sq_nonneg (‖mollify (hε_pos k) g x - g x‖ - ‖f x - g x‖)]
  have htot_int : Integrable (fun x : E n => ‖mollify (hε_pos k) f x - f x‖ ^ 2) volume := by
    have hdom := ((h1_int.const_mul 3).add (h2_int.const_mul 3)).add (h3_int.const_mul 3)
    have hmeas : AEStronglyMeasurable (fun x => ‖mollify (hε_pos k) f x - f x‖ ^ 2) volume :=
      ((((contDiff_mollify (hε_pos k) (hf.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable).sub
        hf.aestronglyMeasurable).norm).pow 2
    exact hdom.mono' hmeas (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt3 x)
  have hle_int : (∫ x : E n, ‖mollify (hε_pos k) f x - f x‖ ^ 2) ≤
      3 * (∫ x : E n, ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2) +
      3 * (∫ x : E n, ‖mollify (hε_pos k) g x - g x‖ ^ 2) +
      3 * (∫ x : E n, ‖f x - g x‖ ^ 2) := by
    have h12_int : Integrable (fun x : E n => 3 * ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2 +
        3 * ‖mollify (hε_pos k) g x - g x‖ ^ 2) volume :=
      (h1_int.const_mul 3).add (h2_int.const_mul 3)
    have hdom : Integrable (fun x : E n => 3 * ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2 +
        3 * ‖mollify (hε_pos k) g x - g x‖ ^ 2 + 3 * ‖f x - g x‖ ^ 2) volume :=
      h12_int.add (h3_int.const_mul 3)
    have hmono := integral_mono htot_int hdom hpt3
    rw [integral_add h12_int (h3_int.const_mul 3), integral_add (h1_int.const_mul 3) (h2_int.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hY_bound : (∫ x : E n, ‖mollify (hε_pos k) (fun y => f y - g y) x‖ ^ 2) ≤ δ / 18 :=
    le_trans hY.2 hg_sq
  have hnn : 0 ≤ ∫ x : E n, ‖mollify (hε_pos k) f x - f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/- ## Section 4B: Weighted Hormander estimate via mollification and cutoff truncation -/

private lemma dbarCoeff_add {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarCoeff j (fun x => f x + g x) z = dbarCoeff j f z + dbarCoeff j g z := by
  simp only [dbarCoeff_eq, fderiv_fun_add hf hg, add_apply]; ring

private lemma delCoeff_add {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delCoeff j (fun x => f x + g x) z = delCoeff j f z + delCoeff j g z := by
  simp only [delCoeff, fderiv_fun_add hf hg, add_apply]; ring

private lemma dbarCoeff_sub {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarCoeff j (fun x => f x - g x) z = dbarCoeff j f z - dbarCoeff j g z := by
  simp only [dbarCoeff_eq, fderiv_fun_sub hf hg, sub_apply]; ring

private lemma delCoeff_sub {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delCoeff j (fun x => f x - g x) z = delCoeff j f z - delCoeff j g z := by
  simp only [delCoeff, fderiv_fun_sub hf hg, sub_apply]; ring

private lemma dbarCoeff_mul {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarCoeff j (fun x => f x * g x) z = dbarCoeff j f z * g z + f z * dbarCoeff j g z := by
  have hm := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  have hfe : fderiv ℝ (fun x => f x * g x) z (eVec j) = f z * fderiv ℝ g z (eVec j) + g z * fderiv ℝ f z (eVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (eVec j)) hm.fderiv
  have hff : fderiv ℝ (fun x => f x * g x) z (fVec j) = f z * fderiv ℝ g z (fVec j) + g z * fderiv ℝ f z (fVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (fVec j)) hm.fderiv
  simp only [dbarCoeff_eq, hfe, hff]; ring

private lemma delCoeff_mul {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    delCoeff j (fun x => f x * g x) z = delCoeff j f z * g z + f z * delCoeff j g z := by
  have hm := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  have hfe : fderiv ℝ (fun x => f x * g x) z (eVec j) = f z * fderiv ℝ g z (eVec j) + g z * fderiv ℝ f z (eVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (eVec j)) hm.fderiv
  have hff : fderiv ℝ (fun x => f x * g x) z (fVec j) = f z * fderiv ℝ g z (fVec j) + g z * fderiv ℝ f z (fVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (fVec j)) hm.fderiv
  simp only [delCoeff, hfe, hff]; ring

private lemma dbarCoeff_real_exp {n : ℕ} {φ : E n → ℝ} {z : E n} (j : Fin n) (hφ : DifferentiableAt ℝ φ z) :
    dbarCoeff j (fun x => (Real.exp (φ x) : ℂ)) z =
      (Real.exp (φ z) : ℂ) * dbarCoeff j (fun x => (φ x : ℂ)) z := by
  have h1 : HasFDerivAt (fun x => Real.exp (φ x)) (Real.exp (φ z) • fderiv ℝ φ z) z :=
    hφ.hasFDerivAt.exp
  have h2 : HasFDerivAt (fun x => (Real.exp (φ x) : ℂ)) (Complex.ofRealCLM.comp (Real.exp (φ z) • fderiv ℝ φ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have he : fderiv ℝ (fun x => (Real.exp (φ x) : ℂ)) z (eVec j) =
      (Real.exp (φ z) : ℂ) * fderiv ℝ (fun x => (φ x : ℂ)) z (eVec j) := by
    rw [h2.fderiv, h3.fderiv]; simp
  have hf : fderiv ℝ (fun x => (Real.exp (φ x) : ℂ)) z (fVec j) =
      (Real.exp (φ z) : ℂ) * fderiv ℝ (fun x => (φ x : ℂ)) z (fVec j) := by
    rw [h2.fderiv, h3.fderiv]; simp
  simp only [dbarCoeff_eq, he, hf]; ring

private lemma delCoeff_real_exp {n : ℕ} {φ : E n → ℝ} {z : E n} (j : Fin n) (hφ : DifferentiableAt ℝ φ z) :
    delCoeff j (fun x => (Real.exp (φ x) : ℂ)) z =
      (Real.exp (φ z) : ℂ) * delCoeff j (fun x => (φ x : ℂ)) z := by
  have h1 : HasFDerivAt (fun x => Real.exp (φ x)) (Real.exp (φ z) • fderiv ℝ φ z) z :=
    hφ.hasFDerivAt.exp
  have h2 : HasFDerivAt (fun x => (Real.exp (φ x) : ℂ)) (Complex.ofRealCLM.comp (Real.exp (φ z) • fderiv ℝ φ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have he : fderiv ℝ (fun x => (Real.exp (φ x) : ℂ)) z (eVec j) =
      (Real.exp (φ z) : ℂ) * fderiv ℝ (fun x => (φ x : ℂ)) z (eVec j) := by
    rw [h2.fderiv, h3.fderiv]; simp
  have hf : fderiv ℝ (fun x => (Real.exp (φ x) : ℂ)) z (fVec j) =
      (Real.exp (φ z) : ℂ) * fderiv ℝ (fun x => (φ x : ℂ)) z (fVec j) := by
    rw [h2.fderiv, h3.fderiv]; simp
  simp only [delCoeff, he, hf]; ring

private lemma conj_dbarCoeff_real {n : ℕ} {φ : E n → ℝ} {z : E n} (j : Fin n) (hφ : DifferentiableAt ℝ φ z) :
    conj (dbarCoeff j (fun x => (φ x : ℂ)) z) = delCoeff j (fun x => (φ x : ℂ)) z := by
  have hc : ∀ v : E n, conj (fderiv ℝ (fun x => (φ x : ℂ)) z v) = fderiv ℝ (fun x => (φ x : ℂ)) z v := fun v => by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
    change conj (fderiv ℝ (⇑Complex.ofRealCLM ∘ φ) z v) = fderiv ℝ (⇑Complex.ofRealCLM ∘ φ) z v
    rw [h.fderiv]; simp
  simp only [dbarCoeff_eq, delCoeff, map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat, hc]
  ring

private lemma dbarCoeff_sub_left {n : ℕ} {g : E n → ℂ} {x t : E n} (j : Fin n)
    (hg : DifferentiableAt ℝ g (x - t)) :
    dbarCoeff j (fun y => g (x - y)) t = -(dbarCoeff j g (x - t)) := by
  have hsub : HasFDerivAt (fun y : E n => x - y) (-ContinuousLinearMap.id ℝ (E n)) t := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) x t).fun_sub (hasFDerivAt_id (𝕜 := ℝ) t)
  have hcomp := hg.hasFDerivAt.comp t hsub
  have hev : ∀ v : E n, fderiv ℝ (fun y => g (x - y)) t v = -(fderiv ℝ g (x - t) v) := fun v => by
    change fderiv ℝ (g ∘ fun y => x - y) t v = _
    rw [hcomp.fderiv]; simp
  simp only [dbarCoeff_eq, hev]; ring

private def sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ (J.filter (fun k => k < j)).card

private lemma conj_sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : conj (sgn j J) = sgn j J := by
  simp [sgn]

private noncomputable def deltaOp {n : ℕ} (φ : E n → ℝ) (j : Fin n) (f : E n → ℂ) (z : E n) : ℂ :=
  delCoeff j f z - delCoeff j (fun x => (φ x : ℂ)) z * f z

private noncomputable def dbarSmooth {n : ℕ} (q : ℕ) (u : Form n) : Form n :=
  fun L z => if L.card = q + 1 then ∑ j ∈ L, sgn j L * dbarCoeff j (u (L.erase j)) z else 0

private noncomputable def dbarStarSmooth {n : ℕ} (φ : E n → ℝ) (q : ℕ) (u : Form n) : Form n :=
  fun M z => if M.card = q - 1 then
    -(∑ j ∈ Finset.univ.filter (fun j => j ∉ M), sgn j (insert j M) * deltaOp φ j (u (insert j M)) z)
  else 0

private noncomputable def leviVec {n : ℕ} (u : Form n) (M : Finset (Fin n)) (z : E n) : E n :=
  ∑ j : Fin n, (if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0) • eVec j

private lemma norm_sq_leviVec {n : ℕ} (u : Form n) (M : Finset (Fin n)) (z : E n) :
    ‖leviVec u M z‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 := by
  let c : Fin n → ℂ := fun j => if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0
  have hcoord : ∀ i : Fin n, (leviVec u M z) i = c i := by
    intro i
    simp only [leviVec, eVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [c]
    · intro b _ hbi; simp [hbi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hcoord, c]
  have hite : ∀ j : Fin n,
      ‖if j ∉ M then sgn j (insert j M) * u (insert j M) z else 0‖ ^ 2 =
        if j ∉ M then ‖u (insert j M) z‖ ^ 2 else 0 := by
    intro j
    by_cases hj : j ∉ M
    · simp only [if_pos hj, norm_mul]
      have hs : ‖sgn j (insert j M)‖ = 1 := by simp [sgn]
      rw [hs, one_mul]
    · simp only [if_neg hj, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  simp_rw [hite]
  exact (Finset.sum_filter (fun j => j ∉ M) (fun j => ‖u (insert j M) z‖ ^ 2)).symm

private lemma sum_norm_sq_leviVec {n : ℕ} {q : ℕ} (hq : 1 ≤ q) (u : Form n) (z : E n) :
    ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1), ‖leviVec u M z‖ ^ 2 =
      (q : ℝ) * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q), ‖u J z‖ ^ 2 := by
  simp_rw [norm_sq_leviVec]
  have hbij : (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = q - 1),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
        ∑ j ∈ J, ‖u J z‖ ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1]; omega, Finset.mem_insert_self _ _⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1_ins : insert p1.2 p1.1 = insert p2.2 p2.1 := by simpa using congrArg Sigma.fst heq
      have h1 : p1.1 = p2.1 := by
        have := congrArg (fun S => S.erase p1.2) h1_ins
        rw [Finset.erase_insert hp1.2, h2, Finset.erase_insert hp2.2] at this
        exact this
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1.erase r.2, r.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_erase_of_mem hr.2, hr.1], Finset.notMem_erase _ _⟩
      · exact Sigma.ext (Finset.insert_erase hr.2) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hcard : J.card = q := (Finset.mem_filter.mp hJ).2
  simp [hcard]

/-- Weighted L² form predicate on Ω with weight `exp (-φ)`. -/
private def weightedL2 {n : ℕ} (Ω : Set (E n)) (φ : E n → ℝ) (q : ℕ) (u : Form n) : Prop :=
  (∀ J, MemLp (fun z => u J z * (Real.exp (-φ z / 2) : ℂ)) 2 (volume.restrict Ω)) ∧
    ∀ J, J.card ≠ q → ∀ᵐ z ∂volume.restrict Ω, u J z = 0

/-- Distributional ∂̄ equation without L² integrability assumptions. -/
private def dbarDist {n : ℕ} (Ω : Set (E n)) (q : ℕ) (u w : Form n) : Prop :=
  ∀ J : Finset (Fin n), J.card = q + 1 → ∀ ϕ : E n → ℂ,
    ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ Ω →
    (∫ z in Ω, w J z * ϕ z) =
      -(∑ j ∈ J, sgn j J * ∫ z in Ω, u (J.erase j) z * dbarCoeff j ϕ z)

/-- Weak weighted adjoint relation tested against smooth compactly supported (0, r-1)-forms. -/
private def weightedAdjointDist {n : ℕ} (Ω : Set (E n)) (φ1 φ2 : E n → ℝ) (r : ℕ) (u a : Form n) : Prop :=
  ∀ w : Form n, (∀ M, ContDiff ℝ ∞ (w M)) → (∀ M, HasCompactSupport (w M)) →
    (∀ M, tsupport (w M) ⊆ Ω) → (∀ M, M.card ≠ r - 1 → w M = 0) →
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
      ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) =
    (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
      ∫ z in Ω, w M z * conj (a M z) * (Real.exp (-φ1 z) : ℂ))

/-- Helper: continuous real function on Ω vanishing outside compact K ⊆ Ω is integrable on Ω. -/
private lemma integrableOn_of_continuousOn_zero_off_compact {n : ℕ} {Ω K : Set (E n)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {F : E n → ℝ}
    (hF : ContinuousOn F Ω) (hzero : ∀ z ∈ Ω, z ∉ K → F z = 0) :
    IntegrableOn F Ω (volume : Measure (E n)) := by
  have hF_ext : Continuous (fun z => if z ∈ Ω then F z else 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] F := by
        filter_upwards [hΩ.mem_nhds hz] with x hx; simp [hx]
      rw [continuousAt_congr heq]; exact hF.continuousAt (hΩ.mem_nhds hz)
    · have hnot : z ∉ K := fun hm => hz (hKΩ hm)
      have heq : (fun x => if x ∈ Ω then F x else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with x hx
        by_cases hxΩ : x ∈ Ω
        · simp [hxΩ, hzero x hxΩ hx]
        · simp [hxΩ]
      rw [continuousAt_congr heq]; exact continuousAt_const
  have hsupp : HasCompactSupport (fun z => if z ∈ Ω then F z else 0) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
      by_contra hnot; refine hz ?_
      by_cases hx : z ∈ Ω
      · simp [hx, hzero z hx hnot]
      · simp [hx]
  exact (hF_ext.integrable_of_hasCompactSupport hsupp).integrableOn.congr_fun
    (fun z hz => by simp [hz]) hΩ.measurableSet

/-- Step 4B.1: Smooth weighted Hormander estimate from Bochner-Hormander identity + Section 3 Levi bound. -/
private lemma smooth_weighted_estimate {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {ψ φ : E n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hlevi_lb : ∀ z ∈ Ω, ∀ v : E n,
      (1 + 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖v‖ ^ 2 ≤ levi φ z v / 4)
    {r : ℕ} (hr : 1 ≤ r)
    {u : Form n} (hu_smooth : ∀ J, ContDiff ℝ ∞ (u J))
    (hu_supp : ∀ J, HasCompactSupport (u J)) (hu_tsupp : ∀ J, tsupport (u J) ⊆ Ω)
    (hBH :
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖dbarSmooth r u L z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)) =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∑ j : Fin n, ∫ z in Ω, ‖dbarCoeff j (u J) z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z))) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
    (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
        ∫ z in Ω, ‖dbarSmooth r u L z‖ ^ 2 * Real.exp (-φ z)) +
    2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, ‖dbarStarSmooth (fun z => φ z - ψ z) r u M z‖ ^ 2 * Real.exp (-φ z)) := by
  let φ2 : E n → ℝ := fun z => φ z - ψ z
  let K : Set (E n) := ⋃ J : Finset (Fin n), tsupport (u J)
  have hK_cpt : IsCompact K := isCompact_iUnion fun J => hu_supp J
  have hK_sub : K ⊆ Ω := iUnion_subset hu_tsupp
  have hcont_exp : ContinuousOn (fun z => Real.exp (-φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg
  have hcont_delψ : ∀ j : Fin n, ContinuousOn (delCoeff j (fun w => (ψ w : ℂ))) Ω := fun j => by
    have hψc : ContDiffOn ℝ 2 (fun w => (ψ w : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
    have hfd := hψc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
      (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
  have hcont_delφ : ∀ (f : E n → ℝ), ContDiffOn ℝ ∞ f Ω → ∀ J j, ContinuousOn (deltaOp f j (u J)) Ω := by
    intro f hf J j
    have hfd : ContinuousOn (fderiv ℝ (u J)) Ω := ((hu_smooth J).continuous_fderiv (by simp)).continuousOn
    have h1 : ContinuousOn (delCoeff j (u J)) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
    have hfc : ContDiffOn ℝ 2 (fun w => (f w : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
    have hfd_f := hfc.continuousOn_fderiv_of_isOpen hΩ (by decide)
    have h2 : ContinuousOn (delCoeff j (fun w => (f w : ℂ))) Ω :=
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd_f).sub
        (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd_f))).div_const 2
    exact h1.sub (h2.mul (hu_smooth J).continuous.continuousOn)
  have hu_zero_off : ∀ J z, z ∉ K → u J z = 0 := fun J z hnot =>
    image_eq_zero_of_notMem_tsupport fun hm => hnot (mem_iUnion.mpr ⟨J, hm⟩)
  have hdl_zero_off : ∀ (f : E n → ℝ) J j z, z ∉ K → deltaOp f j (u J) z = 0 := by
    intro f J j z hnot
    have hnotJ : z ∉ tsupport (u J) := fun hm => hnot (mem_iUnion.mpr ⟨J, hm⟩)
    have hzero : u J =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotJ
    have hfd : fderiv ℝ (u J) z = 0 := by rw [hzero.fderiv_eq]; simp
    simp [deltaOp, delCoeff, hfd, hzero.self_of_nhds]
  -- Pointwise comparison for each M with M.card = r - 1
  have hM_bound : ∀ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
      (∫ z in Ω, ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)) ≤
      2 * (∫ z in Ω, ‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) +
      (∫ z in Ω, (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) *
        ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) := by
    intro M hM
    have hcard : M.card = r - 1 := (Finset.mem_filter.mp hM).2
    have hpt : ∀ z ∈ Ω,
        ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z) ≤
        2 * (‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) +
        (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) *
          ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z) := by
      intro z hz
      have hφ_diff : DifferentiableAt ℝ (fun w => (φ w : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z ((hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      have hψ_diff : DifferentiableAt ℝ (fun w => (ψ w : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z ((hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      have hφ2_diff : DifferentiableAt ℝ (fun w => (φ2 w : ℂ)) z := by
        have hrew : (fun w => (φ2 w : ℂ)) = fun w => (φ w : ℂ) - (ψ w : ℂ) := by
          funext w; simp [φ2]
        rw [hrew]; exact hφ_diff.sub hψ_diff
      have hdel_split : ∀ j : Fin n,
          delCoeff j (fun w => (φ w : ℂ)) z =
            delCoeff j (fun w => (φ2 w : ℂ)) z + delCoeff j (fun w => (ψ w : ℂ)) z := fun j => by
        have hrew : (fun w => (φ w : ℂ)) = fun w => (φ2 w : ℂ) + (ψ w : ℂ) := by
          funext w; simp [φ2]
        rw [hrew, delCoeff_add j hφ2_diff hψ_diff]
      have hstar_split : dbarStarSmooth φ r u M z =
          dbarStarSmooth φ2 r u M z +
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            sgn j (insert j M) * delCoeff j (fun w => (ψ w : ℂ)) z * u (insert j M) z := by
        simp only [dbarStarSmooth, hcard, ↓reduceIte, deltaOp, hdel_split]
        rw [← sub_eq_iff_eq_add', sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      set Bsum : ℂ := ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
        sgn j (insert j M) * delCoeff j (fun w => (ψ w : ℂ)) z * u (insert j M) z
      have hnorm_ab : ‖dbarStarSmooth φ r u M z‖ ^ 2 ≤
          2 * ‖dbarStarSmooth φ2 r u M z‖ ^ 2 + 2 * ‖Bsum‖ ^ 2 := by
        rw [hstar_split]
        have htri := norm_add_le (dbarStarSmooth φ2 r u M z) Bsum
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖dbarStarSmooth φ2 r u M z‖ - ‖Bsum‖)]
      have hB_le : ‖Bsum‖ ^ 2 ≤
          (∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖leviVec u M z‖ ^ 2 := by
        have h1 : ‖Bsum‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ * ‖u (insert j M) z‖ := by
          calc ‖Bsum‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
                ‖sgn j (insert j M) * delCoeff j (fun w => (ψ w : ℂ)) z * u (insert j M) z‖ :=
                norm_sum_le _ _
            _ = _ := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hs : ‖sgn j (insert j M)‖ = 1 := by simp [sgn]
                rw [norm_mul, norm_mul, hs, one_mul]
        have h2 : ‖Bsum‖ ^ 2 ≤
            (∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) *
            (∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2) :=
          le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
            (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
        rw [← norm_sq_leviVec] at h2
        have hsub : (∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) ≤
            ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        exact le_trans h2 (mul_le_mul_of_nonneg_right hsub (sq_nonneg _))
      have hexp_nn : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
      nlinarith
    have hintL : IntegrableOn (fun z => ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · have hcs : ContinuousOn (dbarStarSmooth φ r u M) Ω := by
          have : dbarStarSmooth φ r u M = fun z =>
              -(∑ j ∈ Finset.univ.filter (fun j => j ∉ M), sgn j (insert j M) * deltaOp φ j (u (insert j M)) z) := by
            funext z; simp [dbarStarSmooth, hcard]
          rw [this]
          exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hcont_delφ φ hφ _ j)).neg
        exact (hcs.norm.pow 2).mul hcont_exp
      · intro z _ hnot
        have h0 : dbarStarSmooth φ r u M z = 0 := by
          simp only [dbarStarSmooth, hcard, ↓reduceIte, neg_eq_zero]
          exact Finset.sum_eq_zero fun j _ => by simp [hdl_zero_off φ _ j z hnot]
        simp [h0]
    have hintR1 : IntegrableOn (fun z => ‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · have hcs : ContinuousOn (dbarStarSmooth φ2 r u M) Ω := by
          have : dbarStarSmooth φ2 r u M = fun z =>
              -(∑ j ∈ Finset.univ.filter (fun j => j ∉ M), sgn j (insert j M) * deltaOp φ2 j (u (insert j M)) z) := by
            funext z; simp [dbarStarSmooth, hcard]
          rw [this]
          exact (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hcont_delφ φ2 (hφ.sub hψ) _ j)).neg
        exact (hcs.norm.pow 2).mul hcont_exp
      · intro z _ hnot
        have h0 : dbarStarSmooth φ2 r u M z = 0 := by
          simp only [dbarStarSmooth, hcard, ↓reduceIte, neg_eq_zero]
          exact Finset.sum_eq_zero fun j _ => by simp [hdl_zero_off φ2 _ j z hnot]
        simp [h0]
    have hintR2 : IntegrableOn (fun z => (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) *
        ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · have hc1 : ContinuousOn (fun z => 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) Ω :=
          continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (hcont_delψ j).norm.pow 2)
        have hc2 : ContinuousOn (fun z => ‖leviVec u M z‖ ^ 2) Ω := by
          have : (fun z => ‖leviVec u M z‖ ^ 2) = fun z => ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 :=
            funext fun z => norm_sq_leviVec u M z
          rw [this]
          exact continuousOn_finsetSum _ fun j _ => ((hu_smooth _).continuous.continuousOn.norm).pow 2
        exact (hc1.mul hc2).mul hcont_exp
      · intro z _ hnot
        have h0 : ‖leviVec u M z‖ ^ 2 = 0 := by
          rw [norm_sq_leviVec]
          exact Finset.sum_eq_zero fun j _ => by simp [hu_zero_off _ z hnot]
        simp [h0]
    have hsum_R : IntegrableOn (fun z => 2 * (‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) +
        (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume :=
      (hintR1.const_mul 2).add hintR2
    calc ∫ z in Ω, ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)
        ≤ ∫ z in Ω, (2 * (‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) +
            (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) :=
          setIntegral_mono_on hintL hsum_R hΩ.measurableSet hpt
      _ = 2 * (∫ z in Ω, ‖dbarStarSmooth φ2 r u M z‖ ^ 2 * Real.exp (-φ z)) +
          (∫ z in Ω, (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) := by
          rw [integral_add (hintR1.const_mul 2) hintR2, integral_const_mul]
  -- Lower bound on the Levi integral using hlevi_lb
  have hM_levi : ∀ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
      (∫ z in Ω, ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) +
      (∫ z in Ω, (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) ≤
      ∫ z in Ω, (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z) := by
    intro M _
    have hint1 : IntegrableOn (fun z => ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · simp_rw [norm_sq_leviVec]
        exact (continuousOn_finsetSum _ fun j _ => ((hu_smooth _).continuous.continuousOn.norm).pow 2).mul hcont_exp
      · intro z _ hnot
        have h0 : ‖leviVec u M z‖ ^ 2 = 0 := by
          rw [norm_sq_leviVec]; exact Finset.sum_eq_zero fun j _ => by simp [hu_zero_off _ z hnot]
        simp [h0]
    have hint2 : IntegrableOn (fun z => (2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) *
        ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · have hc1 : ContinuousOn (fun z => 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) Ω :=
          continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (hcont_delψ j).norm.pow 2)
        have hc2 : ContinuousOn (fun z => ‖leviVec u M z‖ ^ 2) Ω := by
          have : (fun z => ‖leviVec u M z‖ ^ 2) = fun z => ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 :=
            funext fun z => norm_sq_leviVec u M z
          rw [this]
          exact continuousOn_finsetSum _ fun j _ => ((hu_smooth _).continuous.continuousOn.norm).pow 2
        exact (hc1.mul hc2).mul hcont_exp
      · intro z _ hnot
        have h0 : ‖leviVec u M z‖ ^ 2 = 0 := by
          rw [norm_sq_leviVec]; exact Finset.sum_eq_zero fun j _ => by simp [hu_zero_off _ z hnot]
        simp [h0]
    have hint3 : IntegrableOn (fun z => (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z)) Ω volume := by
      refine integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub ?_ ?_
      · have hlv_cont : ContinuousOn (fun z => levi φ z (leviVec u M z)) Ω := by
          have hH_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) Ω := by
            have h1 : ContDiffOn ℝ 2 (fderiv ℝ φ) Ω := hφ.fderiv_of_isOpen hΩ (m := 2) (WithTop.coe_le_coe.mpr le_top)
            exact h1.continuousOn_fderiv_of_isOpen hΩ (by decide)
          have hvec_cont : Continuous (fun z => leviVec u M z) :=
            continuous_finsetSum _ fun j _ => by
              by_cases hj : j ∉ M
              · simp only [if_pos hj]
                exact (continuous_const.mul (hu_smooth _).continuous).smul continuous_const
              · simp only [if_neg hj]; exact continuous_const
          have heq : EqOn (fun z => levi φ z (leviVec u M z))
              (fun z => (fderiv ℝ (fderiv ℝ φ) z (leviVec u M z)) (leviVec u M z) +
                (fderiv ℝ (fderiv ℝ φ) z (Complex.I • leviVec u M z)) (Complex.I • leviVec u M z)) Ω := by
            intro z hz
            have h2ev : ∀ v : E n, fderiv ℝ (fun w => fderiv ℝ φ w v) z v = (fderiv ℝ (fderiv ℝ φ) z v) v := fun v => by
              have hfd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
                ((hφ.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
              have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd.hasFDerivAt
              change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ φ) z v = _
              rw [hcomp.fderiv]; rfl
            dsimp only
            rw [levi, h2ev, h2ev]
          have hc_eval : ContinuousOn (fun z => (fderiv ℝ (fderiv ℝ φ) z (leviVec u M z)) (leviVec u M z) +
              (fderiv ℝ (fderiv ℝ φ) z (Complex.I • leviVec u M z)) (Complex.I • leviVec u M z)) Ω := by
            have hclm : ∀ (g : E n → E n), Continuous g →
                ContinuousOn (fun z => (fderiv ℝ (fderiv ℝ φ) z (g z)) (g z)) Ω := fun g hg => by
              have h1 : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ φ) z (g z)) Ω :=
                isBoundedBilinearMap_apply.continuous.comp_continuousOn (hH_cont.prodMk hg.continuousOn)
              exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk hg.continuousOn)
            exact (hclm _ hvec_cont).add (hclm _ (hvec_cont.const_smul Complex.I))
          exact hc_eval.congr heq
        exact (hlv_cont.div_const 4).mul hcont_exp
      · intro z _ hnot
        have h0 : leviVec u M z = 0 := by
          dsimp only [leviVec]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∉ M
          · simp [hj, hu_zero_off _ z hnot]
          · simp [hj]
        have hl0 : levi φ z 0 = 0 := by simp [levi]
        simp [h0, hl0]
    rw [← integral_add hint1 hint2]
    refine setIntegral_mono_on (hint1.add hint2) hint3 hΩ.measurableSet fun z hz => ?_
    have hlb := hlevi_lb z hz (leviVec u M z)
    have hexp_nn : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right hlb hexp_nn
    linarith
  -- Sum over M and relate to ∑_{|J|=r} ∫ ‖u J‖^2 e^{-φ}
  have hsum_dbar_nn : 0 ≤ ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
      ∑ j : Fin n, ∫ z in Ω, ‖dbarCoeff j (u J) z‖ ^ 2 * Real.exp (-φ z) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg hΩ.measurableSet fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsum_M_bound := Finset.sum_le_sum hM_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_M_bound
  have hsum_M_levi := Finset.sum_le_sum hM_levi
  rw [Finset.sum_add_distrib] at hsum_M_levi
  have hsum_norm_eq :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) =
      (r : ℝ) * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z) := by
    have hint_J : ∀ J : Finset (Fin n), IntegrableOn (fun z => ‖u J z‖ ^ 2 * Real.exp (-φ z)) Ω volume := fun J =>
      integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub
        (((hu_smooth J).continuous.continuousOn.norm.pow 2).mul hcont_exp)
        fun z _ hnot => by simp [hu_zero_off J z hnot]
    have hint_M : ∀ M : Finset (Fin n), IntegrableOn (fun z => ‖leviVec u M z‖ ^ 2 * Real.exp (-φ z)) Ω volume := fun M =>
      integrableOn_of_continuousOn_zero_off_compact hΩ hK_cpt hK_sub
        (by
          simp_rw [norm_sq_leviVec]
          exact (continuousOn_finsetSum _ fun j _ => ((hu_smooth _).continuous.continuousOn.norm).pow 2).mul hcont_exp)
        fun z _ hnot => by
          have h0 : ‖leviVec u M z‖ ^ 2 = 0 := by
            rw [norm_sq_leviVec]; exact Finset.sum_eq_zero fun j _ => by simp [hu_zero_off _ z hnot]
          simp [h0]
    rw [← integral_finsetSum _ fun M _ => hint_M M, ← integral_finsetSum _ fun J _ => hint_J J, ← integral_const_mul]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
    rw [← Finset.sum_mul, sum_norm_sq_leviVec hr u z, ← Finset.sum_mul]
    ring
  have hsum_J_nn : 0 ≤ ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
      ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z) :=
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg hΩ.measurableSet fun _ _ =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1r : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
      ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
      (r : ℝ) * ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z) :=
    le_mul_of_one_le_left hsum_J_nn hr1
  linarith

/-- Step 4B.2a: Positive safety radius δ₀ > 0 so K + closedBall 0 (2*δ₀) ⊆ Ω for compact K ⊆ open Ω. -/
private lemma exists_thickening_subset {n : ℕ} {Ω K : Set (E n)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ y : E n, ‖y‖ ≤ 2 * δ → z + y ∈ Ω := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h => absurd h (notMem_empty _)⟩
  rcases Ωᶜ.eq_empty_or_nonempty with hOc | hOc_ne
  · refine ⟨1, one_pos, fun z _ y _ => ?_⟩
    by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hOc) (z + y) hnot
  have hpos : ∀ z ∈ K, 0 < Metric.infDist z Ωᶜ := fun z hz =>
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hOc_ne).mp fun h => h (hKΩ hz)
  obtain ⟨z0, hz0K, hmin⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Ωᶜ).continuousOn
  have hd_pos : 0 < Metric.infDist z0 Ωᶜ := hpos z0 hz0K
  refine ⟨Metric.infDist z0 Ωᶜ / 3, by positivity, fun z hz y hy => ?_⟩
  by_contra hnot
  have hle : Metric.infDist z Ωᶜ ≤ dist z (z + y) := Metric.infDist_le_dist_of_mem hnot
  have hdist : dist z (z + y) = ‖y‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hz_ge : Metric.infDist z0 Ωᶜ ≤ Metric.infDist z Ωᶜ := hmin hz
  linarith

/-- Support thickening for mollification of a function vanishing outside K. -/
private lemma mollify_zero_off_thickening {n : ℕ} {ε : ℝ} (hε : 0 < ε) {K : Set (E n)}
    {f : E n → ℂ} (hzero : ∀ z, z ∉ K → f z = 0) {x : E n}
    (hx : x ∉ (K + Metric.closedBall (0 : E n) ε)) :
    mollify hε f x = 0 := by
  rw [mollify_apply_swap]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases htK : t ∈ K
  · have hgt : ε < ‖x - t‖ := by
      by_contra hle
      push Not at hle
      exact hx (Set.add_mem_add htK (by simpa [Metric.mem_closedBall, dist_zero_right] using hle : x - t ∈ Metric.closedBall (0 : E n) ε) |>
        fun h => by rwa [add_sub_cancel] at h)
    simp [mollKernel_eq_zero_of_gt hε hgt]
  · simp [hzero t htK]

/-- Step 4B.2b: Exact commutation of mollify with dbarSmooth for compactly supported forms. -/
private lemma dbarSmooth_mollify {n : ℕ} {Ω K : Set (E n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : ∀ z ∈ K, ∀ y : E n, ‖y‖ ≤ 2 * δ → z + y ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) {r : ℕ} {v h : Form n}
    (hv_L2 : ∀ J, MemLp (v J) 2 (volume : Measure (E n)))
    (hv_zero : ∀ J z, z ∉ K → v J z = 0)
    (_hh_L2 : ∀ L, MemLp (h L) 2 (volume : Measure (E n)))
    (hh_zero : ∀ L z, z ∉ K → h L z = 0)
    (hdbar : dbarDist Ω r v h)
    {L : Finset (Fin n)} (hL : L.card = r + 1) (x : E n) :
    dbarSmooth r (fun J => mollify hε (v J)) L x = mollify hε (h L) x := by
  let K1 : Set (E n) := K + Metric.closedBall (0 : E n) ε
  have hK1_cpt : IsCompact K1 := hK.add (isCompact_closedBall 0 ε)
  have hK_sub : K ⊆ Ω := fun z hz => by simpa using hδ_sub z hz 0 (by simp; linarith)
  by_cases hx : x ∈ K1
  · rcases hx with ⟨k0, hk0K, y0, hy0, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hy0
    let ϕ : E n → ℂ := fun t => (mollKernel hε (k0 + y0 - t) : ℂ)
    have hϕ_sm : ContDiff ℝ ∞ ϕ :=
      Complex.ofRealCLM.contDiff.comp ((mollKernel_contDiff hε).comp (contDiff_const.sub contDiff_id))
    have hϕ_tsupp : tsupport ϕ ⊆ Metric.closedBall (k0 + y0) ε := by
      refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
      simp only [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt; push Not at hgt
      have hgt' : ε < ‖k0 + y0 - t‖ := by rwa [norm_sub_rev] at hgt
      exact ht (by simp [ϕ, mollKernel_eq_zero_of_gt hε hgt'])
    have hϕ_supp : HasCompactSupport ϕ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ ε)
        (subset_trans (subset_tsupport _) hϕ_tsupp)
    have hϕ_Ω : tsupport ϕ ⊆ Ω := fun t ht => by
      have hmem := hϕ_tsupp ht
      simp only [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hnorm : ‖y0 + (t - (k0 + y0))‖ ≤ 2 * δ := by
        calc ‖y0 + (t - (k0 + y0))‖ ≤ ‖y0‖ + ‖t - (k0 + y0)‖ := norm_add_le _ _
          _ ≤ ε + ε := add_le_add hy0 hmem
          _ ≤ 2 * δ := by linarith
      have heq : k0 + (y0 + (t - (k0 + y0))) = t := by abel
      rw [← heq]
      exact hδ_sub k0 hk0K _ hnorm
    have hdist := hdbar L hL ϕ hϕ_sm hϕ_supp hϕ_Ω
    -- Rewrite set integrals over Ω as full integrals since v, h vanish outside K ⊆ Ω
    have hint_eq : ∀ {F : E n → ℂ} (hF : ∀ z, z ∉ K → F z = 0) (G : E n → ℂ),
        (∫ z in Ω, F z * G z) = ∫ z : E n, F z * G z := by
      intro F hF G
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Ω
      · simp [Set.indicator_of_mem hz]
      · have hnotK : z ∉ K := fun hm => hz (hK_sub hm)
        simp [Set.indicator_of_notMem hz, hF z hnotK]
    have hLHS : mollify hε (h L) (k0 + y0) = ∫ z in Ω, h L z * ϕ z := by
      rw [mollify_apply_swap, hint_eq (hh_zero L)]
      refine integral_congr_ae (Eventually.of_forall fun t => by simp [ϕ, mul_comm])
    rw [hLHS, hdist]
    simp only [dbarSmooth, hL, ↓reduceIte, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dbarCoeff_mollify hε ((hv_L2 _).locallyIntegrable (by norm_num)), hint_eq (hv_zero _)]
    have hneg : ∀ t : E n, v (L.erase j) t * dbarCoeff j ϕ t =
        -(dbarCoeff j (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t) * v (L.erase j) t) := fun t => by
      have hd : DifferentiableAt ℝ (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t) :=
        Complex.ofRealCLM.differentiableAt.comp _ ((mollKernel_contDiff hε).differentiable (by simp) _)
      rw [show dbarCoeff j ϕ t = -(dbarCoeff j (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t)) from
        dbarCoeff_sub_left j hd]
      ring
    simp_rw [hneg, integral_neg]
    ring
  · -- Outside K1: both sides vanish identically on an open neighborhood of x
    have hRHS0 : mollify hε (h L) x = 0 := mollify_zero_off_thickening hε (hh_zero L) hx
    have hLHS0 : dbarSmooth r (fun J => mollify hε (v J)) L x = 0 := by
      simp only [dbarSmooth, hL, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : mollify hε (v (L.erase j)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK1_cpt.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact mollify_zero_off_thickening hε (hv_zero _) hy
      have hfd : fderiv ℝ (mollify hε (v (L.erase j))) x = 0 := by rw [hev.fderiv_eq]; simp
      simp [dbarCoeff_eq, hfd]
    rw [hLHS0, hRHS0]

/-- Step 4B.2c: Exact zero-commutator commutation of mollify with dbarStarSmooth 0! -/
private lemma dbarStarSmooth_zero_mollify {n : ℕ} {Ω K : Set (E n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : ∀ z ∈ K, ∀ y : E n, ‖y‖ ≤ 2 * δ → z + y ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) {r : ℕ} (hr : 1 ≤ r) {v b : Form n}
    (hv_L2 : ∀ J, MemLp (v J) 2 (volume : Measure (E n)))
    (hv_zero : ∀ J z, z ∉ K → v J z = 0)
    (hb_zero : ∀ M z, z ∉ K → b M z = 0)
    (hadj : weightedAdjointDist Ω (fun _ => 0) (fun _ => 0) r v b)
    {M : Finset (Fin n)} (hM : M.card = r - 1) (x : E n) :
    dbarStarSmooth (fun _ => 0) r (fun J => mollify hε (v J)) M x = mollify hε (b M) x := by
  let K1 : Set (E n) := K + Metric.closedBall (0 : E n) ε
  have hK1_cpt : IsCompact K1 := hK.add (isCompact_closedBall 0 ε)
  have hK_sub : K ⊆ Ω := fun z hz => by simpa using hδ_sub z hz 0 (by simp; linarith)
  by_cases hx : x ∈ K1
  · rcases hx with ⟨k0, hk0K, y0, hy0, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hy0
    let ϕ : E n → ℂ := fun t => (mollKernel hε (k0 + y0 - t) : ℂ)
    have hϕ_sm : ContDiff ℝ ∞ ϕ :=
      Complex.ofRealCLM.contDiff.comp ((mollKernel_contDiff hε).comp (contDiff_const.sub contDiff_id))
    have hϕ_tsupp : tsupport ϕ ⊆ Metric.closedBall (k0 + y0) ε := by
      refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
      simp only [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt; push Not at hgt
      have hgt' : ε < ‖k0 + y0 - t‖ := by rwa [norm_sub_rev] at hgt
      exact ht (by simp [ϕ, mollKernel_eq_zero_of_gt hε hgt'])
    have hϕ_supp : HasCompactSupport ϕ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ ε)
        (subset_trans (subset_tsupport _) hϕ_tsupp)
    have hϕ_Ω : tsupport ϕ ⊆ Ω := fun t ht => by
      have hmem := hϕ_tsupp ht
      simp only [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hnorm : ‖y0 + (t - (k0 + y0))‖ ≤ 2 * δ := by
        calc ‖y0 + (t - (k0 + y0))‖ ≤ ‖y0‖ + ‖t - (k0 + y0)‖ := norm_add_le _ _
          _ ≤ ε + ε := add_le_add hy0 hmem
          _ ≤ 2 * δ := by linarith
      have heq : k0 + (y0 + (t - (k0 + y0))) = t := by abel
      rw [← heq]; exact hδ_sub k0 hk0K _ hnorm
    -- Single-component test (0, r-1)-form w with w M = ϕ
    let w : Form n := fun M' => if M' = M then ϕ else 0
    have hw_sm : ∀ M', ContDiff ℝ ∞ (w M') := fun M' => by
      by_cases h : M' = M
      · simp only [w, if_pos h]; exact hϕ_sm
      · simp only [w, if_neg h]; exact contDiff_const
    have hw_supp : ∀ M', HasCompactSupport (w M') := fun M' => by
      by_cases h : M' = M
      · simp [w, h, hϕ_supp]
      · simp [w, h, HasCompactSupport.zero]
    have hw_tsupp : ∀ M', tsupport (w M') ⊆ Ω := fun M' => by
      by_cases h : M' = M
      · simp [w, h, hϕ_Ω]
      · simp [w, h, tsupport_zero]
    have hw_deg : ∀ M', M'.card ≠ r - 1 → w M' = 0 := fun M' hne => by
      have : M' ≠ M := fun h => hne (h ▸ hM)
      simp [w, this]
    have hrel := hadj w hw_sm hw_supp hw_tsupp hw_deg
    -- Simplify RHS of hrel
    have hRHS_rel :
        (∑ M' ∈ Finset.univ.filter (fun M' : Finset (Fin n) => M'.card = r - 1),
          ∫ z in Ω, w M' z * conj (b M' z) * (Real.exp (-(0 : ℝ)) : ℂ)) =
        conj (mollify hε (b M) (k0 + y0)) := by
      rw [Finset.sum_eq_single M]
      · simp only [w, ↓reduceIte, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
        rw [mollify_apply_swap, ← integral_conj, ← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases htΩ : t ∈ Ω
        · simp only [Set.indicator_of_mem htΩ, ϕ, map_mul, Complex.conj_ofReal]
        · have hnotK : t ∉ K := fun hm => htΩ (hK_sub hm)
          simp [Set.indicator_of_notMem htΩ, hb_zero M t hnotK]
      · intro M' _ hne; simp [w, hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩) hnot
    -- Simplify LHS of hrel: only J = insert j M (j ∉ M) contribute!
    have hdb_w : ∀ J : Finset (Fin n), J.card = r → ∀ t : E n,
        dbarSmooth (r - 1) w J t =
          if h : M ⊆ J then
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ M ∧ J = insert j M), sgn j J * dbarCoeff j ϕ t
          else 0 := by
      intro J hJ t
      have hcard' : J.card = r - 1 + 1 := by omega
      simp only [dbarSmooth, hcard', ↓reduceIte]
      by_cases hsub : M ⊆ J
      · rw [dif_pos hsub]
        have honly : ∀ j ∈ J,
            sgn j J * dbarCoeff j (w (J.erase j)) t =
              if j ∉ M ∧ J = insert j M then sgn j J * dbarCoeff j ϕ t else 0 := by
          intro j hjJ
          by_cases heq : J.erase j = M
          · have hjM : j ∉ M := heq ▸ Finset.notMem_erase j J
            have hJins : J = insert j M := by rw [← heq, Finset.insert_erase hjJ]
            simp [w, hjM, hJins]
          · have hnot : ¬(j ∉ M ∧ J = insert j M) := fun ⟨hjM, hJins⟩ =>
              heq (by rw [hJins, Finset.erase_insert hjM])
            have h0 : dbarCoeff j (0 : E n → ℂ) t = 0 := by simp [dbarCoeff_eq]
            simp [w, heq, hnot, h0]
        rw [Finset.sum_congr rfl honly, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun ⟨hjM, hJins⟩ => ⟨by rw [hJins]; exact Finset.mem_insert_self j M, hjM, hJins⟩⟩
      · rw [dif_neg hsub]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : J.erase j ≠ M := fun heq => hsub (heq ▸ Finset.erase_subset j J)
        have h0 : dbarCoeff j (0 : E n → ℂ) t = 0 := by simp [dbarCoeff_eq]
        simp [w, hne, h0]
    have hLHS_rel :
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (v J z) * (Real.exp (-(0 : ℝ)) : ℂ)) =
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          ∫ z in Ω, sgn j (insert j M) * dbarCoeff j ϕ z * conj (v (insert j M) z) := by
      simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
      have hterm_eq : ∀ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          (∫ z in Ω, dbarSmooth (r - 1) w J z * conj (v J z)) =
          if ∃ j, j ∉ M ∧ J = insert j M then
            ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (v J z)
          else 0 := by
        intro J hJ
        have hcard : J.card = r := (Finset.mem_filter.mp hJ).2
        by_cases hex : ∃ j, j ∉ M ∧ J = insert j M
        · simp [hex]
        · simp only [if_neg hex]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hdb_w J hcard z]
          split_ifs with hsub
          · have hemp : Finset.univ.filter (fun j => j ∉ M ∧ J = insert j M) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro j _; exact fun h => hex ⟨j, h⟩
            simp [hemp]
          · simp
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun j => insert j M) ?_ ?_ ?_ ?_
      · intro j hj
        have hjM : j ∉ M := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_insert_of_notMem hjM, hM]; omega, ⟨j, hjM, rfl⟩⟩
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have heq' : insert j1 M = insert j2 M := heq
        have hmem : j1 ∈ insert j2 M := heq' ▸ Finset.mem_insert_self j1 M
        rcases Finset.mem_insert.mp hmem with rfl | hm
        · rfl
        · exact absurd hm hj1
      · intro J hJ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        rcases hJ.2 with ⟨j, hjM, rfl⟩
        exact ⟨j, by simp [hjM], rfl⟩
      · intro j hj
        have hjM : j ∉ M := (Finset.mem_filter.mp hj).2
        refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
        have hcard' : (insert j M).card = r - 1 + 1 := by rw [Finset.card_insert_of_notMem hjM, hM]
        simp only [dbarSmooth, hcard', ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [w, Finset.erase_insert hjM]
        · intro i hi hne
          have hneM : (insert j M).erase i ≠ M := fun heq =>
            hjM (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_insert_self j M⟩)
          have h0 : dbarCoeff i (0 : E n → ℂ) z = 0 := by simp [dbarCoeff_eq]
          simp [w, hneM, h0]
        · intro hnot; exact absurd (Finset.mem_insert_self j M) hnot
    rw [hLHS_rel, hRHS_rel] at hrel
    have hconj := congrArg (starRingEnd ℂ) hrel
    rw [starRingEnd_self_apply, map_sum] at hconj
    rw [← hconj]
    simp only [dbarStarSmooth, hM, ↓reduceIte, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdelta0 : deltaOp (fun _ => 0) j (mollify hε (v (insert j M))) (k0 + y0) =
        delCoeff j (mollify hε (v (insert j M))) (k0 + y0) := by
      have h0 : delCoeff j (fun _ : E n => ((0 : ℝ) : ℂ)) (k0 + y0) = 0 := by simp [delCoeff]
      change delCoeff j (mollify hε (v (insert j M))) (k0 + y0) -
        delCoeff j (fun _ : E n => ((0 : ℝ) : ℂ)) (k0 + y0) * mollify hε (v (insert j M)) (k0 + y0) = _
      rw [h0, zero_mul, sub_zero]
    rw [hdelta0, delCoeff_mollify hε ((hv_L2 _).locallyIntegrable (by norm_num)),
      ← integral_conj, ← integral_const_mul, ← integral_neg, ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases htΩ : t ∈ Ω
    · simp only [Set.indicator_of_mem htΩ, map_mul, conj_sgn, starRingEnd_self_apply]
      have hd_r : DifferentiableAt ℝ (mollKernel hε) (k0 + y0 - t) :=
        (mollKernel_contDiff hε).differentiable (by simp) _
      have hd_c : DifferentiableAt ℝ (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t) :=
        Complex.ofRealCLM.differentiableAt.comp _ hd_r
      have hsub := dbarCoeff_sub_left (x := k0 + y0) (t := t) j hd_c
      have hcd := conj_dbarCoeff_real j hd_r
      change -(sgn j (insert j M) * (delCoeff j (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t) * v (insert j M) t)) =
        sgn j (insert j M) * conj (dbarCoeff j ϕ t) * v (insert j M) t
      rw [show dbarCoeff j ϕ t = -(dbarCoeff j (fun y => (mollKernel hε y : ℂ)) (k0 + y0 - t)) from hsub,
        map_neg, hcd]
      ring
    · have hnotK : t ∉ K := fun hm => htΩ (hK_sub hm)
      simp [Set.indicator_of_notMem htΩ, hv_zero _ t hnotK]
  · -- Outside K1: both sides vanish
    have hRHS0 : mollify hε (b M) x = 0 := mollify_zero_off_thickening hε (hb_zero M) hx
    have hLHS0 : dbarStarSmooth (fun _ => 0) r (fun J => mollify hε (v J)) M x = 0 := by
      simp only [dbarStarSmooth, hM, ↓reduceIte, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : mollify hε (v (insert j M)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK1_cpt.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact mollify_zero_off_thickening hε (hv_zero _) hy
      have hfd : fderiv ℝ (mollify hε (v (insert j M))) x = 0 := by rw [hev.fderiv_eq]; simp
      simp [deltaOp, delCoeff, hfd, hev.self_of_nhds]
    rw [hLHS0, hRHS0]

/-- Reusable helper: if F_k → F in L²(E n) and all F_k, F vanish outside compact K1 ⊆ Ω,
then ∫_Ω ‖F_k‖² * w → ∫_Ω ‖F‖² * w for any continuous nonnegative weight w on Ω. -/
private lemma tendsto_weighted_sq_of_L2 {n : ℕ} {Ω K1 : Set (E n)}
    (hΩ : IsOpen Ω) (hK1 : IsCompact K1) (hK1Ω : K1 ⊆ Ω)
    {w : E n → ℝ} (hw_cont : ContinuousOn w Ω) (hw_nn : ∀ z ∈ Ω, 0 ≤ w z)
    {F_seq : ℕ → E n → ℂ} {F : E n → ℂ}
    (hF_L2 : MemLp F 2 (volume : Measure (E n)))
    (hFk_L2 : ∀ k, MemLp (F_seq k) 2 (volume : Measure (E n)))
    (hF_zero : ∀ z, z ∉ K1 → F z = 0)
    (hFk_zero : ∀ k z, z ∉ K1 → F_seq k z = 0)
    (hlim : Tendsto (fun k => ∫ z : E n, ‖F_seq k z - F z‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) atTop
      (𝓝 (∫ z in Ω, ‖F z‖ ^ 2 * w z)) := by
  -- Bound w by C ≥ 0 on compact K1
  obtain ⟨C, hC_nn, hC_le⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K1, w z ≤ C := by
    rcases K1.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨z0, _, hmax⟩ := hK1.exists_isMaxOn hne (hw_cont.mono hK1Ω)
      exact ⟨max 0 (w z0), le_max_left _ _, fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩
  have hw_meas : AEStronglyMeasurable w (volume.restrict Ω) := hw_cont.aestronglyMeasurable hΩ.measurableSet
  have hint_w : ∀ {G : E n → ℂ}, MemLp G 2 (volume : Measure (E n)) → (∀ z, z ∉ K1 → G z = 0) →
      IntegrableOn (fun z => ‖G z‖ ^ 2 * w z) Ω (volume : Measure (E n)) := by
    intro G hG hG0
    refine (hG.norm.integrable_sq.integrableOn.const_mul C).mono'
      ((hG.norm.integrable_sq.integrableOn.aestronglyMeasurable).mul hw_meas) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn z hz))]
    by_cases hzK : z ∈ K1
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC_le z hzK) (sq_nonneg _)
    · simp [hG0 z hzK]
  have hF_wint := hint_w hF_L2 hF_zero
  -- Show |∫_Ω ‖F_k‖^2 w - ∫_Ω ‖F‖^2 w| ≤ C * (∫ ‖F_k - F‖^2 + 2 * √(∫ ‖F_k - F‖^2) * √(∫ ‖F‖^2))
  have hbound : ∀ k : ℕ,
      |(∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) - (∫ z in Ω, ‖F z‖ ^ 2 * w z)| ≤
        C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
          2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) := by
    intro k
    have hFk_wint := hint_w (hFk_L2 k) (hFk_zero k)
    have hdiff_L2 : MemLp (fun z => F_seq k z - F z) 2 (volume : Measure (E n)) := (hFk_L2 k).sub hF_L2
    have hprod_int : Integrable (fun z : E n => ‖F_seq k z - F z‖ * ‖F z‖) (volume : Measure (E n)) :=
      hdiff_L2.norm.integrable_mul hF_L2.norm
    have hcs : ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖ ≤
        Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2) := by
      have hquad : ∀ s : ℝ,
          0 ≤ s ^ 2 * (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) -
              2 * s * (∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖) +
              (∫ z : E n, ‖F z‖ ^ 2) := by
        intro s
        have hnn : 0 ≤ ∫ z : E n, (s * ‖F_seq k z - F z‖ - ‖F z‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hcomb : (fun z : E n => (s * ‖F_seq k z - F z‖ - ‖F z‖) ^ 2) =
            fun z => s ^ 2 * ‖F_seq k z - F z‖ ^ 2 - 2 * s * (‖F_seq k z - F z‖ * ‖F z‖) + ‖F z‖ ^ 2 := by
          funext z; ring
        have h12 : Integrable (fun z : E n => s ^ 2 * ‖F_seq k z - F z‖ ^ 2 -
            2 * s * (‖F_seq k z - F z‖ * ‖F z‖)) volume :=
          (hdiff_L2.norm.integrable_sq.const_mul (s ^ 2)).sub (hprod_int.const_mul (2 * s))
        rw [hcomb, integral_add h12 hF_L2.norm.integrable_sq,
          integral_sub (hdiff_L2.norm.integrable_sq.const_mul (s ^ 2)) (hprod_int.const_mul (2 * s)),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      set A := ∫ z : E n, ‖F_seq k z - F z‖ ^ 2
      set B := ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖
      set D := ∫ z : E n, ‖F z‖ ^ 2
      have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
      have hsq_le : B ^ 2 ≤ A * D := by
        by_cases hA0 : A = 0
        · by_contra hgt; push Not at hgt
          rw [hA0, zero_mul] at hgt
          have hBpos : 0 < B := by nlinarith
          have hq := hquad ((D + 1) / (2 * B))
          rw [hA0, mul_zero, zero_sub] at hq
          have h2B : 2 * B ≠ 0 := by linarith
          have hsimp : 2 * ((D + 1) / (2 * B)) * B = D + 1 := by field_simp [h2B]
          linarith
        · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have hq := hquad (B / A)
          have hmul : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + D) = A * D - B ^ 2 := by
            field_simp [hApos.ne']; ring
          have h0 : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + D) := mul_nonneg hApos.le hq
          linarith
      calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nn).symm
        _ ≤ Real.sqrt (A * D) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt A * Real.sqrt D := Real.sqrt_mul hA_nn D
    rw [← integral_sub hFk_wint hF_wint]
    have hpt_abs : ∀ z ∈ Ω,
        |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z| ≤
          C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) := by
      intro z hz
      by_cases hzK : z ∈ K1
      · have hwz_nn : 0 ≤ w z := hw_nn z hz
        have hwz_le : w z ≤ C := hC_le z hzK
        have hdiff_norm : |‖F_seq k z‖ - ‖F z‖| ≤ ‖F_seq k z - F z‖ := abs_norm_sub_norm_le _ _
        have hsum_norm : ‖F_seq k z‖ + ‖F z‖ ≤ ‖F_seq k z - F z‖ + 2 * ‖F z‖ := by
          have := norm_add_le (F_seq k z - F z) (F z)
          simp only [sub_add_cancel] at this; linarith
        have h1 : |‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2| ≤
            ‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖) := by
          have hfac : ‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2 = (‖F_seq k z‖ - ‖F z‖) * (‖F_seq k z‖ + ‖F z‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc |‖F_seq k z‖ - ‖F z‖| * (‖F_seq k z‖ + ‖F z‖)
              ≤ ‖F_seq k z - F z‖ * (‖F_seq k z - F z‖ + 2 * ‖F z‖) :=
                mul_le_mul hdiff_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = _ := by ring
        calc |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z|
            = |‖F_seq k z‖ ^ 2 - ‖F z‖ ^ 2| * w z := by
                rw [← sub_mul, abs_mul, abs_of_nonneg hwz_nn]
          _ ≤ (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) * C :=
                mul_le_mul h1 hwz_le hwz_nn (by positivity)
          _ = C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) := mul_comm _ _
      · simp [hFk_zero k z hzK, hF_zero z hzK]
    have hdom_int : Integrable (fun z : E n => C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖))) volume :=
      (hdiff_L2.norm.integrable_sq.add (hprod_int.const_mul 2)).const_mul C
    have hsub_wint : IntegrableOn (fun z => ‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z) Ω volume :=
      hFk_wint.sub hF_wint
    calc |∫ z in Ω, (‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z)|
        ≤ ∫ z in Ω, |‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => ‖F_seq k z‖ ^ 2 * w z - ‖F z‖ ^ 2 * w z)
      _ ≤ ∫ z in Ω, C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) :=
            setIntegral_mono_on hsub_wint.abs hdom_int.integrableOn hΩ.measurableSet hpt_abs
      _ ≤ ∫ z : E n, C * (‖F_seq k z - F z‖ ^ 2 + 2 * (‖F_seq k z - F z‖ * ‖F z‖)) :=
            setIntegral_le_integral hdom_int (Eventually.of_forall fun z => mul_nonneg hC_nn (by positivity))
      _ = C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) + 2 * ∫ z : E n, ‖F_seq k z - F z‖ * ‖F z‖) := by
            rw [integral_const_mul, integral_add hdiff_L2.norm.integrable_sq (hprod_int.const_mul 2), integral_const_mul]
      _ ≤ C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
            2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) := by
            have h2 := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_left (by linarith) hC_nn
  have hRHS_lim : Tendsto (fun k => C * ((∫ z : E n, ‖F_seq k z - F z‖ ^ 2) +
      2 * Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2) * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2))) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k => Real.sqrt (∫ z : E n, ‖F_seq k z - F z‖ ^ 2)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ fun k => ∫ z : E n, ‖F_seq k z - F z‖ ^ 2) atTop (𝓝 0)
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlim
    have h0 : C * (0 + 2 * 0 * Real.sqrt (∫ z : E n, ‖F z‖ ^ 2)) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul (hlim.add ((tendsto_const_nhds.mul hsq0).mul tendsto_const_nhds))
  have h0_lim : Tendsto (fun k => (∫ z in Ω, ‖F_seq k z‖ ^ 2 * w z) - (∫ z in Ω, ‖F z‖ ^ 2 * w z)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun k => by simpa [Real.norm_eq_abs] using hbound k) hRHS_lim
  have hadd := h0_lim.add_const (∫ z in Ω, ‖F z‖ ^ 2 * w z)
  rw [zero_add] at hadd
  exact hadd.congr fun k => sub_add_cancel _ _

/-- Step 4B.3: Weighted Hormander estimate for compactly supported (u, g, a) vanishing outside compact K ⊆ Ω. -/
private lemma compact_weighted_estimate {n : ℕ} {Ω K : Set (E n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {ψ φ : E n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hlevi_lb : ∀ z ∈ Ω, ∀ v : E n,
      (1 + 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖v‖ ^ 2 ≤ levi φ z v / 4)
    {r : ℕ} (hr : 1 ≤ r)
    (hBH : ∀ (u : Form n), (∀ J, ContDiff ℝ ∞ (u J)) → (∀ J, HasCompactSupport (u J)) →
      (∀ J, tsupport (u J) ⊆ Ω) →
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖dbarSmooth r u L z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)) =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∑ j : Fin n, ∫ z in Ω, ‖dbarCoeff j (u J) z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z)))
    {u g a : Form n}
    (hu_L2 : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) (hu_zero : ∀ J z, z ∉ K → u J z = 0)
    (hg_L2 : ∀ L, MemLp (g L) 2 (volume.restrict Ω)) (hg_zero : ∀ L z, z ∉ K → g L z = 0)
    (ha_L2 : ∀ M, MemLp (a M) 2 (volume.restrict Ω)) (ha_zero : ∀ M z, z ∉ K → a M z = 0)
    (hdbar : dbarDist Ω r u g)
    (hadj : weightedAdjointDist Ω (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) r u a) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
    (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
        ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z)) +
    2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-(φ z - 2 * ψ z))) := by
  let φ1 : E n → ℝ := fun z => φ z - 2 * ψ z
  let φ2 : E n → ℝ := fun z => φ z - ψ z
  have hφ1_sm : ContDiffOn ℝ ∞ φ1 Ω := hφ.sub (contDiffOn_const.mul hψ)
  have hφ2_sm : ContDiffOn ℝ ∞ φ2 Ω := hφ.sub hψ
  -- Helper: multiplying a compactly-supported L²(Ω) function by a continuous-on-Ω function gives MemLp on E n
  have hmul_L2 : ∀ {F : E n → ℂ} {c : E n → ℂ},
      MemLp F 2 (volume.restrict Ω) → (∀ z, z ∉ K → F z = 0) → ContinuousOn c Ω →
      MemLp (fun z => if z ∈ Ω then c z * F z else 0) 2 (volume : Measure (E n)) := by
    intro F c hF hF0 hc
    obtain ⟨B, hB_nn, hB_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖c z‖ ≤ B := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
      · obtain ⟨z0, _, hmax⟩ := hK.exists_isMaxOn hne (hc.norm.mono hKΩ)
        exact ⟨max 0 ‖c z0‖, le_max_left _ _, fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩
    have hF_ext : MemLp (Ω.indicator F) 2 (volume : Measure (E n)) :=
      ⟨(aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr hF.aestronglyMeasurable, by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]; exact hF.2⟩
    have hc_meas : AEStronglyMeasurable (Ω.indicator c) (volume : Measure (E n)) :=
      (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr (hc.aestronglyMeasurable hΩ.measurableSet)
    have heq_fn : (fun z => if z ∈ Ω then c z * F z else 0) = fun z => Ω.indicator c z * Ω.indicator F z := by
      funext z; by_cases hz : z ∈ Ω <;> simp [Set.indicator, hz]
    rw [heq_fn]
    refine (hF_ext.const_smul B).mono (hc_meas.mul hF_ext.aestronglyMeasurable) ?_
    filter_upwards with z
    by_cases hz : z ∈ Ω
    · simp only [Pi.smul_apply, Set.indicator_of_mem hz, norm_mul, norm_smul, Real.norm_of_nonneg hB_nn]
      by_cases hzK : z ∈ K
      · exact mul_le_mul_of_nonneg_right (hB_le z hzK) (norm_nonneg _)
      · simp [hF0 z hzK]
    · simp [Pi.smul_apply, Set.indicator_of_notMem hz]
  -- Define unweighted transformed forms v = e^{-φ2} u, b = e^{-φ1} a, h = e^{-φ2} (g - dbar φ2 ∧ u)
  let v : Form n := fun J z => if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) * u J z else 0
  let b : Form n := fun M z => if z ∈ Ω then (Real.exp (-φ1 z) : ℂ) * a M z else 0
  let h : Form n := fun L z =>
    if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) *
      (g L z - ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * u (L.erase j) z)
    else 0
  have hcont_dbarφ2 : ∀ j : Fin n, ContinuousOn (dbarCoeff j (fun w => (φ2 w : ℂ))) Ω := fun j => by
    have hφ2c : ContDiffOn ℝ 2 (fun w => (φ2 w : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.contDiffOn.comp (hφ2_sm.of_le (WithTop.coe_le_coe.mpr le_top)) (mapsTo_univ _ _)
    have hfd := hφ2c.continuousOn_fderiv_of_isOpen hΩ (by decide)
    exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp_continuousOn hfd).add
      (continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp_continuousOn hfd))).div_const 2
  have hv_L2 : ∀ J, MemLp (v J) 2 (volume : Measure (E n)) := fun J =>
    hmul_L2 (hu_L2 J) (hu_zero J)
      (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
  have hv_zero : ∀ J z, z ∉ K → v J z = 0 := fun J z hnot => by simp [v, hu_zero J z hnot]
  have hb_L2 : ∀ M, MemLp (b M) 2 (volume : Measure (E n)) := fun M =>
    hmul_L2 (ha_L2 M) (ha_zero M)
      (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ1_sm.continuousOn.neg))
  have hb_zero : ∀ M z, z ∉ K → b M z = 0 := fun M z hnot => by simp [b, ha_zero M z hnot]
  have hh_L2 : ∀ L, MemLp (h L) 2 (volume : Measure (E n)) := fun L => by
    have hterm1 : MemLp (fun z => if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) * g L z else 0) 2 volume :=
      hmul_L2 (hg_L2 L) (hg_zero L)
        (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
    have hterm2 : MemLp (fun z => ∑ j ∈ L, if z ∈ Ω then
        ((Real.exp (-φ2 z) : ℂ) * sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z) * u (L.erase j) z else 0) 2 volume := by
      refine memLp_finsetSum L fun j _ => ?_
      exact hmul_L2 (hu_L2 _) (hu_zero _)
        (((Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul continuousOn_const).mul (hcont_dbarφ2 j))
    have heq : h L = fun z => (if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) * g L z else 0) -
        ∑ j ∈ L, if z ∈ Ω then
          ((Real.exp (-φ2 z) : ℂ) * sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z) * u (L.erase j) z else 0 := by
      funext z
      by_cases hz : z ∈ Ω
      · simp only [h, hz, ↓reduceIte, mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      · simp [h, hz]
    rw [heq]; exact hterm1.sub hterm2
  have hh_zero : ∀ L z, z ∉ K → h L z = 0 := fun L z hnot => by
    have hsum0 : ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * u (L.erase j) z = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hu_zero _ z hnot]
    simp [h, hg_zero L z hnot, hsum0]
  -- Verify dbarDist Ω r v h
  have hdbar_vh : dbarDist Ω r v h := by
    intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    let ϕ' : E n → ℂ := fun z => if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) * ϕ z else 0
    have hϕ'_sm : ContDiff ℝ ∞ ϕ' := by
      refine contDiff_iff_contDiffAt.mpr fun z => ?_
      by_cases hz : z ∈ Ω
      · have heq : ϕ' =ᶠ[𝓝 z] fun w => (Real.exp (-φ2 w) : ℂ) * ϕ w := by
          filter_upwards [hΩ.mem_nhds hz] with w hw; simp [ϕ', hw]
        have h1 : ContDiffAt ℝ ∞ (fun w => (Real.exp (-φ2 w) : ℂ) * ϕ w) z :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).neg.exp).mul hϕ_sm.contDiffAt
        exact h1.congr_of_eventuallyEq heq
      · have hnot : z ∉ tsupport ϕ := fun hm => hz (hϕ_tsupp hm)
        have hzero : ϕ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have heq : ϕ' =ᶠ[𝓝 z] 0 := by filter_upwards [hzero] with w hw; simp [ϕ', hw]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hϕ'_tsupp : tsupport ϕ' ⊆ tsupport ϕ :=
      closure_minimal (fun z hz => by by_contra hnot; exact hz (by simp [ϕ', image_eq_zero_of_notMem_tsupport hnot])) isClosed_closure
    have hϕ'_supp : HasCompactSupport ϕ' :=
      HasCompactSupport.of_support_subset_isCompact hϕ_supp (subset_trans (subset_tsupport _) hϕ'_tsupp)
    have hdist := hdbar L hL ϕ' hϕ'_sm hϕ'_supp (subset_trans hϕ'_tsupp hϕ_tsupp)
    -- Expand dbarCoeff j ϕ' on Ω
    have hdbar_ϕ' : ∀ j : Fin n, ∀ z ∈ Ω,
        dbarCoeff j ϕ' z = (Real.exp (-φ2 z) : ℂ) * (dbarCoeff j ϕ z - dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z) := by
      intro j z hz
      have heq : ϕ' =ᶠ[𝓝 z] fun w => (Real.exp (-φ2 w) : ℂ) * ϕ w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw; simp [ϕ', hw]
      have h1 : dbarCoeff j ϕ' z = dbarCoeff j (fun w => (Real.exp (-φ2 w) : ℂ) * ϕ w) z := by
        simp only [dbarCoeff_eq, heq.fderiv_eq]
      rw [h1]
      have hφ2d : DifferentiableAt ℝ φ2 z := (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hexpd : DifferentiableAt ℝ (fun w => (Real.exp (-φ2 w) : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z hφ2d.neg.exp
      have hϕd : DifferentiableAt ℝ ϕ z := hϕ_sm.differentiable (by simp) z
      rw [dbarCoeff_mul j hexpd hϕd, dbarCoeff_real_exp j hφ2d.fun_neg]
      have hneg : dbarCoeff j (fun w => ((-φ2 w : ℝ) : ℂ)) z = -(dbarCoeff j (fun w => (φ2 w : ℂ)) z) := by
        have hrw : (fun w => ((-φ2 w : ℝ) : ℂ)) = fun w => -(φ2 w : ℂ) := by funext w; simp
        rw [hrw]
        simp only [dbarCoeff_eq, fderiv_fun_neg, neg_apply]; ring
      rw [hneg]; ring
    -- Check integrability of the two parts on Ω
    have hint_part : ∀ (F : E n → ℂ) (c : E n → ℂ),
        MemLp F 2 (volume.restrict Ω) → (∀ z, z ∉ K → F z = 0) → ContinuousOn c Ω →
        IntegrableOn (fun z => c z * F z) Ω volume := by
      intro F c hF hF0 hc
      have hL2 := hmul_L2 hF hF0 hc
      have hK_fin : volume K < ⊤ := hK.measure_lt_top
      have h1 : IntegrableOn (fun z => if z ∈ Ω then c z * F z else 0) K volume :=
        (hL2.integrable_mul (memLp_indicator_const 2 hK.measurableSet (1 : ℂ) (Or.inr hK_fin.ne))).integrableOn.congr_fun
          (fun z hz => by simp [Set.indicator_of_mem hz]) hK.measurableSet
      have h_int_full : Integrable (fun z => if z ∈ Ω then c z * F z else 0) volume := by
        have h_ind : (fun z => if z ∈ Ω then c z * F z else 0) =
            K.indicator (fun z => if z ∈ Ω then c z * F z else 0) := by
          funext z; by_cases hzK : z ∈ K
          · simp [Set.indicator_of_mem hzK]
          · simp [Set.indicator_of_notMem hzK, hF0 z hzK]
        rw [h_ind]; exact h1.integrable_indicator hK.measurableSet
      exact h_int_full.integrableOn.congr_fun (fun z hz => by simp [hz]) hΩ.measurableSet
    have hL_split : (∫ z in Ω, h L z * ϕ z) =
        (∫ z in Ω, g L z * ϕ' z) -
        ∑ j ∈ L, sgn j L * ∫ z in Ω, u (L.erase j) z * ((Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z) := by
      have hi1 : IntegrableOn (fun z => g L z * ϕ' z) Ω volume :=
        (hint_part (g L) (fun z => (Real.exp (-φ2 z) : ℂ) * ϕ z) (hg_L2 L) (hg_zero L)
          ((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
            hϕ_sm.continuous.continuousOn)).congr_fun (fun z hz => by simp [ϕ', hz]; ring) hΩ.measurableSet
      have hi2 : ∀ j ∈ L, IntegrableOn (fun z => sgn j L * (u (L.erase j) z *
          ((Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z))) Ω volume := fun j _ =>
        ((hint_part (u (L.erase j)) (fun z => (Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z)
          (hu_L2 _) (hu_zero _)
          (((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
            (hcont_dbarφ2 j)).mul hϕ_sm.continuous.continuousOn)).congr_fun
          (fun z _ => by ring) hΩ.measurableSet).const_mul _
      have heq_sub : EqOn (fun z => h L z * ϕ z)
          (fun z => g L z * ϕ' z - ∑ j ∈ L, sgn j L * (u (L.erase j) z *
            ((Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z))) Ω := by
        intro z hz
        dsimp only
        simp only [h, ϕ', hz, ↓reduceIte, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; · ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      rw [setIntegral_congr_fun hΩ.measurableSet heq_sub, integral_sub hi1 (integrable_finsetSum L hi2),
        integral_finsetSum L hi2]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]
    rw [hL_split, hdist]
    have hR_split : ∀ j ∈ L,
        (∫ z in Ω, u (L.erase j) z * dbarCoeff j ϕ' z) =
        (∫ z in Ω, v (L.erase j) z * dbarCoeff j ϕ z) -
        (∫ z in Ω, u (L.erase j) z * ((Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z)) := by
      intro j _
      have hiA : IntegrableOn (fun z => v (L.erase j) z * dbarCoeff j ϕ z) Ω volume :=
        (hint_part (u (L.erase j)) (fun z => (Real.exp (-φ2 z) : ℂ) * dbarCoeff j ϕ z) (hu_L2 _) (hu_zero _)
          ((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
            ((((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hϕ_sm.continuous_fderiv (by simp))).add
              (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
                (hϕ_sm.continuous_fderiv (by simp))))).div_const 2).continuousOn)).congr_fun
          (fun z hz => by simp [v, hz]; ring) hΩ.measurableSet
      have hiB : IntegrableOn (fun z => u (L.erase j) z *
          ((Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z)) Ω volume :=
        (hint_part (u (L.erase j)) (fun z => (Real.exp (-φ2 z) : ℂ) * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ϕ z)
          (hu_L2 _) (hu_zero _)
          (((Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg)).mul
            (hcont_dbarφ2 j)).mul hϕ_sm.continuous.continuousOn)).congr_fun
          (fun z _ => by ring) hΩ.measurableSet
      rw [← integral_sub hiA hiB]
      refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
      rw [hdbar_ϕ' j z hz]; simp only [v, hz, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [hR_split j hj, mul_sub]]
    rw [Finset.sum_sub_distrib]
    ring
  -- Verify unweighted weak adjoint relation for (v, b)
  have hadj_vb : weightedAdjointDist Ω (fun _ => 0) (fun _ => 0) r v b := by
    intro w hw_sm hw_supp hw_tsupp hw_deg
    have hrel := hadj w hw_sm hw_supp hw_tsupp hw_deg
    have hL : ∀ J : Finset (Fin n),
        (∫ z in Ω, dbarSmooth (r - 1) w J z * conj (v J z) * (Real.exp (-(0 : ℝ)) : ℂ)) =
        ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (u J z) * (Real.exp (-φ2 z) : ℂ) := fun J =>
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [v, hz, ↓reduceIte, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
          map_mul, Complex.conj_ofReal]; ring
    have hR : ∀ M : Finset (Fin n),
        (∫ z in Ω, w M z * conj (b M z) * (Real.exp (-(0 : ℝ)) : ℂ)) =
        ∫ z in Ω, w M z * conj (a M z) * (Real.exp (-φ1 z) : ℂ) := fun M =>
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [b, hz, ↓reduceIte, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
          map_mul, Complex.conj_ofReal]; ring
    simp_rw [hL, hR]
    exact hrel
  -- Choose safety radius δ > 0 so K + closedBall 0 (2*δ) ⊆ Ω, and ε_k = δ / (k + 1)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_thickening_subset hΩ hK hKΩ
  let K1 : Set (E n) := K + Metric.closedBall (0 : E n) δ
  have hK1_cpt : IsCompact K1 := hK.add (isCompact_closedBall 0 δ)
  have hK1_sub : K1 ⊆ Ω := by
    rintro x ⟨k0, hk0K, y0, hy0, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hy0
    exact hδ_sub k0 hk0K y0 (by linarith)
  let ε : ℕ → ℝ := fun k => δ / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hε_le : ∀ k, ε k ≤ δ := fun k => div_le_self hδ_pos.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each k, define smooth u_k = e^{φ2} * mollify (ε k) v ∈ C^∞_c(Ω)
  let u_seq : ℕ → Form n := fun k J z =>
    if z ∈ Ω then (Real.exp (φ2 z) : ℂ) * mollify (hε_pos k) (v J) z else 0
  have hu_seq_zero : ∀ k J z, z ∉ K1 → u_seq k J z = 0 := by
    intro k J z hz
    have hnot : z ∉ K + Metric.closedBall (0 : E n) (ε k) := fun ⟨k0, hk0, y0, hy0, heq⟩ => by
      refine hz ⟨k0, hk0, y0, ?_, heq⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hy0 ⊢
      exact le_trans hy0 (hε_le k)
    simp [u_seq, mollify_zero_off_thickening (hε_pos k) (hv_zero J) hnot]
  have hu_seq_sm : ∀ k J, ContDiff ℝ ∞ (u_seq k J) := by
    intro k J
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have heq : u_seq k J =ᶠ[𝓝 z] fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v J) w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw; simp [u_seq, hw]
      have h1 : ContDiffAt ℝ ∞ (fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v J) w) z :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).exp).mul
          (contDiff_mollify (hε_pos k) ((hv_L2 J).locallyIntegrable (by norm_num))).contDiffAt
      exact h1.congr_of_eventuallyEq heq
    · have hnot : z ∉ K1 := fun hm => hz (hK1_sub hm)
      have heq : u_seq k J =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK1_cpt.isClosed.isOpen_compl.mem_nhds hnot] with w hw
        exact hu_seq_zero k J w hw
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hu_seq_tsupp : ∀ k J, tsupport (u_seq k J) ⊆ K1 := fun k J =>
    closure_minimal (fun z hz => by by_contra hnot; exact hz (hu_seq_zero k J z hnot)) hK1_cpt.isClosed
  have hu_seq_supp : ∀ k J, HasCompactSupport (u_seq k J) := fun k J =>
    HasCompactSupport.of_support_subset_isCompact hK1_cpt (subset_trans (subset_tsupport _) (hu_seq_tsupp k J))
  -- Apply smooth_weighted_estimate to u_seq k for every k!
  have hest_k : ∀ k : ℕ,
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u_seq k J z‖ ^ 2 * Real.exp (-φ z)) ≤
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖dbarSmooth r (u_seq k) L z‖ ^ 2 * Real.exp (-φ z)) +
      2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖dbarStarSmooth φ2 r (u_seq k) M z‖ ^ 2 * Real.exp (-φ z)) := fun k =>
    smooth_weighted_estimate hΩ hψ hφ hlevi_lb hr (hu_seq_sm k) (hu_seq_supp k)
      (fun J => subset_trans (hu_seq_tsupp k J) hK1_sub)
      (hBH (u_seq k) (hu_seq_sm k) (hu_seq_supp k) (fun J => subset_trans (hu_seq_tsupp k J) hK1_sub))
  -- Exact formulas for dbarSmooth r (u_seq k) and dbarStarSmooth φ2 r (u_seq k) on Ω!
  have hdbar_uk : ∀ k L, L.card = r + 1 → ∀ z ∈ Ω,
      dbarSmooth r (u_seq k) L z = (Real.exp (φ2 z) : ℂ) *
        (mollify (hε_pos k) (h L) z +
          ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * mollify (hε_pos k) (v (L.erase j)) z) := by
    intro k L hL z hz
    have hcomm := dbarSmooth_mollify hΩ hK hδ_pos hδ_sub (hε_pos k) (hε_le k) hv_L2 hv_zero hh_L2 hh_zero hdbar_vh hL z
    simp only [dbarSmooth, hL, ↓reduceIte] at hcomm ⊢
    rw [← hcomm, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : u_seq k (L.erase j) =ᶠ[𝓝 z] fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v (L.erase j)) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw; simp [u_seq, hw]
    have hdb : dbarCoeff j (u_seq k (L.erase j)) z =
        dbarCoeff j (fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v (L.erase j)) w) z := by
      simp only [dbarCoeff_eq, heq.fderiv_eq]
    have hφ2d : DifferentiableAt ℝ φ2 z := (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hexpd : DifferentiableAt ℝ (fun w => (Real.exp (φ2 w) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z hφ2d.exp
    have hmd : DifferentiableAt ℝ (mollify (hε_pos k) (v (L.erase j))) z :=
      (contDiff_mollify (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).differentiable (by simp) z
    rw [hdb, dbarCoeff_mul j hexpd hmd, dbarCoeff_real_exp j hφ2d]
    ring
  have hdbarStar_uk : ∀ k M, M.card = r - 1 → ∀ z ∈ Ω,
      dbarStarSmooth φ2 r (u_seq k) M z = (Real.exp (φ2 z) : ℂ) * mollify (hε_pos k) (b M) z := by
    intro k M hM z hz
    have hcomm := dbarStarSmooth_zero_mollify hΩ hK hδ_pos hδ_sub (hε_pos k) (hε_le k) hr hv_L2 hv_zero hb_zero hadj_vb hM z
    simp only [dbarStarSmooth, hM, ↓reduceIte] at hcomm ⊢
    rw [← hcomm, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : u_seq k (insert j M) =ᶠ[𝓝 z] fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v (insert j M)) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw; simp [u_seq, hw]
    have hdl : delCoeff j (u_seq k (insert j M)) z =
        delCoeff j (fun w => (Real.exp (φ2 w) : ℂ) * mollify (hε_pos k) (v (insert j M)) w) z := by
      simp only [delCoeff, heq.fderiv_eq]
    have hφ2d : DifferentiableAt ℝ φ2 z := (hφ2_sm.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hexpd : DifferentiableAt ℝ (fun w => (Real.exp (φ2 w) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z hφ2d.exp
    have hmd : DifferentiableAt ℝ (mollify (hε_pos k) (v (insert j M))) z :=
      (contDiff_mollify (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).differentiable (by simp) z
    have h0 : delCoeff j (fun _ : E n => ((0 : ℝ) : ℂ)) z = 0 := by simp [delCoeff]
    simp only [deltaOp, hdl, h0, zero_mul, sub_zero, u_seq, hz, ↓reduceIte]
    rw [delCoeff_mul j hexpd hmd, delCoeff_real_exp j hφ2d]
    ring
  -- Now pass to the limit k → ∞ on all 3 terms using tendsto_weighted_sq_of_L2!
  have hlim_LHS :
      Tendsto (fun k => ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u_seq k J z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z))) := by
    refine tendsto_finsetSum _ fun J _ => ?_
    have hrew_k : ∀ k, (∫ z in Ω, ‖u_seq k J z‖ ^ 2 * Real.exp (-φ z)) =
        ∫ z in Ω, ‖mollify (hε_pos k) (v J) z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) := fun k =>
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [u_seq, hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (φ2 z) ^ 2 * Real.exp (-φ z) = Real.exp (2 * φ2 z - φ z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        rw [← hexp]; ring
    have hrew_lim : (∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) =
        ∫ z in Ω, ‖v J z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) :=
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [v, hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (-φ2 z) ^ 2 * Real.exp (2 * φ2 z - φ z) = Real.exp (-φ z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp only [Nat.cast_ofNat]; ring
        rw [← hexp]; ring
    simp_rw [hrew_k]; rw [hrew_lim]
    refine tendsto_weighted_sq_of_L2 hΩ hK1_cpt hK1_sub
      (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
      (fun z _ => (Real.exp_pos _).le) (hv_L2 J)
      (fun k => by
        have hY := young_L2_mollify (hε_pos k) (hv_L2 J)
        exact ⟨(contDiff_mollify (hε_pos k) ((hv_L2 J).locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable, by
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
          have heq : (fun x : E n => ‖mollify (hε_pos k) (v J) x‖ₑ ^ ENNReal.toReal (2 : ENNReal)) =
              fun x : E n => ENNReal.ofReal (‖mollify (hε_pos k) (v J) x‖ ^ 2) := by
            funext x; rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [heq]
          simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] using hY.1.hasFiniteIntegral⟩)
      (fun z hz => hv_zero J z fun hm => hz ⟨z, hm, 0, Metric.mem_closedBall_self hδ_pos.le, by simp⟩)
      (fun k z hz => mollify_zero_off_thickening (hε_pos k) (hv_zero J) fun ⟨k0, hk0, y0, hy0, heq⟩ =>
        hz ⟨k0, hk0, y0, by simp only [Metric.mem_closedBall, dist_zero_right] at hy0 ⊢; exact le_trans hy0 (hε_le k), heq⟩)
      (tendsto_mollify_L2 (hv_L2 J) hε_pos hε_lim)
  have hlim_RHS2 :
      Tendsto (fun k => ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖dbarStarSmooth φ2 r (u_seq k) M z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-φ1 z))) := by
    refine tendsto_finsetSum _ fun M hM => ?_
    have hcard : M.card = r - 1 := (Finset.mem_filter.mp hM).2
    have hrew_k : ∀ k, (∫ z in Ω, ‖dbarStarSmooth φ2 r (u_seq k) M z‖ ^ 2 * Real.exp (-φ z)) =
        ∫ z in Ω, ‖mollify (hε_pos k) (b M) z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) := fun k =>
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        rw [hdbarStar_uk k M hcard z hz, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (φ2 z) ^ 2 * Real.exp (-φ z) = Real.exp (2 * φ2 z - φ z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        rw [← hexp]; ring
    have hrew_lim : (∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-φ1 z)) =
        ∫ z in Ω, ‖b M z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) :=
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [b, hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (-φ1 z) ^ 2 * Real.exp (2 * φ2 z - φ z) = Real.exp (-φ1 z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp only [φ1, φ2, Nat.cast_ofNat]; ring
        calc ‖a M z‖ ^ 2 * Real.exp (-φ1 z)
            = ‖a M z‖ ^ 2 * (Real.exp (-φ1 z) ^ 2 * Real.exp (2 * φ2 z - φ z)) := by rw [hexp]
          _ = Real.exp (-φ1 z) ^ 2 * ‖a M z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) := by ring
    simp_rw [hrew_k]; rw [hrew_lim]
    refine tendsto_weighted_sq_of_L2 hΩ hK1_cpt hK1_sub
      (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
      (fun z _ => (Real.exp_pos _).le) (hb_L2 M)
      (fun k => by
        have hY := young_L2_mollify (hε_pos k) (hb_L2 M)
        exact ⟨(contDiff_mollify (hε_pos k) ((hb_L2 M).locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable, by
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
          have heq : (fun x : E n => ‖mollify (hε_pos k) (b M) x‖ₑ ^ ENNReal.toReal (2 : ENNReal)) =
              fun x : E n => ENNReal.ofReal (‖mollify (hε_pos k) (b M) x‖ ^ 2) := by
            funext x; rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [heq]
          simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] using hY.1.hasFiniteIntegral⟩)
      (fun z hz => hb_zero M z fun hm => hz ⟨z, hm, 0, Metric.mem_closedBall_self hδ_pos.le, by simp⟩)
      (fun k z hz => mollify_zero_off_thickening (hε_pos k) (hb_zero M) fun ⟨k0, hk0, y0, hy0, heq⟩ =>
        hz ⟨k0, hk0, y0, by simp only [Metric.mem_closedBall, dist_zero_right] at hy0 ⊢; exact le_trans hy0 (hε_le k), heq⟩)
      (tendsto_mollify_L2 (hb_L2 M) hε_pos hε_lim)
  have hlim_RHS1 :
      Tendsto (fun k => ∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖dbarSmooth r (u_seq k) L z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z))) := by
    refine tendsto_finsetSum _ fun L hL => ?_
    have hcard : L.card = r + 1 := (Finset.mem_filter.mp hL).2
    let F_seq : ℕ → E n → ℂ := fun k z =>
      if z ∈ Ω then mollify (hε_pos k) (h L) z +
        ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * mollify (hε_pos k) (v (L.erase j)) z
      else 0
    let F_lim : E n → ℂ := fun z =>
      if z ∈ Ω then (Real.exp (-φ2 z) : ℂ) * g L z else 0
    have hF_lim_eq : ∀ z ∈ Ω, F_lim z = h L z +
        ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * v (L.erase j) z := by
      intro z hz
      simp only [F_lim, h, v, hz, ↓reduceIte, mul_sub, Finset.mul_sum]
      have hsum_eq : (∑ j ∈ L, (Real.exp (-φ2 z) : ℂ) * (sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * u (L.erase j) z)) =
          ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * ((Real.exp (-φ2 z) : ℂ) * u (L.erase j) z) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq]; ring
    have hrew_k : ∀ k, (∫ z in Ω, ‖dbarSmooth r (u_seq k) L z‖ ^ 2 * Real.exp (-φ z)) =
        ∫ z in Ω, ‖F_seq k z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) := fun k =>
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        rw [hdbar_uk k L hcard z hz, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        simp only [F_seq, hz, ↓reduceIte]
        have hexp : Real.exp (φ2 z) ^ 2 * Real.exp (-φ z) = Real.exp (2 * φ2 z - φ z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        rw [← hexp]; ring
    have hrew_lim : (∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z)) =
        ∫ z in Ω, ‖F_lim z‖ ^ 2 * Real.exp (2 * φ2 z - φ z) :=
      setIntegral_congr_fun hΩ.measurableSet fun z hz => by
        simp only [F_lim, hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (-φ2 z) ^ 2 * Real.exp (2 * φ2 z - φ z) = Real.exp (-φ z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp only [Nat.cast_ofNat]; ring
        rw [← hexp]; ring
    simp_rw [hrew_k]; rw [hrew_lim]
    -- Bound |dbarCoeff j φ2| ≤ M0 on compact K1
    obtain ⟨M0, hM0_nn, hM0_le⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ j : Fin n, ∀ z ∈ K1,
        ‖dbarCoeff j (fun w => (φ2 w : ℂ)) z‖ ≤ M0 := by
      have hsup : ContinuousOn (fun z => ∑ j : Fin n, ‖dbarCoeff j (fun w => (φ2 w : ℂ)) z‖) K1 :=
        continuousOn_finsetSum _ fun j _ => (hcont_dbarφ2 j).norm.mono hK1_sub
      rcases K1.eq_empty_or_nonempty with hKe | hne
      · exact ⟨0, le_rfl, fun _ z hz => absurd (hKe ▸ hz) (notMem_empty _)⟩
      · obtain ⟨z0, _, hmax⟩ := hK1_cpt.exists_isMaxOn hne hsup
        refine ⟨max 0 (∑ j : Fin n, ‖dbarCoeff j (fun w => (φ2 w : ℂ)) z0‖), le_max_left _ _, fun j z hz => ?_⟩
        exact le_trans (Finset.single_le_sum (f := fun i => ‖dbarCoeff i (fun w => (φ2 w : ℂ)) z‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (le_trans (hmax hz) (le_max_right _ _))
    have hFk_zero : ∀ k z, z ∉ K1 → F_seq k z = 0 := fun k z hz => by
      have hnot : z ∉ K + Metric.closedBall (0 : E n) (ε k) := fun ⟨k0, hk0, y0, hy0, heq⟩ =>
        hz ⟨k0, hk0, y0, by simp only [Metric.mem_closedBall, dist_zero_right] at hy0 ⊢; exact le_trans hy0 (hε_le k), heq⟩
      have h0 : mollify (hε_pos k) (h L) z = 0 := mollify_zero_off_thickening (hε_pos k) (hh_zero L) hnot
      have h1 : ∀ j, mollify (hε_pos k) (v (L.erase j)) z = 0 := fun j =>
        mollify_zero_off_thickening (hε_pos k) (hv_zero _) hnot
      simp [F_seq, h0, h1]
    have hF_lim_zero : ∀ z, z ∉ K1 → F_lim z = 0 := fun z hz => by
      have hnotK : z ∉ K := fun hm => hz ⟨z, hm, 0, Metric.mem_closedBall_self hδ_pos.le, by simp⟩
      simp [F_lim, hg_zero L z hnotK]
    have hF_lim_L2 : MemLp F_lim 2 (volume : Measure (E n)) :=
      hmul_L2 (hg_L2 L) (hg_zero L)
        (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ2_sm.continuousOn.neg))
    have hFk_L2 : ∀ k, MemLp (F_seq k) 2 (volume : Measure (E n)) := fun k => by
      have hcont : Continuous (F_seq k) := by
        refine continuous_iff_continuousAt.mpr fun z => ?_
        by_cases hz : z ∈ Ω
        · have heq : F_seq k =ᶠ[𝓝 z] fun w => mollify (hε_pos k) (h L) w +
              ∑ j ∈ L, sgn j L * dbarCoeff j (fun y => (φ2 y : ℂ)) w * mollify (hε_pos k) (v (L.erase j)) w := by
            filter_upwards [hΩ.mem_nhds hz] with w hw; simp [F_seq, hw]
          rw [continuousAt_congr heq]
          refine (contDiff_mollify (hε_pos k) ((hh_L2 L).locallyIntegrable (by norm_num))).continuous.continuousAt.add ?_
          exact (continuousOn_finsetSum L fun j _ =>
            (continuousOn_const.mul (hcont_dbarφ2 j)).mul
              (contDiff_mollify (hε_pos k) ((hv_L2 _).locallyIntegrable (by norm_num))).continuous.continuousOn).continuousAt
              (hΩ.mem_nhds hz)
        · have hnot : z ∉ K1 := fun hm => hz (hK1_sub hm)
          have heq : F_seq k =ᶠ[𝓝 z] 0 := by
            filter_upwards [hK1_cpt.isClosed.isOpen_compl.mem_nhds hnot] with w hw; exact hFk_zero k w hw
          rw [continuousAt_congr heq]; exact continuousAt_const
      have hsupp : HasCompactSupport (F_seq k) :=
        HasCompactSupport.of_support_subset_isCompact hK1_cpt fun z hz => by
          by_contra hnot; exact hz (hFk_zero k z hnot)
      exact hcont.memLp_of_hasCompactSupport hsupp
    have hL2_lim : Tendsto (fun k => ∫ z : E n, ‖F_seq k z - F_lim z‖ ^ 2) atTop (𝓝 0) := by
      -- Pointwise bound by 2 * ‖mollify h - h‖^2 + 2 * (r+1) * M0^2 * ∑_{j ∈ L} ‖mollify v_j - v_j‖^2
      have hpt_L2 : ∀ k z,
          ‖F_seq k z - F_lim z‖ ^ 2 ≤
            2 * ‖mollify (hε_pos k) (h L) z - h L z‖ ^ 2 +
            (2 * ((L.card : ℝ) * M0 ^ 2)) * ∑ j ∈ L, ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖ ^ 2 := by
        intro k z
        by_cases hzK : z ∈ K1
        · have hzΩ : z ∈ Ω := hK1_sub hzK
          have hsub_eq : F_seq k z - F_lim z = (mollify (hε_pos k) (h L) z - h L z) +
              ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z *
                (mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z) := by
            rw [hF_lim_eq z hzΩ]
            simp only [F_seq, hzΩ, ↓reduceIte]
            rw [show (mollify (hε_pos k) (h L) z +
                  ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * mollify (hε_pos k) (v (L.erase j)) z) -
                (h L z + ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * v (L.erase j) z) =
                (mollify (hε_pos k) (h L) z - h L z) +
                ((∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * mollify (hε_pos k) (v (L.erase j)) z) -
                  ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z * v (L.erase j) z) by ring]
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsub_eq]
          set A := mollify (hε_pos k) (h L) z - h L z
          set B := ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z *
            (mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z)
          have hAB : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
            nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
          have hB_le : ‖B‖ ^ 2 ≤ ((L.card : ℝ) * M0 ^ 2) *
              ∑ j ∈ L, ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖ ^ 2 := by
            have hB1 : ‖B‖ ≤ ∑ j ∈ L, M0 * ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖ := by
              calc ‖B‖ ≤ ∑ j ∈ L, ‖sgn j L * dbarCoeff j (fun w => (φ2 w : ℂ)) z *
                    (mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z)‖ := norm_sum_le _ _
                _ ≤ _ := Finset.sum_le_sum fun j _ => by
                    have hs : ‖sgn j L‖ = 1 := by simp [sgn]
                    rw [norm_mul, norm_mul, hs, one_mul]
                    exact mul_le_mul_of_nonneg_right (hM0_le j z hzK) (norm_nonneg _)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ => M0)
              (fun j => ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖)
            have hsq := le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) hcs
            simpa [Finset.sum_const, nsmul_eq_mul] using hsq
          nlinarith
        · rw [hFk_zero k z hzK, hF_lim_zero z hzK, sub_self, norm_zero, zero_pow (by norm_num)]
          exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hint_m : ∀ {G : E n → ℂ}, MemLp G 2 (volume : Measure (E n)) → ∀ k,
          Integrable (fun z : E n => ‖mollify (hε_pos k) G z - G z‖ ^ 2) volume := by
        intro G hG k
        have hY := young_L2_mollify (hε_pos k) hG
        have hm_L2 : MemLp (mollify (hε_pos k) G) 2 volume :=
          ⟨(contDiff_mollify (hε_pos k) (hG.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable, by
            rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
            have heq : (fun x : E n => ‖mollify (hε_pos k) G x‖ₑ ^ ENNReal.toReal (2 : ENNReal)) =
                fun x : E n => ENNReal.ofReal (‖mollify (hε_pos k) G x‖ ^ 2) := by
              funext x; rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            rw [heq]
            simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] using hY.1.hasFiniteIntegral⟩
        exact (hm_L2.sub hG).norm.integrable_sq
      refine squeeze_zero (g := fun k =>
          2 * (∫ z : E n, ‖mollify (hε_pos k) (h L) z - h L z‖ ^ 2) +
          2 * ((L.card : ℝ) * M0 ^ 2) *
            ∑ j ∈ L, ∫ z : E n, ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖ ^ 2)
        (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ?_
      · have h1 := (hint_m (hh_L2 L) k).const_mul 2
        have h2 := (integrable_finsetSum L fun j _ => hint_m (hv_L2 (L.erase j)) k).const_mul (2 * ((L.card : ℝ) * M0 ^ 2))
        have hmono := integral_mono ((hFk_L2 k).sub hF_lim_L2).norm.integrable_sq (h1.add h2) (hpt_L2 k)
        simp only [Pi.add_apply, Pi.sub_apply] at hmono
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
          integral_finsetSum L fun j _ => hint_m (hv_L2 (L.erase j)) k] at hmono
        exact hmono
      · have hlim_h := tendsto_mollify_L2 (hh_L2 L) hε_pos hε_lim
        have hlim_v : Tendsto (fun k => ∑ j ∈ L, ∫ z : E n, ‖mollify (hε_pos k) (v (L.erase j)) z - v (L.erase j) z‖ ^ 2) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum L fun j _ => tendsto_mollify_L2 (hv_L2 (L.erase j)) hε_pos hε_lim
        have h0 : 2 * (0 : ℝ) + 2 * ((L.card : ℝ) * M0 ^ 2) * 0 = 0 := by ring
        rw [← h0]
        exact (tendsto_const_nhds.mul hlim_h).add (tendsto_const_nhds.mul hlim_v)
    exact tendsto_weighted_sq_of_L2 hΩ hK1_cpt hK1_sub
      (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hφ2_sm.continuousOn).sub hφ.continuousOn))
      (fun z _ => (Real.exp_pos _).le) hF_lim_L2 hFk_L2 hF_lim_zero hFk_zero hL2_lim
  exact le_of_tendsto_of_tendsto' hlim_LHS (hlim_RHS1.add (tendsto_const_nhds.mul hlim_RHS2)) hest_k

/-- Step 4B.4: Full weighted Hormander basic estimate on Dom(T*) ∩ Dom(S) via cutoff truncation η_k u → u! -/
private lemma weighted_hormander_estimate {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {Φ ψ φ : E n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ_nn : ∀ z ∈ Ω, 0 ≤ ψ z)
    (hlevi_lb : ∀ z ∈ Ω, ∀ v : E n,
      (1 + 2 * ∑ j : Fin n, ‖delCoeff j (fun w => (ψ w : ℂ)) z‖ ^ 2) * ‖v‖ ^ 2 ≤ levi φ z v / 4)
    {m : ℕ}
    {η : ℕ → E n → ℝ}
    (hη_props : ∀ k : ℕ, ContDiff ℝ ∞ (η k) ∧ HasCompactSupport (η k) ∧ tsupport (η k) ⊆ Ω ∧
      (∀ z, 0 ≤ η k z ∧ η k z ≤ 1) ∧
      (∀ z ∈ Ω, Φ z ≤ (k : ℝ) → η k z = 1) ∧
      (∀ z ∈ Ω, (k : ℝ) + 1 ≤ Φ z → η k z = 0))
    (hη_dbar : ∀ k : ℕ, m + 2 ≤ k → ∀ z ∈ Ω,
      (∑ j : Fin n, ‖dbarCoeff j (fun w => (η k w : ℂ)) z‖ ^ 2) ≤ Real.exp (ψ z))
    {r : ℕ} (hr : 1 ≤ r)
    (hBH : ∀ (u : Form n), (∀ J, ContDiff ℝ ∞ (u J)) → (∀ J, HasCompactSupport (u J)) →
      (∀ J, tsupport (u J) ⊆ Ω) →
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖dbarSmooth r u L z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖dbarStarSmooth φ r u M z‖ ^ 2 * Real.exp (-φ z)) =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∑ j : Fin n, ∫ z in Ω, ‖dbarCoeff j (u J) z‖ ^ 2 * Real.exp (-φ z)) +
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, (levi φ z (leviVec u M z) / 4) * Real.exp (-φ z)))
    {u g a : Form n}
    (hu_L2 : weightedL2 Ω (fun z => φ z - ψ z) r u)
    (hg_L2 : weightedL2 Ω φ (r + 1) g)
    (ha_L2 : weightedL2 Ω (fun z => φ z - 2 * ψ z) (r - 1) a)
    (hdbar : dbarDist Ω r u g)
    (hadj : weightedAdjointDist Ω (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) r u a) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
    (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
        ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z)) +
    2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-(φ z - 2 * ψ z))) := by
  let φ1 : E n → ℝ := fun z => φ z - 2 * ψ z
  let φ2 : E n → ℝ := fun z => φ z - ψ z
  have hφ1_sm : ContDiffOn ℝ ∞ φ1 Ω := hφ.sub (contDiffOn_const.mul hψ)
  have hφ2_sm : ContDiffOn ℝ ∞ φ2 Ω := hφ.sub hψ
  -- For each k, define shifted index k' = m + 2 + k and cutoffs η_{k'}
  let idx : ℕ → ℕ := fun k => m + 2 + k
  let u_k : ℕ → Form n := fun k J z => (η (idx k) z : ℂ) * u J z
  let g_k : ℕ → Form n := fun k L z =>
    if L.card = r + 1 then
      (η (idx k) z : ℂ) * g L z +
        ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z
    else 0
  let a_k : ℕ → Form n := fun k M z =>
    if M.card = r - 1 then
      (η (idx k) z : ℂ) * a M z -
        (Real.exp (-ψ z) : ℂ) *
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z
    else 0
  -- Helper: weighted MemLp on Ω implies unweighted MemLp on Ω after multiplying by compactly-supported continuous function
  have hcut_L2 : ∀ {w_fn : E n → ℝ} {F : E n → ℂ} {c : E n → ℂ} {K : Set (E n)},
      ContinuousOn w_fn Ω → IsCompact K → K ⊆ Ω →
      MemLp (fun z => F z * (Real.exp (-w_fn z / 2) : ℂ)) 2 (volume.restrict Ω) →
      Continuous c → (∀ z, z ∉ K → c z = 0) →
      MemLp (fun z => c z * F z) 2 (volume.restrict Ω) := by
    intro w_fn F c K hw hK hKΩ hF hc hc0
    obtain ⟨B, hB_nn, hB_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖c z * (Real.exp (w_fn z / 2) : ℂ)‖ ≤ B := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, fun _ h => absurd h (notMem_empty _)⟩
      · have hcont : ContinuousOn (fun z => ‖c z * (Real.exp (w_fn z / 2) : ℂ)‖) K :=
          ((hc.continuousOn.mono hKΩ).mul
            (Complex.ofRealCLM.continuous.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn ((hw.mono hKΩ).div_const 2)))).norm
        obtain ⟨z0, _, hmax⟩ := hK.exists_isMaxOn hne hcont
        exact ⟨max 0 ‖c z0 * (Real.exp (w_fn z0 / 2) : ℂ)‖, le_max_left _ _,
          fun z hz => le_trans (hmax hz) (le_max_right _ _)⟩
    have hmeas : AEStronglyMeasurable (fun z => c z * F z) (volume.restrict Ω) := by
      have hfactor : EqOn (fun z => c z * F z)
          (fun z => (c z * (Real.exp (w_fn z / 2) : ℂ)) * (F z * (Real.exp (-w_fn z / 2) : ℂ))) Ω := by
        intro z _
        dsimp only
        rw [show (c z * (Real.exp (w_fn z / 2) : ℂ)) * (F z * (Real.exp (-w_fn z / 2) : ℂ)) =
          c z * F z * ((Real.exp (w_fn z / 2) : ℂ) * (Real.exp (-w_fn z / 2) : ℂ)) by ring]
        rw [← Complex.ofReal_mul, ← Real.exp_add, show w_fn z / 2 + -w_fn z / 2 = 0 by ring,
          Real.exp_zero, Complex.ofReal_one, mul_one]
      have hc_m : AEStronglyMeasurable (fun z => c z * (Real.exp (w_fn z / 2) : ℂ)) (volume.restrict Ω) :=
        (hc.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hw.div_const 2)))).aestronglyMeasurable hΩ.measurableSet
      exact (hc_m.mul hF.aestronglyMeasurable).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => (hfactor hz).symm)
    refine (hF.const_smul B).mono hmeas ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    by_cases hzK : z ∈ K
    · have hfac : c z * F z = (c z * (Real.exp (w_fn z / 2) : ℂ)) * (F z * (Real.exp (-w_fn z / 2) : ℂ)) := by
        rw [show (c z * (Real.exp (w_fn z / 2) : ℂ)) * (F z * (Real.exp (-w_fn z / 2) : ℂ)) =
          c z * F z * ((Real.exp (w_fn z / 2) : ℂ) * (Real.exp (-w_fn z / 2) : ℂ)) by ring]
        rw [← Complex.ofReal_mul, ← Real.exp_add, show w_fn z / 2 + -w_fn z / 2 = 0 by ring,
          Real.exp_zero, Complex.ofReal_one, mul_one]
      rw [Pi.smul_apply, hfac, norm_mul, norm_smul, Real.norm_of_nonneg hB_nn]
      exact mul_le_mul_of_nonneg_right (hB_le z hzK) (norm_nonneg _)
    · simp [Pi.smul_apply, hc0 z hzK]; positivity
  -- Apply compact_weighted_estimate for each k
  have hest_k : ∀ k : ℕ,
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u_k k J z‖ ^ 2 * Real.exp (-φ z)) ≤
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖g_k k L z‖ ^ 2 * Real.exp (-φ z)) +
      2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖a_k k M z‖ ^ 2 * Real.exp (-φ1 z)) := by
    intro k
    have hp := hη_props (idx k)
    let Kk : Set (E n) := tsupport (η (idx k))
    have hKk_cpt : IsCompact Kk := hp.2.1
    have hKk_sub : Kk ⊆ Ω := hp.2.2.1
    have hη_zero : ∀ z, z ∉ Kk → η (idx k) z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
    have hηc_sm : ContDiff ℝ ∞ (fun w => (η (idx k) w : ℂ)) := Complex.ofRealCLM.contDiff.comp hp.1
    have hdbar_η_cont : ∀ j : Fin n, Continuous (dbarCoeff j (fun w => (η (idx k) w : ℂ))) := fun j =>
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hηc_sm.continuous_fderiv (by simp))).add
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
          (hηc_sm.continuous_fderiv (by simp))))).div_const 2
    have hdel_η_cont : ∀ j : Fin n, Continuous (delCoeff j (fun w => (η (idx k) w : ℂ))) := fun j =>
      (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hηc_sm.continuous_fderiv (by simp))).sub
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
          (hηc_sm.continuous_fderiv (by simp))))).div_const 2
    have hdbar_η_zero : ∀ j z, z ∉ Kk → dbarCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 := by
      intro j z hz
      have hzero : η (idx k) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have hczero : (fun w => (η (idx k) w : ℂ)) =ᶠ[𝓝 z] 0 := hzero.mono fun w hw => by simp [hw]
      have hfd : fderiv ℝ (fun w => (η (idx k) w : ℂ)) z = 0 := by rw [hczero.fderiv_eq]; simp
      simp [dbarCoeff_eq, hfd]
    have hdel_η_zero : ∀ j z, z ∉ Kk → delCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 := by
      intro j z hz
      have hzero : η (idx k) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have hczero : (fun w => (η (idx k) w : ℂ)) =ᶠ[𝓝 z] 0 := hzero.mono fun w hw => by simp [hw]
      have hfd : fderiv ℝ (fun w => (η (idx k) w : ℂ)) z = 0 := by rw [hczero.fderiv_eq]; simp
      simp [delCoeff, hfd]
    have huk_L2 : ∀ J, MemLp (u_k k J) 2 (volume.restrict Ω) := fun J =>
      hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J) hηc_sm.continuous fun z hz => by simp [hη_zero z hz]
    have huk_zero : ∀ J z, z ∉ Kk → u_k k J z = 0 := fun J z hz => by simp [u_k, hη_zero z hz]
    have hgk_L2 : ∀ L, MemLp (g_k k L) 2 (volume.restrict Ω) := fun L => by
      by_cases hL : L.card = r + 1
      · simp only [g_k, hL, ↓reduceIte]
        refine (hcut_L2 hφ.continuousOn hKk_cpt hKk_sub (hg_L2.1 L) hηc_sm.continuous
          fun z hz => by simp [hη_zero z hz]).add ?_
        refine memLp_finsetSum L fun j _ => ?_
        exact hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _)
          (continuous_const.mul (hdbar_η_cont j)) fun z hz => by simp [hdbar_η_zero j z hz]
      · simp [g_k, hL]
    have hgk_zero : ∀ L z, z ∉ Kk → g_k k L z = 0 := fun L z hz => by
      by_cases hL : L.card = r + 1
      · simp only [g_k, hL, ↓reduceIte, hη_zero z hz, Complex.ofReal_zero, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun j _ => by simp [hdbar_η_zero j z hz]
      · simp [g_k, hL]
    have hak_L2 : ∀ M, MemLp (a_k k M) 2 (volume.restrict Ω) := fun M => by
      by_cases hM : M.card = r - 1
      · simp only [a_k, hM, ↓reduceIte]
        have h1 := hcut_L2 hφ1_sm.continuousOn hKk_cpt hKk_sub (ha_L2.1 M) hηc_sm.continuous
          fun z hz => by simp [hη_zero z hz]
        have h2 : MemLp (fun z => (Real.exp (-ψ z) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z) 2 (volume.restrict Ω) := by
          have heq : (fun z => (Real.exp (-ψ z) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
              sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z) =
              fun z => ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
                (if z ∈ Ω then (Real.exp (-ψ z) : ℂ) * sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z else 0) *
                u (insert j M) z := by
            -- We only need ae equality on Ω!
            funext z; simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hz : z ∈ Ω
            · simp [hz]; ring
            · simp [hz, hdel_η_zero j z (fun hm => hz (hKk_sub hm))]
          rw [heq]
          refine memLp_finsetSum _ fun j _ => ?_
          have hc_cont : Continuous (fun z => if z ∈ Ω then (Real.exp (-ψ z) : ℂ) * sgn j (insert j M) *
              delCoeff j (fun w => (η (idx k) w : ℂ)) z else 0) := by
            refine continuous_iff_continuousAt.mpr fun z => ?_
            by_cases hz : z ∈ Ω
            · have hev : (fun w => if w ∈ Ω then (Real.exp (-ψ w) : ℂ) * sgn j (insert j M) *
                  delCoeff j (fun y => (η (idx k) y : ℂ)) w else 0) =ᶠ[𝓝 z]
                  fun w => (Real.exp (-ψ w) : ℂ) * sgn j (insert j M) * delCoeff j (fun y => (η (idx k) y : ℂ)) w := by
                filter_upwards [hΩ.mem_nhds hz] with w hw; simp [hw]
              rw [continuousAt_congr hev]
              exact (((Complex.ofRealCLM.continuous.continuousAt.comp
                (Real.continuous_exp.continuousAt.comp (hψ.contDiffAt (hΩ.mem_nhds hz)).continuousAt.neg)).mul
                continuousAt_const).mul (hdel_η_cont j).continuousAt)
            · have hnot : z ∉ Kk := fun hm => hz (hKk_sub hm)
              have hev : (fun w => if w ∈ Ω then (Real.exp (-ψ w) : ℂ) * sgn j (insert j M) *
                  delCoeff j (fun y => (η (idx k) y : ℂ)) w else 0) =ᶠ[𝓝 z] 0 := by
                filter_upwards [hKk_cpt.isClosed.isOpen_compl.mem_nhds hnot] with w hw
                by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, hdel_η_zero j w hw]
              rw [continuousAt_congr hev]; exact continuousAt_const
          exact hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _) hc_cont
            fun z hz => by by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, hdel_η_zero j z hz]
        exact h1.sub h2
      · simp [a_k, hM]
    have hak_zero : ∀ M z, z ∉ Kk → a_k k M z = 0 := fun M z hz => by
      by_cases hM : M.card = r - 1
      · simp only [a_k, hM, ↓reduceIte, hη_zero z hz, Complex.ofReal_zero, zero_mul, zero_sub, neg_eq_zero]
        rw [Finset.sum_eq_zero fun j _ => by simp [hdel_η_zero j z hz], mul_zero]
      · simp [a_k, hM]
    -- Verify dbarDist Ω r (u_k k) (g_k k)
    have hdbar_k : dbarDist Ω r (u_k k) (g_k k) := by
      intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
      let ϕ' : E n → ℂ := fun z => (η (idx k) z : ℂ) * ϕ z
      have hϕ'_sm : ContDiff ℝ ∞ ϕ' := hηc_sm.mul hϕ_sm
      have hϕ'_supp : HasCompactSupport ϕ' := hϕ_supp.mul_left
      have hϕ'_tsupp : tsupport ϕ' ⊆ Ω := subset_trans tsupport_mul_subset_right hϕ_tsupp
      have hdist := hdbar L hL ϕ' hϕ'_sm hϕ'_supp hϕ'_tsupp
      have hprod : ∀ j z, dbarCoeff j ϕ' z =
          dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z + (η (idx k) z : ℂ) * dbarCoeff j ϕ z := fun j z =>
        dbarCoeff_mul j (hηc_sm.differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
      have hint_u : ∀ (F : E n → ℂ) (c : E n → ℂ),
          MemLp F 2 (volume.restrict Ω) → Continuous c → HasCompactSupport c → tsupport c ⊆ Ω →
          IntegrableOn (fun z => F z * c z) Ω volume := by
        intro F c hF hc hcsupp hctsupp
        have hcL2 : MemLp c 2 (volume.restrict Ω) :=
          (hc.memLp_of_hasCompactSupport hcsupp).restrict Ω
        exact hF.integrable_mul hcL2
      -- Split integrals on both sides
      have hL_eq : (∫ z in Ω, g_k k L z * ϕ z) =
          (∫ z in Ω, g L z * ϕ' z) +
          ∑ j ∈ L, sgn j L * ∫ z in Ω, u (L.erase j) z * (dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z) := by
        have hi1 : IntegrableOn (fun z => g L z * ϕ' z) Ω volume := by
          have hg_cut : MemLp (fun z => (η (idx k) z : ℂ) * g L z) 2 (volume.restrict Ω) :=
            hcut_L2 hφ.continuousOn hKk_cpt hKk_sub (hg_L2.1 L) hηc_sm.continuous fun z hz => by simp [hη_zero z hz]
          exact (hint_u _ ϕ hg_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun
            (fun z _ => by simp [ϕ']; ring) hΩ.measurableSet
        have hi2 : ∀ j ∈ L, IntegrableOn (fun z => sgn j L * (u (L.erase j) z *
            (dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z))) Ω volume := fun j _ => by
          have hu_cut : MemLp (fun z => dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z) 2 (volume.restrict Ω) :=
            hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _) (hdbar_η_cont j) (hdbar_η_zero j)
          exact ((hint_u _ ϕ hu_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun
            (fun z _ => by ring) hΩ.measurableSet).const_mul _
        have heq_f : EqOn (fun z => g_k k L z * ϕ z)
            (fun z => g L z * ϕ' z + ∑ j ∈ L, sgn j L * (u (L.erase j) z *
              (dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z))) Ω := by
          intro z _
          simp only [g_k, hL, ↓reduceIte, add_mul, Finset.sum_mul, ϕ']
          congr 1; · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
        rw [setIntegral_congr_fun hΩ.measurableSet heq_f, integral_add hi1 (integrable_finsetSum L hi2),
          integral_finsetSum L hi2]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]
      have hR_eq : ∀ j ∈ L,
          (∫ z in Ω, u (L.erase j) z * dbarCoeff j ϕ' z) =
          (∫ z in Ω, u (L.erase j) z * (dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z)) +
          (∫ z in Ω, u_k k (L.erase j) z * dbarCoeff j ϕ z) := fun j _ => by
        have hiA : IntegrableOn (fun z => u (L.erase j) z * (dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * ϕ z)) Ω volume := by
          have hu_cut := hcut_L2 hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 (L.erase j)) (hdbar_η_cont j) (hdbar_η_zero j)
          exact (hint_u _ ϕ hu_cut hϕ_sm.continuous hϕ_supp hϕ_tsupp).congr_fun (fun z _ => by ring) hΩ.measurableSet
        have hdbϕ_cont : Continuous (dbarCoeff j ϕ) :=
          (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hϕ_sm.continuous_fderiv (by simp))).add
            (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
              (hϕ_sm.continuous_fderiv (by simp))))).div_const 2
        have hdbϕ_tsupp : tsupport (dbarCoeff j ϕ) ⊆ tsupport ϕ :=
          closure_minimal (fun z hz => by
            by_contra hnot
            have hz0 : ϕ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hfd : fderiv ℝ ϕ z = 0 := by rw [hz0.fderiv_eq]; simp
            exact hz (by simp [dbarCoeff_eq, hfd])) isClosed_closure
        have hdbϕ_supp : HasCompactSupport (dbarCoeff j ϕ) :=
          HasCompactSupport.of_support_subset_isCompact hϕ_supp (subset_trans (subset_tsupport _) hdbϕ_tsupp)
        have hiB : IntegrableOn (fun z => u_k k (L.erase j) z * dbarCoeff j ϕ z) Ω volume :=
          hint_u _ _ (huk_L2 _) hdbϕ_cont hdbϕ_supp (subset_trans hdbϕ_tsupp hϕ_tsupp)
        rw [← integral_add hiA hiB]
        refine setIntegral_congr_fun hΩ.measurableSet fun z _ => by rw [hprod j z]; simp only [u_k]; ring
      rw [hL_eq, hdist, Finset.sum_congr rfl fun j hj => by rw [hR_eq j hj, mul_add], Finset.sum_add_distrib]
      ring
    -- Verify weightedAdjointDist Ω φ1 φ2 r (u_k k) (a_k k)
    have hadj_k : weightedAdjointDist Ω φ1 φ2 r (u_k k) (a_k k) := by
      intro w hw_sm hw_supp hw_tsupp hw_deg
      let w' : Form n := fun M z => (η (idx k) z : ℂ) * w M z
      have hw'_sm : ∀ M, ContDiff ℝ ∞ (w' M) := fun M => hηc_sm.mul (hw_sm M)
      have hw'_supp : ∀ M, HasCompactSupport (w' M) := fun M => (hw_supp M).mul_left
      have hw'_tsupp : ∀ M, tsupport (w' M) ⊆ Ω := fun M => subset_trans tsupport_mul_subset_right (hw_tsupp M)
      have hw'_deg : ∀ M, M.card ≠ r - 1 → w' M = 0 := fun M hne => by funext z; simp [w', hw_deg M hne]
      have hrel := hadj w' hw'_sm hw'_supp hw'_tsupp hw'_deg
      -- Product rule: dbarSmooth (r - 1) w' J z = η z * dbarSmooth (r - 1) w J z + ∑ j ∈ J, sgn j J * dbarCoeff j η z * w (J.erase j) z
      have hdbar_w' : ∀ J : Finset (Fin n), J.card = r → ∀ z : E n,
          dbarSmooth (r - 1) w' J z = (η (idx k) z : ℂ) * dbarSmooth (r - 1) w J z +
            ∑ j ∈ J, sgn j J * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z * w (J.erase j) z := by
        intro J hJ z
        have hcard' : J.card = r - 1 + 1 := by omega
        simp only [dbarSmooth, hcard', ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show dbarCoeff j (w' (J.erase j)) z =
          dbarCoeff j (fun y => (η (idx k) y : ℂ)) z * w (J.erase j) z +
            (η (idx k) z : ℂ) * dbarCoeff j (w (J.erase j)) z from
          dbarCoeff_mul j (hηc_sm.differentiable (by simp) z) ((hw_sm _).differentiable (by simp) z)]
        ring
      -- Integrability helper for compactly-supported continuous-on-Ω × weighted-L2 on Ω
      have hint_cw : ∀ {F : E n → ℂ} {c : E n → ℂ} {wt : E n → ℝ} {Kc : Set (E n)},
          ContinuousOn wt Ω → IsCompact Kc → Kc ⊆ Ω →
          MemLp (fun z => F z * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω) →
          ContinuousOn c Ω → (∀ z, z ∉ Kc → c z = 0) →
          IntegrableOn (fun z => c z * conj (F z) * (Real.exp (-wt z) : ℂ)) Ω volume := by
        intro F c wt Kc hwt hKc hKcΩ hF hc hc0
        have hc_L2 : MemLp (fun z => c z * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω) := by
          have hc_ext : Continuous (fun z => if z ∈ Ω then c z * (Real.exp (-wt z / 2) : ℂ) else 0) := by
            refine continuous_iff_continuousAt.mpr fun z => ?_
            by_cases hz : z ∈ Ω
            · have hev : (fun y => if y ∈ Ω then c y * (Real.exp (-wt y / 2) : ℂ) else 0) =ᶠ[𝓝 z]
                  fun y => c y * (Real.exp (-wt y / 2) : ℂ) := by
                filter_upwards [hΩ.mem_nhds hz] with y hy; simp [hy]
              rw [continuousAt_congr hev]
              exact (hc.continuousAt (hΩ.mem_nhds hz)).mul (Complex.ofRealCLM.continuous.continuousAt.comp
                (Real.continuous_exp.continuousAt.comp ((hwt.continuousAt (hΩ.mem_nhds hz)).neg.div_const 2)))
            · have hnot : z ∉ Kc := fun hm => hz (hKcΩ hm)
              have hev : (fun y => if y ∈ Ω then c y * (Real.exp (-wt y / 2) : ℂ) else 0) =ᶠ[𝓝 z] 0 := by
                filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hnot] with y hy
                by_cases hyΩ : y ∈ Ω <;> simp [hyΩ, hc0 y hy]
              rw [continuousAt_congr hev]; exact continuousAt_const
          have hc_supp : HasCompactSupport (fun z => if z ∈ Ω then c z * (Real.exp (-wt z / 2) : ℂ) else 0) :=
            HasCompactSupport.of_support_subset_isCompact hKc fun z hz => by
              by_contra hnot; refine hz ?_; by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, hc0 z hnot]
          exact ((hc_ext.memLp_of_hasCompactSupport hc_supp).restrict Ω).ae_eq
            (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => by simp [hz])
        have hF_conj : MemLp (fun z => conj (F z) * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω) := by
          have hm : AEStronglyMeasurable (fun z => conj (F z) * (Real.exp (-wt z / 2) : ℂ)) (volume.restrict Ω) :=
            (Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable).congr
              (Eventually.of_forall fun z => by
                change conj (F z * (Real.exp (-wt z / 2) : ℂ)) = conj (F z) * (Real.exp (-wt z / 2) : ℂ)
                rw [map_mul, Complex.conj_ofReal])
          refine hF.mono hm (Eventually.of_forall fun z => ?_)
          simp
        refine (hc_L2.integrable_mul hF_conj).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
        change (c z * (Real.exp (-wt z / 2) : ℂ)) * (conj (F z) * (Real.exp (-wt z / 2) : ℂ)) =
          c z * conj (F z) * (Real.exp (-wt z) : ℂ)
        rw [show (c z * (Real.exp (-wt z / 2) : ℂ)) * (conj (F z) * (Real.exp (-wt z / 2) : ℂ)) =
          c z * conj (F z) * ((Real.exp (-wt z / 2) : ℂ) * (Real.exp (-wt z / 2) : ℂ)) by ring]
        rw [← Complex.ofReal_mul, ← Real.exp_add, show -wt z / 2 + -wt z / 2 = -wt z by ring]
      -- Expand LHS of hrel and subtract the cross term
      have hLHS_rel_eq :
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∫ z in Ω, dbarSmooth (r - 1) w' J z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) =
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (u_k k J z) * (Real.exp (-φ2 z) : ℂ)) +
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∑ j ∈ J, ∫ z in Ω, sgn j J * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
              w (J.erase j) z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hcard : J.card = r := (Finset.mem_filter.mp hJ).2
        have hdbw_cont : Continuous (dbarSmooth (r - 1) w J) := by
          have hcard' : J.card = r - 1 + 1 := by omega
          have heq : dbarSmooth (r - 1) w J = fun z => ∑ j ∈ J, sgn j J * dbarCoeff j (w (J.erase j)) z := by
            funext z; simp [dbarSmooth, hcard']
          rw [heq]
          refine continuous_finsetSum J fun j _ => continuous_const.mul ?_
          exact (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp ((hw_sm _).continuous_fderiv (by simp))).add
            (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
              ((hw_sm _).continuous_fderiv (by simp))))).div_const 2
        have hi1 : IntegrableOn (fun z => dbarSmooth (r - 1) w J z * conj (u_k k J z) * (Real.exp (-φ2 z) : ℂ)) Ω volume := by
          have h0 := hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J) (hηc_sm.continuous.mul hdbw_cont).continuousOn
            fun z hz => by simp [hη_zero z hz]
          refine h0.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
          change ((η (idx k) z : ℂ) * dbarSmooth (r - 1) w J z) * conj (u J z) * (Real.exp (-φ2 z) : ℂ) =
            dbarSmooth (r - 1) w J z * conj ((η (idx k) z : ℂ) * u J z) * (Real.exp (-φ2 z) : ℂ)
          rw [map_mul, Complex.conj_ofReal]; ring
        have hi2 : ∀ j ∈ J, IntegrableOn (fun z => sgn j J * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
            w (J.erase j) z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) Ω volume := fun j _ =>
          hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 J)
            (((continuous_const.mul (hdbar_η_cont j)).mul (hw_sm _).continuous).continuousOn)
            fun z hz => by simp [hdbar_η_zero j z hz]
        rw [← integral_finsetSum J hi2, ← integral_add hi1 (integrable_finsetSum J hi2)]
        refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
        rw [hdbar_w' J hcard z]
        simp only [u_k, map_mul, Complex.conj_ofReal, add_mul, Finset.sum_mul]
        congr 1; ring
      -- Re-index cross term by (M, j) with |M| = r - 1, j ∉ M
      have hcross_bij :
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∑ j ∈ J, ∫ z in Ω, sgn j J * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
              w (J.erase j) z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) =
          ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
              ∫ z in Ω, sgn j (insert j M) * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
                w M z * conj (u (insert j M) z) * (Real.exp (-φ2 z) : ℂ) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1], Finset.notMem_erase _ _⟩
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
          have h1e : p1.1.erase p1.2 = p2.1.erase p2.2 := by simpa using congrArg Sigma.fst heq
          have h1 : p1.1 = p2.1 := by
            have := congrArg (fun S => insert p1.2 S) h1e
            rw [Finset.insert_erase hp1.2, h2, Finset.insert_erase hp2.2] at this; exact this
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1]; omega, Finset.mem_insert_self _ _⟩
          · exact Sigma.ext (Finset.erase_insert hq.2) (heq_of_eq rfl)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.insert_erase hp.2]
      -- Expand RHS of goal: ∫ w M * conj (a_k k M) * e^{-φ1}
      have hRHS_goal :
          (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∫ z in Ω, w M z * conj (a_k k M z) * (Real.exp (-φ1 z) : ℂ)) =
          (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∫ z in Ω, w' M z * conj (a M z) * (Real.exp (-φ1 z) : ℂ)) -
          (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
              ∫ z in Ω, sgn j (insert j M) * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
                w M z * conj (u (insert j M) z) * (Real.exp (-φ2 z) : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M hM => ?_
        have hcard : M.card = r - 1 := (Finset.mem_filter.mp hM).2
        have hi1 : IntegrableOn (fun z => w' M z * conj (a M z) * (Real.exp (-φ1 z) : ℂ)) Ω volume :=
          hint_cw hφ1_sm.continuousOn hKk_cpt hKk_sub (ha_L2.1 M) (hw'_sm M).continuous.continuousOn
            fun z hz => by simp [w', hη_zero z hz]
        have hi2 : ∀ j ∈ Finset.univ.filter (fun j => j ∉ M),
            IntegrableOn (fun z => sgn j (insert j M) * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
              w M z * conj (u (insert j M) z) * (Real.exp (-φ2 z) : ℂ)) Ω volume := fun j _ =>
          hint_cw hφ2_sm.continuousOn hKk_cpt hKk_sub (hu_L2.1 _)
            (((continuous_const.mul (hdbar_η_cont j)).mul (hw_sm M).continuous).continuousOn)
            fun z hz => by simp [hdbar_η_zero j z hz]
        rw [← integral_finsetSum _ hi2, ← integral_sub hi1 (integrable_finsetSum _ hi2)]
        refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
        simp only [a_k, hcard, ↓reduceIte, w', map_sub, map_mul, map_sum, Complex.conj_ofReal, conj_sgn,
          sub_mul, mul_sub, Finset.mul_sum, Finset.sum_mul]
        congr 1; · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hcd : conj (delCoeff j (fun y => (η (idx k) y : ℂ)) z) = dbarCoeff j (fun y => (η (idx k) y : ℂ)) z := by
            have := congrArg (starRingEnd ℂ) (conj_dbarCoeff_real j (hp.1.differentiable (by simp) z))
            simpa [starRingEnd_self_apply] using this.symm
          rw [hcd]
          have hexp : (Real.exp (-ψ z) : ℂ) * (Real.exp (-φ1 z) : ℂ) = (Real.exp (-φ2 z) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp only [φ1, φ2]; ring
          calc w M z * ((Real.exp (-ψ z) : ℂ) * (sgn j (insert j M) * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z *
                conj (u (insert j M) z))) * (Real.exp (-φ1 z) : ℂ)
              = sgn j (insert j M) * dbarCoeff j (fun y => (η (idx k) y : ℂ)) z * w M z *
                conj (u (insert j M) z) * ((Real.exp (-ψ z) : ℂ) * (Real.exp (-φ1 z) : ℂ)) := by ring
            _ = _ := by rw [hexp]
      rw [hRHS_goal, ← hrel, hLHS_rel_eq, hcross_bij]
      ring
    exact compact_weighted_estimate hΩ hKk_cpt hKk_sub hψ hφ hlevi_lb hr hBH
      huk_L2 huk_zero hgk_L2 hgk_zero hak_L2 hak_zero hdbar_k hadj_k
  -- Now take k → ∞ via Dominated Convergence on all 3 sums!
  have hwt_sq_int : ∀ {wt : E n → ℝ} {F : E n → ℂ},
      MemLp (fun z => F z * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω) →
      IntegrableOn (fun z => ‖F z‖ ^ 2 * Real.exp (-wt z)) Ω volume := by
    intro wt F hF
    refine hF.norm.integrable_sq.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
    change ‖F z * (Real.exp (-wt z / 2) : ℂ)‖ ^ 2 = ‖F z‖ ^ 2 * Real.exp (-wt z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; simp only [Nat.cast_ofNat]; ring
  have hu_φ3_int : ∀ J, IntegrableOn (fun z => ‖u J z‖ ^ 2 * Real.exp (-φ z)) Ω volume := fun J => by
    have hmeas_φ3 : AEStronglyMeasurable (fun z => ‖u J z‖ ^ 2 * Real.exp (-φ z)) (volume.restrict Ω) := by
      have hm := (hwt_sq_int (hu_L2.1 J)).aestronglyMeasurable.mul
        ((Real.continuous_exp.comp_continuousOn hψ.continuousOn.neg).aestronglyMeasurable hΩ.measurableSet)
      refine hm.congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
      change (‖u J z‖ ^ 2 * Real.exp (-(φ z - ψ z))) * Real.exp (-ψ z) = ‖u J z‖ ^ 2 * Real.exp (-φ z)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine (hwt_sq_int (hu_L2.1 J)).mono' hmeas_φ3 ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hψ_nn z hz])) (sq_nonneg _)
  have hη_ev1 : ∀ z ∈ Ω, ∀ᶠ k in atTop, η (idx k) z = 1 := fun z hz => by
    obtain ⟨K, hK⟩ := exists_nat_gt (Φ z)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have hle : Φ z ≤ (idx k : ℝ) := by
      have : (K : ℝ) ≤ (idx k : ℝ) := by exact_mod_cast (show K ≤ m + 2 + k by omega)
      linarith
    exact (hη_props (idx k)).2.2.2.2.1 z hz hle
  have hη_ev_dbar0 : ∀ z ∈ Ω, ∀ j : Fin n, ∀ᶠ k in atTop,
      dbarCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 := fun z hz j => by
    obtain ⟨K, hK⟩ := exists_nat_gt (Φ z)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have hlt : Φ z < (idx k : ℝ) := by
      have : (K : ℝ) ≤ (idx k : ℝ) := by exact_mod_cast (show K ≤ m + 2 + k by omega)
      linarith
    have hev : (fun w => (η (idx k) w : ℂ)) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz, (hΦ.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually (Iio_mem_nhds hlt)] with w hw hΦw
      simp [(hη_props (idx k)).2.2.2.2.1 w hw hΦw.le]
    have hfd : fderiv ℝ (fun w => (η (idx k) w : ℂ)) z = 0 := by rw [hev.fderiv_eq]; simp
    simp [dbarCoeff_eq, hfd]
  have hη_ev_del0 : ∀ z ∈ Ω, ∀ j : Fin n, ∀ᶠ k in atTop,
      delCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 := fun z hz j => by
    filter_upwards [hη_ev_dbar0 z hz j] with k hk
    rw [← conj_dbarCoeff_real j ((hη_props (idx k)).1.differentiable (by simp) z), hk, map_zero]
  -- DCT 1: LHS → ∑ ‖u J‖² e^{-φ}
  have hDCT_LHS :
      Tendsto (fun k => ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u_k k J z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z))) := by
    refine tendsto_finsetSum _ fun J _ => ?_
    refine tendsto_integral_of_dominated_convergence (fun z => ‖u J z‖ ^ 2 * Real.exp (-φ z)) ?_
      (hu_φ3_int J) ?_ ?_
    · intro k
      have hm : AEStronglyMeasurable (fun z => (η (idx k) z) ^ 2 * (‖u J z‖ ^ 2 * Real.exp (-φ z))) (volume.restrict Ω) :=
        (((hη_props (idx k)).1.continuous.pow 2).aestronglyMeasurable).mul (hu_φ3_int J).aestronglyMeasurable
      refine hm.congr (Eventually.of_forall fun z => ?_)
      simp only [u_k, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hη_props (idx k)).2.2.2.1 z).1, mul_pow]
      ring
    · intro k
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      simp only [u_k, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hη_props (idx k)).2.2.2.1 z).1, mul_pow]
      have hle1 : η (idx k) z ^ 2 ≤ 1 := by
        have h01 := (hη_props (idx k)).2.2.2.1 z; nlinarith
      calc η (idx k) z ^ 2 * ‖u J z‖ ^ 2 * Real.exp (-φ z)
          = η (idx k) z ^ 2 * (‖u J z‖ ^ 2 * Real.exp (-φ z)) := by ring
        _ ≤ 1 * (‖u J z‖ ^ 2 * Real.exp (-φ z)) :=
            mul_le_mul_of_nonneg_right hle1 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = ‖u J z‖ ^ 2 * Real.exp (-φ z) := one_mul _
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hη_ev1 z hz] with k hk
      simp [u_k, hk]
  -- DCT 2: RHS1 → ∑ ‖g L‖² e^{-φ}
  have hDCT_RHS1 :
      Tendsto (fun k => ∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖g_k k L z‖ ^ 2 * Real.exp (-φ z)) atTop
        (𝓝 (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z))) := by
    refine tendsto_finsetSum _ fun L hL => ?_
    have hcard : L.card = r + 1 := (Finset.mem_filter.mp hL).2
    let dom : E n → ℝ := fun z =>
      2 * (‖g L z‖ ^ 2 * Real.exp (-φ z)) +
      2 * ∑ j ∈ L, ‖u (L.erase j) z‖ ^ 2 * Real.exp (-φ2 z)
    have hdom_int : IntegrableOn dom Ω volume :=
      ((hwt_sq_int (hg_L2.1 L)).const_mul 2).add
        ((integrable_finsetSum L fun j _ => hwt_sq_int (hu_L2.1 (L.erase j))).const_mul 2)
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro k
      have hgk_m : AEStronglyMeasurable (fun z => g_k k L z * (Real.exp (-φ z / 2) : ℂ)) (volume.restrict Ω) := by
        have h1 : AEStronglyMeasurable (fun z => (η (idx k) z : ℂ) * (g L z * (Real.exp (-φ z / 2) : ℂ))) (volume.restrict Ω) :=
          (Complex.ofRealCLM.continuous.comp (hη_props (idx k)).1.continuous).aestronglyMeasurable.mul (hg_L2.1 L).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z => ∑ j ∈ L,
            (sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ)) *
              (u (L.erase j) z * (Real.exp (-φ2 z / 2) : ℂ))) (volume.restrict Ω) := by
          refine Finset.aestronglyMeasurable_fun_sum L fun j _ => ?_
          have hc : ContinuousOn (fun z => sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ)) Ω := by
            have hηc : ContDiff ℝ ∞ (fun w => (η (idx k) w : ℂ)) := Complex.ofRealCLM.contDiff.comp (hη_props (idx k)).1
            have hdb : Continuous (dbarCoeff j (fun w => (η (idx k) w : ℂ))) :=
              (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hηc.continuous_fderiv (by simp))).add
                (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
                  (hηc.continuous_fderiv (by simp))))).div_const 2
            exact (continuousOn_const.mul hdb.continuousOn).mul
              (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2)))
          exact (hc.aestronglyMeasurable hΩ.measurableSet).mul (hu_L2.1 _).aestronglyMeasurable
        refine (h1.add h2).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
        change (η (idx k) z : ℂ) * (g L z * (Real.exp (-φ z / 2) : ℂ)) +
            (∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ) *
              (u (L.erase j) z * (Real.exp (-φ2 z / 2) : ℂ))) =
            g_k k L z * (Real.exp (-φ z / 2) : ℂ)
        dsimp only [g_k]
        rw [if_pos hcard, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hexp : (Real.exp (-ψ z / 2) : ℂ) * (Real.exp (-φ2 z / 2) : ℂ) = (Real.exp (-φ z / 2) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp [φ2]; ring
          calc sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ) *
                (u (L.erase j) z * (Real.exp (-φ2 z / 2) : ℂ))
              = sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z *
                ((Real.exp (-ψ z / 2) : ℂ) * (Real.exp (-φ2 z / 2) : ℂ)) := by ring
            _ = _ := by rw [hexp]
      refine (hgk_m.norm.pow 2).congr (Eventually.of_forall fun z => ?_)
      change ‖g_k k L z * (Real.exp (-φ z / 2) : ℂ)‖ ^ 2 = ‖g_k k L z‖ ^ 2 * Real.exp (-φ z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      congr 2; simp only [Nat.cast_ofNat]; ring
    · intro k
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      simp only [g_k, hcard, ↓reduceIte]
      set A := (η (idx k) z : ℂ) * g L z
      set B := ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z
      have hAB : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
        nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
      have hA_le : ‖A‖ ^ 2 ≤ ‖g L z‖ ^ 2 := by
        have h01 := (hη_props (idx k)).2.2.2.1 z
        simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1, mul_pow]
        have hle1 : η (idx k) z ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
        nlinarith [sq_nonneg ‖g L z‖]
      have hB_le : ‖B‖ ^ 2 ≤ Real.exp (ψ z) * ∑ j ∈ L, ‖u (L.erase j) z‖ ^ 2 := by
        have hB1 : ‖B‖ ≤ ∑ j ∈ L, ‖dbarCoeff j (fun w => (η (idx k) w : ℂ)) z‖ * ‖u (L.erase j) z‖ := by
          calc ‖B‖ ≤ ∑ j ∈ L, ‖sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun j _ => by
                have hs : ‖sgn j L‖ = 1 := by simp [sgn]
                rw [norm_mul, norm_mul, hs, one_mul]
        have hcs := le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) (Finset.sum_mul_sq_le_sq_mul_sq L _ _)
        have hsub : (∑ j ∈ L, ‖dbarCoeff j (fun w => (η (idx k) w : ℂ)) z‖ ^ 2) ≤ Real.exp (ψ z) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _ => sq_nonneg _)
            (hη_dbar (idx k) (by dsimp [idx]; omega) z hz)
        exact le_trans hcs (mul_le_mul_of_nonneg_right hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hexp_eq : Real.exp (ψ z) * (∑ j ∈ L, ‖u (L.erase j) z‖ ^ 2) * Real.exp (-φ z) =
          ∑ j ∈ L, ‖u (L.erase j) z‖ ^ 2 * Real.exp (-φ2 z) := by
        rw [mul_right_comm, ← Real.exp_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_comm]; congr 2; dsimp [φ2]; ring
      have hexp_nn : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
      dsimp only [dom]
      nlinarith
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      have hev_all : ∀ᶠ k in atTop, η (idx k) z = 1 ∧ ∀ j ∈ L, dbarCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 :=
        (hη_ev1 z hz).and ((Filter.eventually_all_finset L).mpr fun j _ => hη_ev_dbar0 z hz j)
      filter_upwards [hev_all] with k ⟨hk1, hk0⟩
      have hsum0 : ∑ j ∈ L, sgn j L * dbarCoeff j (fun w => (η (idx k) w : ℂ)) z * u (L.erase j) z = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hk0 j hj]
      simp [g_k, hcard, hk1, hsum0]
  -- DCT 3: RHS2 → ∑ ‖a M‖² e^{-φ1}
  have hDCT_RHS2 :
      Tendsto (fun k => ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖a_k k M z‖ ^ 2 * Real.exp (-φ1 z)) atTop
        (𝓝 (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-φ1 z))) := by
    refine tendsto_finsetSum _ fun M hM => ?_
    have hcard : M.card = r - 1 := (Finset.mem_filter.mp hM).2
    let dom : E n → ℝ := fun z =>
      2 * (‖a M z‖ ^ 2 * Real.exp (-φ1 z)) +
      2 * ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 * Real.exp (-φ2 z)
    have hdom_int : IntegrableOn dom Ω volume :=
      ((hwt_sq_int (ha_L2.1 M)).const_mul 2).add
        ((integrable_finsetSum _ fun j _ => hwt_sq_int (hu_L2.1 (insert j M))).const_mul 2)
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro k
      have hak_m : AEStronglyMeasurable (fun z => a_k k M z * (Real.exp (-φ1 z / 2) : ℂ)) (volume.restrict Ω) := by
        have h1 : AEStronglyMeasurable (fun z => (η (idx k) z : ℂ) * (a M z * (Real.exp (-φ1 z / 2) : ℂ))) (volume.restrict Ω) :=
          (Complex.ofRealCLM.continuous.comp (hη_props (idx k)).1.continuous).aestronglyMeasurable.mul (ha_L2.1 M).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z => ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            (sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ)) *
              (u (insert j M) z * (Real.exp (-φ2 z / 2) : ℂ))) (volume.restrict Ω) := by
          refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
          have hc : ContinuousOn (fun z => sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z *
              (Real.exp (-ψ z / 2) : ℂ)) Ω := by
            have hηc : ContDiff ℝ ∞ (fun w => (η (idx k) w : ℂ)) := Complex.ofRealCLM.contDiff.comp (hη_props (idx k)).1
            have hdl : Continuous (delCoeff j (fun w => (η (idx k) w : ℂ))) :=
              (((ContinuousLinearMap.apply ℝ ℂ (eVec j)).continuous.comp (hηc.continuous_fderiv (by simp))).sub
                (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (fVec j)).continuous.comp
                  (hηc.continuous_fderiv (by simp))))).div_const 2
            exact (continuousOn_const.mul hdl.continuousOn).mul
              (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2)))
          exact (hc.aestronglyMeasurable hΩ.measurableSet).mul (hu_L2.1 _).aestronglyMeasurable
        refine (h1.sub h2).congr (ae_restrict_of_forall_mem hΩ.measurableSet fun z _ => ?_)
        change (η (idx k) z : ℂ) * (a M z * (Real.exp (-φ1 z / 2) : ℂ)) -
            (∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
              sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ) *
                (u (insert j M) z * (Real.exp (-φ2 z / 2) : ℂ))) =
            a_k k M z * (Real.exp (-φ1 z / 2) : ℂ)
        dsimp only [a_k]
        rw [if_pos hcard, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hexp : (Real.exp (-ψ z / 2) : ℂ) * (Real.exp (-φ2 z / 2) : ℂ) =
              (Real.exp (-ψ z) : ℂ) * (Real.exp (-φ1 z / 2) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
            congr 2; dsimp [φ1, φ2]; ring
          calc sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * (Real.exp (-ψ z / 2) : ℂ) *
                (u (insert j M) z * (Real.exp (-φ2 z / 2) : ℂ))
              = sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z *
                ((Real.exp (-ψ z / 2) : ℂ) * (Real.exp (-φ2 z / 2) : ℂ)) := by ring
            _ = _ := by rw [hexp]; ring
      refine (hak_m.norm.pow 2).congr (Eventually.of_forall fun z => ?_)
      change ‖a_k k M z * (Real.exp (-φ1 z / 2) : ℂ)‖ ^ 2 = ‖a_k k M z‖ ^ 2 * Real.exp (-φ1 z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      congr 2; simp only [Nat.cast_ofNat]; ring
    · intro k
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      simp only [a_k, hcard, ↓reduceIte]
      set A := (η (idx k) z : ℂ) * a M z
      set B := (Real.exp (-ψ z) : ℂ) * ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
        sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z
      have hAB : ‖A - B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2
        nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
      have hA_le : ‖A‖ ^ 2 ≤ ‖a M z‖ ^ 2 := by
        have h01 := (hη_props (idx k)).2.2.2.1 z
        simp only [A, norm_mul, Complex.norm_real, Real.norm_of_nonneg h01.1, mul_pow]
        have hle1 : η (idx k) z ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
        nlinarith [sq_nonneg ‖a M z‖]
      have hB_le : ‖B‖ ^ 2 ≤ Real.exp (-2 * ψ z) * (Real.exp (ψ z) *
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2) := by
        rw [show ‖B‖ ^ 2 = Real.exp (-2 * ψ z) * ‖∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z‖ ^ 2 by
          simp only [B, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
          congr 2; simp only [Nat.cast_ofNat]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hB1 : ‖∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
            sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z‖ ≤
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
              ‖dbarCoeff j (fun w => (η (idx k) w : ℂ)) z‖ * ‖u (insert j M) z‖ := by
          calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
                ‖sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun j _ => by
                have hs : ‖sgn j (insert j M)‖ = 1 := by simp [sgn]
                have hcd : ‖delCoeff j (fun w => (η (idx k) w : ℂ)) z‖ =
                    ‖dbarCoeff j (fun w => (η (idx k) w : ℂ)) z‖ := by
                  rw [← conj_dbarCoeff_real j ((hη_props (idx k)).1.differentiable (by simp) z), Complex.norm_conj]
                rw [norm_mul, norm_mul, hs, one_mul, hcd]
        have hcs := le_trans (pow_le_pow_left₀ (norm_nonneg _) hB1 2) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
        have hsub : (∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖dbarCoeff j (fun w => (η (idx k) w : ℂ)) z‖ ^ 2) ≤
            Real.exp (ψ z) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
            (hη_dbar (idx k) (by dsimp [idx]; omega) z hz)
        exact le_trans hcs (mul_le_mul_of_nonneg_right hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hexp_eq : Real.exp (-2 * ψ z) * (Real.exp (ψ z) *
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2) * Real.exp (-φ1 z) =
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ M), ‖u (insert j M) z‖ ^ 2 * Real.exp (-φ2 z) := by
        rw [← mul_assoc, ← Real.exp_add, mul_right_comm, ← Real.exp_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_comm]; congr 2; dsimp [φ1, φ2]; ring
      have hexp_nn : 0 ≤ Real.exp (-φ1 z) := (Real.exp_pos _).le
      dsimp only [dom]
      nlinarith
    · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      have hev_all : ∀ᶠ k in atTop, η (idx k) z = 1 ∧
          ∀ j ∈ Finset.univ.filter (fun j => j ∉ M), delCoeff j (fun w => (η (idx k) w : ℂ)) z = 0 :=
        (hη_ev1 z hz).and ((Filter.eventually_all_finset _).mpr fun j _ => hη_ev_del0 z hz j)
      filter_upwards [hev_all] with k ⟨hk1, hk0⟩
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ M),
          sgn j (insert j M) * delCoeff j (fun w => (η (idx k) w : ℂ)) z * u (insert j M) z = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hk0 j hj]
      simp [a_k, hcard, hk1, hsum0]
  exact le_of_tendsto_of_tendsto' hDCT_LHS (hDCT_RHS1.add (tendsto_const_nhds.mul hDCT_RHS2)) hest_k

end S4

namespace S5
open Set MeasureTheory Filter Topology ContinuousLinearMap OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical

open Set MeasureTheory Filter Topology ContinuousLinearMap OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical

/- ## Shared definitions (matching Sections 1-4) -/

private noncomputable abbrev eVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℂ)
private noncomputable abbrev fVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j Complex.I

private lemma dbarCoeff_eq {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) :
    dbarCoeff j φ z = (fderiv ℝ φ z (eVec j) + Complex.I * fderiv ℝ φ z (fVec j)) / 2 := rfl

private noncomputable def delCoeff {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) : ℂ :=
  (fderiv ℝ φ z (eVec j) - Complex.I * fderiv ℝ φ z (fVec j)) / 2

private noncomputable def sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ (J.filter (fun k => k < j)).card

private lemma conj_sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) :
    conj (sgn j J) = sgn j J := by
  simp [sgn]

private noncomputable def dbarSmooth {n : ℕ} (q : ℕ) (u : Form n) : Form n :=
  fun J z => if J.card = q + 1 then ∑ j ∈ J, sgn j J * dbarCoeff j (u (J.erase j)) z else 0

private def weightedL2 {n : ℕ} (Ω : Set (E n)) (wt : E n → ℝ) (q : ℕ) (u : Form n) : Prop :=
  (∀ J, MemLp (fun z => u J z * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω)) ∧
    ∀ J, J.card ≠ q → ∀ᵐ z ∂volume.restrict Ω, u J z = 0

private def dbarDist {n : ℕ} (Ω : Set (E n)) (q : ℕ) (u w : Form n) : Prop :=
  ∀ J : Finset (Fin n), J.card = q + 1 → ∀ φ : E n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z in Ω, w J z * φ z) =
      -(∑ j ∈ J, sgn j J * ∫ z in Ω, u (J.erase j) z * dbarCoeff j φ z)

private def weightedAdjointDist {n : ℕ} (Ω : Set (E n)) (φ1 φ2 : E n → ℝ) (r : ℕ) (u a : Form n) : Prop :=
  ∀ w : Form n,
    (∀ M, ContDiff ℝ ∞ (w M)) → (∀ M, HasCompactSupport (w M)) → (∀ M, tsupport (w M) ⊆ Ω) →
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (u J z) * (Real.exp (-φ2 z) : ℂ)) =
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, w M z * conj (a M z) * (Real.exp (-φ1 z) : ℂ)

private lemma dbarCoeff_mul {n : ℕ} {f g : E n → ℂ} {z : E n} (j : Fin n)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarCoeff j (fun x => f x * g x) z = dbarCoeff j f z * g z + f z * dbarCoeff j g z := by
  have hm := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  have hfe : fderiv ℝ (fun x => f x * g x) z (eVec j) = f z * fderiv ℝ g z (eVec j) + g z * fderiv ℝ f z (eVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (eVec j)) hm.fderiv
  have hff : fderiv ℝ (fun x => f x * g x) z (fVec j) = f z * fderiv ℝ g z (fVec j) + g z * fderiv ℝ f z (fVec j) := by
    simpa [smul_eq_mul] using congrArg (fun L => L (fVec j)) hm.fderiv
  simp only [dbarCoeff_eq, hfe, hff]; ring

private lemma dbarCoeff_contDiff {n : ℕ} {f : E n → ℂ} (j : Fin n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dbarCoeff j f) := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eVec j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec j)).contDiff.comp (hf.fderiv_right (by simp))
  have h2 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (fVec j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (fVec j)).contDiff.comp (hf.fderiv_right (by simp))
  exact (h1.add (contDiff_const.mul h2)).div_const 2

private lemma dbarCoeff_tsupport_subset {n : ℕ} {f : E n → ℂ} (j : Fin n) :
    tsupport (dbarCoeff j f) ⊆ tsupport f :=
  closure_minimal (fun z hz => by
    by_contra hnot
    have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ f z = 0 := by rw [h0.fderiv_eq]; simp
    exact hz (by simp [dbarCoeff_eq, hfd])) isClosed_closure

private lemma dbarSmooth_props {n : ℕ} {Ω : Set (E n)} {q : ℕ} {w : Form n}
    (hw_sm : ∀ M, ContDiff ℝ ∞ (w M)) (hw_supp : ∀ M, HasCompactSupport (w M))
    (hw_tsupp : ∀ M, tsupport (w M) ⊆ Ω) :
    (∀ J, ContDiff ℝ ∞ (dbarSmooth q w J)) ∧
    (∀ J, HasCompactSupport (dbarSmooth q w J)) ∧
    (∀ J, tsupport (dbarSmooth q w J) ⊆ Ω) := by
  have hsm : ∀ J, ContDiff ℝ ∞ (dbarSmooth q w J) := fun J => by
    by_cases hJ : J.card = q + 1
    · have heq : dbarSmooth q w J = fun z => ∑ j ∈ J, sgn j J * dbarCoeff j (w (J.erase j)) z := by
        funext z; simp [dbarSmooth, hJ]
      rw [heq]
      exact ContDiff.sum fun j _ => contDiff_const.mul (dbarCoeff_contDiff j (hw_sm _))
    · have heq : dbarSmooth q w J = 0 := by funext z; simp [dbarSmooth, hJ]
      rw [heq]; exact contDiff_const
  have htsupp : ∀ J, tsupport (dbarSmooth q w J) ⊆ ⋃ j ∈ J, tsupport (w (J.erase j)) := fun J => by
    have hcl : IsClosed (⋃ j ∈ J, tsupport (w (J.erase j))) :=
      isClosed_biUnion_finset fun j _ => isClosed_closure
    refine closure_minimal (fun z hz => ?_) hcl
    by_contra hnot
    refine hz ?_
    by_cases hJ : J.card = q + 1
    · simp only [dbarSmooth, hJ, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnj : z ∉ tsupport (w (J.erase j)) := fun hm => hnot (mem_biUnion hj hm)
      have h0 : dbarCoeff j (w (J.erase j)) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hnj (dbarCoeff_tsupport_subset j hm)
      simp [h0]
    · simp [dbarSmooth, hJ]
  have hsupp : ∀ J, HasCompactSupport (dbarSmooth q w J) := fun J => by
    have hcpt : IsCompact (⋃ j ∈ J, tsupport (w (J.erase j))) :=
      J.isCompact_biUnion fun j _ => hw_supp _
    exact HasCompactSupport.of_support_subset_isCompact hcpt (subset_trans (subset_tsupport _) (htsupp J))
  have hsub : ∀ J, tsupport (dbarSmooth q w J) ⊆ Ω := fun J =>
    subset_trans (htsupp J) (iUnion₂_subset fun j _ => hw_tsupp _)
  exact ⟨hsm, hsupp, hsub⟩

/- ## Section 5: Hilbert space FormL2, weighted dbar existence, and Banach-Alaoglu limit -/

private abbrev FormL2 {n : ℕ} (Ω : Set (E n)) :=
  PiLp 2 (fun _ : Finset (Fin n) => Lp ℂ 2 (volume.restrict Ω))

private noncomputable def toFormL2 {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) : FormL2 Ω :=
  WithLp.toLp 2 (fun J => (hu J).toLp (u J))

private noncomputable def fromFormL2 {n : ℕ} {Ω : Set (E n)} (x : FormL2 Ω) : Form n :=
  fun J z => (x J : E n → ℂ) z

private noncomputable def fromWeightedFormL2 {n : ℕ} {Ω : Set (E n)} (wt : E n → ℝ) (x : FormL2 Ω) : Form n :=
  fun J z => (x J : E n → ℂ) z * (Real.exp (wt z / 2) : ℂ)

private lemma formL2_inner {n : ℕ} {Ω : Set (E n)} (x y : FormL2 Ω) :
    ⟪x, y⟫_ℂ = ∑ J : Finset (Fin n), ∫ z in Ω, conj (x J z) * y J z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [RCLike.inner_apply, mul_comm]

private lemma formL2_norm_sq {n : ℕ} {Ω : Set (E n)} (x : FormL2 Ω) :
    ‖x‖ ^ 2 = ∑ J : Finset (Fin n), ∫ z in Ω, ‖(x J : E n → ℂ) z‖ ^ 2 := by
  have h1 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, x⟫_ℂ = ((∑ J : Finset (Fin n), ∫ z in Ω, ‖(x J : E n → ℂ) z‖ ^ 2 : ℝ) : ℂ) := by
    rw [formL2_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Complex.conj_mul']; norm_cast
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re, Complex.ofReal_re] at h3
  exact h3

private lemma toLp_eq_zero_of_ae {n : ℕ} {Ω : Set (E n)} {f : E n → ℂ}
    (hf : MemLp f 2 (volume.restrict Ω)) (h0 : f =ᵐ[volume.restrict Ω] 0) :
    hf.toLp f = 0 :=
  Lp.ext ((hf.coeFn_toLp.trans h0).trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)

private lemma formL2_norm_sq_eq_filter {n : ℕ} {Ω : Set (E n)} {q : ℕ} (x : FormL2 Ω)
    (hx : ∀ J : Finset (Fin n), J.card ≠ q → x J = 0) :
    ‖x‖ ^ 2 = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
      ∫ z in Ω, ‖(x J : E n → ℂ) z‖ ^ 2 := by
  rw [formL2_norm_sq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hnot => ?_
  have hne : J.card ≠ q := by simpa using hnot
  have h0 : (x J : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
    rw [hx J hne]; exact Lp.coeFn_zero _ _ _
  exact integral_eq_zero_of_ae (h0.mono fun z hz => by simp [hz])

private lemma toFormL2_apply_ae {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) (J : Finset (Fin n)) :
    (toFormL2 u hu J : E n → ℂ) =ᵐ[volume.restrict Ω] u J :=
  (hu J).coeFn_toLp

private lemma toFormL2_norm_sq {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) :
    ‖toFormL2 u hu‖ ^ 2 = ∑ J : Finset (Fin n), ∫ z in Ω, ‖u J z‖ ^ 2 := by
  rw [formL2_norm_sq]
  refine Finset.sum_congr rfl fun J _ =>
    integral_congr_ae ((toFormL2_apply_ae u hu J).mono fun z hz => by simp [hz])

private lemma fromWeightedFormL2_weightedL2 {n : ℕ} {Ω : Set (E n)} {wt : E n → ℝ} {q : ℕ}
    (x : FormL2 Ω) (hx : ∀ J : Finset (Fin n), J.card ≠ q → x J = 0) :
    weightedL2 Ω wt q (fromWeightedFormL2 wt x) := by
  refine ⟨fun J => ?_, fun J hne => ?_⟩
  · refine (Lp.memLp (x J)).ae_eq (Eventually.of_forall fun z => ?_)
    dsimp only [fromWeightedFormL2]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show wt z / 2 + -wt z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
  · have h0 : (x J : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
      rw [hx J hne]; exact Lp.coeFn_zero _ _ _
    exact h0.mono fun z hz => by simp [fromWeightedFormL2, hz]

private lemma fromWeightedFormL2_norm_sq {n : ℕ} {Ω : Set (E n)} {wt : E n → ℝ} {q : ℕ}
    (x : FormL2 Ω) (hx : ∀ J : Finset (Fin n), J.card ≠ q → x J = 0) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = q),
      ∫ z in Ω, ‖fromWeightedFormL2 wt x J z‖ ^ 2 * Real.exp (-wt z)) = ‖x‖ ^ 2 := by
  rw [formL2_norm_sq_eq_filter x hx]
  refine Finset.sum_congr rfl fun J _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [fromWeightedFormL2]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add,
    show (2 : ℕ) * (wt z / 2) + -wt z = 0 by push_cast; ring, Real.exp_zero, mul_one]

/-- Helper: continuous function on Ω vanishing off a compact subset K ⊆ Ω is MemLp 2 on Ω. -/
private lemma memLp_of_continuousOn_compact_support {n : ℕ} {Ω K : Set (E n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E n → ℂ} (hf : ContinuousOn f Ω) (hf0 : ∀ z, z ∉ K → f z = 0) :
    MemLp f 2 (volume.restrict Ω) := by
  have hext : Continuous (fun z => if z ∈ Ω then f z else 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have hev : (fun w => if w ∈ Ω then f w else 0) =ᶠ[𝓝 z] f := by
        filter_upwards [hΩ.mem_nhds hz] with w hw; simp [hw]
      rw [continuousAt_congr hev]; exact hf.continuousAt (hΩ.mem_nhds hz)
    · have hnot : z ∉ K := fun hm => hz (hKΩ hm)
      have hev : (fun w => if w ∈ Ω then f w else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with w hw
        by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, hf0 w hw]
      rw [continuousAt_congr hev]; exact continuousAt_const
  have hsupp : HasCompactSupport (fun z => if z ∈ Ω then f z else 0) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
      by_contra hnot; refine hz ?_; by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, hf0 z hnot]
  exact ((hext.memLp_of_hasCompactSupport hsupp).restrict Ω).ae_eq
    (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => by simp [hz])

/-- Integration by parts on Ω for compactly supported smooth functions: dbarDist (dbarSmooth w) = 0. -/
private lemma dbarDist_dbarSmooth_zero {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hint_dbar0 : ∀ (j : Fin n) (f : E n → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z : E n, dbarCoeff j f z) = 0)
    (hdbar_sq : ∀ (q : ℕ) (w : Form n), (∀ M, ContDiff ℝ ∞ (w M)) →
      ∀ L z, dbarSmooth (q + 1) (dbarSmooth q w) L z = 0)
    {r : ℕ} (hr : 1 ≤ r) {w : Form n}
    (hw_sm : ∀ M, ContDiff ℝ ∞ (w M)) (hw_supp : ∀ M, HasCompactSupport (w M))
    (hw_tsupp : ∀ M, tsupport (w M) ⊆ Ω) :
    dbarDist Ω r (dbarSmooth (r - 1) w) (fun _ _ => 0) := by
  intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
  have hdb_props := dbarSmooth_props (q := r - 1) hw_sm hw_supp hw_tsupp
  have hLHS : (∫ z in Ω, (0 : ℂ) * ϕ z) = 0 := by simp
  rw [hLHS]
  have hibp : ∀ j ∈ L, (∫ z in Ω, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z) =
      -(∫ z in Ω, dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z) := by
    intro j _
    let F : E n → ℂ := fun z => dbarSmooth (r - 1) w (L.erase j) z * ϕ z
    have hF_sm : ContDiff ℝ ∞ F := (hdb_props.1 _).mul hϕ_sm
    have hF_supp : HasCompactSupport F := hϕ_supp.mul_left
    have hF_tsupp : tsupport F ⊆ Ω := subset_trans tsupport_mul_subset_right hϕ_tsupp
    have h0 := hint_dbar0 j F hF_sm hF_supp
    have hprod : ∀ z, dbarCoeff j F z =
        dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z +
        dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z := fun z =>
      dbarCoeff_mul j ((hdb_props.1 _).differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
    have hi1 : Integrable (fun z => dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z) volume :=
      ((dbarCoeff_contDiff j (hdb_props.1 _)).continuous.mul hϕ_sm.continuous).integrable_of_hasCompactSupport
        hϕ_supp.mul_left
    have hi2 : Integrable (fun z => dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z) volume :=
      ((hdb_props.1 _).continuous.mul (dbarCoeff_contDiff j hϕ_sm).continuous).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hϕ_supp
          (subset_trans (subset_tsupport _) (dbarCoeff_tsupport_subset j))).mul_left)
    have hset1 : (∫ z in Ω, dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z) =
        ∫ z : E n, dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have hnz : z ∉ tsupport ϕ := fun hm => hz (hϕ_tsupp hm)
        simp [image_eq_zero_of_notMem_tsupport hnz]
    have hset2 : (∫ z in Ω, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z) =
        ∫ z : E n, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have hnz : z ∉ tsupport (dbarCoeff j ϕ) := fun hm => hz (hϕ_tsupp (dbarCoeff_tsupport_subset j hm))
        simp [image_eq_zero_of_notMem_tsupport hnz]
    rw [hset1, hset2]
    have hsum0 : (∫ z : E n, dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z) +
        (∫ z : E n, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z) = 0 := by
      rw [← integral_add hi1 hi2]
      simpa [hprod] using h0
    exact eq_neg_of_add_eq_zero_right hsum0
  have hRHS_eq : -(∑ j ∈ L, sgn j L * ∫ z in Ω, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z) =
      ∫ z in Ω, dbarSmooth r (dbarSmooth (r - 1) w) L z * ϕ z := by
    have hi : ∀ j ∈ L, IntegrableOn (fun z => sgn j L * dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z) Ω volume :=
      fun j _ =>
        ((continuous_const.mul (dbarCoeff_contDiff j (hdb_props.1 _)).continuous).mul hϕ_sm.continuous).integrable_of_hasCompactSupport
          hϕ_supp.mul_left |>.integrableOn
    calc -(∑ j ∈ L, sgn j L * ∫ z in Ω, dbarSmooth (r - 1) w (L.erase j) z * dbarCoeff j ϕ z)
        = -(∑ j ∈ L, sgn j L * -(∫ z in Ω, dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z)) := by
            congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hibp j hj]
      _ = ∑ j ∈ L, ∫ z in Ω, sgn j L * dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_neg, neg_neg, ← integral_const_mul]
            exact setIntegral_congr_fun hΩ.measurableSet fun z _ => by ring
      _ = ∫ z in Ω, ∑ j ∈ L, sgn j L * dbarCoeff j (dbarSmooth (r - 1) w (L.erase j)) z * ϕ z :=
            (integral_finsetSum L hi).symm
      _ = ∫ z in Ω, dbarSmooth r (dbarSmooth (r - 1) w) L z * ϕ z :=
            setIntegral_congr_fun hΩ.measurableSet fun z _ => by
              simp only [dbarSmooth, hL, ↓reduceIte, Finset.sum_mul]
  rw [hRHS_eq]
  have hsq0 : ∀ z, dbarSmooth r (dbarSmooth (r - 1) w) L z = 0 := fun z => by
    have hr1 : r = (r - 1) + 1 := by omega
    rw [hr1]; exact hdbar_sq (r - 1) w hw_sm L z
  simp [hsq0]

/-- Helper: extract dbarDist Ω (r - 1) (fromWeightedFormL2 φ1 w_vec) g from the weighted adjoint pairing. -/
private lemma dbarDist_of_weighted_pairing {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hint_dbar0 : ∀ (j : Fin n) (f : E n → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z : E n, dbarCoeff j f z) = 0)
    {φ1 φ2 : E n → ℝ} (hφ1_sm : ContDiffOn ℝ ∞ φ1 Ω) (hφ2_sm : ContDiffOn ℝ ∞ φ2 Ω)
    {r : ℕ} (hr : 1 ≤ r)
    {g : Form n} {g_vec w_vec : FormL2 Ω}
    (hg_vec_ae : ∀ J, (g_vec J : E n → ℂ) =ᵐ[volume.restrict Ω] fun z => g J z * (Real.exp (-φ2 z / 2) : ℂ))
    (hw_pair : ∀ (x y : FormL2 Ω),
      (∀ J, J.card ≠ r → x J = 0) → (∀ M, M.card ≠ r - 1 → y M = 0) →
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x) (fromWeightedFormL2 φ1 y) →
      ⟪w_vec, y⟫_ℂ = ⟪g_vec, x⟫_ℂ) :
    dbarDist Ω (r - 1) (fromWeightedFormL2 φ1 w_vec) g := by
  intro J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp
  have hJr : J.card = r := by omega
  let x_fn : Form n := fun J' z =>
    if J' = J then conj (ϕ z) * (Real.exp (φ2 z / 2) : ℂ) else 0
  let y_fn : Form n := fun M z =>
    -(∑ j ∈ J, if M = J.erase j then
      sgn j J * (Real.exp (φ1 z / 2) : ℂ) * conj (dbarCoeff j ϕ z) else 0)
  have hx_L2 : ∀ J', MemLp (x_fn J') 2 (volume.restrict Ω) := fun J' => by
    by_cases h : J' = J
    · simp only [x_fn, h, ↓reduceIte]
      exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
        ((Complex.continuous_conj.comp hϕ_sm.continuous).continuousOn.mul
          (Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2))))
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
    · simp [x_fn, h]
  have hy_L2 : ∀ M, MemLp (y_fn M) 2 (volume.restrict Ω) := fun M => by
    have hsum : MemLp (fun z => ∑ j ∈ J, if M = J.erase j then
        sgn j J * (Real.exp (φ1 z / 2) : ℂ) * conj (dbarCoeff j ϕ z) else 0) 2 (volume.restrict Ω) := by
      refine memLp_finsetSum J fun j _ => ?_
      by_cases h : M = J.erase j
      · simp only [h, ↓reduceIte]
        exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
          ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.div_const 2)))).mul
            (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn)
          fun z hz => by
            have h0 : dbarCoeff j ϕ z = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
            simp [h0]
      · simp [h]
    exact hsum.neg
  let x_test : FormL2 Ω := toFormL2 x_fn hx_L2
  let y_test : FormL2 Ω := toFormL2 y_fn hy_L2
  have hx_deg : ∀ J', J'.card ≠ r → x_test J' = 0 := fun J' hne => by
    have hneq : J' ≠ J := fun heq => hne (heq ▸ hJr)
    exact toLp_eq_zero_of_ae (hx_L2 J') (Eventually.of_forall fun z => by simp [x_fn, hneq])
  have hy_deg : ∀ M, M.card ≠ r - 1 → y_test M = 0 := fun M hne => by
    refine toLp_eq_zero_of_ae (hy_L2 M) (Eventually.of_forall fun z => ?_)
    dsimp only [y_fn]
    rw [Finset.sum_eq_zero fun j hj => by
      have hneq : M ≠ J.erase j := fun heq => by
        rw [heq, Finset.card_erase_of_mem hj, hJr] at hne; exact hne rfl
      simp [hneq], neg_zero]; rfl
  have htest_adj : weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x_test) (fromWeightedFormL2 φ1 y_test) := by
    intro w hw_sm hw_supp hw_tsupp
    have hL : (∑ J' ∈ Finset.univ.filter (fun J' : Finset (Fin n) => J'.card = r),
        ∫ z in Ω, dbarSmooth (r - 1) w J' z * conj (fromWeightedFormL2 φ2 x_test J' z) * (Real.exp (-φ2 z) : ℂ)) =
        ∫ z in Ω, dbarSmooth (r - 1) w J z * ϕ z := by
      rw [Finset.sum_eq_single J]
      · refine integral_congr_ae ?_
        filter_upwards [toFormL2_apply_ae x_fn hx_L2 J] with z hz
        dsimp only [fromWeightedFormL2]
        rw [hz]; simp only [x_fn, ↓reduceIte, map_mul, Complex.conj_conj, Complex.conj_ofReal]
        have hexp : (Real.exp (φ2 z / 2) : ℂ) * (Real.exp (φ2 z / 2) : ℂ) * (Real.exp (-φ2 z) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
            show φ2 z / 2 + φ2 z / 2 + -φ2 z = 0 by ring, Real.exp_zero, Complex.ofReal_one]
        calc dbarSmooth (r - 1) w J z * (ϕ z * (Real.exp (φ2 z / 2) : ℂ) * (Real.exp (φ2 z / 2) : ℂ)) * (Real.exp (-φ2 z) : ℂ)
            = dbarSmooth (r - 1) w J z * ϕ z *
              ((Real.exp (φ2 z / 2) : ℂ) * (Real.exp (φ2 z / 2) : ℂ) * (Real.exp (-φ2 z) : ℂ)) := by ring
          _ = dbarSmooth (r - 1) w J z * ϕ z := by rw [hexp, mul_one]
      · intro J' _ hneq
        refine integral_eq_zero_of_ae ?_
        filter_upwards [toFormL2_apply_ae x_fn hx_L2 J'] with z hz
        dsimp only [fromWeightedFormL2, x_test]
        rw [hz]; simp [x_fn, hneq]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJr⟩) hnot
    have hR : (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
        ∫ z in Ω, w M z * conj (fromWeightedFormL2 φ1 y_test M z) * (Real.exp (-φ1 z) : ℂ)) =
        -(∑ j ∈ J, sgn j J * ∫ z in Ω, w (J.erase j) z * dbarCoeff j ϕ z) := by
      have hterm : ∀ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          (∫ z in Ω, w M z * conj (fromWeightedFormL2 φ1 y_test M z) * (Real.exp (-φ1 z) : ℂ)) =
          -(∑ j ∈ J, if M = J.erase j then sgn j J * ∫ z in Ω, w (J.erase j) z * dbarCoeff j ϕ z else 0) := by
        intro M _
        have hae : (fun z => w M z * conj (fromWeightedFormL2 φ1 y_test M z) * (Real.exp (-φ1 z) : ℂ)) =ᵐ[volume.restrict Ω]
            fun z => -(∑ j ∈ J, if M = J.erase j then sgn j J * (w (J.erase j) z * dbarCoeff j ϕ z) else 0) := by
          filter_upwards [toFormL2_apply_ae y_fn hy_L2 M] with z hz
          dsimp only [fromWeightedFormL2]
          rw [hz]; dsimp only [y_fn]
          rw [map_mul, map_neg, map_sum, Complex.conj_ofReal, neg_mul, mul_neg, neg_mul,
            Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hM : M = J.erase j
          · subst hM
            simp only [↓reduceIte, map_mul, conj_sgn, Complex.conj_ofReal, Complex.conj_conj]
            have hexp : (Real.exp (φ1 z / 2) : ℂ) * (Real.exp (φ1 z / 2) : ℂ) * (Real.exp (-φ1 z) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
                show φ1 z / 2 + φ1 z / 2 + -φ1 z = 0 by ring, Real.exp_zero, Complex.ofReal_one]
            calc w (J.erase j) z * (sgn j J * (Real.exp (φ1 z / 2) : ℂ) * dbarCoeff j ϕ z * (Real.exp (φ1 z / 2) : ℂ)) *
                  (Real.exp (-φ1 z) : ℂ)
                = sgn j J * (w (J.erase j) z * dbarCoeff j ϕ z) *
                  ((Real.exp (φ1 z / 2) : ℂ) * (Real.exp (φ1 z / 2) : ℂ) * (Real.exp (-φ1 z) : ℂ)) := by ring
              _ = sgn j J * (w (J.erase j) z * dbarCoeff j ϕ z) := by rw [hexp, mul_one]
          · simp [hM]
        rw [integral_congr_ae hae, integral_neg]
        congr 1
        have hi : ∀ j ∈ J, IntegrableOn (fun z => if M = J.erase j then
            sgn j J * (w (J.erase j) z * dbarCoeff j ϕ z) else 0) Ω volume := fun j _ => by
          by_cases hM : M = J.erase j
          · simp only [hM, ↓reduceIte]
            exact ((continuous_const.mul ((hw_sm _).continuous.mul
              (dbarCoeff_contDiff j hϕ_sm).continuous)).integrable_of_hasCompactSupport
              ((HasCompactSupport.of_support_subset_isCompact hϕ_supp
                (subset_trans (subset_tsupport _) (dbarCoeff_tsupport_subset j))).mul_left.mul_left)).integrableOn
          · simp [hM]
        rw [integral_finsetSum J hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hM : M = J.erase j
        · simp only [hM, ↓reduceIte, integral_const_mul]
        · simp [hM]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.card_erase_of_mem hj, hJr]
    rw [hL, hR]
    have hdb_eq : ∀ z, dbarSmooth (r - 1) w J z * ϕ z =
        ∑ j ∈ J, sgn j J * (dbarCoeff j (w (J.erase j)) z * ϕ z) := fun z => by
      simp only [dbarSmooth, hJ, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hi_db : ∀ j ∈ J, IntegrableOn (fun z => sgn j J * (dbarCoeff j (w (J.erase j)) z * ϕ z)) Ω volume :=
      fun j _ =>
        ((continuous_const.mul ((dbarCoeff_contDiff j (hw_sm _)).continuous.mul
          hϕ_sm.continuous)).integrable_of_hasCompactSupport hϕ_supp.mul_left.mul_left).integrableOn
    rw [setIntegral_congr_fun hΩ.measurableSet fun z _ => hdb_eq z, integral_finsetSum J hi_db,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← mul_neg]
    congr 1
    let F : E n → ℂ := fun z => w (J.erase j) z * ϕ z
    have h0 := hint_dbar0 j F ((hw_sm _).mul hϕ_sm) hϕ_supp.mul_left
    have hprod : ∀ z, dbarCoeff j F z =
        dbarCoeff j (w (J.erase j)) z * ϕ z + w (J.erase j) z * dbarCoeff j ϕ z := fun z =>
      dbarCoeff_mul j ((hw_sm _).differentiable (by simp) z) (hϕ_sm.differentiable (by simp) z)
    have hi1 : Integrable (fun z => dbarCoeff j (w (J.erase j)) z * ϕ z) volume :=
      ((dbarCoeff_contDiff j (hw_sm _)).continuous.mul hϕ_sm.continuous).integrable_of_hasCompactSupport hϕ_supp.mul_left
    have hi2 : Integrable (fun z => w (J.erase j) z * dbarCoeff j ϕ z) volume :=
      ((hw_sm _).continuous.mul (dbarCoeff_contDiff j hϕ_sm).continuous).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hϕ_supp
          (subset_trans (subset_tsupport _) (dbarCoeff_tsupport_subset j))).mul_left)
    have hset1 : (∫ z in Ω, dbarCoeff j (w (J.erase j)) z * ϕ z) =
        ∫ z : E n, dbarCoeff j (w (J.erase j)) z * ϕ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport (fun hm => hz (hϕ_tsupp hm))]
    have hset2 : (∫ z in Ω, w (J.erase j) z * dbarCoeff j ϕ z) =
        ∫ z : E n, w (J.erase j) z * dbarCoeff j ϕ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport (fun hm => hz (hϕ_tsupp (dbarCoeff_tsupport_subset j hm)))]
    rw [hset1, hset2]
    have hsum0 : (∫ z : E n, dbarCoeff j (w (J.erase j)) z * ϕ z) +
        (∫ z : E n, w (J.erase j) z * dbarCoeff j ϕ z) = 0 := by
      rw [← integral_add hi1 hi2]; simpa [hprod] using h0
    exact eq_neg_of_add_eq_zero_left hsum0
  have hpair := hw_pair x_test y_test hx_deg hy_deg htest_adj
  have hRHS_pair : ⟪g_vec, x_test⟫_ℂ = conj (∫ z in Ω, g J z * ϕ z) := by
    rw [formL2_inner, Finset.sum_eq_single J]
    · rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hg_vec_ae J, toFormL2_apply_ae x_fn hx_L2 J] with z h1 h2
      rw [h1, h2]; simp only [x_fn, ↓reduceIte, map_mul, Complex.conj_ofReal]
      have hexp : (Real.exp (-φ2 z / 2) : ℂ) * (Real.exp (φ2 z / 2) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, show -φ2 z / 2 + φ2 z / 2 = 0 by ring,
          Real.exp_zero, Complex.ofReal_one]
      calc conj (g J z) * (Real.exp (-φ2 z / 2) : ℂ) * (conj (ϕ z) * (Real.exp (φ2 z / 2) : ℂ))
          = conj (g J z) * conj (ϕ z) * ((Real.exp (-φ2 z / 2) : ℂ) * (Real.exp (φ2 z / 2) : ℂ)) := by ring
        _ = conj (g J z) * conj (ϕ z) := by rw [hexp, mul_one]
    · intro J' _ hneq
      refine integral_eq_zero_of_ae ?_
      filter_upwards [toFormL2_apply_ae x_fn hx_L2 J'] with z hz
      dsimp only [x_test]
      rw [hz]; simp [x_fn, hneq]
    · intro hnot; exact absurd (Finset.mem_univ J) hnot
  have hLHS_pair : ⟪w_vec, y_test⟫_ℂ =
      conj (-(∑ j ∈ J, sgn j J * ∫ z in Ω, fromWeightedFormL2 φ1 w_vec (J.erase j) z * dbarCoeff j ϕ z)) := by
    rw [formL2_inner, map_neg, map_sum]
    have hterm : ∀ M : Finset (Fin n),
        (∫ z in Ω, conj ((w_vec M : E n → ℂ) z) * (y_test M : E n → ℂ) z) =
        -(∑ j ∈ J, if M = J.erase j then
          sgn j J * conj (∫ z in Ω, fromWeightedFormL2 φ1 w_vec (J.erase j) z * dbarCoeff j ϕ z) else 0) := fun M => by
      have hae : (fun z => conj ((w_vec M : E n → ℂ) z) * (y_test M : E n → ℂ) z) =ᵐ[volume.restrict Ω]
          fun z => -(∑ j ∈ J, if M = J.erase j then
            sgn j J * conj (fromWeightedFormL2 φ1 w_vec (J.erase j) z * dbarCoeff j ϕ z) else 0) := by
        filter_upwards [toFormL2_apply_ae y_fn hy_L2 M] with z hz
        rw [hz]; dsimp only [y_fn]
        rw [mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hM : M = J.erase j
        · subst hM
          simp only [↓reduceIte, fromWeightedFormL2, map_mul, Complex.conj_ofReal]
          ring
        · simp [hM]
      rw [integral_congr_ae hae, integral_neg]
      congr 1
      have hi : ∀ j ∈ J, IntegrableOn (fun z => if M = J.erase j then
          sgn j J * conj (fromWeightedFormL2 φ1 w_vec (J.erase j) z * dbarCoeff j ϕ z) else 0) Ω volume := fun j _ => by
        by_cases hM : M = J.erase j
        · subst hM
          simp only [↓reduceIte]
          have hc : MemLp (fun z => sgn j J * (Real.exp (φ1 z / 2) : ℂ) * conj (dbarCoeff j ϕ z)) 2 (volume.restrict Ω) :=
            memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
              ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
                (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.div_const 2)))).mul
                (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn)
              fun z hz => by
                have h0 : dbarCoeff j ϕ z = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
                simp [h0]
          have hw_conj : MemLp (fun z => conj ((w_vec (J.erase j) : E n → ℂ) z)) 2 (volume.restrict Ω) :=
            (Lp.memLp (w_vec (J.erase j))).mono
              (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable)
              (Eventually.of_forall fun z => by simp)
          refine (hc.integrable_mul hw_conj).congr (Eventually.of_forall fun z => ?_)
          change (sgn j J * (Real.exp (φ1 z / 2) : ℂ) * conj (dbarCoeff j ϕ z)) * conj ((w_vec (J.erase j) : E n → ℂ) z) =
            sgn j J * conj ((w_vec (J.erase j) : E n → ℂ) z * (Real.exp (φ1 z / 2) : ℂ) * dbarCoeff j ϕ z)
          rw [map_mul, map_mul, Complex.conj_ofReal]; ring
        · simp [hM]
      rw [integral_finsetSum J hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hM : M = J.erase j
      · simp only [hM, ↓reduceIte, integral_const_mul, integral_conj]
      · simp [hM]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_mul, conj_sgn]
  have hconj := congrArg conj (hLHS_pair.symm.trans (hpair.trans hRHS_pair))
  simpa using hconj.symm

/-- Step 5.1: Weighted L² existence for fixed weight pair (ψ, φ) via Hahn-Banach + Riesz! -/
private lemma exists_weighted_dbar_solution {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hint_dbar0 : ∀ (j : Fin n) (f : E n → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z : E n, dbarCoeff j f z) = 0)
    (hdbar_sq : ∀ (q : ℕ) (w : Form n), (∀ M, ContDiff ℝ ∞ (w M)) →
      ∀ L z, dbarSmooth (q + 1) (dbarSmooth q w) L z = 0)
    {ψ φ : E n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ_nn : ∀ z ∈ Ω, 0 ≤ ψ z)
    (hφ_ge : ∀ z ∈ Ω, ‖z‖ ^ 2 + 2 * ψ z ≤ φ z)
    {r : ℕ} (hr : 1 ≤ r)
    (hest : ∀ (u g a : Form n),
      weightedL2 Ω (fun z => φ z - ψ z) r u →
      weightedL2 Ω φ (r + 1) g →
      weightedL2 Ω (fun z => φ z - 2 * ψ z) (r - 1) a →
      dbarDist Ω r u g →
      weightedAdjointDist Ω (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) r u a →
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
      (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z)) +
      2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-(φ z - 2 * ψ z))))
    {g : Form n} (hg : squareIntegrableForm Ω r g) (hg_closed : dbarDist Ω r g (fun _ _ => 0)) :
    ∃ w_vec : FormL2 Ω,
      ‖w_vec‖ ≤ Real.sqrt 2 * ‖toFormL2 g hg.1‖ ∧
      dbarDist Ω (r - 1) (fromWeightedFormL2 (fun z => φ z - 2 * ψ z) w_vec) g := by
  let φ1 : E n → ℝ := fun z => φ z - 2 * ψ z
  let φ2 : E n → ℝ := fun z => φ z - ψ z
  have hφ1_sm : ContDiffOn ℝ ∞ φ1 Ω := hφ.sub (contDiffOn_const.mul hψ)
  have hφ2_sm : ContDiffOn ℝ ∞ φ2 Ω := hφ.sub hψ
  have hφ1_nn : ∀ z ∈ Ω, 0 ≤ φ1 z := fun z hz => by
    dsimp [φ1]; linarith [hφ_ge z hz, sq_nonneg ‖z‖]
  have hφ2_nn : ∀ z ∈ Ω, 0 ≤ φ2 z := fun z hz => by
    dsimp [φ2]; linarith [hφ_ge z hz, hψ_nn z hz, sq_nonneg ‖z‖]
  -- Helper: test vector in FormL2 Ω for distributional dbar against (L, ϕ)
  have htest_vec : ∀ (L : Finset (Fin n)) (_ : L.card = r + 1) (ϕ : E n → ℂ),
      ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ Ω →
      ∃ v : FormL2 Ω, ∀ x : FormL2 Ω,
        ⟪v, x⟫_ℂ = ∑ j ∈ L, sgn j L *
          ∫ z in Ω, fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z := by
    intro L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    let tf : Form n := fun J z =>
      ∑ j ∈ L, if J = L.erase j then
        sgn j L * (Real.exp (φ2 z / 2) : ℂ) * conj (dbarCoeff j ϕ z)
      else 0
    have htf_L2 : ∀ J, MemLp (tf J) 2 (volume.restrict Ω) := fun J => by
      refine memLp_finsetSum L fun j _ => ?_
      by_cases hJ : J = L.erase j
      · simp only [hJ, ↓reduceIte]
        have hc : ContinuousOn (fun z => sgn j L * (Real.exp (φ2 z / 2) : ℂ) * conj (dbarCoeff j ϕ z)) Ω :=
          (continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2)))).mul
            (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn
        exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp hc fun z hz => by
          have h0 : dbarCoeff j ϕ z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
          simp [h0]
      · simp [hJ]
    refine ⟨toFormL2 tf htf_L2, fun x => ?_⟩
    rw [formL2_inner]
    have h1 : ∀ J, (∫ z in Ω, conj ((toFormL2 tf htf_L2 J : E n → ℂ) z) * (x J : E n → ℂ) z) =
        ∑ j ∈ L, if J = L.erase j then
          sgn j L * ∫ z in Ω, fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z
        else 0 := fun J => by
      have hae : (fun z => conj ((toFormL2 tf htf_L2 J : E n → ℂ) z) * (x J : E n → ℂ) z) =ᵐ[volume.restrict Ω]
          fun z => ∑ j ∈ L, if J = L.erase j then
            sgn j L * (fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z)
          else 0 := by
        filter_upwards [toFormL2_apply_ae tf htf_L2 J] with z hz
        rw [hz]
        dsimp only [tf]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hJ : J = L.erase j
        · subst hJ
          simp only [↓reduceIte, map_mul, conj_sgn, Complex.conj_ofReal, Complex.conj_conj, fromWeightedFormL2]
          ring
        · simp [hJ]
      rw [integral_congr_ae hae]
      have hi : ∀ j ∈ L, IntegrableOn (fun z => if J = L.erase j then
          sgn j L * (fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z) else 0) Ω volume := fun j _ => by
        by_cases hJ : J = L.erase j
        · subst hJ
          simp only [↓reduceIte]
          have hc : MemLp (fun z => sgn j L * (Real.exp (φ2 z / 2) : ℂ) * dbarCoeff j ϕ z) 2 (volume.restrict Ω) :=
            memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
              ((continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn
                (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.div_const 2)))).mul
                (dbarCoeff_contDiff j hϕ_sm).continuous.continuousOn) fun z hz => by
                  have h0 : dbarCoeff j ϕ z = 0 :=
                    image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
                  simp [h0]
          refine (hc.integrable_mul (Lp.memLp (x (L.erase j)))).congr (Eventually.of_forall fun z => ?_)
          change (sgn j L * (Real.exp (φ2 z / 2) : ℂ) * dbarCoeff j ϕ z) * (x (L.erase j) : E n → ℂ) z =
            sgn j L * ((x (L.erase j) : E n → ℂ) z * (Real.exp (φ2 z / 2) : ℂ) * dbarCoeff j ϕ z)
          ring
        · simp [hJ]
      rw [integral_finsetSum L hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hJ : J = L.erase j
      · simp only [hJ, ↓reduceIte, integral_const_mul]
      · simp [hJ]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp
  -- Closed subspace K = ker(dbar) in degree r
  let K : Submodule ℂ (FormL2 Ω) :=
    { carrier := {x : FormL2 Ω | (∀ J : Finset (Fin n), J.card ≠ r → x J = 0) ∧
        dbarDist Ω r (fromWeightedFormL2 φ2 x) (fun _ _ => 0)}
      zero_mem' := ⟨fun _ _ => rfl, fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
        obtain ⟨v, hv⟩ := htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have h0 := hv 0
        simp only [inner_zero_right] at h0
        simp [← h0]⟩
      add_mem' := fun {x y} hx hy => ⟨fun J hJ => by simp [hx.1 J hJ, hy.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
          obtain ⟨v, hv⟩ := htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0 : ⟪v, x⟫_ℂ = 0 := by
            have := hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hv x]; exact neg_eq_zero.mp this.symm
          have hy0 : ⟪v, y⟫_ℂ = 0 := by
            have := hy.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hv y]; exact neg_eq_zero.mp this.symm
          have hxy : ⟪v, x + y⟫_ℂ = 0 := by rw [inner_add_right, hx0, hy0, add_zero]
          rw [← hv (x + y), hxy, neg_zero]; simp⟩
      smul_mem' := fun c {x} hx => ⟨fun J hJ => by simp [hx.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
          obtain ⟨v, hv⟩ := htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0 : ⟪v, x⟫_ℂ = 0 := by
            have := hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hv x]; exact neg_eq_zero.mp this.symm
          have hcx : ⟪v, c • x⟫_ℂ = 0 := by rw [inner_smul_right, hx0, mul_zero]
          rw [← hv (c • x), hcx, neg_zero]; simp⟩ }
  have hK_closed : IsClosed (K : Set (FormL2 Ω)) := by
    have heq : (K : Set (FormL2 Ω)) =
        (⋂ J : Finset (Fin n), ⋂ (_ : J.card ≠ r), {x : FormL2 Ω | x J = 0}) ∩
        (⋂ L : Finset (Fin n), ⋂ (hL : L.card = r + 1), ⋂ ϕ : E n → ℂ,
          ⋂ (hϕ_sm : ContDiff ℝ ∞ ϕ), ⋂ (hϕ_supp : HasCompactSupport ϕ), ⋂ (hϕ_tsupp : tsupport ϕ ⊆ Ω),
            {x : FormL2 Ω | (∫ z in Ω, (0 : ℂ) * ϕ z) =
              -(∑ j ∈ L, sgn j L * ∫ z in Ω, fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z)}) := by
      ext x; simp [K, dbarDist]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun J => isClosed_iInter fun _ => ?_
      exact isClosed_eq (PiLp.continuous_apply 2 _ J) continuous_const
    · refine isClosed_iInter fun L => isClosed_iInter fun hL => isClosed_iInter fun ϕ =>
        isClosed_iInter fun hϕ_sm => isClosed_iInter fun hϕ_supp => isClosed_iInter fun hϕ_tsupp => ?_
      obtain ⟨v, hv⟩ := htest_vec L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
      have hset : {x : FormL2 Ω | (∫ z in Ω, (0 : ℂ) * ϕ z) =
          -(∑ j ∈ L, sgn j L * ∫ z in Ω, fromWeightedFormL2 φ2 x (L.erase j) z * dbarCoeff j ϕ z)} =
          {x : FormL2 Ω | ⟪v, x⟫_ℂ = 0} := by
        ext x; simp only [Set.mem_ofPred_eq, zero_mul, integral_zero, ← hv x, eq_comm (a := (0 : ℂ)), neg_eq_zero]
      rw [hset]
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have : CompleteSpace K := hK_closed.completeSpace_coe
  -- Embed g into FormL2 Ω via weight φ2 (and also weight φ1)
  have hg_wt : ∀ (wt : E n → ℝ), ContinuousOn wt Ω → (∀ z ∈ Ω, 0 ≤ wt z) →
      ∀ J, MemLp (fun z => g J z * (Real.exp (-wt z / 2) : ℂ)) 2 (volume.restrict Ω) := by
    intro wt hwt hwt_nn J
    have hm : AEStronglyMeasurable (fun z => g J z * (Real.exp (-wt z / 2) : ℂ)) (volume.restrict Ω) :=
      (hg.1 J).aestronglyMeasurable.mul
        ((Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hwt.neg.div_const 2))).aestronglyMeasurable hΩ.measurableSet)
    refine (hg.1 J).mono hm (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle1 : Real.exp (-wt z / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hwt_nn z hz])
    exact mul_le_of_le_one_right (norm_nonneg _) hle1
  let g_vec : FormL2 Ω := toFormL2 (fun J z => g J z * (Real.exp (-φ2 z / 2) : ℂ))
    (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn)
  have hg_from_ae : ∀ J, fromWeightedFormL2 φ2 g_vec J =ᵐ[volume.restrict Ω] g J := fun J => by
    filter_upwards [toFormL2_apply_ae _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J] with z hz
    dsimp only [fromWeightedFormL2]
    rw [hz, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -φ2 z / 2 + φ2 z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hg_mem_K : g_vec ∈ K := by
    refine ⟨fun J hJ => ?_, fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    · have h0 : (fun z => g J z * (Real.exp (-φ2 z / 2) : ℂ)) =ᵐ[volume.restrict Ω] 0 :=
        (hg.2 J hJ).mono fun z hz => by simp [hz]
      exact toLp_eq_zero_of_ae (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn J) h0
    · rw [hg_closed L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp]
      congr 1; refine Finset.sum_congr rfl fun j _ => congrArg (sgn j L * ·) ?_
      exact integral_congr_ae ((hg_from_ae (L.erase j)).mono fun z hz => by simp [hz])
  -- Helper: weightedAdjointDist is additive / scalar-linear / a.e.-invariant on FormL2
  have hadj_test_inner : ∀ (w : Form n),
      (∀ M, ContDiff ℝ ∞ (w M)) → (∀ M, HasCompactSupport (w M)) → (∀ M, tsupport (w M) ⊆ Ω) →
      ∃ (v_lhs v_rhs : FormL2 Ω),
        v_lhs ∈ K ∧
        (∀ x : FormL2 Ω, (∀ J, J.card ≠ r → x J = 0) →
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∫ z in Ω, dbarSmooth (r - 1) w J z * conj (fromWeightedFormL2 φ2 x J z) * (Real.exp (-φ2 z) : ℂ)) =
          ⟪x, v_lhs⟫_ℂ) ∧
        (∀ y : FormL2 Ω, (∀ M, M.card ≠ r - 1 → y M = 0) →
          (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∫ z in Ω, w M z * conj (fromWeightedFormL2 φ1 y M z) * (Real.exp (-φ1 z) : ℂ)) =
          ⟪y, v_rhs⟫_ℂ) := by
    intro w hw_sm hw_supp hw_tsupp
    have hdb := dbarSmooth_props (q := r - 1) hw_sm hw_supp hw_tsupp
    have hlhs_L2 : ∀ J, MemLp (fun z => dbarSmooth (r - 1) w J z * (Real.exp (-φ2 z / 2) : ℂ)) 2 (volume.restrict Ω) :=
      fun J => memLp_of_continuousOn_compact_support hΩ (hdb.2.1 J) (hdb.2.2 J)
        ((hdb.1 J).continuous.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hφ2_sm.continuousOn.neg.div_const 2))))
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
    have hrhs_L2 : ∀ M, MemLp (fun z => if M.card = r - 1 then w M z * (Real.exp (-φ1 z / 2) : ℂ) else 0) 2 (volume.restrict Ω) :=
      fun M => by
        by_cases hM : M.card = r - 1
        · simp only [hM, ↓reduceIte]
          exact memLp_of_continuousOn_compact_support hΩ (hw_supp M) (hw_tsupp M)
            ((hw_sm M).continuous.continuousOn.mul (Complex.ofRealCLM.continuous.comp_continuousOn
              (Real.continuous_exp.comp_continuousOn (hφ1_sm.continuousOn.neg.div_const 2))))
            fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
        · simp [hM]
    let v_lhs : FormL2 Ω := toFormL2 (fun J z => dbarSmooth (r - 1) w J z * (Real.exp (-φ2 z / 2) : ℂ)) hlhs_L2
    let v_rhs : FormL2 Ω := toFormL2 (fun M z => if M.card = r - 1 then w M z * (Real.exp (-φ1 z / 2) : ℂ) else 0) hrhs_L2
    have hv_lhs_K : v_lhs ∈ K := by
      refine ⟨fun J hJ => ?_, fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
      · have h0 : (fun z => dbarSmooth (r - 1) w J z * (Real.exp (-φ2 z / 2) : ℂ)) =ᵐ[volume.restrict Ω] 0 :=
          Eventually.of_forall fun z => by
            have hne : J.card ≠ r - 1 + 1 := by omega
            simp [dbarSmooth, hne]
        exact toLp_eq_zero_of_ae (hlhs_L2 J) h0
      · have hdist := dbarDist_dbarSmooth_zero hΩ hint_dbar0 hdbar_sq hr hw_sm hw_supp hw_tsupp
          L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        rw [hdist]
        congr 1; refine Finset.sum_congr rfl fun j _ => congrArg (sgn j L * ·) ?_
        refine integral_congr_ae ?_
        filter_upwards [toFormL2_apply_ae _ hlhs_L2 (L.erase j)] with z hz
        dsimp only [fromWeightedFormL2]
        rw [hz]
        congr 1
        rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          show -φ2 z / 2 + φ2 z / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
    refine ⟨v_lhs, v_rhs, hv_lhs_K, fun x hx => ?_, fun y hy => ?_⟩
    · rw [formL2_inner]
      have hsub : (∑ J : Finset (Fin n), ∫ z in Ω, conj ((x J : E n → ℂ) z) * (v_lhs J : E n → ℂ) z) =
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∫ z in Ω, conj ((x J : E n → ℂ) z) * (v_lhs J : E n → ℂ) z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hnot => ?_
        have hne : J.card ≠ r := by simpa using hnot
        have h0 : (x J : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
          rw [hx J hne]; exact Lp.coeFn_zero _ _ _
        exact integral_eq_zero_of_ae (h0.mono fun z hz => by simp [hz])
      rw [hsub]
      refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
      filter_upwards [toFormL2_apply_ae _ hlhs_L2 J] with z hz
      rw [hz]; dsimp only [fromWeightedFormL2]
      rw [map_mul, Complex.conj_ofReal]
      have hexp : (Real.exp (φ2 z / 2) : ℂ) * (Real.exp (-φ2 z) : ℂ) = (Real.exp (-φ2 z / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      calc dbarSmooth (r - 1) w J z * (conj ((x J : E n → ℂ) z) * (Real.exp (φ2 z / 2) : ℂ)) * (Real.exp (-φ2 z) : ℂ)
          = conj ((x J : E n → ℂ) z) * (dbarSmooth (r - 1) w J z * ((Real.exp (φ2 z / 2) : ℂ) * (Real.exp (-φ2 z) : ℂ))) := by ring
        _ = conj ((x J : E n → ℂ) z) * (dbarSmooth (r - 1) w J z * (Real.exp (-φ2 z / 2) : ℂ)) := by rw [hexp]
    · rw [formL2_inner]
      have hsub : (∑ M : Finset (Fin n), ∫ z in Ω, conj ((y M : E n → ℂ) z) * (v_rhs M : E n → ℂ) z) =
          ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∫ z in Ω, conj ((y M : E n → ℂ) z) * (v_rhs M : E n → ℂ) z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun M _ hnot => ?_
        have hne : M.card ≠ r - 1 := by simpa using hnot
        have h0 : (y M : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
          rw [hy M hne]; exact Lp.coeFn_zero _ _ _
        exact integral_eq_zero_of_ae (h0.mono fun z hz => by simp [hz])
      rw [hsub]
      refine Finset.sum_congr rfl fun M hM => integral_congr_ae ?_
      have hcard : M.card = r - 1 := (Finset.mem_filter.mp hM).2
      filter_upwards [toFormL2_apply_ae _ hrhs_L2 M] with z hz
      rw [hz]; simp only [hcard, ↓reduceIte, fromWeightedFormL2, map_mul, Complex.conj_ofReal]
      have hexp : (Real.exp (φ1 z / 2) : ℂ) * (Real.exp (-φ1 z) : ℂ) = (Real.exp (-φ1 z / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      calc w M z * (conj ((y M : E n → ℂ) z) * (Real.exp (φ1 z / 2) : ℂ)) * (Real.exp (-φ1 z) : ℂ)
          = conj ((y M : E n → ℂ) z) * (w M z * ((Real.exp (φ1 z / 2) : ℂ) * (Real.exp (-φ1 z) : ℂ))) := by ring
        _ = conj ((y M : E n → ℂ) z) * (w M z * (Real.exp (-φ1 z / 2) : ℂ)) := by rw [hexp]
  -- Core Hormander bound for ANY pair (x, y) with weightedAdjointDist
  have hbound : ∀ (x y : FormL2 Ω),
      (∀ J, J.card ≠ r → x J = 0) →
      (∀ M, M.card ≠ r - 1 → y M = 0) →
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x) (fromWeightedFormL2 φ1 y) →
      ‖⟪g_vec, x⟫_ℂ‖ ≤ Real.sqrt 2 * ‖toFormL2 g hg.1‖ * ‖y‖ := by
    intro x y hx hy hadj
    let x1 : FormL2 Ω := K.starProjection x
    let x2 : FormL2 Ω := Kᗮ.starProjection x
    have hx1_K : x1 ∈ K := K.starProjection_apply_mem x
    have hx2_ort : x2 ∈ Kᗮ := Kᗮ.starProjection_apply_mem x
    have hx_split : x1 + x2 = x := K.starProjection_add_starProjection_orthogonal x
    have hx2_deg : ∀ J, J.card ≠ r → x2 J = 0 := fun J hJ => by
      have : x2 = x - x1 := eq_sub_of_add_eq' hx_split
      rw [this]; simp [hx J hJ, hx1_K.1 J hJ]
    -- Show x1 also satisfies weightedAdjointDist with y
    have hadj_x1 : weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x1) (fromWeightedFormL2 φ1 y) := by
      intro w hw_sm hw_supp hw_tsupp
      obtain ⟨v_lhs, v_rhs, hv_lhs_K, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
      rw [hL_eq x1 hx1_K.1, hR_eq y hy]
      have htot := hadj w hw_sm hw_supp hw_tsupp
      rw [hL_eq x hx, hR_eq y hy] at htot
      have hx2_zero : ⟪x2, v_lhs⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hx2_ort v_lhs hv_lhs_K, map_zero]
      rw [← htot, ← hx_split, inner_add_left, hx2_zero, add_zero]
    -- Apply weighted_hormander_estimate to (fromWeightedFormL2 φ2 x1, 0, fromWeightedFormL2 φ1 y)
    have h0_L2 : weightedL2 Ω φ (r + 1) (fun _ _ => 0) :=
      ⟨fun _ => by simp,
       fun _ _ => Eventually.of_forall fun _ => rfl⟩
    have hest_x1 := hest (fromWeightedFormL2 φ2 x1) (fun _ _ => 0) (fromWeightedFormL2 φ1 y)
      (fromWeightedFormL2_weightedL2 x1 hx1_K.1) h0_L2 (fromWeightedFormL2_weightedL2 y hy)
      hx1_K.2 hadj_x1
    have hRHS_eq : (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
          ∫ z in Ω, ‖(0 : ℂ)‖ ^ 2 * Real.exp (-φ z)) +
        2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
          ∫ z in Ω, ‖fromWeightedFormL2 φ1 y M z‖ ^ 2 * Real.exp (-φ1 z)) = 2 * ‖y‖ ^ 2 := by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        integral_zero, Finset.sum_const_zero, zero_add]
      rw [fromWeightedFormL2_norm_sq y hy]
    have h_u1_le : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
        ∫ z in Ω, ‖fromWeightedFormL2 φ2 x1 J z‖ ^ 2 * Real.exp (-φ z)) ≤ 2 * ‖y‖ ^ 2 := by
      linarith [hest_x1, hRHS_eq]
    -- Rewrite ⟪g_vec, x⟫ = ⟪g_vec, x1⟫ = ⟪a_vec, b_vec⟫ and apply Cauchy-Schwarz
    have hinner_eq : ⟪g_vec, x⟫_ℂ = ⟪g_vec, x1⟫_ℂ := by
      rw [← hx_split, inner_add_right, hx2_ort g_vec hg_mem_K, add_zero]
    let a_vec : FormL2 Ω := toFormL2 (fun J z => g J z * (Real.exp (-φ1 z / 2) : ℂ))
      (hg_wt φ1 hφ1_sm.continuousOn hφ1_nn)
    have hb_L2 : ∀ J, MemLp (fun z => (x1 J : E n → ℂ) z * (Real.exp (-ψ z / 2) : ℂ)) 2 (volume.restrict Ω) := fun J => by
      have hm : AEStronglyMeasurable (fun z => (x1 J : E n → ℂ) z * (Real.exp (-ψ z / 2) : ℂ)) (volume.restrict Ω) :=
        (Lp.memLp (x1 J)).aestronglyMeasurable.mul
          ((Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn (hψ.continuousOn.neg.div_const 2))).aestronglyMeasurable hΩ.measurableSet)
      refine (Lp.memLp (x1 J)).mono hm (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hψ_nn z hz]))
    let b_vec : FormL2 Ω := toFormL2 (fun J z => (x1 J : E n → ℂ) z * (Real.exp (-ψ z / 2) : ℂ)) hb_L2
    have h_ab : ⟪g_vec, x1⟫_ℂ = ⟪a_vec, b_vec⟫_ℂ := by
      rw [formL2_inner, formL2_inner]
      refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
      filter_upwards [toFormL2_apply_ae _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J,
        toFormL2_apply_ae _ (hg_wt φ1 hφ1_sm.continuousOn hφ1_nn) J,
        toFormL2_apply_ae _ hb_L2 J] with z h1 h2 h3
      rw [h1, h2, h3, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have hexp : (Real.exp (-φ1 z / 2) : ℂ) * (Real.exp (-ψ z / 2) : ℂ) = (Real.exp (-φ2 z / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp [φ1, φ2]; ring
      calc conj (g J z) * (Real.exp (-φ2 z / 2) : ℂ) * (x1 J : E n → ℂ) z
          = conj (g J z) * ((Real.exp (-φ1 z / 2) : ℂ) * (Real.exp (-ψ z / 2) : ℂ)) * (x1 J : E n → ℂ) z := by rw [hexp]
        _ = conj (g J z) * (Real.exp (-φ1 z / 2) : ℂ) * ((x1 J : E n → ℂ) z * (Real.exp (-ψ z / 2) : ℂ)) := by ring
    have ha_norm : ‖a_vec‖ ≤ ‖toFormL2 g hg.1‖ := by
      have hsq : ‖a_vec‖ ^ 2 ≤ ‖toFormL2 g hg.1‖ ^ 2 := by
        rw [toFormL2_norm_sq, toFormL2_norm_sq]
        refine Finset.sum_le_sum fun J _ => ?_
        refine integral_mono_ae ((hg_wt φ1 hφ1_sm.continuousOn hφ1_nn J).norm.integrable_sq)
          ((hg.1 J).norm.integrable_sq) (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => ?_)
        change ‖g J z * (Real.exp (-φ1 z / 2) : ℂ)‖ ^ 2 ≤ ‖g J z‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hle1 : Real.exp (-φ1 z / 2) ^ 2 ≤ 1 := by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_one_iff.mpr (by push_cast; linarith [hφ1_nn z hz])
        exact mul_le_of_le_one_right (sq_nonneg _) hle1
      nlinarith [norm_nonneg a_vec, norm_nonneg (toFormL2 g hg.1)]
    have hb_norm : ‖b_vec‖ ≤ Real.sqrt 2 * ‖y‖ := by
      have hb_deg : ∀ J, J.card ≠ r → b_vec J = 0 := fun J hJ => by
        have h0 : (fun z => (x1 J : E n → ℂ) z * (Real.exp (-ψ z / 2) : ℂ)) =ᵐ[volume.restrict Ω] 0 := by
          have hx0 : (x1 J : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
            rw [hx1_K.1 J hJ]; exact Lp.coeFn_zero _ _ _
          exact hx0.mono fun z hz => by simp [hz]
        exact toLp_eq_zero_of_ae (hb_L2 J) h0
      have hb_sq : ‖b_vec‖ ^ 2 = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
          ∫ z in Ω, ‖fromWeightedFormL2 φ2 x1 J z‖ ^ 2 * Real.exp (-φ z) := by
        rw [formL2_norm_sq_eq_filter b_vec hb_deg]
        refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
        filter_upwards [toFormL2_apply_ae _ hb_L2 J] with z hz
        rw [hz]; dsimp only [fromWeightedFormL2]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [φ2]; ring
      have hsq : ‖b_vec‖ ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
        rw [hb_sq, mul_pow, Real.sq_sqrt (by norm_num)]; exact h_u1_le
      nlinarith [norm_nonneg b_vec, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg y)]
    calc ‖⟪g_vec, x⟫_ℂ‖ = ‖⟪a_vec, b_vec⟫_ℂ‖ := by rw [hinner_eq, h_ab]
      _ ≤ ‖a_vec‖ * ‖b_vec‖ := norm_inner_le_norm a_vec b_vec
      _ ≤ ‖toFormL2 g hg.1‖ * (Real.sqrt 2 * ‖y‖) :=
          mul_le_mul ha_norm hb_norm (norm_nonneg _) (norm_nonneg _)
      _ = Real.sqrt 2 * ‖toFormL2 g hg.1‖ * ‖y‖ := by ring
  -- Subspace W = range of weighted adjoint operator
  let W : Submodule ℂ (FormL2 Ω) :=
    { carrier := {y : FormL2 Ω | (∀ M, M.card ≠ r - 1 → y M = 0) ∧
        ∃ x : FormL2 Ω, (∀ J, J.card ≠ r → x J = 0) ∧
          weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x) (fromWeightedFormL2 φ1 y)}
      zero_mem' := ⟨fun _ _ => rfl, 0, fun _ _ => rfl, fun w hw_sm hw_supp hw_tsupp => by
        obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
        rw [hL_eq 0 (fun _ _ => rfl), hR_eq 0 (fun _ _ => rfl), inner_zero_left, inner_zero_left]⟩
      add_mem' := fun {y1 y2} hy1 hy2 => by
        obtain ⟨x1, hx1_deg, hx1_adj⟩ := hy1.2
        obtain ⟨x2, hx2_deg, hx2_adj⟩ := hy2.2
        refine ⟨fun M hM => by simp [hy1.1 M hM, hy2.1 M hM], x1 + x2,
          fun J hJ => by simp [hx1_deg J hJ, hx2_deg J hJ], fun w hw_sm hw_supp hw_tsupp => ?_⟩
        obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1 := hx1_adj w hw_sm hw_supp hw_tsupp
        have h2 := hx2_adj w hw_sm hw_supp hw_tsupp
        rw [hL_eq x1 hx1_deg, hR_eq y1 hy1.1] at h1
        rw [hL_eq x2 hx2_deg, hR_eq y2 hy2.1] at h2
        rw [hL_eq (x1 + x2) (fun J hJ => by simp [hx1_deg J hJ, hx2_deg J hJ]),
          hR_eq (y1 + y2) (fun M hM => by simp [hy1.1 M hM, hy2.1 M hM]),
          inner_add_left, inner_add_left, h1, h2]
      smul_mem' := fun c {y} hy => by
        obtain ⟨x, hx_deg, hx_adj⟩ := hy.2
        refine ⟨fun M hM => by simp [hy.1 M hM], c • x,
          fun J hJ => by simp [hx_deg J hJ], fun w hw_sm hw_supp hw_tsupp => ?_⟩
        obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1 := hx_adj w hw_sm hw_supp hw_tsupp
        rw [hL_eq x hx_deg, hR_eq y hy.1] at h1
        rw [hL_eq (c • x) (fun J hJ => by simp [hx_deg J hJ]),
          hR_eq (c • y) (fun M hM => by simp [hy.1 M hM]),
          inner_smul_left, inner_smul_left, h1] }
  -- Well-definedness of ⟪g_vec, x⟫ for any witness x of y ∈ W
  have huniq : ∀ (y : FormL2 Ω) (x x' : FormL2 Ω),
      (∀ M, M.card ≠ r - 1 → y M = 0) →
      (∀ J, J.card ≠ r → x J = 0) → (∀ J, J.card ≠ r → x' J = 0) →
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x) (fromWeightedFormL2 φ1 y) →
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x') (fromWeightedFormL2 φ1 y) →
      ⟪g_vec, x⟫_ℂ = ⟪g_vec, x'⟫_ℂ := by
    intro y x x' hy hx hx' hadj hadj'
    have hdiff_adj : weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 (x - x')) (fromWeightedFormL2 φ1 (0 : FormL2 Ω)) := by
      intro w hw_sm hw_supp hw_tsupp
      obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
      have h1 := hadj w hw_sm hw_supp hw_tsupp
      have h2 := hadj' w hw_sm hw_supp hw_tsupp
      rw [hL_eq x hx, hR_eq y hy] at h1
      rw [hL_eq x' hx', hR_eq y hy] at h2
      rw [hL_eq (x - x') (fun J hJ => by simp [hx J hJ, hx' J hJ]),
        hR_eq 0 (fun _ _ => rfl), inner_sub_left, inner_zero_left, h1, h2, sub_self]
    have hle := hbound (x - x') 0 (fun J hJ => by simp [hx J hJ, hx' J hJ]) (fun _ _ => rfl) hdiff_adj
    simp only [norm_zero, mul_zero] at hle
    have h0 : ⟪g_vec, x - x'⟫_ℂ = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [inner_sub_right] at h0
    exact sub_eq_zero.mp h0
  -- Build bounded linear functional Λ : StrongDual ℂ W
  let pickX : W → FormL2 Ω := fun y => y.2.2.choose
  have hpickX : ∀ y : W, (∀ J, J.card ≠ r → pickX y J = 0) ∧
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 (pickX y)) (fromWeightedFormL2 φ1 y.1) :=
    fun y => y.2.2.choose_spec
  let Λ_lin : W →ₗ[ℂ] ℂ :=
    { toFun := fun y => ⟪g_vec, pickX y⟫_ℂ
      map_add' := fun y1 y2 => by
        rw [← inner_add_right]
        refine huniq (y1.1 + y2.1) (pickX (y1 + y2)) (pickX y1 + pickX y2)
          (y1 + y2).2.1 (hpickX (y1 + y2)).1
          (fun J hJ => by simp [(hpickX y1).1 J hJ, (hpickX y2).1 J hJ])
          (hpickX (y1 + y2)).2 (fun w hw_sm hw_supp hw_tsupp => ?_)
        obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1 := (hpickX y1).2 w hw_sm hw_supp hw_tsupp
        have h2 := (hpickX y2).2 w hw_sm hw_supp hw_tsupp
        rw [hL_eq (pickX y1) (hpickX y1).1, hR_eq y1.1 y1.2.1] at h1
        rw [hL_eq (pickX y2) (hpickX y2).1, hR_eq y2.1 y2.2.1] at h2
        rw [hL_eq (pickX y1 + pickX y2) (fun J hJ => by simp [(hpickX y1).1 J hJ, (hpickX y2).1 J hJ]),
          hR_eq (y1.1 + y2.1) (y1 + y2).2.1, inner_add_left, inner_add_left, h1, h2]
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, smul_eq_mul, ← inner_smul_right]
        refine huniq (c • y.1) (pickX (c • y)) (c • pickX y)
          (c • y).2.1 (hpickX (c • y)).1 (fun J hJ => by simp [(hpickX y).1 J hJ])
          (hpickX (c • y)).2 (fun w hw_sm hw_supp hw_tsupp => ?_)
        obtain ⟨v_lhs, v_rhs, _, hL_eq, hR_eq⟩ := hadj_test_inner w hw_sm hw_supp hw_tsupp
        have h1 := (hpickX y).2 w hw_sm hw_supp hw_tsupp
        rw [hL_eq (pickX y) (hpickX y).1, hR_eq y.1 y.2.1] at h1
        rw [hL_eq (c • pickX y) (fun J hJ => by simp [(hpickX y).1 J hJ]),
          hR_eq (c • y.1) (c • y).2.1, inner_smul_left, inner_smul_left, h1] }
  let Λ : StrongDual ℂ W :=
    Λ_lin.mkContinuous (Real.sqrt 2 * ‖toFormL2 g hg.1‖) fun y =>
      hbound (pickX y) y.1 (hpickX y).1 y.2.1 (hpickX y).2
  have hΛ_norm_le : ‖Λ‖ ≤ Real.sqrt 2 * ‖toFormL2 g hg.1‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  -- Hahn-Banach extension + Riesz representation
  obtain ⟨Λ_ext, hΛ_ext, hΛ_ext_norm⟩ := exists_extension_norm_eq W Λ
  let w_vec : FormL2 Ω := (InnerProductSpace.toDual ℂ (FormL2 Ω)).symm Λ_ext
  have hw_norm : ‖w_vec‖ ≤ Real.sqrt 2 * ‖toFormL2 g hg.1‖ := by
    rw [show ‖w_vec‖ = ‖Λ_ext‖ from LinearIsometryEquiv.norm_map _ Λ_ext, hΛ_ext_norm]
    exact hΛ_norm_le
  have hw_pair : ∀ (x y : FormL2 Ω),
      (∀ J, J.card ≠ r → x J = 0) → (∀ M, M.card ≠ r - 1 → y M = 0) →
      weightedAdjointDist Ω φ1 φ2 r (fromWeightedFormL2 φ2 x) (fromWeightedFormL2 φ1 y) →
      ⟪w_vec, y⟫_ℂ = ⟪g_vec, x⟫_ℂ := by
    intro x y hx hy hadj
    have hyW : y ∈ W := ⟨hy, x, hx, hadj⟩
    have h1 : ⟪w_vec, y⟫_ℂ = Λ ⟨y, hyW⟩ := by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := y) (y := Λ_ext)
      rw [this, hΛ_ext ⟨y, hyW⟩]
    rw [h1]
    exact huniq y (pickX ⟨y, hyW⟩) x hy (hpickX ⟨y, hyW⟩).1 hx (hpickX ⟨y, hyW⟩).2 hadj
  -- Verify dbarDist Ω (r - 1) (fromWeightedFormL2 φ1 w_vec) g by testing explicit (u_test, a_test)!
  exact ⟨w_vec, hw_norm, dbarDist_of_weighted_pairing hΩ hint_dbar0 hφ1_sm hφ2_sm hr
    (fun J => toFormL2_apply_ae _ (hg_wt φ2 hφ2_sm.continuousOn hφ2_nn) J) hw_pair⟩

/-- Step 5.2: Unweighted L² dbar existence with uniform bound ‖w‖_{L²}² ≤ 2 e^{R²} ‖g‖_{L²}² via Banach-Alaoglu! -/
private lemma exists_unweighted_dbar_solution {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : ∀ z ∈ Ω, ‖z‖ ≤ R)
    {Φ : E n → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΦ_cpt : ∀ M : ℝ, IsCompact {z ∈ Ω | Φ z ≤ M})
    (hint_dbar0 : ∀ (j : Fin n) (f : E n → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z : E n, dbarCoeff j f z) = 0)
    (hdbar_sq : ∀ (q : ℕ) (w : Form n), (∀ M, ContDiff ℝ ∞ (w M)) →
      ∀ L z, dbarSmooth (q + 1) (dbarSmooth q w) L z = 0)
    {r : ℕ} (hr : 1 ≤ r)
    (hwt_ex : ∀ m : ℕ, ∃ ψ φ : E n → ℝ,
      ContDiffOn ℝ ∞ ψ Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧
      (∀ z ∈ Ω, 0 ≤ ψ z) ∧
      (∀ z ∈ Ω, Φ z ≤ (m : ℝ) → ψ z = 0 ∧ φ z = ‖z‖ ^ 2) ∧
      (∀ z ∈ Ω, ‖z‖ ^ 2 + 2 * ψ z ≤ φ z) ∧
      (∀ (u g a : Form n),
        weightedL2 Ω (fun z => φ z - ψ z) r u →
        weightedL2 Ω φ (r + 1) g →
        weightedL2 Ω (fun z => φ z - 2 * ψ z) (r - 1) a →
        dbarDist Ω r u g →
        weightedAdjointDist Ω (fun z => φ z - 2 * ψ z) (fun z => φ z - ψ z) r u a →
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = r),
            ∫ z in Ω, ‖u J z‖ ^ 2 * Real.exp (-φ z)) ≤
        (∑ L ∈ Finset.univ.filter (fun L : Finset (Fin n) => L.card = r + 1),
            ∫ z in Ω, ‖g L z‖ ^ 2 * Real.exp (-φ z)) +
        2 * (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = r - 1),
            ∫ z in Ω, ‖a M z‖ ^ 2 * Real.exp (-(φ z - 2 * ψ z)))))
    {g : Form n} (hg : squareIntegrableForm Ω r g) (hg_closed : dbarDist Ω r g (fun _ _ => 0)) :
    ∃ w : Form n,
      dbarGraph Ω (r - 1) w g ∧
      (∑ M : Finset (Fin n), ∫ z in Ω, ‖w M z‖ ^ 2) ≤
        2 * Real.exp (R ^ 2) * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2) := by
  let B : ℝ := Real.sqrt 2 * Real.exp (R ^ 2 / 2) * ‖toFormL2 g hg.1‖
  have hB_nn : 0 ≤ B := by positivity
  -- For each m : ℕ, construct truncated unweighted vector v_m ∈ FormL2 Ω with ‖v_m‖ ≤ B
  have hv_ex : ∀ m : ℕ, ∃ v : FormL2 Ω,
      ‖v‖ ≤ B ∧
      (∀ M, M.card ≠ r - 1 → v M = 0) ∧
      (∀ J : Finset (Fin n), J.card = (r - 1) + 1 → ∀ ϕ : E n → ℂ,
        ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ Ω →
        (∀ z ∈ tsupport ϕ, Φ z ≤ (m : ℝ)) →
        (∫ z in Ω, g J z * ϕ z) =
          -(∑ j ∈ J, sgn j J * ∫ z in Ω, fromFormL2 v (J.erase j) z * dbarCoeff j ϕ z)) := by
    intro m
    obtain ⟨ψ, φ, hψ, hφ, hψ_nn, hΦ_eq, hφ_ge, hest⟩ := hwt_ex m
    obtain ⟨w_vec, hw_norm, hw_dbar⟩ :=
      exists_weighted_dbar_solution hΩ hint_dbar0 hdbar_sq hψ hφ hψ_nn hφ_ge hr hest hg hg_closed
    let φ1 : E n → ℝ := fun z => φ z - 2 * ψ z
    let Km : Set (E n) := {z ∈ Ω | Φ z ≤ (m : ℝ)}
    have hKm_meas : MeasurableSet Km := (hΦ_cpt (m : ℝ)).measurableSet
    have hv_fn_L2 : ∀ M, MemLp (fun z => if M.card = r - 1 then
        Km.indicator (fromWeightedFormL2 φ1 w_vec M) z else 0) 2 (volume.restrict Ω) := fun M => by
      by_cases hM : M.card = r - 1
      · simp only [hM, ↓reduceIte]
        have hmeas_φ1 : AEStronglyMeasurable (fun z => (Real.exp (φ1 z / 2) : ℂ)) (volume.restrict Ω) :=
          (Complex.ofRealCLM.continuous.comp_continuousOn
            (Real.continuous_exp.comp_continuousOn ((hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).div_const 2))).aestronglyMeasurable hΩ.measurableSet
        have hmeas : AEStronglyMeasurable (Km.indicator (fromWeightedFormL2 φ1 w_vec M)) (volume.restrict Ω) :=
          ((Lp.memLp (w_vec M)).aestronglyMeasurable.mul hmeas_φ1).indicator hKm_meas
        refine ((Lp.memLp (w_vec M)).const_smul (Real.exp (R ^ 2 / 2))).mono hmeas
          (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => ?_)
        by_cases hzK : z ∈ Km
        · simp only [Set.indicator_of_mem hzK, Pi.smul_apply, fromWeightedFormL2,
            norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hφ1_le : φ1 z ≤ R ^ 2 := by
            have h0 := hΦ_eq z hz hzK.2
            have hnorm_le : ‖z‖ ^ 2 ≤ R ^ 2 := by
              have hR0 : 0 ≤ R := le_trans (norm_nonneg z) (hR z hz)
              nlinarith [hR z hz, norm_nonneg z]
            dsimp [φ1]; rw [h0.1, h0.2]; linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hzK, Pi.smul_apply]
      · simp [hM]
    let v : FormL2 Ω := toFormL2 (fun M z => if M.card = r - 1 then
        Km.indicator (fromWeightedFormL2 φ1 w_vec M) z else 0) hv_fn_L2
    refine ⟨v, ?_, ?_, ?_⟩
    · -- ‖v‖ ≤ B
      have hsq : ‖v‖ ^ 2 ≤ B ^ 2 := by
        have hv_le : ‖v‖ ^ 2 ≤ Real.exp (R ^ 2) * ‖w_vec‖ ^ 2 := by
          rw [toFormL2_norm_sq, formL2_norm_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun M _ => ?_
          rw [← integral_const_mul]
          refine integral_mono_ae ((hv_fn_L2 M).norm.integrable_sq)
            (((Lp.memLp (w_vec M)).norm.integrable_sq).const_mul _)
            (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => ?_)
          by_cases hM : M.card = r - 1
          · simp only [hM, ↓reduceIte]
            by_cases hzK : z ∈ Km
            · simp only [Set.indicator_of_mem hzK, fromWeightedFormL2, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
              have hφ1_le : φ1 z ≤ R ^ 2 := by
                have h0 := hΦ_eq z hz hzK.2
                have hnorm_le : ‖z‖ ^ 2 ≤ R ^ 2 := by
                  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) (hR z hz)
                  nlinarith [hR z hz, norm_nonneg z]
                dsimp [φ1]; rw [h0.1, h0.2]; linarith
              rw [show (2 : ℕ) * (φ1 z / 2) = φ1 z by push_cast; ring, mul_comm]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hφ1_le) (sq_nonneg _)
            · simp [Set.indicator_of_notMem hzK]; positivity
          · simp [hM]; positivity
        have hB_sq : B ^ 2 = Real.exp (R ^ 2) * (Real.sqrt 2 * ‖toFormL2 g hg.1‖) ^ 2 := by
          dsimp only [B]
          have hexp2 : Real.exp (R ^ 2 / 2) ^ 2 = Real.exp (R ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          calc (Real.sqrt 2 * Real.exp (R ^ 2 / 2) * ‖toFormL2 g hg.1‖) ^ 2
              = Real.exp (R ^ 2 / 2) ^ 2 * (Real.sqrt 2 * ‖toFormL2 g hg.1‖) ^ 2 := by ring
            _ = Real.exp (R ^ 2) * (Real.sqrt 2 * ‖toFormL2 g hg.1‖) ^ 2 := by rw [hexp2]
        rw [hB_sq]
        exact le_trans hv_le (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) (Real.exp_pos _).le)
      nlinarith [norm_nonneg v, hB_nn]
    · -- v M = 0 for M.card ≠ r - 1
      intro M hM
      exact toLp_eq_zero_of_ae (hv_fn_L2 M) (Eventually.of_forall fun z => by simp [hM])
    · -- Distributional dbar for ϕ with tsupport ϕ ⊆ {Φ ≤ m}
      intro J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp hϕ_le
      rw [hw_dbar J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp]
      congr 1; refine Finset.sum_congr rfl fun j hj => congrArg (sgn j J * ·) ?_
      have hcard : (J.erase j).card = r - 1 := by
        rw [Finset.card_erase_of_mem hj]; omega
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet, toFormL2_apply_ae _ hv_fn_L2 (J.erase j)] with z hz hvz
      dsimp only [fromFormL2]
      rw [hvz]; simp only [hcard, ↓reduceIte]
      by_cases hsupp : z ∈ tsupport ϕ
      · have hzK : z ∈ Km := ⟨hz, hϕ_le z hsupp⟩
        simp [Set.indicator_of_mem hzK, φ1]
      · have h0 : dbarCoeff j ϕ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hsupp (dbarCoeff_tsupport_subset j hm)
        simp [h0]
  choose v hv_norm hv_deg hv_dbar using hv_ex
  -- Apply WeakDual.isCompact_closedBall to L m := toWeakDual (toDual (v m))
  let L : ℕ → WeakDual ℂ (FormL2 Ω) := fun m =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (FormL2 Ω) (v m))
  have hcpt : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (FormL2 Ω)) B) :=
    WeakDual.isCompact_closedBall 0 B
  have hL_mem : ∀ m : ℕ, L m ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (FormL2 Ω)) B := fun m => by
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, L,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    exact hv_norm m
  obtain ⟨L_lim, hL_lim_mem, hL_cl⟩ :=
    hcpt.exists_mapClusterPt (f := atTop) (u := L) (Filter.tendsto_principal.mpr (Eventually.of_forall hL_mem))
  let w_lim : FormL2 Ω := (InnerProductSpace.toDual ℂ (FormL2 Ω)).symm (WeakDual.toStrongDual L_lim)
  -- Helper: if ⟪v m, y⟫_ℂ is eventually constant equal to c, then ⟪w_lim, y⟫_ℂ = c!
  have hlim_eval : ∀ (y : FormL2 Ω) (c : ℂ), (∀ᶠ m in atTop, ⟪v m, y⟫_ℂ = c) → ⟪w_lim, y⟫_ℂ = c := by
    intro y c hev
    have hcl_y : ClusterPt (L_lim y) (Filter.map (fun m => L m y) atTop) := by
      have hcont : ContinuousAt (fun f : WeakDual ℂ (FormL2 Ω) => f y) L_lim :=
        (WeakDual.eval_continuous y).continuousAt
      have h := hL_cl.map hcont tendsto_map
      rwa [Filter.map_map] at h
    have htend : Tendsto (fun m => L m y) atTop (𝓝 c) :=
      tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
    have heq : L_lim y = c := by
      have : NeBot (𝓝 (L_lim y) ⊓ Filter.map (fun m => L m y) atTop) := hcl_y
      exact tendsto_nhds_unique (f := id) (l := 𝓝 (L_lim y) ⊓ Filter.map (fun m => L m y) atTop)
        inf_le_left (inf_le_right.trans htend)
    have hw_apply : ⟪w_lim, y⟫_ℂ = L_lim y := by
      exact InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := y) (y := WeakDual.toStrongDual L_lim)
    rw [hw_apply, heq]
  -- Extract squareIntegrableForm, dbarGraph, and L² norm bound for w := fromFormL2 w_lim!
  have hw_deg : ∀ M : Finset (Fin n), M.card ≠ r - 1 → w_lim M = 0 := by
    intro M hM
    let yM : FormL2 Ω := WithLp.toLp 2 (fun M' => if M' = M then w_lim M else 0)
    have h0 : ⟪w_lim, yM⟫_ℂ = 0 := by
      refine hlim_eval yM 0 (Eventually.of_forall fun m => ?_)
      rw [PiLp.inner_apply, Finset.sum_eq_single M]
      · simp [yM, hv_deg m M hM]
      · intro M' _ hneq; simp [yM, hneq]
      · intro hnot; exact absurd (Finset.mem_univ M) hnot
    have hself : ⟪w_lim, yM⟫_ℂ = ⟪w_lim M, w_lim M⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single M]
      · simp [yM]
      · intro M' _ hneq; simp [yM, hneq]
      · intro hnot; exact absurd (Finset.mem_univ M) hnot
    rw [hself] at h0
    exact inner_self_eq_zero.mp h0
  have hw_L2 : squareIntegrableForm Ω (r - 1) (fromFormL2 w_lim) := by
    refine ⟨fun M => Lp.memLp (w_lim M), fun M hM => ?_⟩
    have h0 : (w_lim M : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := by
      rw [hw_deg M hM]; exact Lp.coeFn_zero _ _ _
    exact h0
  have hw_dbar : dbarGraph Ω (r - 1) (fromFormL2 w_lim) g := by
    refine ⟨hw_L2, ?_, fun J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    · have hr1 : r - 1 + 1 = r := by omega
      rw [hr1]; exact hg
    · -- Find M0 : ℕ bounding Φ on compact tsupport ϕ ⊆ Ω
      obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, ∀ z ∈ tsupport ϕ, Φ z ≤ (M0 : ℝ) := by
        rcases (tsupport ϕ).eq_empty_or_nonempty with hempty | hne
        · exact ⟨0, fun z hz => by simp [hempty] at hz⟩
        · obtain ⟨z0, _, hmax⟩ := hϕ_supp.exists_isMaxOn hne (hΦ.continuousOn.mono hϕ_tsupp)
          obtain ⟨M0, hgt⟩ := exists_nat_gt (Φ z0)
          exact ⟨M0, fun z hz => le_trans (hmax hz) hgt.le⟩
      -- Test vector y_{J, ϕ} in FormL2 Ω
      let yf : Form n := fun M z =>
        ∑ j ∈ J, if M = J.erase j then sgn j J * conj (dbarCoeff j ϕ z) else 0
      have hyf_L2 : ∀ M, MemLp (yf M) 2 (volume.restrict Ω) := fun M => by
        refine memLp_finsetSum J fun j _ => ?_
        by_cases hM : M = J.erase j
        · simp only [hM, ↓reduceIte]
          exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
            (continuousOn_const.mul (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn)
            fun z hz => by
              have h0 : dbarCoeff j ϕ z = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
              simp [h0]
        · simp [hM]
      let y_test : FormL2 Ω := toFormL2 yf hyf_L2
      have hpair_any : ∀ x : FormL2 Ω, ⟪x, y_test⟫_ℂ =
          conj (∑ j ∈ J, sgn j J * ∫ z in Ω, fromFormL2 x (J.erase j) z * dbarCoeff j ϕ z) := fun x => by
        rw [formL2_inner, map_sum]
        have hterm : ∀ M : Finset (Fin n),
            (∫ z in Ω, conj ((x M : E n → ℂ) z) * (y_test M : E n → ℂ) z) =
            ∑ j ∈ J, if M = J.erase j then
              sgn j J * conj (∫ z in Ω, fromFormL2 x (J.erase j) z * dbarCoeff j ϕ z) else 0 := fun M => by
          have hae : (fun z => conj ((x M : E n → ℂ) z) * (y_test M : E n → ℂ) z) =ᵐ[volume.restrict Ω]
              fun z => ∑ j ∈ J, if M = J.erase j then
                sgn j J * conj (fromFormL2 x (J.erase j) z * dbarCoeff j ϕ z) else 0 := by
            filter_upwards [toFormL2_apply_ae yf hyf_L2 M] with z hz
            rw [hz]; dsimp only [yf]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hM : M = J.erase j
            · subst hM; simp only [↓reduceIte, fromFormL2, map_mul]; ring
            · simp [hM]
          rw [integral_congr_ae hae]
          have hi : ∀ j ∈ J, IntegrableOn (fun z => if M = J.erase j then
              sgn j J * conj (fromFormL2 x (J.erase j) z * dbarCoeff j ϕ z) else 0) Ω volume := fun j _ => by
            by_cases hM : M = J.erase j
            · subst hM; simp only [↓reduceIte]
              have hc : MemLp (fun z => sgn j J * conj (dbarCoeff j ϕ z)) 2 (volume.restrict Ω) :=
                memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
                  (continuousOn_const.mul (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn)
                  fun z hz => by
                    have h0 : dbarCoeff j ϕ z = 0 :=
                      image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
                    simp [h0]
              have hx_conj : MemLp (fun z => conj ((x (J.erase j) : E n → ℂ) z)) 2 (volume.restrict Ω) :=
                (Lp.memLp (x (J.erase j))).mono
                  (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable)
                  (Eventually.of_forall fun z => by simp)
              refine (hc.integrable_mul hx_conj).congr (Eventually.of_forall fun z => ?_)
              change (sgn j J * conj (dbarCoeff j ϕ z)) * conj ((x (J.erase j) : E n → ℂ) z) =
                sgn j J * conj ((x (J.erase j) : E n → ℂ) z * dbarCoeff j ϕ z)
              rw [map_mul]; ring
            · simp [hM]
          rw [integral_finsetSum J hi]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hM : M = J.erase j
          · simp only [hM, ↓reduceIte, integral_const_mul, integral_conj]
          · simp [hM]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by simp [map_mul, conj_sgn]
      have hev : ∀ᶠ m in atTop, ⟪v m, y_test⟫_ℂ = conj (-(∫ z in Ω, g J z * ϕ z)) := by
        refine Filter.eventually_atTop.mpr ⟨M0, fun m hm => ?_⟩
        rw [hpair_any (v m)]
        have hm_le : ∀ z ∈ tsupport ϕ, Φ z ≤ (m : ℝ) := fun z hz =>
          le_trans (hM0 z hz) (by exact_mod_cast hm)
        have hd := hv_dbar m J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp hm_le
        congr 1; rw [hd, neg_neg]
      have hlim_eq := hlim_eval y_test (conj (-(∫ z in Ω, g J z * ϕ z))) hev
      rw [hpair_any w_lim] at hlim_eq
      have hconj := congrArg conj hlim_eq
      simp only [Complex.conj_conj] at hconj
      calc ∫ z in Ω, g J z * ϕ z = -(-(∫ z in Ω, g J z * ϕ z)) := (neg_neg _).symm
        _ = -(∑ j ∈ J, sgn j J * ∫ z in Ω, fromFormL2 w_lim (J.erase j) z * dbarCoeff j ϕ z) := by rw [← hconj]
  -- Norm bound
  have hw_bound : (∑ M : Finset (Fin n), ∫ z in Ω, ‖fromFormL2 w_lim M z‖ ^ 2) ≤
      2 * Real.exp (R ^ 2) * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2) := by
    have hnorm : ‖w_lim‖ ≤ B := by
      have hm : ‖WeakDual.toStrongDual L_lim‖ ≤ B := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hL_lim_mem
      simpa [w_lim, LinearIsometryEquiv.norm_map] using hm
    have hsq : ‖w_lim‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [formL2_norm_sq] at hsq
    have hB_sq : B ^ 2 = 2 * Real.exp (R ^ 2) * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2) := by
      dsimp only [B]
      rw [← toFormL2_norm_sq g hg.1]
      have hexp2 : Real.exp (R ^ 2 / 2) ^ 2 = Real.exp (R ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc (Real.sqrt 2 * Real.exp (R ^ 2 / 2) * ‖toFormL2 g hg.1‖) ^ 2
          = Real.sqrt 2 ^ 2 * Real.exp (R ^ 2 / 2) ^ 2 * ‖toFormL2 g hg.1‖ ^ 2 := by ring
        _ = 2 * Real.exp (R ^ 2) * ‖toFormL2 g hg.1‖ ^ 2 := by rw [Real.sq_sqrt (by norm_num), hexp2]
    rw [hB_sq] at hsq
    exact hsq
  exact ⟨fromFormL2 w_lim, hw_dbar, hw_bound⟩

end S5

namespace S6
open Set MeasureTheory Filter Topology ContinuousLinearMap OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical

open Set MeasureTheory Filter Topology ContinuousLinearMap OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate BigOperators InnerProductSpace Classical

/- ## Shared definitions (matching Sections 1-5) -/

private noncomputable abbrev eVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j (1 : ℂ)
private noncomputable abbrev fVec {n : ℕ} (j : Fin n) : E n := EuclideanSpace.single j Complex.I

private lemma dbarCoeff_eq {n : ℕ} (j : Fin n) (φ : E n → ℂ) (z : E n) :
    dbarCoeff j φ z = (fderiv ℝ φ z (eVec j) + Complex.I * fderiv ℝ φ z (fVec j)) / 2 := rfl

private noncomputable abbrev sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ (J.filter (fun k => k < j)).card

private lemma conj_sgn {n : ℕ} (j : Fin n) (J : Finset (Fin n)) :
    conj (sgn j J) = sgn j J := by
  simp [sgn]

private def dbarDist {n : ℕ} (Ω : Set (E n)) (q : ℕ) (u w : Form n) : Prop :=
  ∀ J : Finset (Fin n), J.card = q + 1 → ∀ φ : E n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ z in Ω, w J z * φ z) =
      -(∑ j ∈ J, sgn j J * ∫ z in Ω, u (J.erase j) z * dbarCoeff j φ z)

private lemma dbarCoeff_contDiff {n : ℕ} {f : E n → ℂ} (j : Fin n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dbarCoeff j f) := by
  have h1 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (eVec j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec j)).contDiff.comp (hf.fderiv_right (by simp))
  have h2 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (fVec j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (fVec j)).contDiff.comp (hf.fderiv_right (by simp))
  exact (h1.add (contDiff_const.mul h2)).div_const 2

private lemma dbarCoeff_tsupport_subset {n : ℕ} {f : E n → ℂ} (j : Fin n) :
    tsupport (dbarCoeff j f) ⊆ tsupport f :=
  closure_minimal (fun z hz => by
    by_contra hnot
    have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ f z = 0 := by rw [h0.fderiv_eq]; simp
    exact hz (by simp [dbarCoeff_eq, hfd])) isClosed_closure

private abbrev FormL2 {n : ℕ} (Ω : Set (E n)) :=
  PiLp 2 (fun _ : Finset (Fin n) => Lp ℂ 2 (volume.restrict Ω))

private noncomputable def toFormL2 {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) : FormL2 Ω :=
  WithLp.toLp 2 (fun J => (hu J).toLp (u J))

private noncomputable def fromFormL2 {n : ℕ} {Ω : Set (E n)} (x : FormL2 Ω) : Form n :=
  fun J z => (x J : E n → ℂ) z

private lemma formL2_inner {n : ℕ} {Ω : Set (E n)} (x y : FormL2 Ω) :
    ⟪x, y⟫_ℂ = ∑ J : Finset (Fin n), ∫ z in Ω, conj (x J z) * y J z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [RCLike.inner_apply, mul_comm]

private lemma formL2_norm_sq {n : ℕ} {Ω : Set (E n)} (x : FormL2 Ω) :
    ‖x‖ ^ 2 = ∑ J : Finset (Fin n), ∫ z in Ω, ‖(x J : E n → ℂ) z‖ ^ 2 := by
  have h1 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, x⟫_ℂ = ((∑ J : Finset (Fin n), ∫ z in Ω, ‖(x J : E n → ℂ) z‖ ^ 2 : ℝ) : ℂ) := by
    rw [formL2_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Complex.conj_mul']; norm_cast
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re, Complex.ofReal_re] at h3
  exact h3

private lemma toFormL2_apply_ae {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) (J : Finset (Fin n)) :
    (toFormL2 u hu J : E n → ℂ) =ᵐ[volume.restrict Ω] u J :=
  (hu J).coeFn_toLp

private lemma toFormL2_norm_sq {n : ℕ} {Ω : Set (E n)} (u : Form n)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) :
    ‖toFormL2 u hu‖ ^ 2 = ∑ J : Finset (Fin n), ∫ z in Ω, ‖u J z‖ ^ 2 := by
  rw [formL2_norm_sq]
  refine Finset.sum_congr rfl fun J _ =>
    integral_congr_ae ((toFormL2_apply_ae u hu J).mono fun z hz => by simp [hz])

private lemma toLp_eq_zero_of_ae {n : ℕ} {Ω : Set (E n)} {f : E n → ℂ}
    (hf : MemLp f 2 (volume.restrict Ω)) (h0 : f =ᵐ[volume.restrict Ω] 0) :
    hf.toLp f = 0 :=
  Lp.ext ((hf.coeFn_toLp.trans h0).trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)

private lemma memLp_of_continuousOn_compact_support {n : ℕ} {Ω K : Set (E n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E n → ℂ} (hf : ContinuousOn f Ω) (hf0 : ∀ z, z ∉ K → f z = 0) :
    MemLp f 2 (volume.restrict Ω) := by
  have hext : Continuous (fun z => if z ∈ Ω then f z else 0) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ Ω
    · have hev : (fun w => if w ∈ Ω then f w else 0) =ᶠ[𝓝 z] f := by
        filter_upwards [hΩ.mem_nhds hz] with w hw; simp [hw]
      rw [continuousAt_congr hev]; exact hf.continuousAt (hΩ.mem_nhds hz)
    · have hnot : z ∉ K := fun hm => hz (hKΩ hm)
      have hev : (fun w => if w ∈ Ω then f w else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with w hw
        by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, hf0 w hw]
      rw [continuousAt_congr hev]; exact continuousAt_const
  have hsupp : HasCompactSupport (fun z => if z ∈ Ω then f z else 0) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
      by_contra hnot; refine hz ?_; by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, hf0 z hnot]
  exact ((hext.memLp_of_hasCompactSupport hsupp).restrict Ω).ae_eq
    (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz => by simp [hz])

/- ## Section 6: From unweighted dbar L² existence to the dbar-Neumann solution -/

/-- Distributional dbar² = 0: if dbarGraph Ω q u w then dbarDist Ω (q + 1) w 0. -/
private lemma dbarGraph_dbar_sq_zero {n : ℕ} {Ω : Set (E n)} {q : ℕ}
    (hdbar_comm : ∀ (j k : Fin n) (φ : E n → ℂ), ContDiff ℝ ∞ φ →
      ∀ z, dbarCoeff j (dbarCoeff k φ) z = dbarCoeff k (dbarCoeff j φ) z)
    (hsgn_flip : ∀ (M : Finset (Fin n)) (j k : Fin n), j ∈ M → k ∈ M → j ≠ k →
      sgn k M * sgn j (M.erase k) = -(sgn j M * sgn k (M.erase j)))
    {u w : Form n} (hd : dbarGraph Ω q u w) :
    dbarDist Ω (q + 1) w (fun _ _ => 0) := by
  intro M hM ϕ hϕ_sm hϕ_supp hϕ_tsupp
  have hLHS : (∫ z in Ω, (0 : ℂ) * ϕ z) = 0 := by simp
  rw [hLHS]
  -- Expand each ∫ w (M.erase k) * dbarCoeff k ϕ using dbarGraph Ω q u w
  have hexp : ∀ k ∈ M, (∫ z in Ω, w (M.erase k) z * dbarCoeff k ϕ z) =
      -(∑ j ∈ M.erase k, sgn j (M.erase k) *
        ∫ z in Ω, u ((M.erase k).erase j) z * dbarCoeff j (dbarCoeff k ϕ) z) := by
    intro k hk
    have hcard : (M.erase k).card = q + 1 := by
      rw [Finset.card_erase_of_mem hk, hM]; omega
    have hk_supp : HasCompactSupport (dbarCoeff k ϕ) :=
      HasCompactSupport.of_support_subset_isCompact hϕ_supp
        (subset_trans (subset_tsupport _) (dbarCoeff_tsupport_subset k))
    exact hd.2.2 (M.erase k) hcard (dbarCoeff k ϕ) (dbarCoeff_contDiff k hϕ_sm) hk_supp
      (subset_trans (dbarCoeff_tsupport_subset k) hϕ_tsupp)
  -- Define double sum S over off-diagonal pairs (k, j) ∈ M × M
  let F : Fin n × Fin n → ℂ := fun p =>
    sgn p.1 M * sgn p.2 (M.erase p.1) *
      ∫ z in Ω, u ((M.erase p.1).erase p.2) z * dbarCoeff p.2 (dbarCoeff p.1 ϕ) z
  let P : Finset (Fin n × Fin n) := (M ×ˢ M).filter (fun p => p.1 ≠ p.2)
  have hsum_eq : (∑ k ∈ M, sgn k M * ∫ z in Ω, w (M.erase k) z * dbarCoeff k ϕ z) = -(∑ p ∈ P, F p) := by
    have h1 : (∑ k ∈ M, sgn k M * ∫ z in Ω, w (M.erase k) z * dbarCoeff k ϕ z) =
        -(∑ k ∈ M, ∑ j ∈ M.erase k, F (k, j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hexp k hk, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by dsimp only [F]; ring
    rw [h1]; congr 1
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_erase] at hs
      simp only [P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1, hs.2.2⟩, hs.2.1.symm⟩
    · intro s1 _ s2 _ heq
      cases s1; cases s2; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩
    · intro _ _; rfl
  -- Swap (k, j) ↔ (j, k) in P shows ∑ p ∈ P, F p = -(∑ p ∈ P, F p), hence 0!
  have hS_neg : (∑ p ∈ P, F p) = -(∑ p ∈ P, F p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [P, hp.1.1, hp.1.2, hp.2.symm], rfl⟩
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      dsimp only [F]
      rw [hsgn_flip M p.2 p.1 hp.1.2 hp.1.1 hp.2.symm, Finset.erase_right_comm]
      have hcomm : (∫ z in Ω, u ((M.erase p.2).erase p.1) z * dbarCoeff p.2 (dbarCoeff p.1 ϕ) z) =
          ∫ z in Ω, u ((M.erase p.2).erase p.1) z * dbarCoeff p.1 (dbarCoeff p.2 ϕ) z :=
        integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [hdbar_comm p.2 p.1 ϕ hϕ_sm z])
      rw [hcomm]; ring
  have hS0 : (∑ p ∈ P, F p) = 0 := by
    have h2 : (2 : ℂ) * (∑ p ∈ P, F p) = 0 := by
      have : (∑ p ∈ P, F p) + (∑ p ∈ P, F p) = 0 := eq_neg_iff_add_eq_zero.mp hS_neg
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsum_eq, hS0, neg_zero, neg_zero]

private lemma pairing_fromFormL2 {n : ℕ} {Ω : Set (E n)} (x y : FormL2 Ω) :
    pairing Ω (fromFormL2 x) (fromFormL2 y) = ⟪y, x⟫_ℂ := by
  rw [pairing, formL2_inner]
  refine Finset.sum_congr rfl fun J _ => integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only [fromFormL2]; ring)

private lemma pairing_toFormL2 {n : ℕ} {Ω : Set (E n)} {u v : Form n}
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) (hv : ∀ J, MemLp (v J) 2 (volume.restrict Ω)) :
    pairing Ω u v = ⟪toFormL2 v hv, toFormL2 u hu⟫_ℂ := by
  rw [← pairing_fromFormL2]
  refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
  filter_upwards [toFormL2_apply_ae u hu J, toFormL2_apply_ae v hv J] with z h1 h2
  simp [fromFormL2, h1, h2]

private lemma pairing_congr_ae {n : ℕ} {Ω : Set (E n)} {u u' v v' : Form n}
    (hu : ∀ J, u J =ᵐ[volume.restrict Ω] u' J) (hv : ∀ J, v J =ᵐ[volume.restrict Ω] v' J) :
    pairing Ω u v = pairing Ω u' v' := by
  refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
  filter_upwards [hu J, hv J] with z h1 h2; rw [h1, h2]

private lemma squareIntegrableForm_congr_ae {n : ℕ} {Ω : Set (E n)} {q : ℕ} {u u' : Form n}
    (h : ∀ J, u J =ᵐ[volume.restrict Ω] u' J) :
    squareIntegrableForm Ω q u ↔ squareIntegrableForm Ω q u' := by
  constructor <;> intro hu
  · exact ⟨fun J => (hu.1 J).ae_eq (h J), fun J hJ => (h J).symm.trans (hu.2 J hJ)⟩
  · exact ⟨fun J => (hu.1 J).ae_eq (h J).symm, fun J hJ => (h J).trans (hu.2 J hJ)⟩

private lemma dbarGraph_congr_ae {n : ℕ} {Ω : Set (E n)} {q : ℕ} {u u' w w' : Form n}
    (hu : ∀ J, u J =ᵐ[volume.restrict Ω] u' J) (hw : ∀ J, w J =ᵐ[volume.restrict Ω] w' J) :
    dbarGraph Ω q u w ↔ dbarGraph Ω q u' w' := by
  constructor <;> intro h
  · refine ⟨(squareIntegrableForm_congr_ae hu).mp h.1, (squareIntegrableForm_congr_ae hw).mp h.2.1,
      fun J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    have hL : (∫ z in Ω, w' J z * ϕ z) = ∫ z in Ω, w J z * ϕ z :=
      integral_congr_ae ((hw J).symm.mono fun z hz => by simp [hz])
    rw [hL, h.2.2 J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp]
    congr 1; refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact integral_congr_ae ((hu (J.erase j)).mono fun z hz => by simp [hz])
  · refine ⟨(squareIntegrableForm_congr_ae hu).mpr h.1, (squareIntegrableForm_congr_ae hw).mpr h.2.1,
      fun J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    have hL : (∫ z in Ω, w J z * ϕ z) = ∫ z in Ω, w' J z * ϕ z :=
      integral_congr_ae ((hw J).mono fun z hz => by simp [hz])
    rw [hL, h.2.2 J hJ ϕ hϕ_sm hϕ_supp hϕ_tsupp]
    congr 1; refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact integral_congr_ae ((hu (J.erase j)).symm.mono fun z hz => by simp [hz])

private lemma adjointGraph_congr_ae {n : ℕ} {Ω : Set (E n)} {q : ℕ} {u u' a a' : Form n}
    (hu : ∀ J, u J =ᵐ[volume.restrict Ω] u' J) (ha : ∀ J, a J =ᵐ[volume.restrict Ω] a' J) :
    adjointGraph Ω q u a ↔ adjointGraph Ω q u' a' := by
  constructor <;> intro h
  · refine ⟨(squareIntegrableForm_congr_ae hu).mp h.1, (squareIntegrableForm_congr_ae ha).mp h.2.1,
      fun v w hvw => ?_⟩
    rw [pairing_congr_ae (fun _ => EventuallyEq.rfl) (fun J => (hu J).symm),
      pairing_congr_ae (fun _ => EventuallyEq.rfl) (fun J => (ha J).symm)]
    exact h.2.2 v w hvw
  · refine ⟨(squareIntegrableForm_congr_ae hu).mpr h.1, (squareIntegrableForm_congr_ae ha).mpr h.2.1,
      fun v w hvw => ?_⟩
    rw [pairing_congr_ae (fun _ => EventuallyEq.rfl) hu,
      pairing_congr_ae (fun _ => EventuallyEq.rfl) ha]
    exact h.2.2 v w hvw

private abbrev PairL2 {n : ℕ} (Ω : Set (E n)) :=
  PiLp 2 (fun _ : Bool => FormL2 Ω)

private lemma sq_le_of_mul_le_self {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) :
    a ^ 2 ≤ b ^ 2 := by
  by_cases h0 : a = 0
  · subst h0; simp [sq_nonneg]
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hle : a ≤ b := le_of_mul_le_mul_right (by linarith [sq a]) hpos
    exact pow_le_pow_left₀ ha hle 2

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

private lemma formL2_test_lhs {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (L : Finset (Fin n)) (ϕ : E n → ℂ)
    (hϕ_sm : ContDiff ℝ ∞ ϕ) (hϕ_supp : HasCompactSupport ϕ) (hϕ_tsupp : tsupport ϕ ⊆ Ω) :
    ∃ vl : FormL2 Ω, ∀ y : FormL2 Ω, ⟪vl, y⟫_ℂ = ∫ z in Ω, fromFormL2 y L z * ϕ z := by
  let tf : Form n := fun J z => if J = L then conj (ϕ z) else 0
  have htf_L2 : ∀ J, MemLp (tf J) 2 (volume.restrict Ω) := fun J => by
    by_cases hJ : J = L
    · simp only [tf, hJ, ↓reduceIte]
      exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
        (Complex.continuous_conj.comp hϕ_sm.continuous).continuousOn
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
    · simp [tf, hJ]
  refine ⟨toFormL2 tf htf_L2, fun y => ?_⟩
  rw [formL2_inner, Finset.sum_eq_single L]
  · refine integral_congr_ae ?_
    filter_upwards [toFormL2_apply_ae tf htf_L2 L] with z hz
    rw [hz]; simp only [tf, ↓reduceIte, Complex.conj_conj, fromFormL2]; ring
  · intro J _ hneq
    refine integral_eq_zero_of_ae ?_
    filter_upwards [toFormL2_apply_ae tf htf_L2 J] with z hz
    simp [hz, tf, hneq]
  · intro hnot; exact absurd (Finset.mem_univ L) hnot

private lemma formL2_test_rhs {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (L : Finset (Fin n)) (ϕ : E n → ℂ)
    (hϕ_sm : ContDiff ℝ ∞ ϕ) (hϕ_supp : HasCompactSupport ϕ) (hϕ_tsupp : tsupport ϕ ⊆ Ω) :
    ∃ vr : FormL2 Ω, ∀ x : FormL2 Ω,
      ⟪vr, x⟫_ℂ = ∑ j ∈ L, sgn j L * ∫ z in Ω, fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z := by
  let tf : Form n := fun J z =>
    ∑ j ∈ L, if J = L.erase j then sgn j L * conj (dbarCoeff j ϕ z) else 0
  have htf_L2 : ∀ J, MemLp (tf J) 2 (volume.restrict Ω) := fun J => by
    refine memLp_finsetSum L fun j _ => ?_
    by_cases hJ : J = L.erase j
    · simp only [hJ, ↓reduceIte]
      exact memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
        (continuousOn_const.mul (Complex.continuous_conj.comp (dbarCoeff_contDiff j hϕ_sm).continuous).continuousOn)
        fun z hz => by
          have h0 : dbarCoeff j ϕ z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
          simp [h0]
    · simp [hJ]
  refine ⟨toFormL2 tf htf_L2, fun x => ?_⟩
  rw [formL2_inner]
  have h1 : ∀ J, (∫ z in Ω, conj ((toFormL2 tf htf_L2 J : E n → ℂ) z) * (x J : E n → ℂ) z) =
      ∑ j ∈ L, if J = L.erase j then
        sgn j L * ∫ z in Ω, fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z else 0 := fun J => by
    have hae : (fun z => conj ((toFormL2 tf htf_L2 J : E n → ℂ) z) * (x J : E n → ℂ) z) =ᵐ[volume.restrict Ω]
        fun z => ∑ j ∈ L, if J = L.erase j then
          sgn j L * (fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z) else 0 := by
      filter_upwards [toFormL2_apply_ae tf htf_L2 J] with z hz
      rw [hz]; dsimp only [tf]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hJ : J = L.erase j
      · subst hJ; simp only [↓reduceIte, map_mul, conj_sgn, Complex.conj_conj, fromFormL2]; ring
      · simp [hJ]
    rw [integral_congr_ae hae]
    have hi : ∀ j ∈ L, IntegrableOn (fun z => if J = L.erase j then
        sgn j L * (fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z) else 0) Ω volume := fun j _ => by
      by_cases hJ : J = L.erase j
      · subst hJ; simp only [↓reduceIte]
        have hc : MemLp (fun z => sgn j L * dbarCoeff j ϕ z) 2 (volume.restrict Ω) :=
          memLp_of_continuousOn_compact_support hΩ hϕ_supp hϕ_tsupp
            (continuousOn_const.mul (dbarCoeff_contDiff j hϕ_sm).continuous.continuousOn)
            fun z hz => by
              have h0 : dbarCoeff j ϕ z = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm => hz (dbarCoeff_tsupport_subset j hm)
              simp [h0]
        refine (hc.integrable_mul (Lp.memLp (x (L.erase j)))).congr (Eventually.of_forall fun z => ?_)
        change (sgn j L * dbarCoeff j ϕ z) * (x (L.erase j) : E n → ℂ) z =
          sgn j L * ((x (L.erase j) : E n → ℂ) z * dbarCoeff j ϕ z)
        ring
      · simp [hJ]
    rw [integral_finsetSum L hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hJ : J = L.erase j
    · simp only [hJ, ↓reduceIte, integral_const_mul]
    · simp [hJ]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma formL2_deg_iff {n : ℕ} {Ω : Set (E n)} (k : ℕ) (x : FormL2 Ω) :
    squareIntegrableForm Ω k (fromFormL2 x) ↔ ∀ J : Finset (Fin n), J.card ≠ k → x J = 0 := by
  constructor
  · intro h J hJ
    have h0 : (x J : E n → ℂ) =ᵐ[volume.restrict Ω] 0 := h.2 J hJ
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)
  · intro h
    refine ⟨fun J => Lp.memLp (x J), fun J hJ => ?_⟩
    change (x J : E n → ℂ) =ᵐ[volume.restrict Ω] 0
    rw [h J hJ]; exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)

/-- Fundamental a priori bound ‖x‖² ≤ C² (‖dx‖² + ‖ax‖²) on Dom(dbar) ∩ Dom(dbar*)! -/
private lemma apriori_graph_bound {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {C : ℝ} (hC_pos : 0 < C)
    (hdbar_comm : ∀ (j k : Fin n) (φ : E n → ℂ), ContDiff ℝ ∞ φ →
      ∀ z, dbarCoeff j (dbarCoeff k φ) z = dbarCoeff k (dbarCoeff j φ) z)
    (hsgn_flip : ∀ (M : Finset (Fin n)) (j k : Fin n), j ∈ M → k ∈ M → j ≠ k →
      sgn k M * sgn j (M.erase k) = -(sgn j M * sgn k (M.erase j)))
    (hdbar_ex : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ g : Form n,
      squareIntegrableForm Ω r g → dbarDist Ω r g (fun _ _ => 0) →
      ∃ w : Form n, dbarGraph Ω (r - 1) w g ∧
        (∑ M : Finset (Fin n), ∫ z in Ω, ‖w M z‖ ^ 2) ≤
          C ^ 2 * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2))
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (x dx ax : FormL2 Ω)
    (hd : dbarGraph Ω q (fromFormL2 x) (fromFormL2 dx))
    (ha : adjointGraph Ω q (fromFormL2 x) (fromFormL2 ax)) :
    ‖x‖ ^ 2 ≤ C ^ 2 * (‖dx‖ ^ 2 + ‖ax‖ ^ 2) := by
  let Kq : Submodule ℂ (FormL2 Ω) :=
    { carrier := {x : FormL2 Ω | (∀ J, J.card ≠ q → x J = 0) ∧ dbarDist Ω q (fromFormL2 x) (fun _ _ => 0)}
      zero_mem' := ⟨fun _ _ => rfl, fun L _ ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
        obtain ⟨vr, hvr⟩ := formL2_test_rhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have h0 := hvr 0; simp only [inner_zero_right] at h0; simp [← h0]⟩
      add_mem' := fun {x y} hx hy => ⟨fun J hJ => by simp [hx.1 J hJ, hy.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
          obtain ⟨vr, hvr⟩ := formL2_test_rhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0 : ⟪vr, x⟫_ℂ = 0 := by
            have := hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hvr x]; exact neg_eq_zero.mp this.symm
          have hy0 : ⟪vr, y⟫_ℂ = 0 := by
            have := hy.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hvr y]; exact neg_eq_zero.mp this.symm
          have hxy : ⟪vr, x + y⟫_ℂ = 0 := by rw [inner_add_right, hx0, hy0, add_zero]
          rw [← hvr (x + y), hxy, neg_zero]; simp⟩
      smul_mem' := fun c {x} hx => ⟨fun J hJ => by simp [hx.1 J hJ],
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => by
          obtain ⟨vr, hvr⟩ := formL2_test_rhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
          have hx0 : ⟪vr, x⟫_ℂ = 0 := by
            have := hx.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp; simp only [zero_mul, integral_zero] at this
            rw [hvr x]; exact neg_eq_zero.mp this.symm
          have hcx : ⟪vr, c • x⟫_ℂ = 0 := by rw [inner_smul_right, hx0, mul_zero]
          rw [← hvr (c • x), hcx, neg_zero]; simp⟩ }
  have hKq_closed : IsClosed (Kq : Set (FormL2 Ω)) := by
    have heq : (Kq : Set (FormL2 Ω)) =
        (⋂ J : Finset (Fin n), ⋂ (_ : J.card ≠ q), {x : FormL2 Ω | x J = 0}) ∩
        (⋂ L : Finset (Fin n), ⋂ (_ : L.card = q + 1), ⋂ ϕ : E n → ℂ,
          ⋂ (_ : ContDiff ℝ ∞ ϕ), ⋂ (_ : HasCompactSupport ϕ), ⋂ (_ : tsupport ϕ ⊆ Ω),
            {x : FormL2 Ω | (∫ z in Ω, (0 : ℂ) * ϕ z) =
              -(∑ j ∈ L, sgn j L * ∫ z in Ω, fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z)}) := by
      ext x; simp [Kq, dbarDist]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun J => isClosed_iInter fun _ =>
        isClosed_eq (PiLp.continuous_apply 2 _ J) continuous_const
    · refine isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun ϕ =>
        isClosed_iInter fun hϕ_sm => isClosed_iInter fun hϕ_supp => isClosed_iInter fun hϕ_tsupp => ?_
      obtain ⟨vr, hvr⟩ := formL2_test_rhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
      have hset : {x : FormL2 Ω | (∫ z in Ω, (0 : ℂ) * ϕ z) =
          -(∑ j ∈ L, sgn j L * ∫ z in Ω, fromFormL2 x (L.erase j) z * dbarCoeff j ϕ z)} =
          {x : FormL2 Ω | ⟪vr, x⟫_ℂ = 0} := by
        ext x; simp only [Set.mem_ofPred_eq, zero_mul, integral_zero, ← hvr x, eq_comm (a := (0 : ℂ)), neg_eq_zero]
      rw [hset]
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have : CompleteSpace Kq := hKq_closed.completeSpace_coe
  let x1 : FormL2 Ω := Kq.starProjection x
  let x2 : FormL2 Ω := Kqᗮ.starProjection x
  have hx1_K : x1 ∈ Kq := Kq.starProjection_apply_mem x
  have hx2_ort : x2 ∈ Kqᗮ := Kqᗮ.starProjection_apply_mem x
  have hx_split : x1 + x2 = x := Kq.starProjection_add_starProjection_orthogonal x
  have hpyth : ‖x‖ ^ 2 = ‖x1‖ ^ 2 + ‖x2‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection x Kq
  -- Bound 1: ‖x1‖² ≤ C² * ‖ax‖²
  have hx1_le : ‖x1‖ ^ 2 ≤ C ^ 2 * ‖ax‖ ^ 2 := by
    have hx1_sq : squareIntegrableForm Ω q (fromFormL2 x1) := (formL2_deg_iff q x1).mpr hx1_K.1
    obtain ⟨w, hw_dbar, hw_bound⟩ := hdbar_ex q hq1 hqn (fromFormL2 x1) hx1_sq hx1_K.2
    let w_vec : FormL2 Ω := toFormL2 w hw_dbar.1.1
    have hw_norm : ‖w_vec‖ ≤ C * ‖x1‖ :=
      le_of_sq_le_sq_nonneg (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
        (by rw [toFormL2_norm_sq, mul_pow, formL2_norm_sq]; exact hw_bound)
    have hinner_eq : ⟪x, x1⟫_ℂ = ⟪ax, w_vec⟫_ℂ := by
      rw [← pairing_fromFormL2 x1 x, ha.2.2 w (fromFormL2 x1) hw_dbar]
      rw [← pairing_fromFormL2 w_vec ax]
      exact pairing_congr_ae (fun J => (toFormL2_apply_ae w hw_dbar.1.1 J).symm) (fun _ => EventuallyEq.rfl)
    have hself : ⟪x, x1⟫_ℂ = ((‖x1‖ ^ 2 : ℝ) : ℂ) := by
      have hx21 : ⟪x2, x1⟫_ℂ = 0 := by rw [← inner_conj_symm, hx2_ort x1 hx1_K, map_zero]
      rw [← hx_split, inner_add_left, hx21, add_zero, inner_self_eq_norm_sq_to_K]; simp
    have hle : ‖x1‖ ^ 2 ≤ (C * ‖ax‖) * ‖x1‖ := by
      calc ‖x1‖ ^ 2 = ‖((‖x1‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖⟪x, x1⟫_ℂ‖ := by rw [hself]
        _ = ‖⟪ax, w_vec⟫_ℂ‖ := by rw [hinner_eq]
        _ ≤ ‖ax‖ * ‖w_vec‖ := norm_inner_le_norm ax w_vec
        _ ≤ ‖ax‖ * (C * ‖x1‖) := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
        _ = (C * ‖ax‖) * ‖x1‖ := by ring
    have hsq := sq_le_of_mul_le_self (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _)) hle
    rwa [mul_pow] at hsq
  -- Bound 2: ‖x2‖² ≤ C² * ‖dx‖²
  have hx2_le : ‖x2‖ ^ 2 ≤ C ^ 2 * ‖dx‖ ^ 2 := by
    by_cases hqlt : q < n
    · have hdx_closed : dbarDist Ω (q + 1) (fromFormL2 dx) (fun _ _ => 0) :=
        dbarGraph_dbar_sq_zero hdbar_comm hsgn_flip hd
      obtain ⟨v, hv_dbar, hv_bound⟩ := hdbar_ex (q + 1) (by omega) (by omega) (fromFormL2 dx) hd.2.1 hdx_closed
      have hv_dbar' : dbarGraph Ω q v (fromFormL2 dx) := by simpa using hv_dbar
      let v_vec : FormL2 Ω := toFormL2 v hv_dbar'.1.1
      have hv_norm : ‖v_vec‖ ≤ C * ‖dx‖ :=
        le_of_sq_le_sq_nonneg (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
          (by rw [toFormL2_norm_sq, mul_pow, formL2_norm_sq]; exact hv_bound)
      have hdiff_K : x - v_vec ∈ Kq := by
        have hx_deg : ∀ J, J.card ≠ q → x J = 0 := (formL2_deg_iff q x).mp hd.1
        have hv_deg : ∀ J, J.card ≠ q → v_vec J = 0 := (formL2_deg_iff q v_vec).mp
          ((squareIntegrableForm_congr_ae (fun J => (toFormL2_apply_ae v hv_dbar'.1.1 J).symm)).mp hv_dbar'.1)
        refine ⟨fun J hJ => by simp [hx_deg J hJ, hv_deg J hJ], fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
        obtain ⟨vl, hvl⟩ := formL2_test_lhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
        obtain ⟨vr, hvr⟩ := formL2_test_rhs hΩ L ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have hd_x : ⟪vl, dx⟫_ℂ = -⟪vr, x⟫_ℂ := by
          rw [hvl dx, hvr x]; exact hd.2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have hv_dbar_vec : dbarGraph Ω q (fromFormL2 v_vec) (fromFormL2 dx) :=
          (dbarGraph_congr_ae (fun J => (toFormL2_apply_ae v hv_dbar'.1.1 J).symm) (fun _ => EventuallyEq.rfl)).mp hv_dbar'
        have hd_v : ⟪vl, dx⟫_ℂ = -⟪vr, v_vec⟫_ℂ := by
          rw [hvl dx, hvr v_vec]; exact hv_dbar_vec.2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        have hvr_eq : ⟪vr, x - v_vec⟫_ℂ = 0 := by
          rw [inner_sub_right]
          have : ⟪vr, x⟫_ℂ = ⟪vr, v_vec⟫_ℂ := neg_inj.mp (hd_x.symm.trans hd_v)
          rw [this, sub_self]
        rw [← hvr (x - v_vec), hvr_eq, neg_zero]; simp
      have hinner_eq : ⟪x, x2⟫_ℂ = ⟪v_vec, x2⟫_ℂ := by
        have h0 : ⟪x - v_vec, x2⟫_ℂ = 0 := hx2_ort (x - v_vec) hdiff_K
        rw [inner_sub_left] at h0
        exact sub_eq_zero.mp h0
      have hself : ⟪x, x2⟫_ℂ = ((‖x2‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hx_split, inner_add_left, hx2_ort x1 hx1_K, zero_add, inner_self_eq_norm_sq_to_K]; simp
      have hle : ‖x2‖ ^ 2 ≤ (C * ‖dx‖) * ‖x2‖ := by
        calc ‖x2‖ ^ 2 = ‖((‖x2‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          _ = ‖⟪x, x2⟫_ℂ‖ := by rw [hself]
          _ = ‖⟪v_vec, x2⟫_ℂ‖ := by rw [hinner_eq]
          _ ≤ ‖v_vec‖ * ‖x2‖ := norm_inner_le_norm v_vec x2
          _ ≤ (C * ‖dx‖) * ‖x2‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
      have hsq := sq_le_of_mul_le_self (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _)) hle
      rwa [mul_pow] at hsq
    · have hqn_eq : q = n := by omega
      have hxK : x ∈ Kq := by
        refine ⟨(formL2_deg_iff q x).mp hd.1, fun L hL _ _ _ _ => ?_⟩
        have hcard := Finset.card_le_univ L
        simp only [Fintype.card_fin] at hcard
        omega
      have hx2_zero : x2 = 0 := by
        have h1 : x1 = x := Submodule.starProjection_eq_self_iff.mpr hxK
        calc x2 = x1 + x2 - x1 := (add_sub_cancel_left x1 x2).symm
          _ = x - x := by rw [hx_split, h1]
          _ = 0 := sub_self x
      rw [hx2_zero, norm_zero, zero_pow (by norm_num)]
      positivity
  rw [hpyth, mul_add]
  linarith

/-- Step 6: Existence of a dbar-Neumann solution from unweighted L² dbar existence! -/
private lemma exists_neumann_of_dbar_existence {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    {C : ℝ} (hC_pos : 0 < C)
    (hdbar_comm : ∀ (j k : Fin n) (φ : E n → ℂ), ContDiff ℝ ∞ φ →
      ∀ z, dbarCoeff j (dbarCoeff k φ) z = dbarCoeff k (dbarCoeff j φ) z)
    (hsgn_flip : ∀ (M : Finset (Fin n)) (j k : Fin n), j ∈ M → k ∈ M → j ≠ k →
      sgn k M * sgn j (M.erase k) = -(sgn j M * sgn k (M.erase j)))
    (hdbar_ex : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ g : Form n,
      squareIntegrableForm Ω r g → dbarDist Ω r g (fun _ _ => 0) →
      ∃ w : Form n, dbarGraph Ω (r - 1) w g ∧
        (∑ M : Finset (Fin n), ∫ z in Ω, ‖w M z‖ ^ 2) ≤
          C ^ 2 * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2))
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {f : Form n} (hf : squareIntegrableForm Ω q f) :
    ∃ u : Form n, neumannSolution Ω q f u := by
  have hapriori := apriori_graph_bound hΩ hC_pos hdbar_comm hsgn_flip hdbar_ex hq1 hqn
  have htest_lhs := formL2_test_lhs hΩ
  have htest_rhs := formL2_test_rhs hΩ
  have hdeg_iff := formL2_deg_iff (Ω := Ω)
  -- Graph Hilbert subspace S ⊆ PairL2 Ω
  have hpair_norm_sq : ∀ p : PairL2 Ω, ‖p‖ ^ 2 = ‖p false‖ ^ 2 + ‖p true‖ ^ 2 := fun p => by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]
  have hpair_inner : ∀ p r : PairL2 Ω, ⟪p, r⟫_ℂ = ⟪p false, r false⟫_ℂ + ⟪p true, r true⟫_ℂ := fun p r => by
    rw [PiLp.inner_apply, Fintype.sum_bool, add_comm]
  -- Helper: linearity of dbarGraph and adjointGraph on FormL2 Ω
  have hdbar_zero : dbarGraph Ω q (fromFormL2 (0 : FormL2 Ω)) (fromFormL2 (0 : FormL2 Ω)) := by
    refine ⟨(hdeg_iff q 0).mpr (fun _ _ => rfl), (hdeg_iff (q + 1) 0).mpr (fun _ _ => rfl),
      fun L _ ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    obtain ⟨vl, hvl⟩ := htest_lhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    obtain ⟨vr, hvr⟩ := htest_rhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    rw [← hvl 0, ← hvr 0, inner_zero_right, inner_zero_right, neg_zero]
  have hadj_zero : adjointGraph Ω q (fromFormL2 (0 : FormL2 Ω)) (fromFormL2 (0 : FormL2 Ω)) := by
    refine ⟨(hdeg_iff q 0).mpr (fun _ _ => rfl), (hdeg_iff (q - 1) 0).mpr (fun _ _ => rfl),
      fun v w _ => ?_⟩
    have hp0 : ∀ u : Form n, pairing Ω u (fromFormL2 (0 : FormL2 Ω)) = 0 := fun u => by
      refine Finset.sum_eq_zero fun J _ => integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z hz
      change u J z * conj (((0 : Lp ℂ 2 (volume.restrict Ω)) : E n → ℂ) z) = 0
      rw [hz]; simp
    rw [hp0 w, hp0 v]
  have hdbar_add : ∀ {x1 x2 d1 d2 : FormL2 Ω},
      dbarGraph Ω q (fromFormL2 x1) (fromFormL2 d1) → dbarGraph Ω q (fromFormL2 x2) (fromFormL2 d2) →
      dbarGraph Ω q (fromFormL2 (x1 + x2)) (fromFormL2 (d1 + d2)) := by
    intro x1 x2 d1 d2 h1 h2
    refine ⟨(hdeg_iff q _).mpr (fun J hJ => by simp [(hdeg_iff q x1).mp h1.1 J hJ, (hdeg_iff q x2).mp h2.1 J hJ]),
      (hdeg_iff (q + 1) _).mpr (fun J hJ => by simp [(hdeg_iff (q + 1) d1).mp h1.2.1 J hJ, (hdeg_iff (q + 1) d2).mp h2.2.1 J hJ]),
      fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    obtain ⟨vl, hvl⟩ := htest_lhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    obtain ⟨vr, hvr⟩ := htest_rhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    have e1 := h1.2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    have e2 := h2.2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    rw [← hvl d1, ← hvr x1] at e1
    rw [← hvl d2, ← hvr x2] at e2
    rw [← hvl (d1 + d2), ← hvr (x1 + x2), inner_add_right, inner_add_right, e1, e2]; ring
  have hadj_add : ∀ {x1 x2 a1 a2 : FormL2 Ω},
      adjointGraph Ω q (fromFormL2 x1) (fromFormL2 a1) → adjointGraph Ω q (fromFormL2 x2) (fromFormL2 a2) →
      adjointGraph Ω q (fromFormL2 (x1 + x2)) (fromFormL2 (a1 + a2)) := by
    intro x1 x2 a1 a2 h1 h2
    refine ⟨(hdeg_iff q _).mpr (fun J hJ => by simp [(hdeg_iff q x1).mp h1.1 J hJ, (hdeg_iff q x2).mp h2.1 J hJ]),
      (hdeg_iff (q - 1) _).mpr (fun J hJ => by simp [(hdeg_iff (q - 1) a1).mp h1.2.1 J hJ, (hdeg_iff (q - 1) a2).mp h2.2.1 J hJ]),
      fun v w hvw => ?_⟩
    let v_vec := toFormL2 v hvw.1.1
    let w_vec := toFormL2 w hvw.2.1.1
    have hpw : ∀ z : FormL2 Ω, pairing Ω w (fromFormL2 z) = ⟪z, w_vec⟫_ℂ := fun z => by
      rw [← pairing_fromFormL2 w_vec z]
      exact pairing_congr_ae (fun J => (toFormL2_apply_ae w hvw.2.1.1 J).symm) (fun _ => EventuallyEq.rfl)
    have hpv : ∀ z : FormL2 Ω, pairing Ω v (fromFormL2 z) = ⟪z, v_vec⟫_ℂ := fun z => by
      rw [← pairing_fromFormL2 v_vec z]
      exact pairing_congr_ae (fun J => (toFormL2_apply_ae v hvw.1.1 J).symm) (fun _ => EventuallyEq.rfl)
    have e1 := h1.2.2 v w hvw; rw [hpw x1, hpv a1] at e1
    have e2 := h2.2.2 v w hvw; rw [hpw x2, hpv a2] at e2
    rw [hpw (x1 + x2), hpv (a1 + a2), inner_add_left, inner_add_left, e1, e2]
  have hdbar_smul : ∀ (c : ℂ) {x d : FormL2 Ω},
      dbarGraph Ω q (fromFormL2 x) (fromFormL2 d) →
      dbarGraph Ω q (fromFormL2 (c • x)) (fromFormL2 (c • d)) := by
    intro c x d h1
    refine ⟨(hdeg_iff q _).mpr (fun J hJ => by simp [(hdeg_iff q x).mp h1.1 J hJ]),
      (hdeg_iff (q + 1) _).mpr (fun J hJ => by simp [(hdeg_iff (q + 1) d).mp h1.2.1 J hJ]),
      fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
    obtain ⟨vl, hvl⟩ := htest_lhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    obtain ⟨vr, hvr⟩ := htest_rhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
    have e1 := h1.2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
    rw [← hvl d, ← hvr x] at e1
    rw [← hvl (c • d), ← hvr (c • x), inner_smul_right, inner_smul_right, e1]; ring
  have hadj_smul : ∀ (c : ℂ) {x a : FormL2 Ω},
      adjointGraph Ω q (fromFormL2 x) (fromFormL2 a) →
      adjointGraph Ω q (fromFormL2 (c • x)) (fromFormL2 (c • a)) := by
    intro c x a h1
    refine ⟨(hdeg_iff q _).mpr (fun J hJ => by simp [(hdeg_iff q x).mp h1.1 J hJ]),
      (hdeg_iff (q - 1) _).mpr (fun J hJ => by simp [(hdeg_iff (q - 1) a).mp h1.2.1 J hJ]),
      fun v w hvw => ?_⟩
    let v_vec := toFormL2 v hvw.1.1
    let w_vec := toFormL2 w hvw.2.1.1
    have hpw : ∀ z : FormL2 Ω, pairing Ω w (fromFormL2 z) = ⟪z, w_vec⟫_ℂ := fun z => by
      rw [← pairing_fromFormL2 w_vec z]
      exact pairing_congr_ae (fun J => (toFormL2_apply_ae w hvw.2.1.1 J).symm) (fun _ => EventuallyEq.rfl)
    have hpv : ∀ z : FormL2 Ω, pairing Ω v (fromFormL2 z) = ⟪z, v_vec⟫_ℂ := fun z => by
      rw [← pairing_fromFormL2 v_vec z]
      exact pairing_congr_ae (fun J => (toFormL2_apply_ae v hvw.1.1 J).symm) (fun _ => EventuallyEq.rfl)
    have e1 := h1.2.2 v w hvw; rw [hpw x, hpv a] at e1
    rw [hpw (c • x), hpv (c • a), inner_smul_left, inner_smul_left, e1]
  have hdbar_sub : ∀ {x1 x2 d1 d2 : FormL2 Ω},
      dbarGraph Ω q (fromFormL2 x1) (fromFormL2 d1) → dbarGraph Ω q (fromFormL2 x2) (fromFormL2 d2) →
      dbarGraph Ω q (fromFormL2 (x1 - x2)) (fromFormL2 (d1 - d2)) := fun h1 h2 => by
    have := hdbar_add h1 (hdbar_smul (-1 : ℂ) h2)
    simpa [sub_eq_add_neg] using this
  have hadj_sub : ∀ {x1 x2 a1 a2 : FormL2 Ω},
      adjointGraph Ω q (fromFormL2 x1) (fromFormL2 a1) → adjointGraph Ω q (fromFormL2 x2) (fromFormL2 a2) →
      adjointGraph Ω q (fromFormL2 (x1 - x2)) (fromFormL2 (a1 - a2)) := fun h1 h2 => by
    have := hadj_add h1 (hadj_smul (-1 : ℂ) h2)
    simpa [sub_eq_add_neg] using this
  let S : Submodule ℂ (PairL2 Ω) :=
    { carrier := {p : PairL2 Ω | ∃ x : FormL2 Ω,
        dbarGraph Ω q (fromFormL2 x) (fromFormL2 (p false)) ∧
        adjointGraph Ω q (fromFormL2 x) (fromFormL2 (p true))}
      zero_mem' := ⟨0, hdbar_zero, hadj_zero⟩
      add_mem' := fun {p1 p2} hp1 hp2 => by
        obtain ⟨x1, hd1, ha1⟩ := hp1
        obtain ⟨x2, hd2, ha2⟩ := hp2
        exact ⟨x1 + x2, hdbar_add hd1 hd2, hadj_add ha1 ha2⟩
      smul_mem' := fun c {p} hp => by
        obtain ⟨x, hd, ha⟩ := hp
        exact ⟨c • x, hdbar_smul c hd, hadj_smul c ha⟩ }
  -- Uniqueness and a priori norm bound on S
  have hS_bound : ∀ (p : PairL2 Ω) (x : FormL2 Ω),
      dbarGraph Ω q (fromFormL2 x) (fromFormL2 (p false)) →
      adjointGraph Ω q (fromFormL2 x) (fromFormL2 (p true)) →
      ‖x‖ ≤ C * ‖p‖ := by
    intro p x hd ha
    have hsq : ‖x‖ ^ 2 ≤ (C * ‖p‖) ^ 2 := by
      rw [mul_pow, hpair_norm_sq p]
      exact hapriori x (p false) (p true) hd ha
    exact le_of_sq_le_sq_nonneg (norm_nonneg x) (mul_nonneg hC_pos.le (norm_nonneg p)) hsq
  have hS_uniq : ∀ (p : PairL2 Ω) (x x' : FormL2 Ω),
      dbarGraph Ω q (fromFormL2 x) (fromFormL2 (p false)) →
      adjointGraph Ω q (fromFormL2 x) (fromFormL2 (p true)) →
      dbarGraph Ω q (fromFormL2 x') (fromFormL2 (p false)) →
      adjointGraph Ω q (fromFormL2 x') (fromFormL2 (p true)) →
      x = x' := by
    intro p x x' hd ha hd' ha'
    have hle := hS_bound 0 (x - x')
      (by simpa using hdbar_sub hd hd')
      (by simpa using hadj_sub ha ha')
    simp only [norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  -- Prove S is sequentially closed, hence closed, hence CompleteSpace S!
  have hS_closed : IsClosed (S : Set (PairL2 Ω)) := by
    refine IsSeqClosed.isClosed fun p p_lim hp_mem hp_tend => ?_
    choose x hxd hxa using hp_mem
    have hx_cauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp_tend.cauchySeq (ε / C) (div_pos hε hC_pos)
      refine ⟨N, fun k hk l hl => ?_⟩
      rw [dist_eq_norm]
      have hle := hS_bound (p k - p l) (x k - x l) (hdbar_sub (hxd k) (hxd l)) (hadj_sub (hxa k) (hxa l))
      have hdist := hN k hk l hl
      rw [dist_eq_norm] at hdist
      have hlt : C * ‖p k - p l‖ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
      have hCeq : C * (ε / C) = ε := mul_div_cancel₀ ε hC_pos.ne'
      linarith
    obtain ⟨x_lim, hx_tend⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hp_false_tend : Tendsto (fun k => p k false) atTop (𝓝 (p_lim false)) :=
      (PiLp.continuous_apply 2 _ false).continuousAt.tendsto.comp hp_tend
    have hp_true_tend : Tendsto (fun k => p k true) atTop (𝓝 (p_lim true)) :=
      (PiLp.continuous_apply 2 _ true).continuousAt.tendsto.comp hp_tend
    refine ⟨x_lim, ?_, ?_⟩
    · refine ⟨(hdeg_iff q x_lim).mpr fun J hJ => ?_, (hdeg_iff (q + 1) (p_lim false)).mpr fun J hJ => ?_,
        fun L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp => ?_⟩
      · have h0 : ∀ k, x k J = 0 := fun k => (hdeg_iff q (x k)).mp (hxd k).1 J hJ
        have ht : Tendsto (fun k => x k J) atTop (𝓝 (x_lim J)) :=
          (PiLp.continuous_apply 2 _ J).continuousAt.tendsto.comp hx_tend
        exact tendsto_nhds_unique ht (by simp [h0])
      · have h0 : ∀ k, p k false J = 0 := fun k => (hdeg_iff (q + 1) (p k false)).mp (hxd k).2.1 J hJ
        have ht : Tendsto (fun k => p k false J) atTop (𝓝 (p_lim false J)) :=
          (PiLp.continuous_apply 2 _ J).continuousAt.tendsto.comp hp_false_tend
        exact tendsto_nhds_unique ht (by simp [h0])
      · obtain ⟨vl, hvl⟩ := htest_lhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
        obtain ⟨vr, hvr⟩ := htest_rhs L ϕ hϕ_sm hϕ_supp hϕ_tsupp
        rw [← hvl (p_lim false), ← hvr x_lim]
        have ht1 : Tendsto (fun k => ⟪vl, p k false⟫_ℂ) atTop (𝓝 ⟪vl, p_lim false⟫_ℂ) :=
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp hp_false_tend
        have ht2 : Tendsto (fun k => -⟪vr, x k⟫_ℂ) atTop (𝓝 (-⟪vr, x_lim⟫_ℂ)) :=
          ((continuous_const.inner continuous_id).neg).continuousAt.tendsto.comp hx_tend
        have heq_k : ∀ k, ⟪vl, p k false⟫_ℂ = -⟪vr, x k⟫_ℂ := fun k => by
          rw [hvl (p k false), hvr (x k)]; exact (hxd k).2.2 L hL ϕ hϕ_sm hϕ_supp hϕ_tsupp
        exact tendsto_nhds_unique ht1 (ht2.congr fun k => (heq_k k).symm)
    · refine ⟨(hdeg_iff q x_lim).mpr fun J hJ => ?_, (hdeg_iff (q - 1) (p_lim true)).mpr fun J hJ => ?_,
        fun v w hvw => ?_⟩
      · have h0 : ∀ k, x k J = 0 := fun k => (hdeg_iff q (x k)).mp (hxa k).1 J hJ
        have ht : Tendsto (fun k => x k J) atTop (𝓝 (x_lim J)) :=
          (PiLp.continuous_apply 2 _ J).continuousAt.tendsto.comp hx_tend
        exact tendsto_nhds_unique ht (by simp [h0])
      · have h0 : ∀ k, p k true J = 0 := fun k => (hdeg_iff (q - 1) (p k true)).mp (hxa k).2.1 J hJ
        have ht : Tendsto (fun k => p k true J) atTop (𝓝 (p_lim true J)) :=
          (PiLp.continuous_apply 2 _ J).continuousAt.tendsto.comp hp_true_tend
        exact tendsto_nhds_unique ht (by simp [h0])
      · let v_vec := toFormL2 v hvw.1.1
        let w_vec := toFormL2 w hvw.2.1.1
        have hpw : ∀ z : FormL2 Ω, pairing Ω w (fromFormL2 z) = ⟪z, w_vec⟫_ℂ := fun z => by
          rw [← pairing_fromFormL2 w_vec z]
          exact pairing_congr_ae (fun J => (toFormL2_apply_ae w hvw.2.1.1 J).symm) (fun _ => EventuallyEq.rfl)
        have hpv : ∀ z : FormL2 Ω, pairing Ω v (fromFormL2 z) = ⟪z, v_vec⟫_ℂ := fun z => by
          rw [← pairing_fromFormL2 v_vec z]
          exact pairing_congr_ae (fun J => (toFormL2_apply_ae v hvw.1.1 J).symm) (fun _ => EventuallyEq.rfl)
        rw [hpw x_lim, hpv (p_lim true)]
        have ht1 : Tendsto (fun k => ⟪x k, w_vec⟫_ℂ) atTop (𝓝 ⟪x_lim, w_vec⟫_ℂ) :=
          (continuous_id.inner continuous_const).continuousAt.tendsto.comp hx_tend
        have ht2 : Tendsto (fun k => ⟪p k true, v_vec⟫_ℂ) atTop (𝓝 ⟪p_lim true, v_vec⟫_ℂ) :=
          (continuous_id.inner continuous_const).continuousAt.tendsto.comp hp_true_tend
        have heq_k : ∀ k, ⟪x k, w_vec⟫_ℂ = ⟪p k true, v_vec⟫_ℂ := fun k => by
          rw [← hpw (x k), ← hpv (p k true)]; exact (hxa k).2.2 v w hvw
        exact tendsto_nhds_unique ht1 (ht2.congr fun k => (heq_k k).symm)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  -- Bounded linear functional Λ : StrongDual ℂ S, Λ p = ⟪f_vec, pickX p⟫_ℂ
  let f_vec : FormL2 Ω := toFormL2 f hf.1
  let pickX : S → FormL2 Ω := fun p => p.2.choose
  have hpickX : ∀ p : S, dbarGraph Ω q (fromFormL2 (pickX p)) (fromFormL2 (p.1 false)) ∧
      adjointGraph Ω q (fromFormL2 (pickX p)) (fromFormL2 (p.1 true)) := fun p => p.2.choose_spec
  let Λ_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun p => ⟪f_vec, pickX p⟫_ℂ
      map_add' := fun p1 p2 => by
        rw [← inner_add_right]
        congr 1
        exact hS_uniq (p1.1 + p2.1) (pickX (p1 + p2)) (pickX p1 + pickX p2)
          (hpickX (p1 + p2)).1 (hpickX (p1 + p2)).2
          (hdbar_add (hpickX p1).1 (hpickX p2).1) (hadj_add (hpickX p1).2 (hpickX p2).2)
      map_smul' := fun c p => by
        simp only [RingHom.id_apply, smul_eq_mul, ← inner_smul_right]
        congr 1
        exact hS_uniq (c • p.1) (pickX (c • p)) (c • pickX p)
          (hpickX (c • p)).1 (hpickX (c • p)).2
          (hdbar_smul c (hpickX p).1) (hadj_smul c (hpickX p).2) }
  let Λ : StrongDual ℂ S :=
    Λ_lin.mkContinuous (C * ‖f_vec‖) fun p => by
      have h1 : ‖⟪f_vec, pickX p⟫_ℂ‖ ≤ ‖f_vec‖ * ‖pickX p‖ := norm_inner_le_norm (𝕜 := ℂ) f_vec (pickX p)
      have h2 := hS_bound p.1 (pickX p) (hpickX p).1 (hpickX p).2
      calc ‖⟪f_vec, pickX p⟫_ℂ‖ ≤ ‖f_vec‖ * ‖pickX p‖ := h1
        _ ≤ ‖f_vec‖ * (C * ‖p.1‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = C * ‖f_vec‖ * ‖p‖ := by rw [show ‖p.1‖ = ‖p‖ from rfl]; ring
  -- Riesz representation on complete Hilbert space S!
  let p0 : S := (InnerProductSpace.toDual ℂ S).symm Λ
  refine ⟨fromFormL2 (pickX p0), fromFormL2 (p0.1 false), fromFormL2 (p0.1 true),
    (hpickX p0).1, (hpickX p0).2, fun v dv av hdv hav => ?_⟩
  let v_vec : FormL2 Ω := toFormL2 v hdv.1.1
  let dv_vec : FormL2 Ω := toFormL2 dv hdv.2.1.1
  let av_vec : FormL2 Ω := toFormL2 av hav.2.1.1
  let pv : PairL2 Ω := WithLp.toLp 2 (fun b : Bool => if b then av_vec else dv_vec)
  have hpv_mem : pv ∈ S := by
    refine ⟨v_vec, ?_, ?_⟩
    · exact (dbarGraph_congr_ae (fun J => (toFormL2_apply_ae v hdv.1.1 J).symm)
        (fun J => (toFormL2_apply_ae dv hdv.2.1.1 J).symm)).mp hdv
    · exact (adjointGraph_congr_ae (fun J => (toFormL2_apply_ae v hav.1.1 J).symm)
        (fun J => (toFormL2_apply_ae av hav.2.1.1 J).symm)).mp hav
  have hpick_pv : pickX ⟨pv, hpv_mem⟩ = v_vec :=
    hS_uniq pv (pickX ⟨pv, hpv_mem⟩) v_vec (hpickX ⟨pv, hpv_mem⟩).1 (hpickX ⟨pv, hpv_mem⟩).2
      ((dbarGraph_congr_ae (fun J => (toFormL2_apply_ae v hdv.1.1 J).symm)
        (fun J => (toFormL2_apply_ae dv hdv.2.1.1 J).symm)).mp hdv)
      ((adjointGraph_congr_ae (fun J => (toFormL2_apply_ae v hav.1.1 J).symm)
        (fun J => (toFormL2_apply_ae av hav.2.1.1 J).symm)).mp hav)
  have hriesz : ⟪p0, ⟨pv, hpv_mem⟩⟫_ℂ = ⟪f_vec, v_vec⟫_ℂ := by
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := (⟨pv, hpv_mem⟩ : S)) (y := Λ)
    change ⟪p0, ⟨pv, hpv_mem⟩⟫_ℂ = ⟪f_vec, pickX ⟨pv, hpv_mem⟩⟫_ℂ at h1
    rw [h1, hpick_pv]
  have hconj := congrArg conj hriesz
  rw [Submodule.coe_inner, hpair_inner p0.1 pv, map_add,
    inner_conj_symm, inner_conj_symm, inner_conj_symm] at hconj
  have h1 : pairing Ω (fromFormL2 (p0.1 false)) dv = ⟪dv_vec, p0.1 false⟫_ℂ := by
    rw [← pairing_fromFormL2 (p0.1 false) dv_vec]
    exact pairing_congr_ae (fun _ => EventuallyEq.rfl) (fun J => (toFormL2_apply_ae dv hdv.2.1.1 J).symm)
  have h2 : pairing Ω (fromFormL2 (p0.1 true)) av = ⟪av_vec, p0.1 true⟫_ℂ := by
    rw [← pairing_fromFormL2 (p0.1 true) av_vec]
    exact pairing_congr_ae (fun _ => EventuallyEq.rfl) (fun J => (toFormL2_apply_ae av hav.2.1.1 J).symm)
  have h3 : pairing Ω f v = ⟪v_vec, f_vec⟫_ℂ := pairing_toFormL2 hf.1 hdv.1.1
  rw [h1, h2, h3]
  simpa [pv] using hconj

end S6

/- Final assembly: smooth dbar² = 0 and theorem OMA.solution -/

open Set MeasureTheory Filter Topology OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate BigOperators Classical

private lemma dbarSmooth_sq_zero {n : ℕ} (k : ℕ) (w : Form n) (hw : ∀ M, ContDiff ℝ ∞ (w M))
    (L : Finset (Fin n)) (z : E n) :
    S5.dbarSmooth (k + 1) (S5.dbarSmooth k w) L z = 0 := by
  by_cases hL : L.card = k + 1 + 1
  · simp only [S5.dbarSmooth, hL, ↓reduceIte]
    have hinner : ∀ j ∈ L, dbarCoeff j (fun x => S5.dbarSmooth k w (L.erase j) x) z =
        ∑ i ∈ L.erase j, S5.sgn i (L.erase j) * dbarCoeff j (dbarCoeff i (w ((L.erase j).erase i))) z := by
      intro j hj
      have hcard : (L.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hL]; omega
      have heq : (fun x => S5.dbarSmooth k w (L.erase j) x) =
          fun x => ∑ i ∈ L.erase j, S5.sgn i (L.erase j) * dbarCoeff i (w ((L.erase j).erase i)) x := by
        funext x; simp [S5.dbarSmooth, hcard]
      rw [heq]
      have hd : ∀ i ∈ L.erase j, DifferentiableAt ℝ (fun x => S5.sgn i (L.erase j) * dbarCoeff i (w ((L.erase j).erase i)) x) z :=
        fun i _ => ((S5.dbarCoeff_contDiff i (hw _)).differentiable (by simp) z).const_mul _
      have hfd : fderiv ℝ (fun x => ∑ i ∈ L.erase j, S5.sgn i (L.erase j) * dbarCoeff i (w ((L.erase j).erase i)) x) z =
          ∑ i ∈ L.erase j, fderiv ℝ (fun x => S5.sgn i (L.erase j) * dbarCoeff i (w ((L.erase j).erase i)) x) z :=
        fderiv_fun_sum hd
      have hconst : ∀ i ∈ L.erase j, ∀ v : E n,
          fderiv ℝ (fun x => S5.sgn i (L.erase j) * dbarCoeff i (w ((L.erase j).erase i)) x) z v =
            S5.sgn i (L.erase j) * fderiv ℝ (dbarCoeff i (w ((L.erase j).erase i))) z v := fun i _ v => by
        have h := ((S5.dbarCoeff_contDiff i (hw ((L.erase j).erase i))).differentiable (by simp) z).hasFDerivAt.const_mul (S5.sgn i (L.erase j))
        simpa [smul_eq_mul] using congrArg (fun T => T v) h.fderiv
      rw [S5.dbarCoeff_eq, hfd]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hconst i hi, hconst i hi, S5.dbarCoeff_eq]; ring
    let F : Fin n × Fin n → ℂ := fun p =>
      S5.sgn p.1 L * S5.sgn p.2 (L.erase p.1) * dbarCoeff p.1 (dbarCoeff p.2 (w ((L.erase p.1).erase p.2))) z
    let P : Finset (Fin n × Fin n) := (L ×ˢ L).filter (fun p => p.1 ≠ p.2)
    have hsum_eq : (∑ j ∈ L, S5.sgn j L * dbarCoeff j (S5.dbarSmooth k w (L.erase j)) z) = ∑ p ∈ P, F p := by
      have h1 : (∑ j ∈ L, S5.sgn j L * dbarCoeff j (S5.dbarSmooth k w (L.erase j)) z) =
          ∑ j ∈ L, ∑ i ∈ L.erase j, F (j, i) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner j hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [F]; ring
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_erase] at hs
        simp only [P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hs.1, hs.2.2⟩, hs.2.1.symm⟩
      · intro s1 _ s2 _ heq
        cases s1; cases s2; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
      · intro p hp
        simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩
      · intro _ _; rfl
    have hS_neg : (∑ p ∈ P, F p) = -(∑ p ∈ P, F p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
      · intro p1 _ p2 _ heq
        cases p1; cases p2; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
      · intro p hp
        simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by simp [P, hp.1.1, hp.1.2, hp.2.symm], rfl⟩
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        dsimp only [F]
        have hflip : S5.sgn p.2 L * S5.sgn p.1 (L.erase p.2) = -(S5.sgn p.1 L * S5.sgn p.2 (L.erase p.1)) :=
          S12.sgn_erase_flip hp.1.2 hp.1.1 hp.2.symm
        rw [hflip, Finset.erase_right_comm,
          S12.dbarCoeff_comm ((hw _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) p.2 p.1]
        ring
    rw [hsum_eq]
    have h2 : (2 : ℂ) * (∑ p ∈ P, F p) = 0 := by
      have : (∑ p ∈ P, F p) + (∑ p ∈ P, F p) = 0 := eq_neg_iff_add_eq_zero.mp hS_neg
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · simp [S5.dbarSmooth, hL]

end OMA.P_arxiv_2504_03562_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_03562_R1.H1 := by
  intro n _hn Ω hΩ _hconn hb _hpseudo hdf q hq1 hqn f hf
  obtain ⟨R0, hR0⟩ := hb.subset_closedBall (0 : OMA.S_arxiv_2504_03562.E n)
  let R : ℝ := max R0 0
  have hR : ∀ z ∈ Ω, ‖z‖ ≤ R := fun z hz => by
    have h1 : dist z 0 ≤ R0 := Metric.mem_closedBall.mp (hR0 hz)
    rw [dist_zero_right] at h1
    exact le_trans h1 (le_max_left _ _)
  obtain ⟨Φ, hΦ_sm, hΦ_levi, hΦ_cpt⟩ :=
    OMA.P_arxiv_2504_03562_R1_H1.S3.exists_psh_exhaustion hΩ hb hdf
  let C : ℝ := Real.sqrt 2 * Real.exp (R ^ 2 / 2)
  have hC_pos : 0 < C := by positivity
  have hC_sq : C ^ 2 = 2 * Real.exp (R ^ 2) := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hdbar_ex : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ g : OMA.S_arxiv_2504_03562.Form n,
      OMA.S_arxiv_2504_03562.squareIntegrableForm Ω r g →
      OMA.P_arxiv_2504_03562_R1_H1.S6.dbarDist Ω r g (fun _ _ => 0) →
      ∃ w : OMA.S_arxiv_2504_03562.Form n,
        OMA.S_arxiv_2504_03562.dbarGraph Ω (r - 1) w g ∧
        (∑ M : Finset (Fin n), ∫ z in Ω, ‖w M z‖ ^ 2) ≤
          C ^ 2 * (∑ J : Finset (Fin n), ∫ z in Ω, ‖g J z‖ ^ 2) := by
    intro r hr1 _hrn g hg hg_closed
    rw [hC_sq]
    refine OMA.P_arxiv_2504_03562_R1_H1.S5.exists_unweighted_dbar_solution hΩ hR hΦ_sm hΦ_cpt
      (fun j fn hfn hsupp => OMA.P_arxiv_2504_03562_R1_H1.S12.integral_dbarCoeff_eq_zero
        (hfn.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp j)
      (fun k w hw L z => OMA.P_arxiv_2504_03562_R1_H1.dbarSmooth_sq_zero k w hw L z)
      hr1 ?_ hg hg_closed
    intro m
    obtain ⟨ψ, φ, hψ_sm, hφ_sm, hψ_nn, hΦ_eq, hφ_ge, hη_dbar, hlevi_lb⟩ :=
      OMA.P_arxiv_2504_03562_R1_H1.S3.exists_hormander_weights hΩ hR hΦ_sm hΦ_levi hΦ_cpt m
    refine ⟨ψ, φ, hψ_sm, hφ_sm, hψ_nn, hΦ_eq, hφ_ge, fun u g' a hu hg' ha hd hadj => ?_⟩
    exact OMA.P_arxiv_2504_03562_R1_H1.S4.weighted_hormander_estimate hΩ hΦ_sm hψ_sm hφ_sm
      hψ_nn hlevi_lb
      (fun k => OMA.P_arxiv_2504_03562_R1_H1.S3.cutoffFn_props hΩ hΦ_sm hΦ_cpt k)
      hη_dbar hr1
      (fun u' hu'_sm hu'_supp hu'_tsupp =>
        OMA.P_arxiv_2504_03562_R1_H1.S12.bochner_hormander_identity hΩ
          (hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hr1 hu'_sm hu'_supp hu'_tsupp)
      hu hg' ha hd (fun w h1 h2 h3 _ => hadj w h1 h2 h3)
  exact OMA.P_arxiv_2504_03562_R1_H1.S6.exists_neumann_of_dbar_existence hΩ hC_pos
    (fun j k φ hφ z => OMA.P_arxiv_2504_03562_R1_H1.S12.dbarCoeff_comm
      ((hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) j k)
    (fun M j k hj hk hne => OMA.P_arxiv_2504_03562_R1_H1.S12.sgn_erase_flip hk hj hne.symm)
    hdbar_ex hq1 hqn hf
