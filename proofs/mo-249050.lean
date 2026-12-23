import OMAStatements.S_mo_249050

/-!
# Disproof of MO249050: Extending the Tangent Bundle of a Submanifold

We disprove `OMA.S_mo_249050.main` using the smooth quadric surface
`Y = ℙ¹ × ℙ¹ = { z₀ z₃ = z₁ z₂ } ⊂ ℙ³` (lifted to an arbitrary universe `u`).
If `TY` extended holomorphically to an open neighborhood `U ⊇ Y` in `ℙ³`, then
forming the first-order normal-derivative cocycle `D^{(α)}_{ij} = M_{i,α}⁻¹ (∂T_{ij}/∂w_α)|_0 M_{j,α}`
on a finite trivializing cover of compact `Y`, splitting it smoothly via a partition of unity,
and integrating via polar Green's theorem over all four Klein-4 affine charts of `ℙ¹ × ℙ¹`
yields `8π² = 0`, contradiction.
-/

noncomputable section


section PolarGreenModule

/-!
# Polar Green's Theorem and Analytic Obstruction Contradiction

Pure real/complex calculus module proving the core analytic contradiction behind the
non-extendability of `T(ℙ¹ × ℙ¹)` to any open neighborhood in `ℙ³`.
-/


open Complex Real MeasureTheory Set Filter Topology
open scoped Interval

namespace MO249050.PolarGreen

/-- The Wirtinger derivative `∂f/∂z̄ = (1/2) (∂_1 f + i ∂_i f)`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

/-- Wirtinger `∂/∂x̄` on `ℂ × ℂ`. -/
def dbar1 (f : ℂ × ℂ → ℂ) (x y : ℂ) : ℂ :=
  dbar (fun x' => f (x', y)) x

/-- Wirtinger `∂/∂ȳ` on `ℂ × ℂ`. -/
def dbar2 (f : ℂ × ℂ → ℂ) (x y : ℂ) : ℂ :=
  dbar (fun y' => f (x, y')) y

lemma dbar_congr_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dbar f z = dbar g z := by
  simp only [dbar, h.fderiv_eq]

lemma dbar1_comp_swap (f : ℂ × ℂ → ℂ) (x y : ℂ) :
    dbar1 (f ∘ Prod.swap) y x = dbar2 f x y := rfl

/-- Diamond-free product rule for `ℝ → ℂ` via `ContinuousLinearMap.mul ℝ ℂ`. -/
lemma hasDerivAt_mul_C {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => f x * g x) (f' * g t + f t * g') t := by
  have hbil := (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.hasFDerivAt (f t, g t)
  have hcomp := hbil.comp_hasDerivAt t (hf.prodMk hg)
  refine hcomp.congr_deriv ?_
  change f t * g' + f' * g t = f' * g t + f t * g'
  ring

lemma fderiv_real_apply_eq_deriv {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z v = deriv (fun t : ℝ => f (z + (t : ℂ) * v)) 0 := by
  have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const v).const_add z
  have hz0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [hz0]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * v)) (fderiv ℝ f z v) 0 :=
    hf'.comp_hasDerivAt 0 hg
  exact hcomp.deriv.symm

lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  have hR : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    hf.hasFDerivAt.restrictScalars ℝ
  rw [dbar, hR.fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℂ f z 1 + Complex.I * fderiv ℂ f z Complex.I) = 0
  have hI : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    have h := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at h
    exact h
  rw [hI]
  ring_nf
  simp [Complex.I_sq]

lemma dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar]
  have hfg : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [hfg, FunLike.coe_add, Pi.add_apply, Pi.add_apply]
  ring

lemma dbar_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar]
  have hfg : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [hfg, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply]
  ring

lemma dbar_mul_holo_left {h f : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => h w * f w) z = h z * dbar f z := by
  have hhR : DifferentiableAt ℝ h z := (hh.hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hmul_dir : ∀ v : ℂ,
      fderiv ℝ (fun w => h w * f w) z v =
        fderiv ℝ h z v * f z + h z * fderiv ℝ f z v := by
    intro v
    have hz0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
    have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
    have h1 : HasDerivAt (fun t : ℝ => h (z + (t : ℂ) * v)) (fderiv ℝ h z v) 0 := by
      have hh' : HasFDerivAt h (fderiv ℝ h z) (z + ((0 : ℝ) : ℂ) * v) := by
        rw [hz0]; exact hhR.hasFDerivAt
      exact hh'.comp_hasDerivAt 0 hg
    have h2 : HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * v)) (fderiv ℝ f z v) 0 := by
      have hf' : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * v) := by
        rw [hz0]; exact hf.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 hg
    have h12 : HasDerivAt (fun t : ℝ => h (z + (t : ℂ) * v) * f (z + (t : ℂ) * v))
        (fderiv ℝ h z v * f z + h z * fderiv ℝ f z v) 0 := by
      have := hasDerivAt_mul_C h1 h2
      simpa [hz0] using this
    have hdiff : DifferentiableAt ℝ (fun w => h w * f w) z := hhR.mul hf
    rw [fderiv_real_apply_eq_deriv hdiff]
    exact h12.deriv
  have h0 : fderiv ℝ h z 1 + Complex.I * fderiv ℝ h z Complex.I = 0 := by
    have hd := dbar_eq_zero_of_differentiableAt hh
    unfold dbar at hd
    exact (mul_eq_zero.mp hd).resolve_left (by norm_num)
  simp only [dbar, hmul_dir]
  linear_combination (2 : ℂ)⁻¹ * f z * h0

lemma dbar_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => c * f w) z = c * dbar f z :=
  dbar_mul_holo_left (differentiableAt_const c) hf

lemma dbar_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, dbar (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [dbar]
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun w => ∑ i ∈ s, f i w) z :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [dbar_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma dbar1_eq_fderiv {f : ℂ × ℂ → ℂ} {x y : ℂ} (hf : DifferentiableAt ℝ f (x, y)) :
    dbar1 f x y = (2 : ℂ)⁻¹ * (fderiv ℝ f (x, y) (1, 0) + Complex.I * fderiv ℝ f (x, y) (Complex.I, 0)) := by
  have hcomp : HasFDerivAt (fun x' : ℂ => f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) x := by
    have hin : HasFDerivAt (fun x' : ℂ => (x', y)) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    exact hf.hasFDerivAt.comp x hin
  simp only [dbar1, dbar, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

lemma dbar2_eq_fderiv {f : ℂ × ℂ → ℂ} {x y : ℂ} (hf : DifferentiableAt ℝ f (x, y)) :
    dbar2 f x y = (2 : ℂ)⁻¹ * (fderiv ℝ f (x, y) (0, 1) + Complex.I * fderiv ℝ f (x, y) (0, Complex.I)) := by
  have hcomp : HasFDerivAt (fun y' : ℂ => f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) y := by
    have hin : HasFDerivAt (fun y' : ℂ => (x, y')) (ContinuousLinearMap.inr ℝ ℂ ℂ) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    exact hf.hasFDerivAt.comp y hin
  simp only [dbar2, dbar, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

lemma contDiffAt_dbar1 {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) :
    ContDiffAt ℝ n (fun q : ℂ × ℂ => dbar1 f q.1 q.2) p := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) p :=
    hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
  have h_ev : (fun q : ℂ × ℂ => dbar1 f q.1 q.2) =ᶠ[𝓝 p]
      fun q => (2 : ℂ)⁻¹ * (fderiv ℝ f q ((1 : ℂ), (0 : ℂ)) +
        Complex.I * fderiv ℝ f q (Complex.I, (0 : ℂ))) := by
    have h1 : ContDiffAt ℝ 1 f p := hf.of_le (by norm_cast; omega)
    exact (h1.eventually (by decide)).mono fun q hq => dbar1_eq_fderiv (hq.differentiableAt (by simp))
  refine ContDiffAt.congr_of_eventuallyEq ?_ h_ev
  have h1 : ContDiffAt ℝ n (fun q => fderiv ℝ f q ((1 : ℂ), (0 : ℂ))) p :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℂ), (0 : ℂ))).contDiff.contDiffAt.comp p hfd
  have h2 : ContDiffAt ℝ n (fun q => fderiv ℝ f q (Complex.I, (0 : ℂ))) p :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I, (0 : ℂ))).contDiff.contDiffAt.comp p hfd
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))

lemma contDiffAt_dbar2 {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) :
    ContDiffAt ℝ n (fun q : ℂ × ℂ => dbar2 f q.1 q.2) p := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) p :=
    hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
  have h_ev : (fun q : ℂ × ℂ => dbar2 f q.1 q.2) =ᶠ[𝓝 p]
      fun q => (2 : ℂ)⁻¹ * (fderiv ℝ f q ((0 : ℂ), (1 : ℂ)) +
        Complex.I * fderiv ℝ f q ((0 : ℂ), Complex.I)) := by
    have h1 : ContDiffAt ℝ 1 f p := hf.of_le (by norm_cast; omega)
    exact (h1.eventually (by decide)).mono fun q hq => dbar2_eq_fderiv (hq.differentiableAt (by simp))
  refine ContDiffAt.congr_of_eventuallyEq ?_ h_ev
  have h1 : ContDiffAt ℝ n (fun q => fderiv ℝ f q ((0 : ℂ), (1 : ℂ))) p :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), (1 : ℂ))).contDiff.contDiffAt.comp p hfd
  have h2 : ContDiffAt ℝ n (fun q => fderiv ℝ f q ((0 : ℂ), Complex.I)) p :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), Complex.I)).contDiff.contDiffAt.comp p hfd
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))

/-- Commutativity `∂/∂ȳ (∂f/∂x̄) = ∂/∂x̄ (∂f/∂ȳ)` for `C²` functions on `ℂ × ℂ`. -/
lemma dbar1_dbar2_comm {f : ℂ × ℂ → ℂ} {x y : ℂ} (hf : ContDiffAt ℝ 2 f (x, y)) :
    dbar2 (fun p => dbar1 f p.1 p.2) x y = dbar1 (fun p => dbar2 f p.1 p.2) x y := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (x, y) :=
      hf.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)
    exact h1.differentiableAt (by simp)
  have hsymm : ∀ u v : ℂ × ℂ,
      fderiv ℝ (fderiv ℝ f) (x, y) u v = fderiv ℝ (fderiv ℝ f) (x, y) v u :=
    fun u v => hf.isSymmSndFDerivAt (by norm_num) u v
  have hdiff_ev : ∀ᶠ q in 𝓝 (x, y), DifferentiableAt ℝ f q := by
    have h1 : ContDiffAt ℝ 1 f (x, y) := hf.of_le (by norm_num)
    exact (h1.eventually (by decide)).mono fun q hq => hq.differentiableAt (by simp)
  have heval_deriv : ∀ v : ℂ × ℂ,
      HasFDerivAt (fun q : ℂ × ℂ => fderiv ℝ f q v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) (x, y))) (x, y) :=
    fun v => (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (x, y) hfd_diff.hasFDerivAt
  have hd1_ev : (fun q : ℂ × ℂ => dbar1 f q.1 q.2) =ᶠ[𝓝 (x, y)]
      fun q => (2 : ℂ)⁻¹ * (fderiv ℝ f q ((1 : ℂ), (0 : ℂ)) +
        Complex.I * fderiv ℝ f q (Complex.I, (0 : ℂ))) :=
    hdiff_ev.mono fun q hq => dbar1_eq_fderiv hq
  have hd2_ev : (fun q : ℂ × ℂ => dbar2 f q.1 q.2) =ᶠ[𝓝 (x, y)]
      fun q => (2 : ℂ)⁻¹ * (fderiv ℝ f q ((0 : ℂ), (1 : ℂ)) +
        Complex.I * fderiv ℝ f q ((0 : ℂ), Complex.I)) :=
    hdiff_ev.mono fun q hq => dbar2_eq_fderiv hq
  let mulCLM : ℂ → (ℂ →L[ℝ] ℂ) := fun c => (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ
  have hmul_clm : ∀ c u : ℂ, mulCLM c u = c * u := fun _ _ => rfl
  have hF1 : HasFDerivAt (fun q : ℂ × ℂ => dbar1 f q.1 q.2)
      ((mulCLM (2 : ℂ)⁻¹).comp
        ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℂ), (0 : ℂ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)) +
          (mulCLM Complex.I).comp
            ((ContinuousLinearMap.apply ℝ ℂ (Complex.I, (0 : ℂ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)))))
      (x, y) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hd1_ev
    have hA := heval_deriv ((1 : ℂ), (0 : ℂ))
    have hB := (mulCLM Complex.I).hasFDerivAt.comp (x, y) (heval_deriv (Complex.I, (0 : ℂ)))
    exact (mulCLM (2 : ℂ)⁻¹).hasFDerivAt.comp (x, y) (hA.add hB)
  have hF2 : HasFDerivAt (fun q : ℂ × ℂ => dbar2 f q.1 q.2)
      ((mulCLM (2 : ℂ)⁻¹).comp
        ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), (1 : ℂ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)) +
          (mulCLM Complex.I).comp
            ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), Complex.I)).comp (fderiv ℝ (fderiv ℝ f) (x, y)))))
      (x, y) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hd2_ev
    have hA := heval_deriv ((0 : ℂ), (1 : ℂ))
    have hB := (mulCLM Complex.I).hasFDerivAt.comp (x, y) (heval_deriv ((0 : ℂ), Complex.I))
    exact (mulCLM (2 : ℂ)⁻¹).hasFDerivAt.comp (x, y) (hA.add hB)
  rw [dbar2_eq_fderiv hF1.differentiableAt, hF1.fderiv,
      dbar1_eq_fderiv hF2.differentiableAt, hF2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.apply_apply, hmul_clm]
  rw [hsymm (0, 1) (1, 0), hsymm (0, 1) (Complex.I, 0),
      hsymm (0, Complex.I) (1, 0), hsymm (0, Complex.I) (Complex.I, 0)]
  ring

/-- Fubini swap for iterated interval integrals of continuous functions on `[a, b] × [c, d]`. -/
lemma intervalIntegral_swap {f : ℝ → ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [MeasureTheory.Measure.prod_restrict]
  have hIcc : IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)
      (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Parametric continuity of an interval integral of a jointly continuous function. -/
lemma continuous_intervalIntegral_param {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℂ} (a b : ℝ) (hf : Continuous (fun p : α × ℝ => f p.1 p.2)) :
    Continuous (fun x : α => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

private lemma polar_green_algebra (f : ℂ → ℂ) (r φ : ℝ) :
    let e := Complex.exp (Complex.I * (φ : ℂ))
    let z := (r : ℂ) * e
    (Complex.I * e * f z + Complex.I * (r : ℂ) * e * fderiv ℝ f z e) -
      (Complex.I * e * f z + e * fderiv ℝ f z (Complex.I * (r : ℂ) * e)) =
      Complex.I * ((2 * (r : ℂ)) * dbar f z) := by
  intro e z
  have he_val : e = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    simp only [e, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he_decomp : e = (Real.cos φ : ℝ) • (1 : ℂ) + (Real.sin φ : ℝ) • Complex.I := by
    rw [he_val]; simp [Complex.real_smul]
  have hIe_decomp : Complex.I * (r : ℂ) * e =
      (-(r * Real.sin φ) : ℝ) • (1 : ℂ) + (r * Real.cos φ : ℝ) • Complex.I := by
    rw [he_val]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_neg, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hL1 : fderiv ℝ f z e =
      (Real.cos φ : ℂ) * fderiv ℝ f z 1 + (Real.sin φ : ℂ) * fderiv ℝ f z Complex.I := by
    rw [he_decomp, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hL2 : fderiv ℝ f z (Complex.I * (r : ℂ) * e) =
      (-(r : ℂ) * (Real.sin φ : ℂ)) * fderiv ℝ f z 1 +
      ((r : ℂ) * (Real.cos φ : ℂ)) * fderiv ℝ f z Complex.I := by
    rw [hIe_decomp, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [hL1, hL2, he_val]
  unfold dbar
  set fu := fderiv ℝ f z 1
  set fv := fderiv ℝ f z Complex.I
  linear_combination (Complex.I * (r : ℂ) * fu - (r : ℂ) * fv) * hcs +
    ((Real.cos φ : ℂ) * (Real.sin φ : ℂ) * (r : ℂ) * fu +
      (Real.sin φ : ℂ) ^ 2 * (r : ℂ) * fv - (r : ℂ) * fv) * Complex.I_sq

/-- Polar Green's theorem on the unit disk `{z ∈ ℂ : ‖z‖ ≤ 1}` for a `C¹` function `f : ℂ → ℂ`. -/
theorem polar_green {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * dbar f ((r : ℂ) * Complex.exp (Complex.I * φ))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * φ) * f (Complex.exp (Complex.I * φ)) := by
  have hdiff : ∀ z : ℂ, DifferentiableAt ℝ f z := fun z => hf.differentiable (by decide) z
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
  let e : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
  let z : ℝ → ℝ → ℂ := fun r φ => (r : ℂ) * e φ
  let F : ℝ → ℝ → ℂ := fun r φ => f (z r φ)
  let A : ℝ → ℝ → ℂ := fun r φ =>
    Complex.I * e φ * F r φ + Complex.I * (r : ℂ) * e φ * fderiv ℝ f (z r φ) (e φ)
  let B : ℝ → ℝ → ℂ := fun r φ =>
    Complex.I * e φ * F r φ + e φ * fderiv ℝ f (z r φ) (Complex.I * (r : ℂ) * e φ)
  have hderiv_r : ∀ r φ : ℝ,
      HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ) * e φ) * F t φ) (A r φ) r := by
    intro r φ
    have hz_r : HasDerivAt (fun t : ℝ => z t φ) (e φ) r := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      simpa [z] using h1.mul_const (e φ)
    have hF_r : HasDerivAt (fun t : ℝ => F t φ) (fderiv ℝ f (z r φ) (e φ)) r :=
      (hdiff (z r φ)).hasFDerivAt.comp_hasDerivAt r hz_r
    have hc_r : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * e φ) (Complex.I * e φ) r := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.const_mul Complex.I).mul_const (e φ)
      exact h2.congr_deriv (by ring)
    exact hasDerivAt_mul_C hc_r hF_r
  have hderiv_φ : ∀ r φ : ℝ,
      HasDerivAt (fun ψ : ℝ => e ψ * F r ψ) (B r φ) φ := by
    intro r φ
    have he_φ : HasDerivAt e (Complex.I * e φ) φ := by
      have h1 : HasDerivAt (fun ψ : ℝ => Complex.I * (ψ : ℂ)) Complex.I φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul Complex.I
      exact h1.cexp.congr_deriv (by ring)
    have hz_φ : HasDerivAt (fun ψ : ℝ => z r ψ) (Complex.I * (r : ℂ) * e φ) φ :=
      (he_φ.const_mul (r : ℂ)).congr_deriv (by ring)
    have hF_φ : HasDerivAt (fun ψ : ℝ => F r ψ) (fderiv ℝ f (z r φ) (Complex.I * (r : ℂ) * e φ)) φ :=
      (hdiff (z r φ)).hasFDerivAt.comp_hasDerivAt φ hz_φ
    exact hasDerivAt_mul_C he_φ hF_φ
  have hAB : ∀ r φ : ℝ,
      A r φ - B r φ = Complex.I * ((2 * (r : ℂ)) * dbar f (z r φ)) :=
    fun r φ => polar_green_algebra f r φ
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont_z : Continuous (fun p : ℝ × ℝ => z p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hcont_e.comp continuous_snd)
  have hcont_F : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hcont_f.comp hcont_z
  have hcont_A : Continuous (fun p : ℝ × ℝ => A p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ f (z p.1 p.2) (e p.2)) :=
      (hcont_df.comp hcont_z).clm_apply (hcont_e.comp continuous_snd)
    exact ((continuous_const.mul (hcont_e.comp continuous_snd)).mul hcont_F).add
      ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (hcont_e.comp continuous_snd))).mul h1)
  have hcont_B : Continuous (fun p : ℝ × ℝ => B p.1 p.2) := by
    have harg : Continuous (fun p : ℝ × ℝ => Complex.I * (p.1 : ℂ) * e p.2) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (hcont_e.comp continuous_snd)
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ f (z p.1 p.2) (Complex.I * (p.1 : ℂ) * e p.2)) :=
      (hcont_df.comp hcont_z).clm_apply harg
    exact ((continuous_const.mul (hcont_e.comp continuous_snd)).mul hcont_F).add
      ((hcont_e.comp continuous_snd).mul h1)
  have hIntA : ∀ φ : ℝ, (∫ r in (0 : ℝ)..1, A r φ) = Complex.I * e φ * f (e φ) := by
    intro φ
    have hcont_r : Continuous (fun r : ℝ => A r φ) :=
      hcont_A.comp (f := fun r : ℝ => (r, φ)) (continuous_id.prodMk continuous_const)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (Complex.I * (t : ℂ) * e φ) * F t φ)
      (f' := fun t : ℝ => A t φ) (a := (0 : ℝ)) (b := 1)
      (fun r _ => hderiv_r r φ) (hcont_r.intervalIntegrable 0 1)
    rw [hEq]
    simp only [F, z, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_mul,
      one_mul, sub_zero]
  have hIntB_inner : ∀ r : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), B r φ) = 0 := by
    intro r
    have hcont_φ : Continuous (fun φ : ℝ => B r φ) :=
      hcont_B.comp (f := fun φ : ℝ => (r, φ)) (continuous_const.prodMk continuous_id)
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ψ : ℝ => e ψ * F r ψ) (f' := fun ψ : ℝ => B r ψ)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun φ _ => hderiv_φ r φ) (hcont_φ.intervalIntegrable 0 (2 * Real.pi))
    rw [hEq]
    have h2pi : e (2 * Real.pi) = 1 := by
      simp [e, mul_comm Complex.I, Complex.exp_two_pi_mul_I]
    have h0 : e 0 = 1 := by simp [e]
    simp only [F, z, h2pi, h0, sub_self]
  have hIntB : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, B r φ) = 0 := by
    have hswap : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, B r φ) =
        ∫ r in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), B r φ :=
      intervalIntegral_swap (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by norm_num : (0 : ℝ) ≤ 1)
        (f := fun φ r => B r φ) (hcont_B.comp (f := fun p : ℝ × ℝ => (p.2, p.1))
          (continuous_snd.prodMk continuous_fst))
    rw [hswap]
    simp only [hIntB_inner, intervalIntegral.integral_zero]
  have hmain : Complex.I * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
      (2 * (r : ℂ)) * dbar f (z r φ)) =
      Complex.I * (∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * f (e φ)) := by
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, (A r φ - B r φ)) =
        Complex.I * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
          (2 * (r : ℂ)) * dbar f (z r φ)) := by
      simp_rw [hAB, intervalIntegral.integral_const_mul]
    rw [← h1]
    have hsub_r : ∀ φ : ℝ, (∫ r in (0 : ℝ)..1, (A r φ - B r φ)) =
        (∫ r in (0 : ℝ)..1, A r φ) - (∫ r in (0 : ℝ)..1, B r φ) := fun φ =>
      intervalIntegral.integral_sub
        ((hcont_A.comp (f := fun r : ℝ => (r, φ)) (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
        ((hcont_B.comp (f := fun r : ℝ => (r, φ)) (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    simp_rw [hsub_r]
    have hcont_intA : Continuous (fun φ : ℝ => ∫ r in (0 : ℝ)..1, A r φ) :=
      continuous_intervalIntegral_param 0 1 (f := fun φ r => A r φ)
        (hcont_A.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst))
    have hcont_intB : Continuous (fun φ : ℝ => ∫ r in (0 : ℝ)..1, B r φ) :=
      continuous_intervalIntegral_param 0 1 (f := fun φ r => B r φ)
        (hcont_B.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (continuous_snd.prodMk continuous_fst))
    rw [intervalIntegral.integral_sub (hcont_intA.intervalIntegrable _ _)
      (hcont_intB.intervalIntegrable _ _), hIntB, sub_zero]
    simp_rw [hIntA, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  exact mul_left_cancel₀ Complex.I_ne_zero hmain

/-- Change of variables `φ ↦ 2π - φ` on the unit circle. -/
lemma circle_inv_eq {h : ℂ → ℂ} :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (φ : ℂ)) * h (Complex.exp (Complex.I * (φ : ℂ)))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (φ : ℂ)) * h (Complex.exp (-Complex.I * (φ : ℂ))) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ)) * h (Complex.exp (Complex.I * (φ : ℂ))))
    (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsimp : (2 * Real.pi - 2 * Real.pi : ℝ) = 0 ∧ (2 * Real.pi - 0 : ℝ) = 2 * Real.pi := by
    constructor <;> ring
  rw [hsimp.1, hsimp.2] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi - φ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    have : Complex.I * ((2 * Real.pi - φ : ℝ) : ℂ) =
        (-Complex.I * (φ : ℂ)) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- First iterated integral `I(θx)`. -/
def Ival (θx : ℂ × ℂ → ℂ) : ℂ :=
  ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (ψ : ℂ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * θx ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)),
          Complex.exp (Complex.I * (ψ : ℂ)))

/-- Second iterated integral `J(θy)`. -/
def Jval (θy : ℂ × ℂ → ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (Complex.I * (φ : ℂ)) *
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
        (2 * (s : ℂ)) * θy (Complex.exp (Complex.I * (φ : ℂ)),
          (s : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))

/-- Helper: Fubini swap on `([0, 2π] × [0, 1]) × ([0, 2π] × [0, 1])` for continuous `G`. -/
lemma swap_polar_quad {G : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hG : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => G p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, G φ r ψ s) =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, G φ r ψ s) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hinner_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ s in (0 : ℝ)..1, G p.1.1 p.1.2 p.2 s) :=
    continuous_intervalIntegral_param 0 1 (f := fun (p : (ℝ × ℝ) × ℝ) (s : ℝ) => G p.1.1 p.1.2 p.2 s)
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hswap1 : ∀ φ : ℝ,
      (∫ r in (0 : ℝ)..1, ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, G φ r ψ s) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, G φ r ψ s := by
    intro φ
    exact intervalIntegral_swap h1 hpi
      (hinner_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  have hswap2 : ∀ φ ψ : ℝ,
      (∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, G φ r ψ s) =
        ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, G φ r ψ s := by
    intro φ ψ
    exact intervalIntegral_swap h1 h1
      (hG.comp ((continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)))
  simp_rw [hswap1, hswap2]
  have hc3 : Continuous (fun q : (ℝ × ℝ) × ℝ => ∫ r in (0 : ℝ)..1, G q.1.1 r q.1.2 q.2) :=
    continuous_intervalIntegral_param 0 1 (f := fun (q : (ℝ × ℝ) × ℝ) (r : ℝ) => G q.1.1 r q.1.2 q.2)
      (hG.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst))))
  have hcont_φψ : Continuous (fun p : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, G p.1 r p.2 s) :=
    continuous_intervalIntegral_param 0 1 hc3
  rw [intervalIntegral_swap hpi hpi hcont_φψ]
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  have hc4 : Continuous (fun p : ℝ × ℝ => ∫ r in (0 : ℝ)..1, G p.1 r ψ p.2) :=
    continuous_intervalIntegral_param 0 1 (f := fun (p : ℝ × ℝ) (r : ℝ) => G p.1 r ψ p.2)
      (hG.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst))))
  exact intervalIntegral_swap hpi h1 hc4

/-- `Ival θx = Jval θy` whenever `dbar2 θx = dbar1 θy` on `ℂ × ℂ`. -/
lemma Ival_eq_Jval {θx θy : ℂ × ℂ → ℂ}
    (hθx : ContDiff ℝ 1 θx) (hθy : ContDiff ℝ 1 θy)
    (hsym : ∀ x y : ℂ, dbar2 θx x y = dbar1 θy x y) :
    Ival θx = Jval θy := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  let e : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hI_swap : Ival θx =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          e ψ * θx ((r : ℂ) * e φ, e ψ) := by
    unfold Ival
    have hstep1 : ∀ ψ : ℝ,
        e ψ * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
            (2 * (r : ℂ)) * θx ((r : ℂ) * e φ, e ψ)) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
            (2 * (r : ℂ)) * (e ψ * θx ((r : ℂ) * e φ, e ψ)) := by
      intro ψ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    change (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        e ψ * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
          (2 * (r : ℂ)) * θx ((r : ℂ) * e φ, e ψ))) = _
    simp_rw [hstep1]
    have hcont3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (2 * (p.1.2 : ℂ)) * (e p.2 * θx ((p.1.2 : ℂ) * e p.1.1, e p.2))) := by
      have harg : Continuous (fun p : (ℝ × ℝ) × ℝ => ((p.1.2 : ℂ) * e p.1.1, e p.2)) :=
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
          (hcont_e.comp (continuous_fst.comp continuous_fst))).prodMk
          (hcont_e.comp continuous_snd)
      exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))).mul
        ((hcont_e.comp continuous_snd).mul (hθx.continuous.comp harg))
    have hc_ψφ : Continuous (fun p : ℝ × ℝ =>
        ∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * (e p.1 * θx ((r : ℂ) * e p.2, e p.1))) :=
      continuous_intervalIntegral_param 0 1
        (f := fun (p : ℝ × ℝ) (r : ℝ) => (2 * (r : ℂ)) * (e p.1 * θx ((r : ℂ) * e p.2, e p.1)))
        (hcont3.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)))
    rw [intervalIntegral_swap hpi hpi hc_ψφ]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hc_ψr : Continuous (fun p : ℝ × ℝ =>
        (2 * (p.2 : ℂ)) * (e p.1 * θx ((p.2 : ℂ) * e φ, e p.1))) :=
      hcont3.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    rw [intervalIntegral_swap hpi h1 hc_ψr]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hI_green : Ival θx =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
          (2 * (r : ℂ)) * ((2 * (s : ℂ)) * dbar2 θx ((r : ℂ) * e φ) ((s : ℂ) * e ψ)) := by
    rw [hI_swap]
    refine intervalIntegral.integral_congr fun φ _ => intervalIntegral.integral_congr fun r _ => ?_
    have hpg := polar_green (f := fun y => θx ((r : ℂ) * e φ, y))
      (hθx.comp (contDiff_const.prodMk contDiff_id))
    rw [← hpg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    rfl
  have hJ_swap : Jval θy =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
        (2 * (s : ℂ)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          e φ * θy (e φ, (s : ℂ) * e ψ) := by
    unfold Jval
    have hstep1 : ∀ φ : ℝ,
        e φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
            (2 * (s : ℂ)) * θy (e φ, (s : ℂ) * e ψ)) =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
            (2 * (s : ℂ)) * (e φ * θy (e φ, (s : ℂ) * e ψ)) := by
      intro φ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ψ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by ring
    change (∫ φ in (0 : ℝ)..(2 * Real.pi),
        e φ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
          (2 * (s : ℂ)) * θy (e φ, (s : ℂ) * e ψ))) = _
    simp_rw [hstep1]
    have hcont3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (2 * (p.1.2 : ℂ)) * (e p.2 * θy (e p.2, (p.1.2 : ℂ) * e p.1.1))) := by
      have harg : Continuous (fun p : (ℝ × ℝ) × ℝ => (e p.2, (p.1.2 : ℂ) * e p.1.1)) :=
        (hcont_e.comp continuous_snd).prodMk
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
            (hcont_e.comp (continuous_fst.comp continuous_fst)))
      exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))).mul
        ((hcont_e.comp continuous_snd).mul (hθy.continuous.comp harg))
    have hc_φψ : Continuous (fun p : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..1, (2 * (s : ℂ)) * (e p.1 * θy (e p.1, (s : ℂ) * e p.2))) :=
      continuous_intervalIntegral_param 0 1
        (f := fun (p : ℝ × ℝ) (s : ℝ) => (2 * (s : ℂ)) * (e p.1 * θy (e p.1, (s : ℂ) * e p.2)))
        (hcont3.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)))
    rw [intervalIntegral_swap hpi hpi hc_φψ]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    have hc_φs : Continuous (fun p : ℝ × ℝ =>
        (2 * (p.2 : ℂ)) * (e p.1 * θy (e p.1, (p.2 : ℂ) * e ψ))) :=
      hcont3.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    rw [intervalIntegral_swap hpi h1 hc_φs]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hJ_green : Jval θy =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
          (2 * (r : ℂ)) * ((2 * (s : ℂ)) * dbar1 θy ((r : ℂ) * e φ) ((s : ℂ) * e ψ)) := by
    rw [hJ_swap]
    refine intervalIntegral.integral_congr fun ψ _ => intervalIntegral.integral_congr fun s _ => ?_
    have hpg := polar_green (f := fun x => θy (x, (s : ℂ) * e ψ))
      (hθy.comp (contDiff_id.prodMk contDiff_const))
    rw [← hpg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    change (2 * (s : ℂ)) * ((2 * (r : ℂ)) * dbar1 θy ((r : ℂ) * e φ) ((s : ℂ) * e ψ)) = _
    ring
  rw [hI_green, hJ_green]
  have hcont_dbar2 : Continuous (fun q : ℂ × ℂ => dbar2 θx q.1 q.2) := by
    rw [continuous_iff_continuousAt]
    intro q
    exact (contDiffAt_dbar2 (n := 0) (hθx.contDiffAt)).continuousAt
  have hG_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (2 * (p.1.2 : ℂ)) * ((2 * (p.2.2 : ℂ)) *
        dbar2 θx ((p.1.2 : ℂ) * e p.1.1) ((p.2.2 : ℂ) * e p.2.1))) := by
    have harg : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((p.1.2 : ℂ) * e p.1.1, (p.2.2 : ℂ) * e p.2.1)) :=
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
        (hcont_e.comp (continuous_fst.comp continuous_fst))).prodMk
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul
          (hcont_e.comp (continuous_fst.comp continuous_snd)))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))).mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))).mul
        (hcont_dbar2.comp harg))
  rw [swap_polar_quad hG_cont]
  simp_rw [hsym]

/-- Helper for combining `Ival θa + Ival θb` along the `y`-circle `|y| = 1`. -/
lemma Ival_add_eq {θa θb γa : ℂ × ℂ → ℂ}
    (hθa : Continuous θa) (hθb : Continuous θb)
    (hrel : ∀ x y : ℂ, y ≠ 0 → θa (x, y) + y⁻¹ ^ 2 * θb (x, y⁻¹) = -y⁻¹ * dbar1 γa x y) :
    Ival θa + Ival θb =
      -∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
          (2 * (r : ℂ)) * dbar1 γa ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            (Complex.exp (Complex.I * (ψ : ℂ))) := by
  let e : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  let Fa : ℂ → ℂ := fun y =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * θa ((r : ℂ) * e φ, y)
  let Fb : ℂ → ℂ := fun y =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * θb ((r : ℂ) * e φ, y)
  have hcont_Fa : Continuous Fa := by
    have hc1 : Continuous (fun p : (ℂ × ℝ) × ℝ =>
        (2 * (p.2 : ℂ)) * θa ((p.2 : ℂ) * e p.1.2, p.1.1)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (hθa.comp (((Complex.continuous_ofReal.comp continuous_snd).mul
          (hcont_e.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_fst.comp continuous_fst)))
    have hc2 : Continuous (fun q : ℂ × ℝ => ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * θa ((r : ℂ) * e q.2, q.1)) :=
      continuous_intervalIntegral_param 0 1 hc1
    exact continuous_intervalIntegral_param 0 (2 * Real.pi) hc2
  have hcont_Fb : Continuous Fb := by
    have hc1 : Continuous (fun p : (ℂ × ℝ) × ℝ =>
        (2 * (p.2 : ℂ)) * θb ((p.2 : ℂ) * e p.1.2, p.1.1)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (hθb.comp (((Complex.continuous_ofReal.comp continuous_snd).mul
          (hcont_e.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_fst.comp continuous_fst)))
    have hc2 : Continuous (fun q : ℂ × ℝ => ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * θb ((r : ℂ) * e q.2, q.1)) :=
      continuous_intervalIntegral_param 0 1 hc1
    exact continuous_intervalIntegral_param 0 (2 * Real.pi) hc2
  change (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * Fa (e ψ)) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * Fb (e ψ)) = _
  rw [circle_inv_eq (h := Fb)]
  have hcont_neg : Continuous (fun ψ : ℝ => Complex.exp (-Complex.I * (ψ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hadd_outer :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * Fa (e ψ)) +
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (ψ : ℂ)) * Fb (Complex.exp (-Complex.I * (ψ : ℂ)))) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (e ψ * Fa (e ψ) +
            Complex.exp (-Complex.I * (ψ : ℂ)) * Fb (Complex.exp (-Complex.I * (ψ : ℂ)))) :=
    (intervalIntegral.integral_add
      ((hcont_e.mul (hcont_Fa.comp hcont_e)).intervalIntegrable _ _)
      ((hcont_neg.mul (hcont_Fb.comp hcont_neg)).intervalIntegrable _ _)).symm
  rw [hadd_outer, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  have hy_ne : e ψ ≠ 0 := Complex.exp_ne_zero _
  have hy_inv : (e ψ)⁻¹ = Complex.exp (-Complex.I * (ψ : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hinner : e ψ * Fa (e ψ) + Complex.exp (-Complex.I * (ψ : ℂ)) * Fb (Complex.exp (-Complex.I * (ψ : ℂ))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * (-dbar1 γa ((r : ℂ) * e φ) (e ψ)) := by
    have h1 : e ψ * Fa (e ψ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * (e ψ * θa ((r : ℂ) * e φ, e ψ)) := by
      simp only [Fa, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ =>
        intervalIntegral.integral_congr fun r _ => by ring
    have h2 : Complex.exp (-Complex.I * (ψ : ℂ)) * Fb (Complex.exp (-Complex.I * (ψ : ℂ))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
          (2 * (r : ℂ)) * (Complex.exp (-Complex.I * (ψ : ℂ)) *
            θb ((r : ℂ) * e φ, Complex.exp (-Complex.I * (ψ : ℂ)))) := by
      simp only [Fb, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ =>
        intervalIntegral.integral_congr fun r _ => by ring
    rw [h1, h2]
    have hca : Continuous (fun φ : ℝ => ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * (e ψ * θa ((r : ℂ) * e φ, e ψ))) :=
      continuous_intervalIntegral_param 0 1
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (continuous_const.mul (hθa.comp
            (((Complex.continuous_ofReal.comp continuous_snd).mul
              (hcont_e.comp continuous_fst)).prodMk continuous_const))))
    have hcb : Continuous (fun φ : ℝ => ∫ r in (0 : ℝ)..1,
        (2 * (r : ℂ)) * (Complex.exp (-Complex.I * (ψ : ℂ)) *
          θb ((r : ℂ) * e φ, Complex.exp (-Complex.I * (ψ : ℂ))))) :=
      continuous_intervalIntegral_param 0 1
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (continuous_const.mul (hθb.comp
            (((Complex.continuous_ofReal.comp continuous_snd).mul
              (hcont_e.comp continuous_fst)).prodMk continuous_const))))
    rw [← intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hca_r : Continuous (fun r : ℝ =>
        (2 * (r : ℂ)) * (e ψ * θa ((r : ℂ) * e φ, e ψ))) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        (continuous_const.mul (hθa.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const)))
    have hcb_r : Continuous (fun r : ℝ =>
        (2 * (r : ℂ)) * (Complex.exp (-Complex.I * (ψ : ℂ)) *
          θb ((r : ℂ) * e φ, Complex.exp (-Complex.I * (ψ : ℂ))))) :=
      (continuous_const.mul Complex.continuous_ofReal).mul
        (continuous_const.mul (hθb.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const)))
    rw [← intervalIntegral.integral_add (hca_r.intervalIntegrable _ _) (hcb_r.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hr := hrel ((r : ℂ) * e φ) (e ψ) hy_ne
    rw [← hy_inv]
    have hmul : e ψ * (θa ((r : ℂ) * e φ, e ψ) + (e ψ)⁻¹ ^ 2 * θb ((r : ℂ) * e φ, (e ψ)⁻¹)) =
        e ψ * (-(e ψ)⁻¹ * dbar1 γa ((r : ℂ) * e φ) (e ψ)) := congrArg (e ψ * ·) hr
    have hpt : e ψ * θa ((r : ℂ) * e φ, e ψ) + (e ψ)⁻¹ * θb ((r : ℂ) * e φ, (e ψ)⁻¹) =
        -dbar1 γa ((r : ℂ) * e φ) (e ψ) := by
      have h1' : e ψ * (e ψ)⁻¹ ^ 2 = (e ψ)⁻¹ := by field_simp [hy_ne]
      have h2' : e ψ * (-(e ψ)⁻¹ * dbar1 γa ((r : ℂ) * e φ) (e ψ)) =
          -dbar1 γa ((r : ℂ) * e φ) (e ψ) := by field_simp [hy_ne]
      rw [mul_add, ← mul_assoc, h1', h2'] at hmul
      exact hmul
    linear_combination (2 * (r : ℂ)) * hpt
  rw [hinner]
  have hneg : ∀ φ : ℝ,
      (∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * (-dbar1 γa ((r : ℂ) * e φ) (e ψ))) =
        -(∫ r in (0 : ℝ)..1, (2 * (r : ℂ)) * dbar1 γa ((r : ℂ) * e φ) (e ψ)) := by
    intro φ
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  simp_rw [hneg, intervalIntegral.integral_neg]
  rfl

lemma Jval_eq_Ival_swap (θ : ℂ × ℂ → ℂ) : Jval θ = Ival (θ ∘ Prod.swap) := by
  unfold Jval Ival
  rfl

/-- Helper for combining `Jval θa + Jval θb` along the `x`-circle `|x| = 1`. -/
lemma Jval_add_eq {θa θb γa : ℂ × ℂ → ℂ}
    (hθa : Continuous θa) (hθb : Continuous θb)
    (hrel : ∀ x y : ℂ, x ≠ 0 → θa (x, y) + x⁻¹ ^ 2 * θb (x⁻¹, y) = -x⁻¹ * dbar2 γa x y) :
    Jval θa + Jval θb =
      -∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1,
          (2 * (s : ℂ)) * dbar2 γa (Complex.exp (Complex.I * (φ : ℂ)))
            ((s : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))) := by
  rw [Jval_eq_Ival_swap θa, Jval_eq_Ival_swap θb]
  have hrel' : ∀ y x : ℂ, x ≠ 0 →
      (θa ∘ Prod.swap) (y, x) + x⁻¹ ^ 2 * (θb ∘ Prod.swap) (y, x⁻¹) =
        -x⁻¹ * dbar1 (γa ∘ Prod.swap) y x := by
    intro y x hx
    rw [dbar1_comp_swap]
    exact hrel x y hx
  have h := Ival_add_eq (hθa.comp continuous_swap) (hθb.comp continuous_swap) hrel'
  simpa only [dbar1_comp_swap] using h

/-- Master analytic contradiction theorem: no 4-chart `C¹` tuple `(θx, θy, γx, γy)` can satisfy
the first-order extension identities of `T(ℙ¹ × ℙ¹) ⊂ ℙ³`. -/
theorem main_obstruction_contradiction
    (θx θy γx γy : Fin 4 → ℂ × ℂ → ℂ)
    (hθx : ∀ α, ContDiff ℝ 1 (θx α))
    (hθy : ∀ α, ContDiff ℝ 1 (θy α))
    (hγx : ∀ α, ContDiff ℝ 1 (γx α))
    (hγy : ∀ α, ContDiff ℝ 1 (γy α))
    (hsym : ∀ α x y, dbar2 (θx α) x y = dbar1 (θy α) x y)
    (hθ02 : ∀ x y, y ≠ 0 → θx 0 (x, y) + y⁻¹ ^ 2 * θx 2 (x, y⁻¹) = -y⁻¹ * dbar1 (γx 0) x y)
    (hθ13 : ∀ x y, y ≠ 0 → θx 1 (x, y) + y⁻¹ ^ 2 * θx 3 (x, y⁻¹) = -y⁻¹ * dbar1 (γx 1) x y)
    (hθ01 : ∀ x y, x ≠ 0 → θy 0 (x, y) + x⁻¹ ^ 2 * θy 1 (x⁻¹, y) = -x⁻¹ * dbar2 (γy 0) x y)
    (hθ23 : ∀ x y, x ≠ 0 → θy 2 (x, y) + x⁻¹ ^ 2 * θy 3 (x⁻¹, y) = -x⁻¹ * dbar2 (γy 2) x y)
    (hγx01 : ∀ x y, x ≠ 0 → γx 0 (x, y) + x⁻¹ ^ 2 * γx 1 (x⁻¹, y) = -2 * x⁻¹)
    (hγy02 : ∀ x y, y ≠ 0 → γy 0 (x, y) + y⁻¹ ^ 2 * γy 2 (x, y⁻¹) = 0) :
    False := by
  let e : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont_neg : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (φ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hIJ : ∀ α : Fin 4, Ival (θx α) = Jval (θy α) :=
    fun α => Ival_eq_Jval (hθx α) (hθy α) (hsym α)
  have hI02 := Ival_add_eq (hθx 0).continuous (hθx 2).continuous hθ02
  have hI13 := Ival_add_eq (hθx 1).continuous (hθx 3).continuous hθ13
  have hI02_pg : Ival (θx 0) + Ival (θx 2) =
      -∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 0 (e φ, e ψ) := by
    rw [hI02]
    congr 1
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    exact polar_green (f := fun x => γx 0 (x, e ψ))
      ((hγx 0).comp (contDiff_id.prodMk contDiff_const))
  have hI13_pg : Ival (θx 1) + Ival (θx 3) =
      -∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 1 (e φ, e ψ) := by
    rw [hI13]
    congr 1
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    exact polar_green (f := fun x => γx 1 (x, e ψ))
      ((hγx 1).comp (contDiff_id.prodMk contDiff_const))
  have hIsum : (Ival (θx 0) + Ival (θx 2)) + (Ival (θx 1) + Ival (θx 3)) =
      8 * (Real.pi : ℂ) ^ 2 := by
    rw [hI02_pg, hI13_pg, ← neg_add]
    have hc0 : Continuous (fun ψ : ℝ =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 0 (e φ, e ψ)) :=
      continuous_intervalIntegral_param 0 (2 * Real.pi)
        ((hcont_e.comp continuous_snd).mul
          ((hγx 0).continuous.comp
            ((hcont_e.comp continuous_snd).prodMk (hcont_e.comp continuous_fst))))
    have hc1 : Continuous (fun ψ : ℝ =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 1 (e φ, e ψ)) :=
      continuous_intervalIntegral_param 0 (2 * Real.pi)
        ((hcont_e.comp continuous_snd).mul
          ((hγx 1).continuous.comp
            ((hcont_e.comp continuous_snd).prodMk (hcont_e.comp continuous_fst))))
    rw [← intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)]
    have hinner : ∀ ψ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 0 (e φ, e ψ)) +
          (∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 1 (e φ, e ψ)) =
          -(4 * (Real.pi : ℂ)) := by
      intro ψ
      rw [circle_inv_eq (h := fun x => γx 1 (x, e ψ))]
      have hca : Continuous (fun φ : ℝ => e φ * γx 0 (e φ, e ψ)) :=
        hcont_e.mul ((hγx 0).continuous.comp (hcont_e.prodMk continuous_const))
      have hcb : Continuous (fun φ : ℝ =>
          Complex.exp (-Complex.I * (φ : ℂ)) * γx 1 (Complex.exp (-Complex.I * (φ : ℂ)), e ψ)) :=
        hcont_neg.mul ((hγx 1).continuous.comp (hcont_neg.prodMk continuous_const))
      have hadd_in :
          (∫ φ in (0 : ℝ)..(2 * Real.pi), e φ * γx 0 (e φ, e ψ)) +
            (∫ φ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (φ : ℂ)) * γx 1 (Complex.exp (-Complex.I * (φ : ℂ)), e ψ)) =
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              (e φ * γx 0 (e φ, e ψ) +
                Complex.exp (-Complex.I * (φ : ℂ)) * γx 1 (Complex.exp (-Complex.I * (φ : ℂ)), e ψ)) :=
        (intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)).symm
      rw [hadd_in]
      have hpt : ∀ φ : ℝ,
          e φ * γx 0 (e φ, e ψ) +
            Complex.exp (-Complex.I * (φ : ℂ)) * γx 1 (Complex.exp (-Complex.I * (φ : ℂ)), e ψ) =
            (-2 : ℂ) := by
        intro φ
        have hx_ne : e φ ≠ 0 := Complex.exp_ne_zero _
        have hx_inv : (e φ)⁻¹ = Complex.exp (-Complex.I * (φ : ℂ)) := by
          rw [← Complex.exp_neg]; congr 1; ring
        have hr := hγx01 (e φ) (e ψ) hx_ne
        have hmul := congrArg (e φ * ·) hr
        rw [← hx_inv]
        have h1' : e φ * (e φ)⁻¹ ^ 2 = (e φ)⁻¹ := by field_simp [hx_ne]
        have h2' : e φ * (-2 * (e φ)⁻¹) = -2 := by field_simp [hx_ne]
        rw [mul_add, ← mul_assoc, h1', h2'] at hmul
        exact hmul
      simp_rw [hpt]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  have hJ01 := Jval_add_eq (hθy 0).continuous (hθy 1).continuous hθ01
  have hJ23 := Jval_add_eq (hθy 2).continuous (hθy 3).continuous hθ23
  have hJ01_pg : Jval (θy 0) + Jval (θy 1) =
      -∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 0 (e φ, e ψ) := by
    rw [hJ01]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    exact polar_green (f := fun y => γy 0 (e φ, y))
      ((hγy 0).comp (contDiff_const.prodMk contDiff_id))
  have hJ23_pg : Jval (θy 2) + Jval (θy 3) =
      -∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 2 (e φ, e ψ) := by
    rw [hJ23]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    exact polar_green (f := fun y => γy 2 (e φ, y))
      ((hγy 2).comp (contDiff_const.prodMk contDiff_id))
  have hJsum : (Jval (θy 0) + Jval (θy 1)) + (Jval (θy 2) + Jval (θy 3)) = 0 := by
    rw [hJ01_pg, hJ23_pg, ← neg_add]
    have hc0 : Continuous (fun φ : ℝ =>
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 0 (e φ, e ψ)) :=
      continuous_intervalIntegral_param 0 (2 * Real.pi)
        ((hcont_e.comp continuous_snd).mul
          ((hγy 0).continuous.comp
            ((hcont_e.comp continuous_fst).prodMk (hcont_e.comp continuous_snd))))
    have hc2 : Continuous (fun φ : ℝ =>
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 2 (e φ, e ψ)) :=
      continuous_intervalIntegral_param 0 (2 * Real.pi)
        ((hcont_e.comp continuous_snd).mul
          ((hγy 2).continuous.comp
            ((hcont_e.comp continuous_fst).prodMk (hcont_e.comp continuous_snd))))
    rw [← intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hinner : ∀ φ : ℝ,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 0 (e φ, e ψ)) +
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 2 (e φ, e ψ)) = 0 := by
      intro φ
      rw [circle_inv_eq (h := fun y => γy 2 (e φ, y))]
      have hca : Continuous (fun ψ : ℝ => e ψ * γy 0 (e φ, e ψ)) :=
        hcont_e.mul ((hγy 0).continuous.comp (continuous_const.prodMk hcont_e))
      have hcb : Continuous (fun ψ : ℝ =>
          Complex.exp (-Complex.I * (ψ : ℂ)) * γy 2 (e φ, Complex.exp (-Complex.I * (ψ : ℂ)))) :=
        hcont_neg.mul ((hγy 2).continuous.comp (continuous_const.prodMk hcont_neg))
      have hadd_in :
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), e ψ * γy 0 (e φ, e ψ)) +
            (∫ ψ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (ψ : ℂ)) * γy 2 (e φ, Complex.exp (-Complex.I * (ψ : ℂ)))) =
            ∫ ψ in (0 : ℝ)..(2 * Real.pi),
              (e ψ * γy 0 (e φ, e ψ) +
                Complex.exp (-Complex.I * (ψ : ℂ)) * γy 2 (e φ, Complex.exp (-Complex.I * (ψ : ℂ)))) :=
        (intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)).symm
      rw [hadd_in]
      have hpt : ∀ ψ : ℝ,
          e ψ * γy 0 (e φ, e ψ) +
            Complex.exp (-Complex.I * (ψ : ℂ)) * γy 2 (e φ, Complex.exp (-Complex.I * (ψ : ℂ))) =
            0 := by
        intro ψ
        have hy_ne : e ψ ≠ 0 := Complex.exp_ne_zero _
        have hy_inv : (e ψ)⁻¹ = Complex.exp (-Complex.I * (ψ : ℂ)) := by
          rw [← Complex.exp_neg]; congr 1; ring
        have hr := hγy02 (e φ) (e ψ) hy_ne
        have hmul := congrArg (e ψ * ·) hr
        rw [← hy_inv]
        have h1' : e ψ * (e ψ)⁻¹ ^ 2 = (e ψ)⁻¹ := by field_simp [hy_ne]
        rw [mul_add, ← mul_assoc, h1', mul_zero] at hmul
        exact hmul
      simp_rw [hpt, intervalIntegral.integral_zero]
    simp_rw [hinner, intervalIntegral.integral_zero, neg_zero]
  have heq : (8 : ℂ) * (Real.pi : ℂ) ^ 2 = 0 := by
    calc (8 : ℂ) * (Real.pi : ℂ) ^ 2
        = (Ival (θx 0) + Ival (θx 2)) + (Ival (θx 1) + Ival (θx 3)) := hIsum.symm
      _ = (Jval (θy 0) + Jval (θy 2)) + (Jval (θy 1) + Jval (θy 3)) := by
            rw [hIJ 0, hIJ 1, hIJ 2, hIJ 3]
      _ = (Jval (θy 0) + Jval (θy 1)) + (Jval (θy 2) + Jval (θy 3)) := by ring
      _ = 0 := hJsum
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h8_ne : (8 : ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero h8_ne (pow_ne_zero 2 hpi_ne) heq

end MO249050.PolarGreen

end PolarGreenModule


section ProjectiveQuadricModule

/-!
# Complex Projective 3-Space `CP3` and the Smooth Quadric Surface `Quadric ≅ ℙ¹ × ℙ¹`

We realize `ℂP³` as the subspace of rank-1 Hermitian projection tables inside
`Fin 4 → Fin 4 → ℂ`. This gives `TopologicalSpace`, `T2Space`, and
`SecondCountableTopology` automatically via `Subtype`, and admits 4 explicit affine
charts related by the Klein 4-group `V₄` acting on `Fin 4`, in all of which the
smooth quadric `z₀ z₃ = z₁ z₂` is given by `{w = 0}`.
-/


open Complex Set Filter Topology
open scoped ContDiff Manifold

namespace MO249050.ProjectiveQuadric

open OMA.S_mo_249050

/-- Klein 4-group action on `Fin 4` indexing our 4 affine charts:
`0 ↦ id`, `1 ↦ (0 2)(1 3)`, `2 ↦ (0 1)(2 3)`, `3 ↦ (0 3)(1 2)`. -/
def v4 (α : Fin 4) : Equiv.Perm (Fin 4) :=
  match α with
  | 0 => Equiv.refl _
  | 1 => ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  | 2 => ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  | 3 => ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

/-- XOR on `Fin 4` corresponding to composition in the Klein 4-group. -/
def v4Mul (α β : Fin 4) : Fin 4 :=
  match α.val, β.val with
  | 0, _ => β
  | _, 0 => α
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | _, _ => 0

lemma v4_invol (α : Fin 4) (k : Fin 4) : v4 α (v4 α k) = k := by
  fin_cases α <;> fin_cases k <;> rfl

lemma v4_comp (α β : Fin 4) (k : Fin 4) : v4 α (v4 β k) = v4 (v4Mul α β) k := by
  fin_cases α <;> fin_cases β <;> fin_cases k <;> rfl

/-- Squared Euclidean norm `∑ k, ‖z k‖²` viewed in `ℂ`. -/
def sqNormC (z : Fin 4 → ℂ) : ℂ :=
  ∑ k : Fin 4, ((‖z k‖ ^ 2 : ℝ) : ℂ)

lemma sqNormC_eq_real (z : Fin 4 → ℂ) :
    sqNormC z = ((∑ k : Fin 4, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
  simp [sqNormC]

lemma sqNormC_ne_zero {z : Fin 4 → ℂ} (hz : z ≠ 0) : sqNormC z ≠ 0 := by
  rw [sqNormC_eq_real, Complex.ofReal_ne_zero]
  have hne : ∃ k : Fin 4, z k ≠ 0 := Function.ne_iff.mp hz
  rcases hne with ⟨k₀, hk₀⟩
  have hpos : 0 < ∑ k : Fin 4, ‖z k‖ ^ 2 := by
    refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k₀, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hk₀)
  exact ne_of_gt hpos

/-- The rank-1 Hermitian projection table `(z_i z̄_j) / ∑ ‖z_k‖²`. -/
def rankOneProj (z : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => (z i * starRingEnd ℂ (z j)) / sqNormC z

lemma rankOneProj_smul {c : ℂ} (hc : c ≠ 0) (z : Fin 4 → ℂ) :
    rankOneProj (c • z) = rankOneProj z := by
  funext i j
  simp only [rankOneProj, Pi.smul_apply, smul_eq_mul, map_mul, sqNormC]
  have hc2 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnum : (c * z i) * (starRingEnd ℂ c * starRingEnd ℂ (z j)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (z i * starRingEnd ℂ (z j)) := by
    calc (c * z i) * (starRingEnd ℂ c * starRingEnd ℂ (z j))
        = (c * starRingEnd ℂ c) * (z i * starRingEnd ℂ (z j)) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (z i * starRingEnd ℂ (z j)) := by rw [hc2]
  have hden : (∑ k : Fin 4, ((‖c * z k‖ ^ 2 : ℝ) : ℂ)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (∑ k : Fin 4, ((‖z k‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_pow]
  have hc_sq : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hc_sq]

lemma rankOneProj_diag_ne_zero {z : Fin 4 → ℂ} (hz : z ≠ 0) (a : Fin 4) :
    rankOneProj z a a ≠ 0 ↔ z a ≠ 0 := by
  simp only [rankOneProj, div_ne_zero_iff]
  constructor
  · intro h hza
    exact h.1 (by simp [hza])
  · intro hza
    exact ⟨mul_ne_zero hza ((map_ne_zero (starRingEnd ℂ)).mpr hza), sqNormC_ne_zero hz⟩

lemma rankOneProj_div_diag {z : Fin 4 → ℂ} (hz : z ≠ 0) {a : Fin 4} (hza : z a ≠ 0) (i : Fin 4) :
    rankOneProj z i a / rankOneProj z a a = z i / z a := by
  simp only [rankOneProj]
  have hd : sqNormC z ≠ 0 := sqNormC_ne_zero hz
  have hstar : starRingEnd ℂ (z a) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hza
  field_simp [hd, hza, hstar]

/-- Complex projective 3-space realized as rank-1 Hermitian projection tables. -/
abbrev CP3 : Type :=
  { P : Fin 4 → Fin 4 → ℂ // ∃ z : Fin 4 → ℂ, z ≠ 0 ∧ P = rankOneProj z }

/-- Constructor for points of `CP3`. -/
def mkCP3 (z : Fin 4 → ℂ) (hz : z ≠ 0) : CP3 :=
  ⟨rankOneProj z, ⟨z, hz, rfl⟩⟩

lemma mkCP3_smul {c : ℂ} (hc : c ≠ 0) (z : Fin 4 → ℂ) (hz : z ≠ 0) :
    mkCP3 (c • z) (smul_ne_zero hc hz) = mkCP3 z hz :=
  Subtype.ext (rankOneProj_smul hc z)

lemma exists_diag_ne_zero (P : CP3) : ∃ a : Fin 4, P.val a a ≠ 0 := by
  rcases P.property with ⟨z, hz, hP⟩
  rcases Function.ne_iff.mp hz with ⟨a, ha⟩
  exact ⟨a, by rw [hP]; exact (rankOneProj_diag_ne_zero hz a).mpr ha⟩

/-- Action of the Klein 4-group on `CP3` by permuting homogeneous coordinates. -/
def permCP3 (α : Fin 4) (P : CP3) : CP3 :=
  ⟨fun i j => P.val (v4 α i) (v4 α j), by
    rcases P.property with ⟨z, hz, hP⟩
    refine ⟨fun k => z (v4 α k), ?_, ?_⟩
    · intro h0
      apply hz
      funext k
      have := congrFun h0 (v4 α k)
      simpa [v4_invol] using this
    · funext i j
      simp only [hP, rankOneProj, sqNormC]
      congr 1
      exact (Equiv.sum_comp (v4 α) (fun k => ((‖z k‖ ^ 2 : ℝ) : ℂ))).symm⟩

lemma permCP3_invol (α : Fin 4) (P : CP3) : permCP3 α (permCP3 α P) = P := by
  apply Subtype.ext
  funext i j
  simp [permCP3, v4_invol]

lemma permCP3_comp (α β : Fin 4) (P : CP3) :
    permCP3 α (permCP3 β P) = permCP3 (v4Mul β α) P := by
  apply Subtype.ext
  funext i j
  simp [permCP3, v4_comp]

lemma continuous_permCP3 (α : Fin 4) : Continuous (permCP3 α) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  exact (continuous_apply (v4 α j)).comp ((continuous_apply (v4 α i)).comp continuous_subtype_val)

lemma mkCP3_perm (α : Fin 4) (z : Fin 4 → ℂ) (hz : z ≠ 0) :
    permCP3 α (mkCP3 z hz) =
      mkCP3 (fun k => z (v4 α k)) (fun h0 => hz (by funext k; simpa [v4_invol] using congrFun h0 (v4 α k))) := by
  apply Subtype.ext
  funext i j
  simp only [permCP3, mkCP3, rankOneProj, sqNormC]
  congr 1
  exact (Equiv.sum_comp (v4 α) (fun k => ((‖z k‖ ^ 2 : ℝ) : ℂ))).symm

/-- Helpers converting between `ℂ × ℂ × ℂ` and `ComplexModel 3`, and `ℂ × ℂ` and `ComplexModel 2`. -/
def toCM3 (x y w : ℂ) : ComplexModel 3 :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm ![x, y, w]

def toCM2 (x y : ℂ) : ComplexModel 2 :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![x, y]

@[simp] lemma toCM3_apply_0 (x y w : ℂ) : toCM3 x y w 0 = x := rfl
@[simp] lemma toCM3_apply_1 (x y w : ℂ) : toCM3 x y w 1 = y := rfl
@[simp] lemma toCM3_apply_2 (x y w : ℂ) : toCM3 x y w 2 = w := rfl
@[simp] lemma toCM2_apply_0 (x y : ℂ) : toCM2 x y 0 = x := rfl
@[simp] lemma toCM2_apply_1 (x y : ℂ) : toCM2 x y 1 = y := rfl

lemma toCM3_eta (u : ComplexModel 3) : toCM3 (u 0) (u 1) (u 2) = u := by
  ext i
  fin_cases i <;> rfl

lemma toCM2_eta (u : ComplexModel 2) : toCM2 (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> rfl

/-- Homogeneous coordinate vector `![1, y, x, x*y + w]` for Chart `0`. -/
def vec0 (u : ComplexModel 3) : Fin 4 → ℂ :=
  ![1, u 1, u 0, u 0 * u 1 + u 2]

lemma vec0_ne_zero (u : ComplexModel 3) : vec0 u ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [vec0] at this

/-- Chart `0` of `CP3`: domain `{P | P 0 0 ≠ 0}`, target `univ`. -/
def chartX0 : OpenPartialHomeomorph CP3 (ComplexModel 3) where
  toFun P :=
    let x := P.val 2 0 / P.val 0 0
    let y := P.val 1 0 / P.val 0 0
    let w := P.val 3 0 / P.val 0 0 - x * y
    toCM3 x y w
  invFun u := mkCP3 (vec0 u) (vec0_ne_zero u)
  source := { P : CP3 | P.val 0 0 ≠ 0 }
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := by
    change rankOneProj (vec0 u) 0 0 ≠ 0
    rw [rankOneProj_diag_ne_zero (vec0_ne_zero u)]
    simp [vec0]
  left_inv' P hP := by
    rcases P.property with ⟨z, hz, hPz⟩
    have hz0 : z 0 ≠ 0 := by
      have : rankOneProj z 0 0 ≠ 0 := hPz ▸ hP
      exact (rankOneProj_diag_ne_zero hz 0).mp this
    have hdiv : ∀ i : Fin 4, P.val i 0 / P.val 0 0 = z i / z 0 := by
      intro i
      rw [hPz]
      exact rankOneProj_div_diag hz hz0 i
    have hvec : vec0 (toCM3 (P.val 2 0 / P.val 0 0) (P.val 1 0 / P.val 0 0)
        (P.val 3 0 / P.val 0 0 - (P.val 2 0 / P.val 0 0) * (P.val 1 0 / P.val 0 0))) =
        (z 0)⁻¹ • z := by
      funext k
      fin_cases k
      · simp [vec0, div_eq_inv_mul, hz0]
      · simp [vec0, hdiv 1, div_eq_inv_mul]
      · simp [vec0, hdiv 2, div_eq_inv_mul]
      · simp [vec0, hdiv 3, hdiv 2, hdiv 1, div_eq_inv_mul]
    apply Subtype.ext
    change rankOneProj (vec0 _) = P.val
    rw [hvec, rankOneProj_smul (inv_ne_zero hz0) z, hPz]
  right_inv' u _ := by
    have h0 : vec0 u 0 ≠ 0 := by simp [vec0]
    have hd : ∀ i : Fin 4, rankOneProj (vec0 u) i 0 / rankOneProj (vec0 u) 0 0 = vec0 u i / vec0 u 0 :=
      fun i => rankOneProj_div_diag (vec0_ne_zero u) h0 i
    ext k
    fin_cases k
    · change rankOneProj (vec0 u) 2 0 / rankOneProj (vec0 u) 0 0 = u 0
      rw [hd 2]; simp [vec0]
    · change rankOneProj (vec0 u) 1 0 / rankOneProj (vec0 u) 0 0 = u 1
      rw [hd 1]; simp [vec0]
    · change rankOneProj (vec0 u) 3 0 / rankOneProj (vec0 u) 0 0 -
        (rankOneProj (vec0 u) 2 0 / rankOneProj (vec0 u) 0 0) *
          (rankOneProj (vec0 u) 1 0 / rankOneProj (vec0 u) 0 0) = u 2
      rw [hd 3, hd 2, hd 1]; simp [vec0]
  open_source := by
    have hc : Continuous (fun P : CP3 => P.val 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    exact isOpen_ne.preimage hc
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc : ∀ i : Fin 4, Continuous (fun P : CP3 => P.val i 0) := fun i =>
      (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)
    have hdiv : ∀ i : Fin 4, ContinuousOn (fun P : CP3 => P.val i 0 / P.val 0 0)
        { P : CP3 | P.val 0 0 ≠ 0 } := fun i =>
      (hc i).continuousOn.div (hc 0).continuousOn (fun _ hP => hP)
    refine (EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro k
    fin_cases k
    · exact hdiv 2
    · exact hdiv 1
    · exact ContinuousOn.sub (hdiv 3) (ContinuousOn.mul (hdiv 2) (hdiv 1))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    have hc_vec : ∀ k : Fin 4, Continuous (fun u : ComplexModel 3 => vec0 u k) := by
      intro k
      have hev : ∀ j : Fin 3, Continuous (fun u : ComplexModel 3 => u j) := fun j =>
        (continuous_apply j).comp (EuclideanSpace.equiv (Fin 3) ℂ).continuous
      fin_cases k
      · exact continuous_const
      · exact hev 1
      · exact hev 0
      · exact ((hev 0).mul (hev 1)).add (hev 2)
    have hc_den : Continuous (fun u : ComplexModel 3 => sqNormC (vec0 u)) := by
      unfold sqNormC
      exact continuous_finsetSum _ fun k _ =>
        Complex.continuous_ofReal.comp (((hc_vec k).norm).pow 2)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    exact ((hc_vec i).mul (Complex.continuous_conj.comp (hc_vec j))).div
      hc_den (fun u => sqNormC_ne_zero (vec0_ne_zero u))

/-- The 4 affine charts of `CP3`, obtained from `chartX0` via the Klein 4-group action. -/
def chartX (α : Fin 4) : OpenPartialHomeomorph CP3 (ComplexModel 3) :=
  (Homeomorph.mk
    ⟨permCP3 α, permCP3 α, permCP3_invol α, permCP3_invol α⟩
    (continuous_permCP3 α) (continuous_permCP3 α)).toOpenPartialHomeomorph.trans chartX0

lemma chartX_source (α : Fin 4) :
    (chartX α).source = { P : CP3 | P.val (v4 α 0) (v4 α 0) ≠ 0 } := by
  ext P
  simp [chartX, chartX0, permCP3]

lemma chartX_target (α : Fin 4) : (chartX α).target = Set.univ := by
  ext u
  simp [chartX, chartX0]

lemma chartX_apply (α : Fin 4) (P : CP3) :
    chartX α P = chartX0 (permCP3 α P) := rfl

lemma chartX_symm_apply (α : Fin 4) (u : ComplexModel 3) :
    (chartX α).symm u = permCP3 α (chartX0.symm u) := rfl

lemma chartX_comp_symm_eq (α β : Fin 4) (u : ComplexModel 3) :
    chartX β ((chartX α).symm u) = chartX (v4Mul α β) (chartX0.symm u) := by
  simp only [chartX_apply, chartX_symm_apply, permCP3_comp]

lemma chartX_source_cover (P : CP3) : ∃ α : Fin 4, P ∈ (chartX α).source := by
  rcases exists_diag_ne_zero P with ⟨a, ha⟩
  have hex : ∃ α : Fin 4, v4 α 0 = a := by
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  rcases hex with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  rw [chartX_source]
  simpa [hα] using ha

/-- Explicit transition formulas `chartX α (chartX0.symm u)` for `α = 0, 1, 2, 3`. -/
lemma chartX_trans_0 (u : ComplexModel 3) :
    chartX 0 (chartX0.symm u) = u := by
  have h0 : permCP3 0 (chartX0.symm u) = chartX0.symm u := by
    apply Subtype.ext; funext i j; rfl
  rw [chartX_apply, h0]
  exact chartX0.right_inv (Set.mem_univ u)

lemma chartX_trans_1 (u : ComplexModel 3) (hx : u 0 ≠ 0) :
    chartX 1 (chartX0.symm u) = toCM3 (u 0)⁻¹ (u 1 + u 2 / u 0) (-u 2 / u 0 ^ 2) := by
  rw [chartX_apply]
  change chartX0 (permCP3 1 (mkCP3 (vec0 u) (vec0_ne_zero u))) = _
  rw [mkCP3_perm]
  set v : Fin 4 → ℂ := fun k => vec0 u (v4 1 k)
  have hv : v ≠ 0 := fun h => vec0_ne_zero u (by funext k; simpa [v, v4_invol] using congrFun h (v4 1 k))
  have hv0 : v 0 ≠ 0 := by
    change u 0 ≠ 0
    exact hx
  have hd : ∀ i : Fin 4, rankOneProj v i 0 / rankOneProj v 0 0 = v i / v 0 :=
    fun i => rankOneProj_div_diag hv hv0 i
  have hv0' : v 0 = u 0 := rfl
  have hv1' : v 1 = u 0 * u 1 + u 2 := rfl
  have hv2' : v 2 = 1 := rfl
  have hv3' : v 3 = u 1 := rfl
  ext k
  fin_cases k
  · change rankOneProj v 2 0 / rankOneProj v 0 0 = (u 0)⁻¹
    rw [hd 2, hv2', hv0', one_div]
  · change rankOneProj v 1 0 / rankOneProj v 0 0 = u 1 + u 2 / u 0
    rw [hd 1, hv1', hv0']; field_simp [hx]
  · change rankOneProj v 3 0 / rankOneProj v 0 0 -
      (rankOneProj v 2 0 / rankOneProj v 0 0) * (rankOneProj v 1 0 / rankOneProj v 0 0) =
      -u 2 / u 0 ^ 2
    rw [hd 3, hd 2, hd 1, hv3', hv2', hv1', hv0']; field_simp [hx]; ring

lemma chartX_trans_2 (u : ComplexModel 3) (hy : u 1 ≠ 0) :
    chartX 2 (chartX0.symm u) = toCM3 (u 0 + u 2 / u 1) (u 1)⁻¹ (-u 2 / u 1 ^ 2) := by
  rw [chartX_apply]
  change chartX0 (permCP3 2 (mkCP3 (vec0 u) (vec0_ne_zero u))) = _
  rw [mkCP3_perm]
  set v : Fin 4 → ℂ := fun k => vec0 u (v4 2 k)
  have hv : v ≠ 0 := fun h => vec0_ne_zero u (by funext k; simpa [v, v4_invol] using congrFun h (v4 2 k))
  have hv0 : v 0 ≠ 0 := by
    change u 1 ≠ 0
    exact hy
  have hd : ∀ i : Fin 4, rankOneProj v i 0 / rankOneProj v 0 0 = v i / v 0 :=
    fun i => rankOneProj_div_diag hv hv0 i
  have hv0' : v 0 = u 1 := rfl
  have hv1' : v 1 = 1 := rfl
  have hv2' : v 2 = u 0 * u 1 + u 2 := rfl
  have hv3' : v 3 = u 0 := rfl
  ext k
  fin_cases k
  · change rankOneProj v 2 0 / rankOneProj v 0 0 = u 0 + u 2 / u 1
    rw [hd 2, hv2', hv0']; field_simp [hy]
  · change rankOneProj v 1 0 / rankOneProj v 0 0 = (u 1)⁻¹
    rw [hd 1, hv1', hv0', one_div]
  · change rankOneProj v 3 0 / rankOneProj v 0 0 -
      (rankOneProj v 2 0 / rankOneProj v 0 0) * (rankOneProj v 1 0 / rankOneProj v 0 0) =
      -u 2 / u 1 ^ 2
    rw [hd 3, hd 2, hd 1, hv3', hv2', hv1', hv0']; field_simp [hy]; ring

lemma chartX_trans_3 (u : ComplexModel 3) (hxyw : u 0 * u 1 + u 2 ≠ 0) :
    chartX 3 (chartX0.symm u) =
      toCM3 (u 1 / (u 0 * u 1 + u 2)) (u 0 / (u 0 * u 1 + u 2)) (u 2 / (u 0 * u 1 + u 2) ^ 2) := by
  rw [chartX_apply]
  change chartX0 (permCP3 3 (mkCP3 (vec0 u) (vec0_ne_zero u))) = _
  rw [mkCP3_perm]
  set v : Fin 4 → ℂ := fun k => vec0 u (v4 3 k)
  have hv : v ≠ 0 := fun h => vec0_ne_zero u (by funext k; simpa [v, v4_invol] using congrFun h (v4 3 k))
  have hv0 : v 0 ≠ 0 := by
    change u 0 * u 1 + u 2 ≠ 0
    exact hxyw
  have hd : ∀ i : Fin 4, rankOneProj v i 0 / rankOneProj v 0 0 = v i / v 0 :=
    fun i => rankOneProj_div_diag hv hv0 i
  have hv0' : v 0 = u 0 * u 1 + u 2 := rfl
  have hv1' : v 1 = u 0 := rfl
  have hv2' : v 2 = u 1 := rfl
  have hv3' : v 3 = 1 := rfl
  ext k
  fin_cases k
  · change rankOneProj v 2 0 / rankOneProj v 0 0 = u 1 / (u 0 * u 1 + u 2)
    rw [hd 2, hv2', hv0']
  · change rankOneProj v 1 0 / rankOneProj v 0 0 = u 0 / (u 0 * u 1 + u 2)
    rw [hd 1, hv1', hv0']
  · change rankOneProj v 3 0 / rankOneProj v 0 0 -
      (rankOneProj v 2 0 / rankOneProj v 0 0) * (rankOneProj v 1 0 / rankOneProj v 0 0) =
      u 2 / (u 0 * u 1 + u 2) ^ 2
    rw [hd 3, hd 2, hd 1, hv3', hv2', hv1', hv0']; field_simp [hxyw]; ring

lemma mem_chartX_trans_source (α β : Fin 4) (u : ComplexModel 3) :
    u ∈ ((chartX α).symm.trans (chartX β)).source ↔
      vec0 u (v4 (v4Mul α β) 0) ≠ 0 := by
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    chartX_target, Set.univ_inter, Set.mem_preimage, chartX_source, chartX_symm_apply]
  change (permCP3 α (mkCP3 (vec0 u) (vec0_ne_zero u))).val (v4 β 0) (v4 β 0) ≠ 0 ↔ _
  simp only [permCP3, mkCP3, v4_comp]
  exact rankOneProj_diag_ne_zero (vec0_ne_zero u) (v4 (v4Mul α β) 0)

/-- Coordinate projection `u ↦ u j` on `ComplexModel n` is `ContDiff ℂ ω`. -/
lemma contDiff_cm_coord {n : ℕ} (j : Fin n) :
    ContDiff ℂ ω (fun u : ComplexModel n => u j) :=
  (ContinuousLinearMap.proj (R := ℂ) j).contDiff.comp
    (EuclideanSpace.equiv (Fin n) ℂ).toContinuousLinearMap.contDiff

lemma contDiffOn_toCM3 {s : Set (ComplexModel 3)} {f0 f1 f2 : ComplexModel 3 → ℂ}
    (h0 : ContDiffOn ℂ ω f0 s) (h1 : ContDiffOn ℂ ω f1 s) (h2 : ContDiffOn ℂ ω f2 s) :
    ContDiffOn ℂ ω (fun u => toCM3 (f0 u) (f1 u) (f2 u)) s := by
  refine (EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

lemma contDiffOn_chartX_trans (α β : Fin 4) :
    ContDiffOn ℂ ω ((chartX α).symm.trans (chartX β)) ((chartX α).symm.trans (chartX β)).source := by
  set s := ((chartX α).symm.trans (chartX β)).source
  have hsrc : ∀ u ∈ s, vec0 u (v4 (v4Mul α β) 0) ≠ 0 :=
    fun u hu => (mem_chartX_trans_source α β u).mp hu
  have hc0 : ContDiffOn ℂ ω (fun u : ComplexModel 3 => u 0) s := (contDiff_cm_coord 0).contDiffOn
  have hc1 : ContDiffOn ℂ ω (fun u : ComplexModel 3 => u 1) s := (contDiff_cm_coord 1).contDiffOn
  have hc2 : ContDiffOn ℂ ω (fun u : ComplexModel 3 => u 2) s := (contDiff_cm_coord 2).contDiffOn
  have hcomp : ∀ u, ((chartX α).symm.trans (chartX β)) u = chartX (v4Mul α β) (chartX0.symm u) :=
    chartX_comp_symm_eq α β
  generalize hγ : v4Mul α β = γ at hsrc hcomp
  fin_cases γ
  · refine contDiffOn_id.congr fun u _ => ?_
    rw [hcomp u]; exact chartX_trans_0 u
  · have hx : ∀ u ∈ s, u 0 ≠ 0 := fun u hu => hsrc u hu
    refine (contDiffOn_toCM3
      (hc0.inv hx)
      (hc1.add (hc2.div hc0 hx))
      ((hc2.neg).div (hc0.pow 2) (fun u hu => pow_ne_zero 2 (hx u hu)))).congr fun u hu => ?_
    rw [hcomp u]; exact chartX_trans_1 u (hx u hu)
  · have hy : ∀ u ∈ s, u 1 ≠ 0 := fun u hu => hsrc u hu
    refine (contDiffOn_toCM3
      (hc0.add (hc2.div hc1 hy))
      (hc1.inv hy)
      ((hc2.neg).div (hc1.pow 2) (fun u hu => pow_ne_zero 2 (hy u hu)))).congr fun u hu => ?_
    rw [hcomp u]; exact chartX_trans_2 u (hy u hu)
  · have hxyw : ∀ u ∈ s, u 0 * u 1 + u 2 ≠ 0 := fun u hu => hsrc u hu
    have hden := (hc0.mul hc1).add hc2
    refine (contDiffOn_toCM3
      (hc1.div hden hxyw)
      (hc0.div hden hxyw)
      (hc2.div (hden.pow 2) (fun u hu => pow_ne_zero 2 (hxyw u hu)))).congr fun u hu => ?_
    rw [hcomp u]; exact chartX_trans_3 u (hxyw u hu)

/-- Choose a chart index for any `P : CP3`. -/
def chosenChartIdx (P : CP3) : Fin 4 :=
  Classical.choose (chartX_source_cover P)

instance instChartedSpaceCP3 : ChartedSpace (ComplexModel 3) CP3 where
  atlas := Set.range chartX
  chartAt P := chartX (chosenChartIdx P)
  mem_chart_source P := Classical.choose_spec (chartX_source_cover P)
  chart_mem_atlas P := ⟨chosenChartIdx P, rfl⟩

instance instIsManifoldCP3 : IsManifold 𝓘(ℂ, ComplexModel 3) ω CP3 := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, ComplexModel 3) ω CP3 ?_
  rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
    contDiffOn_chartX_trans α β

/-- The smooth quadric surface `Y = { z₀ z₃ = z₁ z₂ } ⊂ ℂP³` (biholomorphic to `ℙ¹ × ℙ¹`). -/
def Quadric : Set CP3 :=
  { P : CP3 | ∀ j : Fin 4, P.val 0 j * P.val 3 j = P.val 1 j * P.val 2 j }

lemma mem_quadric_iff_rankOneProj {z : Fin 4 → ℂ} (hz : z ≠ 0) :
    mkCP3 z hz ∈ Quadric ↔ z 0 * z 3 = z 1 * z 2 := by
  simp only [Quadric, Set.mem_ofPred_eq, mkCP3, rankOneProj]
  have hd : sqNormC z ≠ 0 := sqNormC_ne_zero hz
  constructor
  · intro h
    rcases Function.ne_iff.mp hz with ⟨j, hj⟩
    have hj' := h j
    have hs : starRingEnd ℂ (z j) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hj
    have hs2 : starRingEnd ℂ (z j) ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hd2 : sqNormC z ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hmul : (z 0 * z 3) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2) =
        (z 1 * z 2) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2) := by
      calc (z 0 * z 3) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2)
          = (z 0 * starRingEnd ℂ (z j) / sqNormC z) * (z 3 * starRingEnd ℂ (z j) / sqNormC z) := by ring
        _ = (z 1 * starRingEnd ℂ (z j) / sqNormC z) * (z 2 * starRingEnd ℂ (z j) / sqNormC z) := hj'
        _ = (z 1 * z 2) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2) := by ring
    exact mul_right_cancel₀ (div_ne_zero hs2 hd2) hmul
  · intro h j
    calc (z 0 * starRingEnd ℂ (z j) / sqNormC z) * (z 3 * starRingEnd ℂ (z j) / sqNormC z)
        = (z 0 * z 3) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2) := by ring
      _ = (z 1 * z 2) * (starRingEnd ℂ (z j) ^ 2 / sqNormC z ^ 2) := by rw [h]
      _ = (z 1 * starRingEnd ℂ (z j) / sqNormC z) * (z 2 * starRingEnd ℂ (z j) / sqNormC z) := by ring

lemma permCP3_mem_quadric (α : Fin 4) {P : CP3} (hP : P ∈ Quadric) :
    permCP3 α P ∈ Quadric := by
  rcases P.property with ⟨z, hz, hPz⟩
  have hPeq : P = mkCP3 z hz := Subtype.ext hPz
  rw [hPeq] at hP ⊢
  rw [mkCP3_perm, mem_quadric_iff_rankOneProj]
  have hz' := (mem_quadric_iff_rankOneProj hz).mp hP
  fin_cases α
  · exact hz'
  · change z 2 * z 1 = z 3 * z 0; linear_combination -hz'
  · change z 1 * z 2 = z 0 * z 3; linear_combination -hz'
  · change z 3 * z 0 = z 2 * z 1; linear_combination hz'

lemma chartX_symm_mem_quadric_iff (α : Fin 4) (u : ComplexModel 3) :
    (chartX α).symm u ∈ Quadric ↔ u 2 = 0 := by
  have h0 : chartX0.symm u ∈ Quadric ↔ u 2 = 0 := by
    change mkCP3 (vec0 u) (vec0_ne_zero u) ∈ Quadric ↔ u 2 = 0
    rw [mem_quadric_iff_rankOneProj]
    simp [vec0, mul_comm]
  constructor
  · intro h
    have h1 := permCP3_mem_quadric α h
    rw [chartX_symm_apply, permCP3_invol] at h1
    exact h0.mp h1
  · intro hu
    rw [chartX_symm_apply]
    exact permCP3_mem_quadric α (h0.mpr hu)

lemma chartX_coord2_eq_zero_of_mem_quadric (α : Fin 4) {P : CP3}
    (hP : P ∈ (chartX α).source) (hQ : P ∈ Quadric) :
    chartX α P 2 = 0 := by
  have h1 : (chartX α).symm (chartX α P) = P := (chartX α).left_inv hP
  exact (chartX_symm_mem_quadric_iff α (chartX α P)).mp (h1.symm ▸ hQ)

/-- `Quadric` is compact (continuous image of `S³ × S³ ⊂ ℂ² × ℂ²` via the Segre map). -/
lemma isCompact_quadric : IsCompact Quadric := by
  let S : Set (ComplexModel 2) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  let segreVec : ComplexModel 2 × ComplexModel 2 → Fin 4 → ℂ := fun p =>
    ![p.1 0 * p.2 0, p.1 0 * p.2 1, p.1 1 * p.2 0, p.1 1 * p.2 1]
  have hsegre_ne : ∀ p ∈ S ×ˢ S, segreVec p ≠ 0 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ h0
    have hu_ne : u ≠ 0 := by intro h; simp [S, h] at hu
    have hv_ne : v ≠ 0 := by intro h; simp [S, h] at hv
    have hu_ex : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hu_ne
      ext k; fin_cases k <;> simp [h]
    have hv_ex : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv_ne
      ext k; fin_cases k <;> simp [h]
    rcases hu_ex with hu0 | hu1 <;> rcases hv_ex with hv0 | hv1
    · exact mul_ne_zero hu0 hv0 (congrFun h0 0)
    · exact mul_ne_zero hu0 hv1 (congrFun h0 1)
    · exact mul_ne_zero hu1 hv0 (congrFun h0 2)
    · exact mul_ne_zero hu1 hv1 (congrFun h0 3)
  let segreMap : ComplexModel 2 × ComplexModel 2 → Fin 4 → Fin 4 → ℂ :=
    fun p => rankOneProj (segreVec p)
  have hcont : ContinuousOn segreMap (S ×ˢ S) := by
    have hc_u : ∀ j : Fin 2, Continuous (fun p : ComplexModel 2 × ComplexModel 2 => p.1 j) := fun j =>
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous).comp continuous_fst
    have hc_v : ∀ j : Fin 2, Continuous (fun p : ComplexModel 2 × ComplexModel 2 => p.2 j) := fun j =>
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous).comp continuous_snd
    have hc_vec : ∀ k : Fin 4, Continuous (fun p : ComplexModel 2 × ComplexModel 2 => segreVec p k) := by
      intro k
      fin_cases k
      · exact (hc_u 0).mul (hc_v 0)
      · exact (hc_u 0).mul (hc_v 1)
      · exact (hc_u 1).mul (hc_v 0)
      · exact (hc_u 1).mul (hc_v 1)
    have hc_den : Continuous (fun p => sqNormC (segreVec p)) := by
      unfold sqNormC
      exact continuous_finsetSum _ fun k _ =>
        Complex.continuous_ofReal.comp (((hc_vec k).norm).pow 2)
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    exact ((hc_vec i).mul (Complex.continuous_conj.comp (hc_vec j))).continuousOn.div
      hc_den.continuousOn (fun p hp => sqNormC_ne_zero (hsegre_ne p hp))
  have hImg : Subtype.val '' Quadric = segreMap '' (S ×ˢ S) := by
    ext M
    constructor
    · rintro ⟨P, hPQ, rfl⟩
      rcases P.property with ⟨z, hz, hPz⟩
      have hquad : z 0 * z 3 = z 1 * z 2 := (mem_quadric_iff_rankOneProj hz).mp (by
        have hPeq : P = mkCP3 z hz := Subtype.ext hPz
        rwa [← hPeq])
      have hfact : ∃ u v : ComplexModel 2, u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ segreVec (u, v) = c • z := by
        by_cases h0 : z 0 ≠ 0
        · refine ⟨toCM2 (z 0) (z 2), toCM2 (1 : ℂ) (z 1 / z 0), ?_, ?_, 1, one_ne_zero, ?_⟩
          · intro hu; exact h0 (by simpa using congrArg (fun f : ComplexModel 2 => f 0) hu)
          · intro hv; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (fun f : ComplexModel 2 => f 0) hv)
          · funext k; fin_cases k
            · change z 0 * 1 = (1 : ℂ) * z 0; ring
            · change z 0 * (z 1 / z 0) = (1 : ℂ) * z 1; rw [mul_div_cancel₀ _ h0, one_mul]
            · change z 2 * 1 = (1 : ℂ) * z 2; ring
            · change z 2 * (z 1 / z 0) = (1 : ℂ) * z 3
              have : z 2 * (z 1 / z 0) = (z 1 * z 2) / z 0 := by ring
              rw [this, ← hquad, mul_div_cancel_left₀ _ h0, one_mul]
        · push Not at h0
          have h12 : z 1 * z 2 = 0 := by rw [← hquad, h0, zero_mul]
          rcases mul_eq_zero.mp h12 with h1 | h2
          · refine ⟨toCM2 (0 : ℂ) (1 : ℂ), toCM2 (z 2) (z 3), ?_, ?_, 1, one_ne_zero, ?_⟩
            · intro hu; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (fun f : ComplexModel 2 => f 1) hu)
            · intro hv
              apply hz
              funext k; fin_cases k
              · exact h0
              · exact h1
              · simpa using congrArg (fun f : ComplexModel 2 => f 0) hv
              · simpa using congrArg (fun f : ComplexModel 2 => f 1) hv
            · funext k; fin_cases k <;> simp [segreVec, h0, h1]
          · refine ⟨toCM2 (z 1) (z 3), toCM2 (0 : ℂ) (1 : ℂ), ?_, ?_, 1, one_ne_zero, ?_⟩
            · intro hu
              apply hz
              funext k; fin_cases k
              · exact h0
              · simpa using congrArg (fun f : ComplexModel 2 => f 0) hu
              · exact h2
              · simpa using congrArg (fun f : ComplexModel 2 => f 1) hu
            · intro hv; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg (fun f : ComplexModel 2 => f 1) hv)
            · funext k; fin_cases k <;> simp [segreVec, h0, h2]
      rcases hfact with ⟨u, v, hu, hv, c, hc, hfac⟩
      let u' : ComplexModel 2 := ((‖u‖ : ℂ)⁻¹) • u
      let v' : ComplexModel 2 := ((‖v‖ : ℂ)⁻¹) • v
      have hu' : u' ∈ S := by
        simp [S, u', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hv' : v' ∈ S := by
        simp [S, v', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      refine ⟨(u', v'), ⟨hu', hv'⟩, ?_⟩
      have hsc : segreVec (u', v') = (((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c) • z := by
        funext k
        have hk := congrFun hfac k
        simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
        fin_cases k
        · change ((‖u‖ : ℂ)⁻¹ * u 0) * ((‖v‖ : ℂ)⁻¹ * v 0) = _
          have hk0 : u 0 * v 0 = c * z 0 := hk
          calc ((‖u‖ : ℂ)⁻¹ * u 0) * ((‖v‖ : ℂ)⁻¹ * v 0)
              = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (u 0 * v 0) := by ring
            _ = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (c * z 0) := by rw [hk0]
            _ = (((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c) * z 0 := by ring
        · change ((‖u‖ : ℂ)⁻¹ * u 0) * ((‖v‖ : ℂ)⁻¹ * v 1) = _
          have hk1 : u 0 * v 1 = c * z 1 := hk
          calc ((‖u‖ : ℂ)⁻¹ * u 0) * ((‖v‖ : ℂ)⁻¹ * v 1)
              = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (u 0 * v 1) := by ring
            _ = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (c * z 1) := by rw [hk1]
            _ = (((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c) * z 1 := by ring
        · change ((‖u‖ : ℂ)⁻¹ * u 1) * ((‖v‖ : ℂ)⁻¹ * v 0) = _
          have hk2 : u 1 * v 0 = c * z 2 := hk
          calc ((‖u‖ : ℂ)⁻¹ * u 1) * ((‖v‖ : ℂ)⁻¹ * v 0)
              = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (u 1 * v 0) := by ring
            _ = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (c * z 2) := by rw [hk2]
            _ = (((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c) * z 2 := by ring
        · change ((‖u‖ : ℂ)⁻¹ * u 1) * ((‖v‖ : ℂ)⁻¹ * v 1) = _
          have hk3 : u 1 * v 1 = c * z 3 := hk
          calc ((‖u‖ : ℂ)⁻¹ * u 1) * ((‖v‖ : ℂ)⁻¹ * v 1)
              = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (u 1 * v 1) := by ring
            _ = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * (c * z 3) := by rw [hk3]
            _ = (((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c) * z 3 := by ring
      have hsc_ne : ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * c ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) hc
        · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
        · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
      simp only [segreMap, hsc, rankOneProj_smul hsc_ne, hPz]
    · rintro ⟨p, hp, rfl⟩
      have hne := hsegre_ne p hp
      refine ⟨mkCP3 (segreVec p) hne, ?_, rfl⟩
      rw [mem_quadric_iff_rankOneProj]
      simp [segreVec]; ring
  have hind : Topology.IsInducing (Subtype.val : CP3 → Fin 4 → Fin 4 → ℂ) := ⟨rfl⟩
  rw [hind.isCompact_iff, hImg]
  exact (hS.prod hS).image_of_continuousOn hcont

/-- Embedding `(x, y) ↦ (x, y, 0)` from `ComplexModel 2` into `ComplexModel 3`. -/
def embed23 : ComplexModel 2 →L[ℂ] ComplexModel 3 :=
  (EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 3 =>
      match k with
      | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap
      | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap
      | ⟨2, _⟩ => 0)

/-- Projection `(x, y, w) ↦ (x, y)` from `ComplexModel 3` onto `ComplexModel 2`. -/
def proj32 : ComplexModel 3 →L[ℂ] ComplexModel 2 :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 2 =>
      match k with
      | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
          (EuclideanSpace.equiv (Fin 3) ℂ).toContinuousLinearMap
      | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
          (EuclideanSpace.equiv (Fin 3) ℂ).toContinuousLinearMap)

@[simp] lemma embed23_apply (u : ComplexModel 2) : embed23 u = toCM3 (u 0) (u 1) 0 := by
  ext k; fin_cases k <;> rfl

@[simp] lemma proj32_apply (u : ComplexModel 3) : proj32 u = toCM2 (u 0) (u 1) := by
  ext k; fin_cases k <;> rfl

@[simp] lemma proj32_embed23 (u : ComplexModel 2) : proj32 (embed23 u) = u := by
  ext k; fin_cases k <;> rfl

/-- The 4 affine charts of `Quadric`, obtained by restricting `chartX α` to `w = 0`. -/
def chartY (α : Fin 4) : OpenPartialHomeomorph Quadric (ComplexModel 2) where
  toFun q := proj32 (chartX α q.val)
  invFun u := ⟨(chartX α).symm (embed23 u), (chartX_symm_mem_quadric_iff α (embed23 u)).mpr rfl⟩
  source := (Subtype.val : Quadric → CP3) ⁻¹' (chartX α).source
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := by
    change (chartX α).symm (embed23 u) ∈ (chartX α).source
    exact (chartX α).map_target (by rw [chartX_target]; exact Set.mem_univ _)
  left_inv' q hq := by
    ext : 1
    have hw : chartX α q.val 2 = 0 := chartX_coord2_eq_zero_of_mem_quadric α hq q.property
    have heq : embed23 (proj32 (chartX α q.val)) = chartX α q.val := by
      ext k; fin_cases k
      · rfl
      · rfl
      · simpa using hw.symm
    change (chartX α).symm (embed23 (proj32 (chartX α q.val))) = q.val
    rw [heq]
    exact (chartX α).left_inv hq
  right_inv' u _ := by
    have hm : embed23 u ∈ (chartX α).target := by rw [chartX_target]; exact Set.mem_univ _
    change proj32 (chartX α ((chartX α).symm (embed23 u))) = u
    rw [(chartX α).right_inv hm, proj32_embed23]
  open_source := (chartX α).open_source.preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun :=
    proj32.continuous.comp_continuousOn
      ((chartX α).continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    exact (chartX α).continuousOn_symm.comp_continuous embed23.continuous (fun u => by
      rw [chartX_target]; exact Set.mem_univ _)

lemma chartY_target (α : Fin 4) : (chartY α).target = Set.univ := rfl

lemma chartY_source_cover (q : Quadric) : ∃ α : Fin 4, q ∈ (chartY α).source :=
  chartX_source_cover q.val

/-- Explicit transition formulas for `chartY`. -/
lemma chartY_trans_eq (α β : Fin 4) (u : ComplexModel 2) :
    ((chartY α).symm.trans (chartY β)) u =
      proj32 (((chartX α).symm.trans (chartX β)) (embed23 u)) := rfl

lemma chartY_trans_0 (u : ComplexModel 2) :
    ((chartY 0).symm.trans (chartY 0)) u = u := by
  rw [chartY_trans_eq]
  change proj32 (chartX 0 ((chartX 0).symm (embed23 u))) = u
  have hmul : v4Mul 0 0 = 0 := rfl
  rw [chartX_comp_symm_eq 0 0, hmul, chartX_trans_0, proj32_embed23]

lemma chartY_trans_01 (u : ComplexModel 2) (hx : u 0 ≠ 0) :
    ((chartY 0).symm.trans (chartY 1)) u = toCM2 (u 0)⁻¹ (u 1) := by
  rw [chartY_trans_eq]
  change proj32 (chartX 1 ((chartX 0).symm (embed23 u))) = _
  have hmul : v4Mul 0 1 = 1 := rfl
  rw [chartX_comp_symm_eq 0 1, hmul, chartX_trans_1 (embed23 u) (by simpa using hx)]
  ext k; fin_cases k <;> simp

lemma chartY_trans_02 (u : ComplexModel 2) (hy : u 1 ≠ 0) :
    ((chartY 0).symm.trans (chartY 2)) u = toCM2 (u 0) (u 1)⁻¹ := by
  rw [chartY_trans_eq]
  change proj32 (chartX 2 ((chartX 0).symm (embed23 u))) = _
  have hmul : v4Mul 0 2 = 2 := rfl
  rw [chartX_comp_symm_eq 0 2, hmul, chartX_trans_2 (embed23 u) (by simpa using hy)]
  ext k; fin_cases k <;> simp

lemma chartY_trans_13 (u : ComplexModel 2) (hy : u 1 ≠ 0) :
    ((chartY 1).symm.trans (chartY 3)) u = toCM2 (u 0) (u 1)⁻¹ := by
  rw [chartY_trans_eq]
  change proj32 (chartX 3 ((chartX 1).symm (embed23 u))) = _
  have hmul : v4Mul 1 3 = 2 := rfl
  rw [chartX_comp_symm_eq 1 3, hmul, chartX_trans_2 (embed23 u) (by simpa using hy)]
  ext k; fin_cases k <;> simp

lemma chartY_trans_23 (u : ComplexModel 2) (hx : u 0 ≠ 0) :
    ((chartY 2).symm.trans (chartY 3)) u = toCM2 (u 0)⁻¹ (u 1) := by
  rw [chartY_trans_eq]
  change proj32 (chartX 3 ((chartX 2).symm (embed23 u))) = _
  have hmul : v4Mul 2 3 = 1 := rfl
  rw [chartX_comp_symm_eq 2 3, hmul, chartX_trans_1 (embed23 u) (by simpa using hx)]
  ext k; fin_cases k <;> simp

lemma contDiffOn_chartY_trans (α β : Fin 4) :
    ContDiffOn ℂ ω ((chartY α).symm.trans (chartY β)) ((chartY α).symm.trans (chartY β)).source := by
  have hsub : embed23 '' ((chartY α).symm.trans (chartY β)).source ⊆
      ((chartX α).symm.trans (chartX β)).source := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] at hu ⊢
    exact ⟨by rw [chartX_target]; exact Set.mem_univ _, hu.2⟩
  exact proj32.contDiff.comp_contDiffOn
    ((contDiffOn_chartX_trans α β).comp embed23.contDiff.contDiffOn (fun u hu => hsub ⟨u, hu, rfl⟩))

/-- Choose a chart index for any `q : Quadric`. -/
def chosenChartYIdx (q : Quadric) : Fin 4 :=
  Classical.choose (chartY_source_cover q)

instance instChartedSpaceQuadric : ChartedSpace (ComplexModel 2) Quadric where
  atlas := Set.range chartY
  chartAt q := chartY (chosenChartYIdx q)
  mem_chart_source q := Classical.choose_spec (chartY_source_cover q)
  chart_mem_atlas q := ⟨chosenChartYIdx q, rfl⟩

instance instIsManifoldQuadric : IsManifold 𝓘(ℂ, ComplexModel 2) ω Quadric := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, ComplexModel 2) ω Quadric ?_
  rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
    contDiffOn_chartY_trans α β

instance instIsManifoldQuadricReal : IsManifold 𝓘(ℝ, ComplexModel 2) ∞ Quadric := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ComplexModel 2) ∞ Quadric ?_
  rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
  have hC := contDiffOn_chartY_trans α β
  have hR : ContDiffOn ℝ ∞ ((chartY α).symm.trans (chartY β))
      ((chartY α).symm.trans (chartY β)).source :=
    (hC.restrict_scalars ℝ).of_le le_top
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hR

/-- Continuous linear equivalence `(ComplexModel 2 × ℂ) ≃L[ℂ] ComplexModel 3` sending
`((x, y), w) ↦ (x, y, w)`. -/
def equivCM2ProdC : (ComplexModel 2 × ℂ) ≃L[ℂ] ComplexModel 3 where
  toFun p := toCM3 (p.1 0) (p.1 1) p.2
  invFun u := (proj32 u, u 2)
  map_add' p q := by ext k; fin_cases k <;> rfl
  map_smul' c p := by ext k; fin_cases k <;> rfl
  left_inv p := by
    apply Prod.ext
    · ext k; fin_cases k <;> rfl
    · rfl
  right_inv u := by ext k; fin_cases k <;> rfl
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro k
    fin_cases k
    · exact ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous).comp continuous_fst
    · exact ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous).comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact proj32.continuous
    · exact (continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℂ).continuous

/-- The inclusion `Subtype.val : Quadric → CP3` is a holomorphic immersion of regularity `ω`. -/
lemma isImmersion_quadric :
    Manifold.IsImmersion 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 3) ω
      (Subtype.val : Quadric → CP3) := by
  refine ⟨ℂ, inferInstance, inferInstance, fun q => ?_⟩
  rcases chartY_source_cover q with ⟨α, hq⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts equivCM2ProdC (chartY α) (chartX α)
    hq hq
    (IsManifold.subset_maximalAtlas ⟨α, rfl⟩)
    (IsManifold.subset_maximalAtlas ⟨α, rfl⟩)
    (fun _ hx => hx) ?_
  intro u _
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq]
  change chartX α ((chartX α).symm (embed23 u)) = toCM3 (u 0) (u 1) 0
  rw [(chartX α).right_inv (by rw [chartX_target]; exact Set.mem_univ _), embed23_apply]

end MO249050.ProjectiveQuadric

end ProjectiveQuadricModule


section BundleDataModule

/-!
# Bundle Trivializations, Partition of Unity, and Holomorphic Transition Matrices

Given a hypothetical holomorphic rank-2 vector bundle `V` on an open neighborhood
`U ⊇ Quadric` in `CP3` whose pullback to `Quadric` is holomorphically isomorphic to
`T(Quadric)`, this module extracts:
- a finite trivializing cover `{W_i}_{i : Fin N}` of `Quadric` and a `C^∞` partition of
  unity `{ρ_i}` subordinate to `{W_i}`;
- the holomorphic `2 × 2` transition matrices `Tmat i j α (x, y, w)` of `V` on `CP3`;
- the holomorphic `2 × 2` frame matrices `Mmat i α (x, y)` (and their inverses `MmatInv`)
  relating the chart coordinate frames of `T(Quadric)` to the trivializations of `V`;
- all exact algebraic, cocycle, and Klein-4 chart transition identities needed for
  `MO249050.BundleObstruction`.
-/


open Complex Set Filter Topology Bundle Matrix
open scoped ContDiff Manifold

namespace MO249050.BundleData

open OMA.S_mo_249050
open MO249050.ProjectiveQuadric

/-- Standard basis vectors `e₀, e₁` of `ComplexModel 2`. -/
def basis2 (j : Fin 2) : ComplexModel 2 :=
  match j with
  | 0 => toCM2 1 0
  | 1 => toCM2 0 1

@[simp] lemma basis2_apply (i j : Fin 2) : basis2 j i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma cm2_eq_sum_basis2 (v : ComplexModel 2) :
    v = v 0 • basis2 0 + v 1 • basis2 1 := by
  ext i
  fin_cases i <;> simp [basis2]

/-- Matrix representation of a `ℂ`-linear map `ComplexModel 2 →L[ℂ] ComplexModel 2`
in the standard basis `basis2`. -/
def toMat (L : ComplexModel 2 →L[ℂ] ComplexModel 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c => L (basis2 c) r

lemma toMat_apply (L : ComplexModel 2 →L[ℂ] ComplexModel 2) (r c : Fin 2) :
    toMat L r c = L (basis2 c) r := rfl

lemma toMat_id : toMat (ContinuousLinearMap.id ℂ (ComplexModel 2)) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [toMat, basis2]

lemma toMat_comp (L₁ L₂ : ComplexModel 2 →L[ℂ] ComplexModel 2) :
    toMat (L₁.comp L₂) = toMat L₁ * toMat L₂ := by
  ext r c
  simp only [toMat, Matrix.of_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  have h := cm2_eq_sum_basis2 (L₂ (basis2 c))
  conv_lhs => rw [h]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma toMat_equiv_mul_symm (E : ComplexModel 2 ≃L[ℂ] ComplexModel 2) :
    toMat E.toContinuousLinearMap * toMat E.symm.toContinuousLinearMap = 1 := by
  rw [← toMat_comp]
  have h : E.toContinuousLinearMap.comp E.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (ComplexModel 2) := by
    ext v; simp
  rw [h, toMat_id]

lemma toMat_symm_mul_equiv (E : ComplexModel 2 ≃L[ℂ] ComplexModel 2) :
    toMat E.symm.toContinuousLinearMap * toMat E.toContinuousLinearMap = 1 := by
  rw [← toMat_comp]
  have h : E.symm.toContinuousLinearMap.comp E.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (ComplexModel 2) := by
    ext v; simp
  rw [h, toMat_id]

/-- Continuous `ℂ`-linear projection `L ↦ (toMat L) r c`. -/
def matEntryCLM (r c : Fin 2) : (ComplexModel 2 →L[ℂ] ComplexModel 2) →L[ℂ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℂ) r).comp
    (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap).comp
      (ContinuousLinearMap.apply ℂ (ComplexModel 2) (basis2 c))

@[simp] lemma matEntryCLM_apply (r c : Fin 2) (L : ComplexModel 2 →L[ℂ] ComplexModel 2) :
    matEntryCLM r c L = toMat L r c := rfl

/-- Coordinate-to-tangent-space frame map on `Quadric` for chart `α`. -/
def frameY (α : Fin 4) (q : Quadric) :
    ComplexModel 2 →L[ℂ] TangentSpace 𝓘(ℂ, ComplexModel 2) q :=
  fderiv ℂ ((chartAt (ComplexModel 2) q) ∘ (chartY α).symm) (chartY α q)

/-- Inverse coordinate frame map `TangentSpace q → ComplexModel 2` for chart `α`. -/
def frameYInv (α : Fin 4) (q : Quadric) :
    TangentSpace 𝓘(ℂ, ComplexModel 2) q →L[ℂ] ComplexModel 2 :=
  fderiv ℂ ((chartY α) ∘ (chartAt (ComplexModel 2) q).symm) (chartAt (ComplexModel 2) q q)

lemma chartY_trans_contDiffAt (α β : Fin 4) {u : ComplexModel 2}
    (hu : u ∈ ((chartY α).symm.trans (chartY β)).source) :
    ContDiffAt ℂ ω ((chartY β) ∘ (chartY α).symm) u := by
  have hopen : IsOpen ((chartY α).symm.trans (chartY β)).source :=
    ((chartY α).symm.trans (chartY β)).open_source
  exact (contDiffOn_chartY_trans α β).contDiffAt (hopen.mem_nhds hu)

lemma chartY_trans_differentiableAt (α β : Fin 4) {u : ComplexModel 2}
    (hu : u ∈ ((chartY α).symm.trans (chartY β)).source) :
    DifferentiableAt ℂ ((chartY β) ∘ (chartY α).symm) u :=
  (chartY_trans_contDiffAt α β hu).differentiableAt (by simp)

lemma mem_chartY_trans_source_of_mem {α β : Fin 4} {q : Quadric}
    (hα : q ∈ (chartY α).source) (hβ : q ∈ (chartY β).source) :
    chartY α q ∈ ((chartY α).symm.trans (chartY β)).source := by
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    chartY_target, Set.univ_inter, Set.mem_preimage]
  rwa [(chartY α).left_inv hα]

lemma fderiv_chartY_trans_comp {α β γ : Fin 4} {q : Quadric}
    (hα : q ∈ (chartY α).source) (hβ : q ∈ (chartY β).source) (hγ : q ∈ (chartY γ).source) :
    (fderiv ℂ ((chartY γ) ∘ (chartY β).symm) (chartY β q)).comp
      (fderiv ℂ ((chartY β) ∘ (chartY α).symm) (chartY α q)) =
      fderiv ℂ ((chartY γ) ∘ (chartY α).symm) (chartY α q) := by
  have h1 : DifferentiableAt ℂ ((chartY γ) ∘ (chartY β).symm) (chartY β q) :=
    chartY_trans_differentiableAt β γ (mem_chartY_trans_source_of_mem hβ hγ)
  have h2 : DifferentiableAt ℂ ((chartY β) ∘ (chartY α).symm) (chartY α q) :=
    chartY_trans_differentiableAt α β (mem_chartY_trans_source_of_mem hα hβ)
  have hcomp_eq : ((chartY γ) ∘ (chartY β).symm) ∘ ((chartY β) ∘ (chartY α).symm) =ᶠ[𝓝 (chartY α q)]
      ((chartY γ) ∘ (chartY α).symm) := by
    have hmem : chartY α q ∈ ((chartY α).symm.trans (chartY β)).source :=
      mem_chartY_trans_source_of_mem hα hβ
    filter_upwards [((chartY α).symm.trans (chartY β)).open_source.mem_nhds hmem] with u hu
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      chartY_target, Set.univ_inter, Set.mem_preimage] at hu
    simp only [Function.comp_apply, (chartY β).left_inv hu]
  have hch := fderiv_comp (𝕜 := ℂ) (chartY α q)
    (by simpa [Function.comp_apply, (chartY α).left_inv hα] using h1) h2
  rw [← hcomp_eq.fderiv_eq]
  simpa [Function.comp_apply, (chartY α).left_inv hα] using hch.symm

lemma fderiv_chartY_trans_self {α : Fin 4} {q : Quadric} :
    fderiv ℂ ((chartY α) ∘ (chartY α).symm) (chartY α q) =
      ContinuousLinearMap.id ℂ (ComplexModel 2) := by
  have hev : ((chartY α) ∘ (chartY α).symm) =ᶠ[𝓝 (chartY α q)] id :=
    Filter.Eventually.of_forall fun u => (chartY α).right_inv (Set.mem_univ u)
  rw [hev.fderiv_eq, fderiv_id]

lemma frameY_comp_frameYInv {α : Fin 4} {q : Quadric} (hα : q ∈ (chartY α).source) :
    (frameY α q).comp (frameYInv α q) = ContinuousLinearMap.id ℂ (ComplexModel 2) := by
  have hq : q ∈ (chartY (chosenChartYIdx q)).source := mem_chart_source (ComplexModel 2) q
  exact (fderiv_chartY_trans_comp hq hα hq).trans fderiv_chartY_trans_self

lemma frameYInv_comp_frameY {α : Fin 4} {q : Quadric} (hα : q ∈ (chartY α).source) :
    (frameYInv α q).comp (frameY α q) = ContinuousLinearMap.id ℂ (ComplexModel 2) := by
  have hq : q ∈ (chartY (chosenChartYIdx q)).source := mem_chart_source (ComplexModel 2) q
  exact (fderiv_chartY_trans_comp hα hq hα).trans fderiv_chartY_trans_self

lemma frameY_trans {α β : Fin 4} {q : Quadric}
    (hα : q ∈ (chartY α).source) (hβ : q ∈ (chartY β).source) :
    frameY α q = (frameY β q).comp (fderiv ℂ ((chartY β) ∘ (chartY α).symm) (chartY α q)) := by
  have hq : q ∈ (chartY (chosenChartYIdx q)).source := mem_chart_source (ComplexModel 2) q
  exact (fderiv_chartY_trans_comp hα hβ hq).symm

/-- Explicit Jacobian matrix `toMat (fderiv ℂ (chartY β ∘ (chartY α).symm) (toCM2 x y))`
when `v4Mul α β = 1` (e.g. `(α, β) = (0, 1)` or `(2, 3)`): `diag(-x⁻², 1)`. -/
lemma fderiv_chartY_trans_type1 {α β : Fin 4} (hmul : v4Mul α β = 1) {x y : ℂ} (hx : x ≠ 0) :
    toMat (fderiv ℂ ((chartY β) ∘ (chartY α).symm) (toCM2 x y)) =
      Matrix.of ![![-(x⁻¹ ^ 2), 0], ![0, 1]] := by
  have htrans : ∀ u : ComplexModel 2, u 0 ≠ 0 →
      ((chartY β) ∘ (chartY α).symm) u = toCM2 (u 0)⁻¹ (u 1) := by
    intro u hu
    change proj32 (chartX β ((chartX α).symm (embed23 u))) = _
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_1 (embed23 u) (by simpa using hu)]
    ext k; fin_cases k <;> simp
  have hopen : IsOpen { u : ComplexModel 2 | u 0 ≠ 0 } :=
    isOpen_ne.preimage ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous)
  have hev : ((chartY β) ∘ (chartY α).symm) =ᶠ[𝓝 (toCM2 x y)] fun u => toCM2 (u 0)⁻¹ (u 1) :=
    Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hx)) htrans
  let L : ComplexModel 2 →L[ℂ] ComplexModel 2 :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 2 =>
        match k with
        | 0 => (-(x⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)
        | 1 => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)
  have hfd : HasFDerivAt (fun u : ComplexModel 2 => toCM2 (u 0)⁻¹ (u 1)) L (toCM2 x y) := by
    have h0 : HasFDerivAt (fun u : ComplexModel 2 => u 0)
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap) (toCM2 x y) :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap).hasFDerivAt
    have h1 : HasFDerivAt (fun u : ComplexModel 2 => u 1)
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap) (toCM2 x y) :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap).hasFDerivAt
    have hinv : HasFDerivAt (fun u : ComplexModel 2 => (u 0)⁻¹)
        ((-(x⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)) (toCM2 x y) := by
      have hi := (hasDerivAt_inv hx).hasFDerivAt.comp (toCM2 x y) h0
      refine hi.congr_fderiv ?_
      ext v
      simp [inv_pow]; ring
    have hpi : HasFDerivAt (fun u : ComplexModel 2 => ![(u 0)⁻¹, u 1])
        (ContinuousLinearMap.pi fun k : Fin 2 =>
          match k with
          | 0 => (-(x⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
              (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)
          | 1 => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
              (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap) (toCM2 x y) := by
      rw [hasFDerivAt_pi]
      intro k
      fin_cases k
      · exact hinv
      · exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp (toCM2 x y) hpi
  rw [hev.fderiv_eq, hfd.fderiv]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [toMat, L, basis2]

/-- Explicit Jacobian matrix when `v4Mul α β = 2` (e.g. `(α, β) = (0, 2)` or `(1, 3)`):
`diag(1, -y⁻²)`. -/
lemma fderiv_chartY_trans_type2 {α β : Fin 4} (hmul : v4Mul α β = 2) {x y : ℂ} (hy : y ≠ 0) :
    toMat (fderiv ℂ ((chartY β) ∘ (chartY α).symm) (toCM2 x y)) =
      Matrix.of ![![1, 0], ![0, -(y⁻¹ ^ 2)]] := by
  have htrans : ∀ u : ComplexModel 2, u 1 ≠ 0 →
      ((chartY β) ∘ (chartY α).symm) u = toCM2 (u 0) (u 1)⁻¹ := by
    intro u hu
    change proj32 (chartX β ((chartX α).symm (embed23 u))) = _
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_2 (embed23 u) (by simpa using hu)]
    ext k; fin_cases k <;> simp
  have hopen : IsOpen { u : ComplexModel 2 | u 1 ≠ 0 } :=
    isOpen_ne.preimage ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℂ).continuous)
  have hev : ((chartY β) ∘ (chartY α).symm) =ᶠ[𝓝 (toCM2 x y)] fun u => toCM2 (u 0) (u 1)⁻¹ :=
    Filter.eventually_of_mem (hopen.mem_nhds (by simpa using hy)) htrans
  let L : ComplexModel 2 →L[ℂ] ComplexModel 2 :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 2 =>
        match k with
        | 0 => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap
        | 1 => (-(y⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap))
  have hfd : HasFDerivAt (fun u : ComplexModel 2 => toCM2 (u 0) (u 1)⁻¹) L (toCM2 x y) := by
    have h0 : HasFDerivAt (fun u : ComplexModel 2 => u 0)
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap) (toCM2 x y) :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap).hasFDerivAt
    have h1 : HasFDerivAt (fun u : ComplexModel 2 => u 1)
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap) (toCM2 x y) :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap).hasFDerivAt
    have hinv : HasFDerivAt (fun u : ComplexModel 2 => (u 1)⁻¹)
        ((-(y⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
          (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)) (toCM2 x y) := by
      have hi := (hasDerivAt_inv hy).hasFDerivAt.comp (toCM2 x y) h1
      refine hi.congr_fderiv ?_
      ext v
      simp [inv_pow]; ring
    have hpi : HasFDerivAt (fun u : ComplexModel 2 => ![u 0, (u 1)⁻¹])
        (ContinuousLinearMap.pi fun k : Fin 2 =>
          match k with
          | 0 => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
              (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap
          | 1 => (-(y⁻¹ ^ 2)) • ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
              (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)) (toCM2 x y) := by
      rw [hasFDerivAt_pi]
      intro k
      fin_cases k
      · exact h0
      · exact hinv
    exact (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp (toCM2 x y) hpi
  rw [hev.fderiv_eq, hfd.fderiv]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [toMat, L, basis2]

/-- Bundled local data extracted from a hypothetical holomorphic extension `V` of `T(Quadric)`. -/
structure ExtData where
  N : ℕ
  ρC : Fin N → Fin 4 → ℂ × ℂ → ℂ
  W : Fin N → Set Quadric
  Tmat : Fin N → Fin N → Fin 4 → ℂ × ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  Mmat : Fin N → Fin 4 → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  MmatInv : Fin N → Fin 4 → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  hW_open : ∀ i, IsOpen (W i)
  hW_cover : ∀ q : Quadric, ∃ i : Fin N, q ∈ W i
  hρ_smooth : ∀ i α, ContDiff ℝ ∞ (ρC i α)
  hρ_sum : ∀ α p, ∑ i : Fin N, ρC i α p = 1
  hρ_supp : ∀ i α p, (chartY α).symm (toCM2 p.1 p.2) ∉ W i → ρC i α =ᶠ[𝓝 p] 0
  hρ_trans1 : ∀ i α β, v4Mul α β = 1 → ∀ x y, x ≠ 0 → ρC i α (x, y) = ρC i β (x⁻¹, y)
  hρ_trans2 : ∀ i α β, v4Mul α β = 2 → ∀ x y, y ≠ 0 → ρC i α (x, y) = ρC i β (x, y⁻¹)
  hT_holo : ∀ i j α x y,
    (chartY α).symm (toCM2 x y) ∈ W i → (chartY α).symm (toCM2 x y) ∈ W j →
    ∀ r c, ContDiffAt ℂ ∞ (fun q : ℂ × ℂ × ℂ => Tmat i j α q r c) (x, y, 0)
  hT_cocycle : ∀ i j k α x y,
    (chartY α).symm (toCM2 x y) ∈ W i → (chartY α).symm (toCM2 x y) ∈ W j →
    (chartY α).symm (toCM2 x y) ∈ W k →
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (x, y, 0), Tmat i j α q * Tmat j k α q = Tmat i k α q
  hT_chart : ∀ i j α β q q',
    (chartX α).symm (toCM3 q.1 q.2.1 q.2.2) = (chartX β).symm (toCM3 q'.1 q'.2.1 q'.2.2) →
    Tmat i j α q = Tmat i j β q'
  hM_holo : ∀ i α x y,
    (chartY α).symm (toCM2 x y) ∈ W i →
    ∀ r c, ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => Mmat i α p r c) (x, y)
  hMinv_holo : ∀ i α x y,
    (chartY α).symm (toCM2 x y) ∈ W i →
    ∀ r c, ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => MmatInv i α p r c) (x, y)
  hMinv_mul : ∀ i α x y,
    (chartY α).symm (toCM2 x y) ∈ W i → MmatInv i α (x, y) * Mmat i α (x, y) = 1
  hM_mul_inv : ∀ i α x y,
    (chartY α).symm (toCM2 x y) ∈ W i → Mmat i α (x, y) * MmatInv i α (x, y) = 1
  hTM : ∀ i j α x y,
    (chartY α).symm (toCM2 x y) ∈ W i → (chartY α).symm (toCM2 x y) ∈ W j →
    Tmat i j α (x, y, 0) * Mmat j α (x, y) = Mmat i α (x, y)
  hM_trans1 : ∀ i α β, v4Mul α β = 1 → ∀ x y, x ≠ 0 →
    (chartY α).symm (toCM2 x y) ∈ W i →
    Mmat i α (x, y) = Mmat i β (x⁻¹, y) * Matrix.of ![![-(x⁻¹ ^ 2), 0], ![0, 1]]
  hM_trans2 : ∀ i α β, v4Mul α β = 2 → ∀ x y, y ≠ 0 →
    (chartY α).symm (toCM2 x y) ∈ W i →
    Mmat i α (x, y) = Mmat i β (x, y⁻¹) * Matrix.of ![![1, 0], ![0, -(y⁻¹ ^ 2)]]

/-- Helper: `(chartY α).symm` is `ContMDiff 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 2) ω`. -/
lemma contMDiff_chartY_symm (α : Fin 4) :
    ContMDiff 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 2) ω (chartY α).symm := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨(chartY α).continuousOn_symm.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ u)), ?_⟩
  simp only [mfld_simps]
  have hq : (chartY α).symm u ∈ (chartY α).source :=
    (chartY α).map_target (Set.mem_univ u)
  have hq' : (chartY α).symm u ∈ (chartAt (ComplexModel 2) ((chartY α).symm u)).source :=
    mem_chart_source _ _
  have hmem : u ∈ ((chartY α).symm.trans (chartY (chosenChartYIdx ((chartY α).symm u)))).source := by
    have hu' := mem_chartY_trans_source_of_mem hq hq'
    simpa [(chartY α).right_inv (Set.mem_univ u)] using hu'
  exact (chartY_trans_contDiffAt α (chosenChartYIdx ((chartY α).symm u)) hmem).contDiffWithinAt

/-- Helper: `(chartX α).symm` is `ContMDiff 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 3) ω`. -/
lemma contMDiff_chartX_symm (α : Fin 4) :
    ContMDiff 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 3) ω (chartX α).symm := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨(chartX α).continuousOn_symm.continuousAt
    (by rw [chartX_target]; exact isOpen_univ.mem_nhds (Set.mem_univ u)), ?_⟩
  simp only [mfld_simps]
  have hP' : (chartX α).symm u ∈ (chartAt (ComplexModel 3) ((chartX α).symm u)).source :=
    mem_chart_source _ _
  have hmem : u ∈ ((chartX α).symm.trans (chartX (chosenChartIdx ((chartX α).symm u)))).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      chartX_target, Set.univ_inter, Set.mem_preimage]
    exact hP'
  exact ((contDiffOn_chartX_trans α (chosenChartIdx ((chartX α).symm u))).contDiffAt
    (((chartX α).symm.trans (chartX (chosenChartIdx ((chartX α).symm u)))).open_source.mem_nhds hmem)).contDiffWithinAt

/-- Helper: `(chartY α).symm` is `ContMDiff 𝓘(ℝ, ComplexModel 2) 𝓘(ℝ, ComplexModel 2) ∞`. -/
lemma contMDiff_chartY_symm_real (α : Fin 4) :
    ContMDiff 𝓘(ℝ, ComplexModel 2) 𝓘(ℝ, ComplexModel 2) ∞ (chartY α).symm := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨(chartY α).continuousOn_symm.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ u)), ?_⟩
  simp only [mfld_simps]
  have hq : (chartY α).symm u ∈ (chartY α).source :=
    (chartY α).map_target (Set.mem_univ u)
  have hq' : (chartY α).symm u ∈ (chartAt (ComplexModel 2) ((chartY α).symm u)).source :=
    mem_chart_source _ _
  have hmem : u ∈ ((chartY α).symm.trans (chartY (chosenChartYIdx ((chartY α).symm u)))).source := by
    have hu' := mem_chartY_trans_source_of_mem hq hq'
    simpa [(chartY α).right_inv (Set.mem_univ u)] using hu'
  have hC := chartY_trans_contDiffAt α (chosenChartYIdx ((chartY α).symm u)) hmem
  exact ((hC.restrict_scalars ℝ).of_le le_top).contDiffWithinAt

/-- Helper: `ℂ × ℂ → ComplexModel 2` as a pair function. -/
private abbrev toCM2C (p : ℂ × ℂ) : ComplexModel 2 := toCM2 p.1 p.2

private lemma contDiff_toCM2C_C : ContDiff ℂ ∞ toCM2C := by
  let hlin : ℂ × ℂ →L[ℂ] ComplexModel 2 :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 2 =>
        match k with
        | 0 => ContinuousLinearMap.fst ℂ ℂ ℂ
        | 1 => ContinuousLinearMap.snd ℂ ℂ ℂ)
  have heq : toCM2C = fun p => hlin p := by
    funext p; ext k; fin_cases k <;> simp [toCM2C, toCM2, hlin]
  rw [heq]
  exact hlin.contDiff.of_le le_top

private lemma contDiff_toCM2C_R : ContDiff ℝ ∞ toCM2C :=
  contDiff_toCM2C_C.restrict_scalars ℝ

/-- Helper: `ℂ × ℂ × ℂ → ComplexModel 3` as a triple function. -/
private abbrev toCM3C (q : ℂ × ℂ × ℂ) : ComplexModel 3 := toCM3 q.1 q.2.1 q.2.2

private lemma contDiff_toCM3C_C : ContDiff ℂ ∞ toCM3C := by
  let hlin : ℂ × ℂ × ℂ →L[ℂ] ComplexModel 3 :=
    (EuclideanSpace.equiv (Fin 3) ℂ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 3 =>
        match k with
        | 0 => ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
        | 1 => (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
        | 2 => (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))
  have heq : toCM3C = fun q => hlin q := by
    funext q; ext k; fin_cases k <;> simp [toCM3C, toCM3, hlin]
  rw [heq]
  exact hlin.contDiff.of_le le_top

private lemma chartY_symm_eq_type1 {α β : Fin 4} (hmul : v4Mul α β = 1)
    (x y : ℂ) (hx : x ≠ 0) :
    (chartY α).symm (toCM2 x y) = (chartY β).symm (toCM2 x⁻¹ y) := by
  have hq_mem : (chartY α).symm (toCM2 x y) ∈ (chartY β).source := by
    change (chartX α).symm (embed23 (toCM2 x y)) ∈ (chartX β).source
    have hsrc : embed23 (toCM2 x y) ∈ ((chartX α).symm.trans (chartX β)).source := by
      rw [mem_chartX_trans_source, hmul]
      simpa [v4, vec0] using hx
    exact hsrc.2
  have htr : chartY β ((chartY α).symm (toCM2 x y)) = toCM2 x⁻¹ y := by
    change proj32 (chartX β ((chartX α).symm (embed23 (toCM2 x y)))) = toCM2 x⁻¹ y
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_1 (embed23 (toCM2 x y)) (by simpa using hx)]
    ext k; fin_cases k <;> simp
  rw [← htr, (chartY β).left_inv hq_mem]

private lemma chartY_symm_eq_type2 {α β : Fin 4} (hmul : v4Mul α β = 2)
    (x y : ℂ) (hy : y ≠ 0) :
    (chartY α).symm (toCM2 x y) = (chartY β).symm (toCM2 x y⁻¹) := by
  have hq_mem : (chartY α).symm (toCM2 x y) ∈ (chartY β).source := by
    change (chartX α).symm (embed23 (toCM2 x y)) ∈ (chartX β).source
    have hsrc : embed23 (toCM2 x y) ∈ ((chartX α).symm.trans (chartX β)).source := by
      rw [mem_chartX_trans_source, hmul]
      simpa [v4, vec0] using hy
    exact hsrc.2
  have htr : chartY β ((chartY α).symm (toCM2 x y)) = toCM2 x y⁻¹ := by
    change proj32 (chartX β ((chartX α).symm (embed23 (toCM2 x y)))) = toCM2 x y⁻¹
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_2 (embed23 (toCM2 x y)) (by simpa using hy)]
    ext k; fin_cases k <;> simp
  rw [← htr, (chartY β).left_inv hq_mem]

/-- Holomorphicity of a 2×2 left-inverse matrix function from Cramer's formula. -/
private lemma contDiffAt_matInv_of_mul_eq_one
    {A B : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p₀ : ℂ × ℂ}
    (hA : ∀ r c, ContDiffAt ℂ ∞ (fun p => A p r c) p₀)
    (hmul : ∀ᶠ p in 𝓝 p₀, B p * A p = 1) (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun p => B p r c) p₀ := by
  have hdet_ne : ∀ {M N : Matrix (Fin 2) (Fin 2) ℂ}, N * M = 1 →
      M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    intro M N hNM
    have h1 := congrArg Matrix.det hNM
    rw [Matrix.det_mul, Matrix.det_one] at h1
    have hd : Matrix.det M ≠ 0 := right_ne_zero_of_mul_eq_one h1
    simpa [Matrix.det_fin_two] using hd
  have hinv_eq : ∀ {M N : Matrix (Fin 2) (Fin 2) ℂ}, N * M = 1 →
      N r c =
        (match r, c with
         | 0, 0 => M 1 1
         | 0, 1 => -M 0 1
         | 1, 0 => -M 1 0
         | 1, 1 => M 0 0) /
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    intro M N hNM
    have h00 := congrFun (congrFun hNM 0) 0
    have h01 := congrFun (congrFun hNM 0) 1
    have h10 := congrFun (congrFun hNM 1) 0
    have h11 := congrFun (congrFun hNM 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    have hd := hdet_ne hNM
    fin_cases r <;> fin_cases c
    · change N 0 0 = M 1 1 / (M 0 0 * M 1 1 - M 0 1 * M 1 0)
      rw [eq_div_iff hd]; linear_combination M 1 1 * h00 - M 1 0 * h01
    · change N 0 1 = (-M 0 1) / (M 0 0 * M 1 1 - M 0 1 * M 1 0)
      rw [eq_div_iff hd]; linear_combination M 0 0 * h01 - M 0 1 * h00
    · change N 1 0 = (-M 1 0) / (M 0 0 * M 1 1 - M 0 1 * M 1 0)
      rw [eq_div_iff hd]; linear_combination M 1 1 * h10 - M 1 0 * h11
    · change N 1 1 = M 0 0 / (M 0 0 * M 1 1 - M 0 1 * M 1 0)
      rw [eq_div_iff hd]; linear_combination M 0 0 * h11 - M 0 1 * h10
  have hden_cd := ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hnum_cd : ContDiffAt ℂ ∞ (fun p =>
      match r, c with
      | 0, 0 => A p 1 1
      | 0, 1 => -A p 0 1
      | 1, 0 => -A p 1 0
      | 1, 1 => A p 0 0) p₀ := by
    fin_cases r <;> fin_cases c
    · exact hA 1 1
    · exact (hA 0 1).neg
    · exact (hA 1 0).neg
    · exact hA 0 0
  exact (hnum_cd.div hden_cd (hdet_ne hmul.self_of_nhds)).congr_of_eventuallyEq
    (hmul.mono fun _ hp => hinv_eq hp)

private lemma holo_frame_section_aux (α : Fin 4) (x y : ℂ) (c : Fin 2) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) ((𝓘(ℂ, ComplexModel 2)).prod (𝓘(ℂ, ComplexModel 2))) ∞
      (fun p : ℂ × ℂ =>
        (TotalSpace.mk ((chartY α).symm (toCM2C p))
          (frameY α ((chartY α).symm (toCM2C p)) (basis2 c)) :
          TangentBundle 𝓘(ℂ, ComplexModel 2) Quadric)) (x, y) := by
  let q₀ : Quadric := (chartY α).symm (toCM2 x y)
  let fY : ℂ × ℂ → Quadric := fun p => (chartY α).symm (toCM2C p)
  have hfY_mdiff : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ComplexModel 2) ∞ fY :=
    ((contMDiff_chartY_symm α).of_le le_top).comp contDiff_toCM2C_C.contMDiff
  rw [contMDiffAt_totalSpace]
  refine ⟨hfY_mdiff (x, y), ?_⟩
  let β₀ : Fin 4 := chosenChartYIdx q₀
  have hq₀β : q₀ ∈ (chartY β₀).source := mem_chart_source (ComplexModel 2) q₀
  have hq₀α : q₀ ∈ (chartY α).source := (chartY α).map_target (Set.mem_univ _)
  have hmem0 : toCM2 x y ∈ ((chartY α).symm.trans (chartY β₀)).source := by
    have := mem_chartY_trans_source_of_mem hq₀α hq₀β
    simpa [q₀, (chartY α).right_inv (Set.mem_univ _)] using this
  have htrans_cd : ContDiffAt ℂ ∞ ((chartY β₀) ∘ (chartY α).symm) (toCM2 x y) :=
    (chartY_trans_contDiffAt α β₀ hmem0).of_le le_top
  have hfd_cd : ContDiffAt ℂ ∞
      (fun p : ℂ × ℂ => fderiv ℂ ((chartY β₀) ∘ (chartY α).symm) (toCM2C p) (basis2 c)) (x, y) := by
    have h1 : ContDiffAt ℂ ∞ (fderiv ℂ ((chartY β₀) ∘ (chartY α).symm)) (toCM2 x y) :=
      htrans_cd.fderiv_right (m := (∞ : WithTop ℕ∞)) le_rfl
    exact ((ContinuousLinearMap.apply ℂ (ComplexModel 2) (basis2 c)).contDiff.contDiffAt.comp
      (toCM2 x y) h1).comp (x, y) contDiff_toCM2C_C.contDiffAt
  have hev : (fun p : ℂ × ℂ =>
      (trivializationAt (ComplexModel 2) (TangentSpace 𝓘(ℂ, ComplexModel 2)) q₀
        (TotalSpace.mk (fY p) (frameY α (fY p) (basis2 c)))).2) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℂ ((chartY β₀) ∘ (chartY α).symm) (toCM2C p) (basis2 c) := by
    have hopen : IsOpen ((chartY β₀).source.preimage fY) :=
      (chartY β₀).open_source.preimage hfY_mdiff.continuous
    filter_upwards [hopen.mem_nhds hq₀β] with p hpβ
    have hpα : fY p ∈ (chartY α).source := (chartY α).map_target (Set.mem_univ _)
    have hpq : fY p ∈ (chartY (chosenChartYIdx (fY p))).source := mem_chart_source _ _
    simp only [TangentBundle.trivializationAt_apply, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, fderivWithin_univ]
    change fderiv ℂ ((chartY β₀) ∘ (chartY (chosenChartYIdx (fY p))).symm)
        (chartY (chosenChartYIdx (fY p)) (fY p)) (frameY α (fY p) (basis2 c)) = _
    have hcomp := fderiv_chartY_trans_comp hpα hpq hpβ
    have hval : chartY α (fY p) = toCM2C p := (chartY α).right_inv (Set.mem_univ _)
    have hcomp_v := congrArg (fun L : ComplexModel 2 →L[ℂ] ComplexModel 2 => L (basis2 c)) hcomp
    simp only [ContinuousLinearMap.comp_apply, hval] at hcomp_v
    have hfr_eq : frameY α (fY p) =
        fderiv ℂ ((chartY (chosenChartYIdx (fY p))) ∘ (chartY α).symm) (toCM2C p) := by
      unfold frameY; rw [hval]; rfl
    rw [hfr_eq]
    exact hcomp_v
  exact (contMDiffAt_iff_contDiffAt.mpr hfd_cd).congr_of_eventuallyEq hev

section WithBundle

open scoped Classical

variable {U : TopologicalSpace.Opens CP3} (hYU : Quadric ⊆ (U : Set CP3))
  {E : U → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace (ComplexModel 2) E)]
  [FiberBundle (ComplexModel 2) E] [VectorBundle ℂ (ComplexModel 2) E]
  [ContMDiffVectorBundle ω (ComplexModel 2) E 𝓘(ℂ, ComplexModel 3)]

private lemma holo_Tmat_aux
    (triv_i triv_j : Trivialization (ComplexModel 2) (π (ComplexModel 2) E))
    [MemTrivializationAtlas triv_i] [MemTrivializationAtlas triv_j]
    (α : Fin 4) (x y : ℂ)
    (hi : (⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩ : U) ∈ triv_i.baseSet)
    (hj : (⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩ : U) ∈ triv_j.baseSet)
    (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ × ℂ =>
      (if hP : (chartX α).symm (toCM3C q) ∈ (U : Set CP3) then
        toMat ((triv_j.coordChangeL ℂ triv_i ⟨(chartX α).symm (toCM3C q), hP⟩).toContinuousLinearMap)
      else 0) r c) (x, y, 0) := by
  let fCP3 : ℂ × ℂ × ℂ → CP3 := fun q => (chartX α).symm (toCM3C q)
  have hfCP3_cont : Continuous fCP3 :=
    (chartX α).continuousOn_symm.comp_continuous contDiff_toCM3C_C.continuous (fun _ => by
      rw [chartX_target]; exact Set.mem_univ _)
  have hfCP3_mdiff : ContMDiff 𝓘(ℂ, ℂ × ℂ × ℂ) 𝓘(ℂ, ComplexModel 3) ∞ fCP3 :=
    ((contMDiff_chartX_symm α).of_le le_top).comp contDiff_toCM3C_C.contMDiff
  have h0U : fCP3 (x, y, 0) ∈ (U : Set CP3) := hYU ((chartY α).symm (toCM2 x y)).property
  let u0 : U := ⟨fCP3 (x, y, 0), h0U⟩
  let fU : ℂ × ℂ × ℂ → U := fun q =>
    if hq : fCP3 q ∈ (U : Set CP3) then ⟨fCP3 q, hq⟩ else u0
  have hfU0 : fU (x, y, 0) = u0 := dif_pos h0U
  have hfU_ev : (fun q => (fU q).val) =ᶠ[𝓝 (x, y, 0)] fCP3 := by
    filter_upwards [(U.isOpen.preimage hfCP3_cont).mem_nhds h0U] with q hq
    have hq' : fCP3 q ∈ (U : Set CP3) := hq
    simp only [fU, dif_pos hq']
  have hfU_mdiff : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × ℂ) 𝓘(ℂ, ComplexModel 3) ∞ fU (x, y, 0) := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (hfCP3_mdiff (x, y, 0)).congr_of_eventuallyEq hfU_ev
  have hcc : ContMDiffAt 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 2 →L[ℂ] ComplexModel 2) ∞
      (fun b : U => (triv_j.coordChangeL ℂ triv_i b : ComplexModel 2 →L[ℂ] ComplexModel 2))
      (fU (x, y, 0)) := by
    rw [hfU0]
    exact (contMDiffAt_coordChangeL (n := ω) (e := triv_j) (e' := triv_i) hj hi).of_le le_top
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × ℂ) 𝓘(ℂ, ℂ) ∞
      (fun q => matEntryCLM r c (triv_j.coordChangeL ℂ triv_i (fU q))) (x, y, 0) :=
    (matEntryCLM r c).contDiff.contMDiff.contMDiffAt.comp (x, y, 0) (hcc.comp (x, y, 0) hfU_mdiff)
  have hdiff_aux : ContDiffAt ℂ ∞
      (fun q => matEntryCLM r c (triv_j.coordChangeL ℂ triv_i (fU q))) (x, y, 0) :=
    contMDiffAt_iff_contDiffAt.mp hcomp
  refine hdiff_aux.congr_of_eventuallyEq ?_
  filter_upwards [(U.isOpen.preimage hfCP3_cont).mem_nhds h0U] with q hq
  have hq' : fCP3 q ∈ (U : Set CP3) := hq
  simp only [fU, fCP3, dif_pos hq', matEntryCLM_apply]

omit [ContMDiffVectorBundle ω (ComplexModel 2) E 𝓘(ℂ, ComplexModel 3)] in
private lemma cocycle_Tmat_aux
    (triv_i triv_j triv_k : Trivialization (ComplexModel 2) (π (ComplexModel 2) E))
    [MemTrivializationAtlas triv_i] [MemTrivializationAtlas triv_j] [MemTrivializationAtlas triv_k]
    (α : Fin 4) (x y : ℂ)
    (hi : (⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩ : U) ∈ triv_i.baseSet)
    (hj : (⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩ : U) ∈ triv_j.baseSet)
    (hk : (⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩ : U) ∈ triv_k.baseSet) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (x, y, 0),
      (if hP : (chartX α).symm (toCM3C q) ∈ (U : Set CP3) then
        toMat ((triv_j.coordChangeL ℂ triv_i ⟨(chartX α).symm (toCM3C q), hP⟩).toContinuousLinearMap)
      else 0) *
      (if hP : (chartX α).symm (toCM3C q) ∈ (U : Set CP3) then
        toMat ((triv_k.coordChangeL ℂ triv_j ⟨(chartX α).symm (toCM3C q), hP⟩).toContinuousLinearMap)
      else 0) =
      (if hP : (chartX α).symm (toCM3C q) ∈ (U : Set CP3) then
        toMat ((triv_k.coordChangeL ℂ triv_i ⟨(chartX α).symm (toCM3C q), hP⟩).toContinuousLinearMap)
      else 0) := by
  let fCP3 : ℂ × ℂ × ℂ → CP3 := fun q => (chartX α).symm (toCM3C q)
  have hfCP3_cont : Continuous fCP3 :=
    (chartX α).continuousOn_symm.comp_continuous contDiff_toCM3C_C.continuous (fun _ => by
      rw [chartX_target]; exact Set.mem_univ _)
  let Ω : Set CP3 := Subtype.val '' (triv_i.baseSet ∩ triv_j.baseSet ∩ triv_k.baseSet)
  have hΩ_open : IsOpen Ω :=
    U.isOpen.isOpenMap_subtype_val _ ((triv_i.open_baseSet.inter triv_j.open_baseSet).inter triv_k.open_baseSet)
  have h0Ω : fCP3 (x, y, 0) ∈ Ω :=
    ⟨⟨((chartY α).symm (toCM2 x y)).val, hYU ((chartY α).symm (toCM2 x y)).property⟩, ⟨⟨hi, hj⟩, hk⟩, rfl⟩
  filter_upwards [(hΩ_open.preimage hfCP3_cont).mem_nhds h0Ω] with q hq
  rcases hq with ⟨u, ⟨⟨hui, huj⟩, huk⟩, huq⟩
  have hqU : fCP3 q ∈ (U : Set CP3) := huq ▸ u.property
  have hu_eq : (⟨fCP3 q, hqU⟩ : U) = u := Subtype.ext huq.symm
  simp only [fCP3, dif_pos hqU, hu_eq]
  rw [← toMat_comp]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have h1 := triv_k.coordChangeL_apply' (R := ℂ) triv_j ⟨huk, huj⟩ v
  have h2 := triv_j.coordChangeL_apply' (R := ℂ) triv_i ⟨huj, hui⟩ (triv_k.coordChangeL ℂ triv_j u v)
  have h3 := triv_k.coordChangeL_apply' (R := ℂ) triv_i ⟨huk, hui⟩ v
  rw [h2, h1, h3]
  set z : TotalSpace (ComplexModel 2) E := triv_k.toOpenPartialHomeomorph.symm (u, v)
  have hz_proj : z.proj = u := triv_k.proj_symm_apply (triv_k.mem_target.mpr huk)
  have hz_src : z ∈ triv_j.source := triv_j.mem_source.mpr (hz_proj.symm ▸ huj)
  have hp : (u, (triv_j z).2) = triv_j z :=
    Prod.ext (by rw [triv_j.coe_fst hz_src, hz_proj]) rfl
  rw [hp]
  exact congrArg (fun w => (triv_i w).2) (triv_j.toOpenPartialHomeomorph.left_inv hz_src)

private lemma holo_Mmat_aux
    [IsManifold 𝓘(ℂ, ComplexModel 2) 1 Quadric]
    (triv_i : Trivialization (ComplexModel 2) (π (ComplexModel 2) E))
    [MemTrivializationAtlas triv_i]
    (inc : C(Quadric, U)) (hinc_eq : ∀ q : Quadric, (inc q).val = q.val)
    (e : ∀ y : Quadric,
      TangentSpace 𝓘(ℂ, ComplexModel 2) y ≃L[ℂ] (Bundle.Pullback inc E) y)
    (he_fwd : ContMDiff (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2))
      (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) ω
      (fun p : TangentBundle 𝓘(ℂ, ComplexModel 2) Quadric =>
        (TotalSpace.mk p.1 (e p.1 p.2) :
          TotalSpace (ComplexModel 2) (Bundle.Pullback inc E))))
    (α : Fin 4) (x y : ℂ)
    (hi : inc ((chartY α).symm (toCM2 x y)) ∈ triv_i.baseSet)
    (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ =>
      let q := (chartY α).symm (toCM2C p)
      (toMat (if hq : inc q ∈ triv_i.baseSet then
        (triv_i.continuousLinearEquivAt ℂ (inc q) hq).toContinuousLinearMap.comp
          ((e q).toContinuousLinearMap.comp (frameY α q))
      else 0)) r c) (x, y) := by
  let q₀ : Quadric := (chartY α).symm (toCM2 x y)
  let fY : ℂ × ℂ → Quadric := fun p => (chartY α).symm (toCM2C p)
  have hfY_mdiff : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ComplexModel 2) ∞ fY :=
    ((contMDiff_chartY_symm α).of_le le_top).comp contDiff_toCM2C_C.contMDiff
  have hsec_mdiff := holo_frame_section_aux α x y c
  have hpb_mdiff : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) ((𝓘(ℂ, ComplexModel 2)).prod (𝓘(ℂ, ComplexModel 2))) ∞
      (fun p => (TotalSpace.mk (fY p) (e (fY p) (frameY α (fY p) (basis2 c))) :
        TotalSpace (ComplexModel 2) (Bundle.Pullback inc E))) (x, y) :=
    (he_fwd.of_le le_top).contMDiffAt.comp (x, y) hsec_mdiff
  have htriv0_mdiff : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ComplexModel 2) ∞
      (fun p => (trivializationAt (ComplexModel 2) E (inc q₀)
        ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩).2) (x, y) :=
    (contMDiffAt_totalSpace.mp hpb_mdiff).2
  have hinc_mdiff : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ComplexModel 3) ∞ (fun p => inc (fY p)) (x, y) := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    have hval : (Subtype.val ∘ fun p => inc (fY p)) = fun p => (chartX α).symm (embed23 (toCM2C p)) := by
      funext p; exact hinc_eq (fY p)
    rw [hval]
    exact ((contMDiff_chartX_symm α).of_le le_top).contMDiffAt.comp (x, y)
      (embed23.contDiff.contMDiff.contMDiffAt.comp (x, y) contDiff_toCM2C_C.contMDiff.contMDiffAt)
  have hcc : ContMDiffAt 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 2 →L[ℂ] ComplexModel 2) ∞
      (fun b : U => ((trivializationAt (ComplexModel 2) E (inc q₀)).coordChangeL ℂ triv_i b :
        ComplexModel 2 →L[ℂ] ComplexModel 2)) (inc q₀) :=
    (contMDiffAt_coordChangeL (n := ω)
      (e := trivializationAt (ComplexModel 2) E (inc q₀)) (e' := triv_i)
      (mem_baseSet_trivializationAt _ _ _) hi).of_le le_top
  have hvec_mdiff : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ComplexModel 2) ∞
      (fun p => ((trivializationAt (ComplexModel 2) E (inc q₀)).coordChangeL ℂ triv_i (inc (fY p)))
        ((trivializationAt (ComplexModel 2) E (inc q₀)
          ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩).2)) (x, y) :=
    (hcc.comp (x, y) hinc_mdiff).clm_apply htriv0_mdiff
  have hcoord_cd : ContDiffAt ℂ ∞
      (fun p => (((trivializationAt (ComplexModel 2) E (inc q₀)).coordChangeL ℂ triv_i (inc (fY p)))
        ((trivializationAt (ComplexModel 2) E (inc q₀)
          ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩).2)) r) (x, y) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contDiff_cm_coord r).of_le le_top).contMDiff.contMDiffAt.comp (x, y) hvec_mdiff)
  refine hcoord_cd.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((inc ⁻¹' triv_i.baseSet ∩
      (inc ⁻¹' (trivializationAt (ComplexModel 2) E (inc q₀)).baseSet)).preimage fY) :=
    ((triv_i.open_baseSet.preimage inc.continuous).inter
      ((trivializationAt (ComplexModel 2) E (inc q₀)).open_baseSet.preimage inc.continuous)).preimage
      hfY_mdiff.continuous
  filter_upwards [hopen.mem_nhds ⟨hi, mem_baseSet_trivializationAt _ _ _⟩] with p ⟨hpi, hp0⟩
  have hpi' : inc (fY p) ∈ triv_i.baseSet := hpi
  have hM_eq : (if hq : inc (fY p) ∈ triv_i.baseSet then
      (triv_i.continuousLinearEquivAt ℂ (inc (fY p)) hq).toContinuousLinearMap.comp
        ((e (fY p)).toContinuousLinearMap.comp (frameY α (fY p)))
    else 0) (basis2 c) =
      (triv_i.continuousLinearEquivAt ℂ (inc (fY p)) hpi') (e (fY p) (frameY α (fY p) (basis2 c))) := by
    simp only [dif_pos hpi']; rfl
  change ((if hq : inc (fY p) ∈ triv_i.baseSet then
      (triv_i.continuousLinearEquivAt ℂ (inc (fY p)) hq).toContinuousLinearMap.comp
        ((e (fY p)).toContinuousLinearMap.comp (frameY α (fY p)))
    else 0) (basis2 c)) r =
    (((trivializationAt (ComplexModel 2) E (inc q₀)).coordChangeL ℂ triv_i (inc (fY p)))
      ((trivializationAt (ComplexModel 2) E (inc q₀)
        ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩).2)) r
  refine congrArg (fun v : ComplexModel 2 => v r) ?_
  symm
  rw [hM_eq]
  have hcc_eq := (trivializationAt (ComplexModel 2) E (inc q₀)).coordChangeL_apply' (R := ℂ) triv_i
    ⟨hp0, hpi⟩ ((trivializationAt (ComplexModel 2) E (inc q₀)
      ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩).2)
  rw [hcc_eq]
  set z : TotalSpace (ComplexModel 2) E := ⟨inc (fY p), e (fY p) (frameY α (fY p) (basis2 c))⟩
  have hz_src : z ∈ (trivializationAt (ComplexModel 2) E (inc q₀)).source :=
    (trivializationAt (ComplexModel 2) E (inc q₀)).mem_source.mpr hp0
  have hp : (inc (fY p), (trivializationAt (ComplexModel 2) E (inc q₀) z).2) =
      trivializationAt (ComplexModel 2) E (inc q₀) z :=
    Prod.ext ((trivializationAt (ComplexModel 2) E (inc q₀)).coe_fst hz_src).symm rfl
  rw [hp]
  exact congrArg (fun w => (triv_i w).2)
    ((trivializationAt (ComplexModel 2) E (inc q₀)).toOpenPartialHomeomorph.left_inv hz_src)

end WithBundle

/-- Extract `Nonempty ExtData` from any holomorphic extension `V` of `T(Quadric)` over an open
neighborhood `U ⊇ Quadric` in `CP3`. -/
theorem exists_extData
    (U : TopologicalSpace.Opens CP3) (hYU : Quadric ⊆ (U : Set CP3))
    (V : HolomorphicVectorBundle U (H := ComplexModel 3) (ComplexModel 2))
    (hRestrict : RestrictsToTangentBundle Quadric U hYU V) : Nonempty ExtData := by
  classical
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) 1 Quadric := IsManifold.of_le (n := ω) le_top
  let _ := V.addCommMonoid
  let _ := V.module
  let _ := V.fiberTopology
  let _ := V.totalSpaceTopology
  let _ := V.fiberBundle
  let _ := V.vectorBundle
  let _ := V.contMDiffVectorBundle
  let _ : CompactSpace Quadric := isCompact_iff_compactSpace.mp isCompact_quadric
  let inc : C(Quadric, U) :=
    ⟨fun y => ⟨y.val, hYU y.property⟩,
      continuous_subtype_val.subtype_mk (fun y : Quadric => hYU y.property)⟩
  -- Step 1: Extract a finite trivializing cover of `Quadric`
  have hcov_all : (Set.univ : Set Quadric) ⊆
      ⋃ q : Quadric, inc ⁻¹' (trivializationAt (ComplexModel 2) V.fiber (inc q)).baseSet := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, mem_baseSet_trivializationAt (ComplexModel 2) V.fiber (inc q)⟩
  have hfin_cov := isCompact_univ.elim_finite_subcover
    (fun q : Quadric => inc ⁻¹' (trivializationAt (ComplexModel 2) V.fiber (inc q)).baseSet)
    (fun q => (trivializationAt (ComplexModel 2) V.fiber (inc q)).open_baseSet.preimage inc.continuous)
    hcov_all
  let Sfin : Finset Quadric := Classical.choose hfin_cov
  have hSfin : (Set.univ : Set Quadric) ⊆
      ⋃ q ∈ Sfin, inc ⁻¹' (trivializationAt (ComplexModel 2) V.fiber (inc q)).baseSet :=
    Classical.choose_spec hfin_cov
  let N : ℕ := Sfin.card
  let enumQ : Fin N ≃ Sfin := Sfin.equivFin.symm
  let triv : Fin N → Trivialization (ComplexModel 2) (π (ComplexModel 2) V.fiber) :=
    fun i => trivializationAt (ComplexModel 2) V.fiber (inc (enumQ i).val)
  have htriv_atlas : ∀ i : Fin N, MemTrivializationAtlas (triv i) := fun _ => inferInstance
  let W : Fin N → Set Quadric := fun i => inc ⁻¹' (triv i).baseSet
  have hW_open : ∀ i, IsOpen (W i) := fun i => (triv i).open_baseSet.preimage inc.continuous
  have hW_cover : ∀ q : Quadric, ∃ i : Fin N, q ∈ W i := by
    intro q
    have hq := hSfin (Set.mem_univ q)
    simp only [Set.mem_iUnion] at hq
    rcases hq with ⟨q', hq'S, hqin⟩
    refine ⟨enumQ.symm ⟨q', hq'S⟩, ?_⟩
    simpa [W, triv, Equiv.apply_symm_apply] using hqin
  -- Step 2: Smooth partition of unity on `Quadric` subordinate to `{W i}`
  have hW_union : (Set.univ : Set Quadric) ⊆ ⋃ i : Fin N, W i := fun q _ =>
    Set.mem_iUnion.mpr (hW_cover q)
  have hPOU_ex := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, ComplexModel 2)) (M := Quadric) (s := Set.univ) isClosed_univ W hW_open hW_union
  let ρ : SmoothPartitionOfUnity (Fin N) 𝓘(ℝ, ComplexModel 2) Quadric Set.univ :=
    Classical.choose hPOU_ex
  have hρ_sub : ρ.IsSubordinate W := Classical.choose_spec hPOU_ex
  let ρC : Fin N → Fin 4 → ℂ × ℂ → ℂ := fun i α p =>
    ((ρ i ((chartY α).symm (toCM2C p)) : ℝ) : ℂ)
  have hρ_smooth : ∀ i α, ContDiff ℝ ∞ (ρC i α) := fun i α =>
    Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp
      ((ρ i).contMDiff.comp ((contMDiff_chartY_symm_real α).comp contDiff_toCM2C_R.contMDiff)))
  have hρ_sum : ∀ α p, ∑ i : Fin N, ρC i α p = 1 := by
    intro α p
    have h1 : ∑ᶠ i : Fin N, ρ i ((chartY α).symm (toCM2C p)) = 1 :=
      ρ.sum_eq_one (Set.mem_univ _)
    rw [finsum_eq_sum_of_fintype] at h1
    have h2 : (∑ i : Fin N, ρC i α p) = ((∑ i : Fin N, ρ i ((chartY α).symm (toCM2C p)) : ℝ) : ℂ) := by
      simp [ρC]
    rw [h2, h1, Complex.ofReal_one]
  have hρ_supp : ∀ i α p, (chartY α).symm (toCM2 p.1 p.2) ∉ W i → ρC i α =ᶠ[𝓝 p] 0 := by
    intro i α p hp
    have hnt : (chartY α).symm (toCM2C p) ∉ tsupport (ρ i) := fun h => hp (hρ_sub i h)
    have hopen : IsOpen ((tsupport (ρ i))ᶜ) := (isClosed_tsupport _).isOpen_compl
    have hcont : Continuous (fun q : ℂ × ℂ => (chartY α).symm (toCM2C q)) :=
      (chartY α).continuousOn_symm.comp_continuous contDiff_toCM2C_R.continuous (fun _ => Set.mem_univ _)
    filter_upwards [(hopen.preimage hcont).mem_nhds hnt] with q hq
    simp [ρC, image_eq_zero_of_notMem_tsupport hq]
  -- Step 3: Transition matrices `Tmat` and frame matrices `Mmat`, `MmatInv`
  let Tmat_pt : Fin N → Fin N → CP3 → Matrix (Fin 2) (Fin 2) ℂ := fun i j P =>
    if hP : P ∈ (U : Set CP3) then
      toMat ((triv j).coordChangeL ℂ (triv i) ⟨P, hP⟩).toContinuousLinearMap
    else 0
  let Tmat : Fin N → Fin N → Fin 4 → ℂ × ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j α q => Tmat_pt i j ((chartX α).symm (toCM3C q))
  rcases hRestrict with ⟨e, he_fwd, _⟩
  let M_CLM : Fin N → Fin 4 → ℂ × ℂ → (ComplexModel 2 →L[ℂ] ComplexModel 2) := fun i α p =>
    let q := (chartY α).symm (toCM2C p)
    if hq : q ∈ W i then
      ((triv i).continuousLinearEquivAt ℂ (inc q) hq).toContinuousLinearMap.comp
        ((e q).toContinuousLinearMap.comp (frameY α q))
    else 0
  let Minv_CLM : Fin N → Fin 4 → ℂ × ℂ → (ComplexModel 2 →L[ℂ] ComplexModel 2) := fun i α p =>
    let q := (chartY α).symm (toCM2C p)
    if hq : q ∈ W i then
      (frameYInv α q).comp
        ((e q).symm.toContinuousLinearMap.comp
          ((triv i).continuousLinearEquivAt ℂ (inc q) hq).symm.toContinuousLinearMap)
    else 0
  let Mmat : Fin N → Fin 4 → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun i α p => toMat (M_CLM i α p)
  let MmatInv : Fin N → Fin 4 → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun i α p => toMat (Minv_CLM i α p)
  have hM_apply : ∀ i α p (hp : (chartY α).symm (toCM2C p) ∈ W i) (v : ComplexModel 2),
      M_CLM i α p v =
        (triv i).continuousLinearEquivAt ℂ (inc ((chartY α).symm (toCM2C p))) hp
          (e ((chartY α).symm (toCM2C p)) (frameY α ((chartY α).symm (toCM2C p)) v)) := by
    intro i α p hp v; simp only [M_CLM, dif_pos hp]; rfl
  have hMinv_apply : ∀ i α p (hp : (chartY α).symm (toCM2C p) ∈ W i) (v : ComplexModel 2),
      Minv_CLM i α p v =
        frameYInv α ((chartY α).symm (toCM2C p))
          ((e ((chartY α).symm (toCM2C p))).symm
            (((triv i).continuousLinearEquivAt ℂ (inc ((chartY α).symm (toCM2C p))) hp).symm v)) := by
    intro i α p hp v; simp only [Minv_CLM, dif_pos hp]; rfl
  have hMinv_mul : ∀ i α x y, (chartY α).symm (toCM2 x y) ∈ W i →
      MmatInv i α (x, y) * Mmat i α (x, y) = 1 := by
    intro i α x y hi
    simp only [MmatInv, Mmat, ← toMat_comp]
    have hcomp : (Minv_CLM i α (x, y)).comp (M_CLM i α (x, y)) =
        ContinuousLinearMap.id ℂ (ComplexModel 2) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [hM_apply i α (x, y) hi v, hMinv_apply i α (x, y) hi]
      set q := (chartY α).symm (toCM2 x y)
      have h1 : ((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm
          (((triv i).continuousLinearEquivAt ℂ (inc q) hi) (e q (frameY α q v))) =
          e q (frameY α q v) :=
        ((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm_apply_apply _
      rw [h1, (e q).symm_apply_apply]
      have hq : q ∈ (chartY α).source := (chartY α).map_target (Set.mem_univ _)
      exact congrArg (fun L : ComplexModel 2 →L[ℂ] ComplexModel 2 => L v) (frameYInv_comp_frameY hq)
    rw [hcomp, toMat_id]
  have hM_holo : ∀ i α x y, (chartY α).symm (toCM2 x y) ∈ W i →
      ∀ r c, ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => Mmat i α p r c) (x, y) := fun i α x y hi r c => by
    let _ := htriv_atlas i
    exact holo_Mmat_aux (triv i) inc (fun _ => rfl) e he_fwd α x y hi r c
  exact ⟨
    { N := N
      ρC := ρC
      W := W
      Tmat := Tmat
      Mmat := Mmat
      MmatInv := MmatInv
      hW_open := hW_open
      hW_cover := hW_cover
      hρ_smooth := hρ_smooth
      hρ_sum := hρ_sum
      hρ_supp := hρ_supp
      hρ_trans1 := fun i α β hmul x y hx => by simp only [ρC, toCM2C, chartY_symm_eq_type1 hmul x y hx]
      hρ_trans2 := fun i α β hmul x y hy => by simp only [ρC, toCM2C, chartY_symm_eq_type2 hmul x y hy]
      hT_holo := fun i j α x y hi hj r c => by
        let _ := htriv_atlas i
        let _ := htriv_atlas j
        exact holo_Tmat_aux hYU (triv i) (triv j) α x y hi hj r c
      hT_cocycle := fun i j k α x y hi hj hk => by
        let _ := htriv_atlas i
        let _ := htriv_atlas j
        let _ := htriv_atlas k
        exact cocycle_Tmat_aux hYU (triv i) (triv j) (triv k) α x y hi hj hk
      hT_chart := fun i j α β q q' heq => by simp only [Tmat, toCM3C, heq]
      hM_holo := hM_holo
      hMinv_holo := fun i α x y hi r c => by
        have hopen : IsOpen ((W i).preimage (fun p : ℂ × ℂ => (chartY α).symm (toCM2C p))) :=
          (hW_open i).preimage ((chartY α).continuousOn_symm.comp_continuous contDiff_toCM2C_C.continuous (fun _ => Set.mem_univ _))
        exact contDiffAt_matInv_of_mul_eq_one (hM_holo i α x y hi)
          (Filter.eventually_of_mem (hopen.mem_nhds hi) fun p hp => hMinv_mul i α p.1 p.2 hp) r c
      hMinv_mul := hMinv_mul
      hM_mul_inv := fun i α x y hi => by
        simp only [MmatInv, Mmat, ← toMat_comp]
        have hcomp : (M_CLM i α (x, y)).comp (Minv_CLM i α (x, y)) =
            ContinuousLinearMap.id ℂ (ComplexModel 2) := by
          apply ContinuousLinearMap.ext; intro v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
          rw [hMinv_apply i α (x, y) hi v, hM_apply i α (x, y) hi]
          set q := (chartY α).symm (toCM2 x y)
          have hq : q ∈ (chartY α).source := (chartY α).map_target (Set.mem_univ _)
          have hfr : frameY α q (frameYInv α q ((e q).symm
              (((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm v))) =
              (e q).symm (((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm v) :=
            congrArg (fun L : ComplexModel 2 →L[ℂ] ComplexModel 2 => L _) (frameY_comp_frameYInv hq)
          have h1 : (e q) ((e q).symm (((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm v)) =
              ((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm v :=
            (e q).apply_symm_apply _
          change ((triv i).continuousLinearEquivAt ℂ (inc q) hi)
              ((e q) (frameY α q (frameYInv α q ((e q).symm
                (((triv i).continuousLinearEquivAt ℂ (inc q) hi).symm v))))) = v
          rw [hfr, h1]
          exact ((triv i).continuousLinearEquivAt ℂ (inc q) hi).apply_symm_apply v
        rw [hcomp, toMat_id]
      hTM := fun i j α x y hi hj => by
        have h0U : (chartX α).symm (toCM3 x y 0) ∈ (U : Set CP3) :=
          hYU ((chartY α).symm (toCM2 x y)).property
        simp only [Tmat, Tmat_pt, Mmat, toCM3C, dif_pos h0U, ← toMat_comp]
        congr 1
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply]
        rw [hM_apply j α (x, y) hj v, hM_apply i α (x, y) hi v]
        set q : Quadric := (chartY α).symm (toCM2 x y)
        set z : TotalSpace (ComplexModel 2) V.fiber := ⟨inc q, e q (frameY α q v)⟩
        have hcc := (triv j).coordChangeL_apply' (R := ℂ) (triv i) ⟨hj, hi⟩ ((triv j z).2)
        change ((triv j).coordChangeL ℂ (triv i) (inc q)) ((triv j z).2) = ((triv i z).2)
        rw [hcc]
        have hz_src : z ∈ (triv j).source := (triv j).mem_source.mpr hj
        have hp : (inc q, ((triv j) z).2) = (triv j) z :=
          Prod.ext ((triv j).coe_fst hz_src).symm rfl
        rw [hp]
        exact congrArg (fun w => ((triv i) w).2) ((triv j).toOpenPartialHomeomorph.left_inv hz_src)
      hM_trans1 := fun i α β hmul x y hx hi => by
        have hqeq := chartY_symm_eq_type1 hmul x y hx
        have hi' : (chartY β).symm (toCM2 x⁻¹ y) ∈ W i := hqeq ▸ hi
        rw [← fderiv_chartY_trans_type1 hmul (y := y) hx]
        simp only [Mmat, ← toMat_comp]
        congr 1
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply]
        rw [hM_apply i α (x, y) hi v, hM_apply i β (x⁻¹, y) hi']
        have hqα : (chartY α).symm (toCM2 x y) ∈ (chartY α).source :=
          (chartY α).map_target (Set.mem_univ _)
        have hqβ : (chartY α).symm (toCM2 x y) ∈ (chartY β).source := by
          rw [hqeq]; exact (chartY β).map_target (Set.mem_univ _)
        have hfr := frameY_trans hqα hqβ
        have hval : chartY α ((chartY α).symm (toCM2 x y)) = toCM2 x y :=
          (chartY α).right_inv (Set.mem_univ _)
        rw [hfr, hval, ContinuousLinearMap.comp_apply]
        have hpt : ∀ (q1 q2 : Quadric) (hq : q1 = q2) (h1 : q1 ∈ W i) (h2 : q2 ∈ W i)
            (w : ComplexModel 2),
            (triv i).continuousLinearEquivAt ℂ (inc q1) h1 (e q1 (frameY β q1 w)) =
              (triv i).continuousLinearEquivAt ℂ (inc q2) h2 (e q2 (frameY β q2 w)) := by
          rintro q _ rfl _ _ _; rfl
        exact hpt _ _ hqeq hi hi' _
      hM_trans2 := fun i α β hmul x y hy hi => by
        have hqeq := chartY_symm_eq_type2 hmul x y hy
        have hi' : (chartY β).symm (toCM2 x y⁻¹) ∈ W i := hqeq ▸ hi
        rw [← fderiv_chartY_trans_type2 hmul (x := x) hy]
        simp only [Mmat, ← toMat_comp]
        congr 1
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply]
        rw [hM_apply i α (x, y) hi v, hM_apply i β (x, y⁻¹) hi']
        have hqα : (chartY α).symm (toCM2 x y) ∈ (chartY α).source :=
          (chartY α).map_target (Set.mem_univ _)
        have hqβ : (chartY α).symm (toCM2 x y) ∈ (chartY β).source := by
          rw [hqeq]; exact (chartY β).map_target (Set.mem_univ _)
        have hfr := frameY_trans hqα hqβ
        have hval : chartY α ((chartY α).symm (toCM2 x y)) = toCM2 x y :=
          (chartY α).right_inv (Set.mem_univ _)
        rw [hfr, hval, ContinuousLinearMap.comp_apply]
        have hpt : ∀ (q1 q2 : Quadric) (hq : q1 = q2) (h1 : q1 ∈ W i) (h2 : q2 ∈ W i)
            (w : ComplexModel 2),
            (triv i).continuousLinearEquivAt ℂ (inc q1) h1 (e q1 (frameY β q1 w)) =
              (triv i).continuousLinearEquivAt ℂ (inc q2) h2 (e q2 (frameY β q2 w)) := by
          rintro q _ rfl _ _ _; rfl
        exact hpt _ _ hqeq hi hi' _ }⟩

end MO249050.BundleData

end BundleDataModule


section BundleObstructionModule

/-!
# First-Order Infinitesimal Obstruction for `T(Quadric) ⊂ CP3`

From `ExtData`, constructs the smooth `(0, 1)`-forms `θx α, θy α` and `(1, 0)`-connection
entries `γx α, γy α` on the 4 affine charts of `Quadric ≅ ℙ¹ × ℙ¹`, verifies their
symmetry and Klein-4 transition identities, and derives `False` from
`MO249050.PolarGreen.main_obstruction_contradiction`.
-/


open Complex Set Filter Topology Matrix
open scoped ContDiff Manifold

namespace MO249050.BundleObstruction

open OMA.S_mo_249050
open MO249050.ProjectiveQuadric
open MO249050.PolarGreen
open MO249050.BundleData

/-- Entrywise derivative of a `2 × 2` complex matrix function along `ℂ`. -/
def derivMat (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c => deriv (fun z => A z r c) t

lemma derivMat_congr {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (h : A =ᶠ[𝓝 t] B) : derivMat A t = derivMat B t := by
  ext r c
  exact Filter.EventuallyEq.deriv_eq (h.mono fun z hz => congrFun (congrFun hz r) c)

lemma derivMat_mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hA : ∀ r c, DifferentiableAt ℂ (fun z => A z r c) t)
    (hB : ∀ r c, DifferentiableAt ℂ (fun z => B z r c) t) :
    derivMat (fun z => A z * B z) t = derivMat A t * B t + A t * derivMat B t := by
  ext r c
  simp only [derivMat, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
  have h0 : HasDerivAt (fun z => A z r 0 * B z 0 c)
      (deriv (fun z => A z r 0) t * B t 0 c + A t r 0 * deriv (fun z => B z 0 c) t) t :=
    (hA r 0).hasDerivAt.mul (hB 0 c).hasDerivAt
  have h1 : HasDerivAt (fun z => A z r 1 * B z 1 c)
      (deriv (fun z => A z r 1) t * B t 1 c + A t r 1 * deriv (fun z => B z 1 c) t) t :=
    (hA r 1).hasDerivAt.mul (hB 1 c).hasDerivAt
  have h01 : HasDerivAt (fun z => A z r 0 * B z 0 c + A z r 1 * B z 1 c)
      ((deriv (fun z => A z r 0) t * B t 0 c + A t r 0 * deriv (fun z => B z 0 c) t) +
        (deriv (fun z => A z r 1) t * B t 1 c + A t r 1 * deriv (fun z => B z 1 c) t)) t :=
    h0.add h1
  rw [h01.deriv]
  ring

/-- Partial derivative in the 3rd coordinate `w` at `w = 0` is `ContDiffAt ℂ ∞`. -/
lemma contDiffAt_deriv3 {F : ℂ × ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : ContDiffAt ℂ ∞ F (x, y, 0)) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => deriv (fun w : ℂ => F (p.1, p.2, w)) 0) (x, y) := by
  have hfd : ContDiffAt ℂ ∞ (fderiv ℂ F) (x, y, 0) :=
    hF.fderiv_right (m := (∞ : WithTop ℕ∞)) le_rfl
  have h_emb : ContDiff ℂ ∞ (fun p : ℂ × ℂ => (p.1, p.2, (0 : ℂ))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hdiff_ev : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (x, y, 0), DifferentiableAt ℂ F q :=
    ((hF.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt (by simp)
  have h_ev : (fun p : ℂ × ℂ => deriv (fun w : ℂ => F (p.1, p.2, w)) 0) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℂ F (p.1, p.2, 0) (0, 0, 1) := by
    filter_upwards [h_emb.continuous.continuousAt.eventually hdiff_ev] with p hp
    have hin : HasDerivAt (fun w : ℂ => (p.1, p.2, w)) ((0 : ℂ), (0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_const 0 p.2).prodMk (hasDerivAt_id 0))
    exact (hp.hasFDerivAt.comp_hasDerivAt 0 hin).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ h_ev
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (0 : ℂ), (1 : ℂ))).contDiff.contDiffAt.comp
    (x, y, 0) hfd).comp (x, y) h_emb.contDiffAt

/-- Partial derivative in the 1st coordinate `x` is `ContDiffAt ℂ ∞`. -/
lemma contDiffAt_deriv1 {G : ℂ × ℂ → ℂ} {x y : ℂ}
    (hG : ContDiffAt ℂ ∞ G (x, y)) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => deriv (fun x' : ℂ => G (x', p.2)) p.1) (x, y) := by
  have hfd : ContDiffAt ℂ ∞ (fderiv ℂ G) (x, y) :=
    hG.fderiv_right (m := (∞ : WithTop ℕ∞)) le_rfl
  have hdiff_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), DifferentiableAt ℂ G p :=
    ((hG.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun p hp => hp.differentiableAt (by simp)
  have h_ev : (fun p : ℂ × ℂ => deriv (fun x' : ℂ => G (x', p.2)) p.1) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℂ G p (1, 0) := by
    filter_upwards [hdiff_ev] with p hp
    have hin : HasDerivAt (fun x' : ℂ => (x', p.2)) ((1 : ℂ), (0 : ℂ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hin).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ h_ev
  exact (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).contDiff.contDiffAt.comp (x, y) hfd

/-- Partial derivative in the 2nd coordinate `y` is `ContDiffAt ℂ ∞`. -/
lemma contDiffAt_deriv2 {G : ℂ × ℂ → ℂ} {x y : ℂ}
    (hG : ContDiffAt ℂ ∞ G (x, y)) :
    ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => deriv (fun y' : ℂ => G (p.1, y')) p.2) (x, y) := by
  have hfd : ContDiffAt ℂ ∞ (fderiv ℂ G) (x, y) :=
    hG.fderiv_right (m := (∞ : WithTop ℕ∞)) le_rfl
  have hdiff_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), DifferentiableAt ℂ G p :=
    ((hG.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun p hp => hp.differentiableAt (by simp)
  have h_ev : (fun p : ℂ × ℂ => deriv (fun y' : ℂ => G (p.1, y')) p.2) =ᶠ[𝓝 (x, y)]
      fun p => fderiv ℂ G p (0, 1) := by
    filter_upwards [hdiff_ev] with p hp
    have hin : HasDerivAt (fun y' : ℂ => (p.1, y')) ((0 : ℂ), (1 : ℂ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hin).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ h_ev
  exact (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).contDiff.contDiffAt.comp (x, y) hfd

/-- Chain rule for `w ↦ F (x₀, y₀ + a * w, b * w)` at `w = 0`. -/
lemma deriv_comp_type1 {F : ℂ × ℂ × ℂ → ℂ} {x₀ y₀ a b : ℂ}
    (hF : DifferentiableAt ℂ F (x₀, y₀, 0)) :
    deriv (fun w : ℂ => F (x₀, y₀ + a * w, b * w)) 0 =
      a * deriv (fun y' : ℂ => F (x₀, y', 0)) y₀ + b * deriv (fun w : ℂ => F (x₀, y₀, w)) 0 := by
  have hg : HasDerivAt (fun w : ℂ => (x₀, y₀ + a * w, b * w)) ((0 : ℂ), a, b) 0 := by
    refine (hasDerivAt_const 0 x₀).prodMk (HasDerivAt.prodMk ?_ ?_)
    · simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add y₀
    · simpa using (hasDerivAt_id (0 : ℂ)).const_mul b
  have h0 : (x₀, y₀ + a * (0 : ℂ), b * (0 : ℂ)) = (x₀, y₀, 0) := by simp
  have hcomp : HasDerivAt (fun w : ℂ => F (x₀, y₀ + a * w, b * w)) (fderiv ℂ F (x₀, y₀, 0) (0, a, b)) 0 := by
    have hF' : HasFDerivAt F (fderiv ℂ F (x₀, y₀, 0)) (x₀, y₀ + a * 0, b * 0) := by
      rw [h0]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hg
  have hdy : deriv (fun y' : ℂ => F (x₀, y', 0)) y₀ = fderiv ℂ F (x₀, y₀, 0) (0, 1, 0) := by
    have h1 : HasDerivAt (fun y' : ℂ => (x₀, y', (0 : ℂ))) ((0 : ℂ), (1 : ℂ), (0 : ℂ)) y₀ :=
      (hasDerivAt_const y₀ x₀).prodMk ((hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ (0 : ℂ)))
    exact (hF.hasFDerivAt.comp_hasDerivAt y₀ h1).deriv
  have hdw : deriv (fun w : ℂ => F (x₀, y₀, w)) 0 = fderiv ℂ F (x₀, y₀, 0) (0, 0, 1) := by
    have h1 : HasDerivAt (fun w : ℂ => (x₀, y₀, w)) ((0 : ℂ), (0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const 0 x₀).prodMk ((hasDerivAt_const 0 y₀).prodMk (hasDerivAt_id 0))
    exact (hF.hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  have hvec : ((0 : ℂ), a, b) = a • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [hcomp.deriv, hdy, hdw, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Chain rule for `w ↦ F (x₀ + a * w, y₀, b * w)` at `w = 0`. -/
lemma deriv_comp_type2 {F : ℂ × ℂ × ℂ → ℂ} {x₀ y₀ a b : ℂ}
    (hF : DifferentiableAt ℂ F (x₀, y₀, 0)) :
    deriv (fun w : ℂ => F (x₀ + a * w, y₀, b * w)) 0 =
      a * deriv (fun x' : ℂ => F (x', y₀, 0)) x₀ + b * deriv (fun w : ℂ => F (x₀, y₀, w)) 0 := by
  have hg : HasDerivAt (fun w : ℂ => (x₀ + a * w, y₀, b * w)) (a, (0 : ℂ), b) 0 := by
    refine HasDerivAt.prodMk ?_ ((hasDerivAt_const 0 y₀).prodMk ?_)
    · simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_add x₀
    · simpa using (hasDerivAt_id (0 : ℂ)).const_mul b
  have h0 : (x₀ + a * (0 : ℂ), y₀, b * (0 : ℂ)) = (x₀, y₀, 0) := by simp
  have hcomp : HasDerivAt (fun w : ℂ => F (x₀ + a * w, y₀, b * w)) (fderiv ℂ F (x₀, y₀, 0) (a, 0, b)) 0 := by
    have hF' : HasFDerivAt F (fderiv ℂ F (x₀, y₀, 0)) (x₀ + a * 0, y₀, b * 0) := by
      rw [h0]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt 0 hg
  have hdx : deriv (fun x' : ℂ => F (x', y₀, 0)) x₀ = fderiv ℂ F (x₀, y₀, 0) (1, 0, 0) := by
    have h1 : HasDerivAt (fun x' : ℂ => (x', y₀, (0 : ℂ))) ((1 : ℂ), (0 : ℂ), (0 : ℂ)) x₀ :=
      (hasDerivAt_id x₀).prodMk ((hasDerivAt_const x₀ y₀).prodMk (hasDerivAt_const x₀ (0 : ℂ)))
    exact (hF.hasFDerivAt.comp_hasDerivAt x₀ h1).deriv
  have hdw : deriv (fun w : ℂ => F (x₀, y₀, w)) 0 = fderiv ℂ F (x₀, y₀, 0) (0, 0, 1) := by
    have h1 : HasDerivAt (fun w : ℂ => (x₀, y₀, w)) ((0 : ℂ), (0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const 0 x₀).prodMk ((hasDerivAt_const 0 y₀).prodMk (hasDerivAt_id 0))
    exact (hF.hasFDerivAt.comp_hasDerivAt 0 h1).deriv
  have hvec : (a, (0 : ℂ), b) = a • ((1 : ℂ), (0 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [hcomp.deriv, hdx, hdw, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

section GivenExtData

variable (E : ExtData)

/-- Convenience map `(x, y) ↦ (chartY α).symm (toCM2 x y) : Quadric`. -/
def ptY (α : Fin 4) (p : ℂ × ℂ) : Quadric :=
  (chartY α).symm (toCM2 p.1 p.2)

lemma continuous_ptY (α : Fin 4) : Continuous (ptY α) := by
  have hlin : Continuous (fun p : ℂ × ℂ => toCM2 p.1 p.2) := by
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro k; fin_cases k
    · exact continuous_fst
    · exact continuous_snd
  exact (chartY α).continuousOn_symm.comp_continuous hlin (fun _ => Set.mem_univ _)

lemma ptY_mem_nhds (α : Fin 4) {i : Fin E.N} {p : ℂ × ℂ} (hp : ptY α p ∈ E.W i) :
    ∀ᶠ q in 𝓝 p, ptY α q ∈ E.W i :=
  ((E.hW_open i).preimage (continuous_ptY α)).mem_nhds hp

/-- Normal derivative `(∂T_{ij}/∂w_α)|_{w=0}` on chart `α`. -/
def derivW (i j : Fin E.N) (α : Fin 4) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  derivMat (fun w => E.Tmat i j α (p.1, p.2, w)) 0

/-- Tangential `x`-derivative `∂M_{i,α}/∂x_α`. -/
def derivX (i : Fin E.N) (α : Fin 4) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  derivMat (fun x' => E.Mmat i α (x', p.2)) p.1

/-- Tangential `y`-derivative `∂M_{i,α}/∂y_α`. -/
def derivY (i : Fin E.N) (α : Fin 4) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  derivMat (fun y' => E.Mmat i α (p.1, y')) p.2

/-- Holomorphic normal-derivative cocycle `D^{(α)}_{ij} = M_{i,α}⁻¹ (∂T_{ij}/∂w_α)|_0 M_{j,α}`. -/
def Dmat (i j : Fin E.N) (α : Fin 4) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  E.MmatInv i α p * derivW E i j α p * E.Mmat j α p

/-- Smooth partition-of-unity splitting `S^{(α)}_i = ∑_k ρ_k D^{(α)}_{ik}`. -/
def Smat (i : Fin E.N) (α : Fin 4) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k : Fin E.N, E.ρC k α p • Dmat E i k α p

/-- Pick an arbitrary covering index `i` with `ptY α p ∈ E.W i`. -/
def pickIdx (α : Fin 4) (p : ℂ × ℂ) : Fin E.N :=
  Classical.choose (E.hW_cover (ptY α p))

lemma ptY_mem_W_pickIdx (α : Fin 4) (p : ℂ × ℂ) :
    ptY α p ∈ E.W (pickIdx E α p) :=
  Classical.choose_spec (E.hW_cover (ptY α p))

/-- Global smooth `(0,1)`-form component `θx α = ∂(S^{(α)}_i)_{00} / ∂x̄_α`. -/
def θx (α : Fin 4) (p : ℂ × ℂ) : ℂ :=
  dbar1 (fun q => Smat E (pickIdx E α p) α q 0 0) p.1 p.2

/-- Global smooth `(0,1)`-form component `θy α = ∂(S^{(α)}_i)_{00} / ∂ȳ_α`. -/
def θy (α : Fin 4) (p : ℂ × ℂ) : ℂ :=
  dbar2 (fun q => Smat E (pickIdx E α p) α q 0 0) p.1 p.2

/-- Global smooth `(1,0)`-connection entry `γx α = (∑_k ρ_k M_k⁻¹ ∂_x M_k)_{00}`. -/
def γx (α : Fin 4) (p : ℂ × ℂ) : ℂ :=
  ∑ k : Fin E.N, E.ρC k α p * (E.MmatInv k α p * derivX E k α p) 0 0

/-- Global smooth `(1,0)`-connection entry `γy α = (∑_k ρ_k M_k⁻¹ ∂_y M_k)_{00}`. -/
def γy (α : Fin 4) (p : ℂ × ℂ) : ℂ :=
  ∑ k : Fin E.N, E.ρC k α p * (E.MmatInv k α p * derivY E k α p) 0 0

lemma contDiffAt_Dmat {i j : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (hj : ptY α p ∈ E.W j) (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => Dmat E i j α q r c) p := by
  have hMinv : ∀ a b, ContDiffAt ℂ ∞ (fun q => E.MmatInv i α q a b) p :=
    E.hMinv_holo i α p.1 p.2 hi
  have hM : ∀ a b, ContDiffAt ℂ ∞ (fun q => E.Mmat j α q a b) p :=
    E.hM_holo j α p.1 p.2 hj
  have hdW : ∀ a b, ContDiffAt ℂ ∞ (fun q => derivW E i j α q a b) p := fun a b =>
    contDiffAt_deriv3 (E.hT_holo i j α p.1 p.2 hi hj a b)
  simp only [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ContDiffAt.add ?_ ?_ <;>
    refine ContDiffAt.mul ?_ (hM _ _) <;>
    refine ContDiffAt.add ?_ ?_ <;>
    exact ContDiffAt.mul (hMinv _ _) (hdW _ _)

lemma contDiffAt_MInv_derivX {k : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hk : ptY α p ∈ E.W k) (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => (E.MmatInv k α q * derivX E k α q) r c) p := by
  have hMinv := E.hMinv_holo k α p.1 p.2 hk
  have hdX : ∀ a b, ContDiffAt ℂ ∞ (fun q => derivX E k α q a b) p := fun a b =>
    contDiffAt_deriv1 (E.hM_holo k α p.1 p.2 hk a b)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hMinv r 0).mul (hdX 0 c)).add ((hMinv r 1).mul (hdX 1 c))

lemma contDiffAt_MInv_derivY {k : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hk : ptY α p ∈ E.W k) (r c : Fin 2) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => (E.MmatInv k α q * derivY E k α q) r c) p := by
  have hMinv := E.hMinv_holo k α p.1 p.2 hk
  have hdY : ∀ a b, ContDiffAt ℂ ∞ (fun q => derivY E k α q a b) p := fun a b =>
    contDiffAt_deriv2 (E.hM_holo k α p.1 p.2 hk a b)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hMinv r 0).mul (hdY 0 c)).add ((hMinv r 1).mul (hdY 1 c))

lemma contDiffAt_Smat_real {i : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (r c : Fin 2) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => Smat E i α q r c) p := by
  have hsum : (fun q : ℂ × ℂ => Smat E i α q r c) =
      fun q => ∑ k : Fin E.N, E.ρC k α q * Dmat E i k α q r c := by
    funext q; simp [Smat, Matrix.sum_apply, smul_eq_mul]
  rw [hsum]
  refine ContDiffAt.sum fun k _ => ?_
  by_cases hk : ptY α p ∈ E.W k
  · have hD : ContDiffAt ℝ ∞ (fun q => Dmat E i k α q r c) p :=
      (contDiffAt_Dmat E hi hk r c).restrict_scalars ℝ
    exact (E.hρ_smooth k α).contDiffAt.mul hD
  · have hev : (fun q => E.ρC k α q * Dmat E i k α q r c) =ᶠ[𝓝 p] 0 := by
      filter_upwards [E.hρ_supp k α p hk] with q hq
      simp [hq]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma contDiff_γx (α : Fin 4) : ContDiff ℝ ∞ (γx E α) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  unfold γx
  refine ContDiffAt.sum fun k _ => ?_
  by_cases hk : ptY α p ∈ E.W k
  · have hG : ContDiffAt ℝ ∞ (fun q => (E.MmatInv k α q * derivX E k α q) 0 0) p :=
      (contDiffAt_MInv_derivX E hk 0 0).restrict_scalars ℝ
    exact (E.hρ_smooth k α).contDiffAt.mul hG
  · have hev : (fun q => E.ρC k α q * (E.MmatInv k α q * derivX E k α q) 0 0) =ᶠ[𝓝 p] 0 := by
      filter_upwards [E.hρ_supp k α p hk] with q hq
      simp [hq]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma contDiff_γy (α : Fin 4) : ContDiff ℝ ∞ (γy E α) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  unfold γy
  refine ContDiffAt.sum fun k _ => ?_
  by_cases hk : ptY α p ∈ E.W k
  · have hG : ContDiffAt ℝ ∞ (fun q => (E.MmatInv k α q * derivY E k α q) 0 0) p :=
      (contDiffAt_MInv_derivY E hk 0 0).restrict_scalars ℝ
    exact (E.hρ_smooth k α).contDiffAt.mul hG
  · have hev : (fun q => E.ρC k α q * (E.MmatInv k α q * derivY E k α q) 0 0) =ᶠ[𝓝 p] 0 := by
      filter_upwards [E.hρ_supp k α p hk] with q hq
      simp [hq]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Cocycle identity `D_{ij} + D_{jk} = D_{ik}`. -/
lemma Dmat_add {i j k : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (hj : ptY α p ∈ E.W j) (hk : ptY α p ∈ E.W k) :
    Dmat E i j α p + Dmat E j k α p = Dmat E i k α p := by
  have hev_w : (fun w : ℂ => E.Tmat i j α (p.1, p.2, w) * E.Tmat j k α (p.1, p.2, w)) =ᶠ[𝓝 0]
      fun w => E.Tmat i k α (p.1, p.2, w) := by
    have hc : Continuous (fun w : ℂ => (p.1, p.2, w)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact hc.continuousAt.eventually (E.hT_cocycle i j k α p.1 p.2 hi hj hk)
  have hdiff_ij : ∀ r c, DifferentiableAt ℂ (fun w => E.Tmat i j α (p.1, p.2, w) r c) 0 := by
    intro r c
    have h1 := (E.hT_holo i j α p.1 p.2 hi hj r c).differentiableAt (by simp)
    have hin : DifferentiableAt ℂ (fun w : ℂ => (p.1, p.2, w)) 0 :=
      (differentiableAt_const p.1).prodMk ((differentiableAt_const p.2).prodMk differentiableAt_id)
    exact h1.comp 0 hin
  have hdiff_jk : ∀ r c, DifferentiableAt ℂ (fun w => E.Tmat j k α (p.1, p.2, w) r c) 0 := by
    intro r c
    have h1 := (E.hT_holo j k α p.1 p.2 hj hk r c).differentiableAt (by simp)
    have hin : DifferentiableAt ℂ (fun w : ℂ => (p.1, p.2, w)) 0 :=
      (differentiableAt_const p.1).prodMk ((differentiableAt_const p.2).prodMk differentiableAt_id)
    exact h1.comp 0 hin
  have hdw : derivW E i k α p =
      derivW E i j α p * E.Tmat j k α (p.1, p.2, 0) +
        E.Tmat i j α (p.1, p.2, 0) * derivW E j k α p := by
    unfold derivW
    rw [← derivMat_congr hev_w, derivMat_mul hdiff_ij hdiff_jk]
  have hMiT : E.MmatInv i α p * E.Tmat i j α (p.1, p.2, 0) = E.MmatInv j α p := by
    calc E.MmatInv i α p * E.Tmat i j α (p.1, p.2, 0)
        = E.MmatInv i α p * E.Tmat i j α (p.1, p.2, 0) * (E.Mmat j α p * E.MmatInv j α p) := by
            rw [E.hM_mul_inv j α p.1 p.2 hj, mul_one]
      _ = E.MmatInv i α p * (E.Tmat i j α (p.1, p.2, 0) * E.Mmat j α p) * E.MmatInv j α p := by
            simp only [Matrix.mul_assoc]
      _ = E.MmatInv i α p * E.Mmat i α p * E.MmatInv j α p := by
            rw [E.hTM i j α p.1 p.2 hi hj]
      _ = E.MmatInv j α p := by
            rw [E.hMinv_mul i α p.1 p.2 hi, one_mul]
  have hTMk : E.Tmat j k α (p.1, p.2, 0) * E.Mmat k α p = E.Mmat j α p :=
    E.hTM j k α p.1 p.2 hj hk
  unfold Dmat
  rw [hdw, Matrix.mul_add, Matrix.add_mul]
  have h1 : E.MmatInv i α p * (derivW E i j α p * E.Tmat j k α (p.1, p.2, 0)) * E.Mmat k α p =
      E.MmatInv i α p * derivW E i j α p * E.Mmat j α p := by
    calc E.MmatInv i α p * (derivW E i j α p * E.Tmat j k α (p.1, p.2, 0)) * E.Mmat k α p
        = E.MmatInv i α p * derivW E i j α p * (E.Tmat j k α (p.1, p.2, 0) * E.Mmat k α p) := by
            simp only [Matrix.mul_assoc]
      _ = E.MmatInv i α p * derivW E i j α p * E.Mmat j α p := by rw [hTMk]
  have h2 : E.MmatInv i α p * (E.Tmat i j α (p.1, p.2, 0) * derivW E j k α p) * E.Mmat k α p =
      E.MmatInv j α p * derivW E j k α p * E.Mmat k α p := by
    calc E.MmatInv i α p * (E.Tmat i j α (p.1, p.2, 0) * derivW E j k α p) * E.Mmat k α p
        = (E.MmatInv i α p * E.Tmat i j α (p.1, p.2, 0)) * derivW E j k α p * E.Mmat k α p := by
            simp only [Matrix.mul_assoc]
      _ = E.MmatInv j α p * derivW E j k α p * E.Mmat k α p := by rw [hMiT]
  rw [h1, h2]

/-- Difference `S_i - S_j = D_{ij}` near any point in `W i ∩ W j`. -/
lemma Smat_sub_eventuallyEq {i j : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (hj : ptY α p ∈ E.W j) :
    (fun q => Smat E i α q - Smat E j α q) =ᶠ[𝓝 p] fun q => Dmat E i j α q := by
  have hterm : ∀ k : Fin E.N,
      (fun q => E.ρC k α q • Dmat E i k α q - E.ρC k α q • Dmat E j k α q) =ᶠ[𝓝 p]
        fun q => E.ρC k α q • Dmat E i j α q := by
    intro k
    by_cases hk : ptY α p ∈ E.W k
    · filter_upwards [ptY_mem_nhds E α hi, ptY_mem_nhds E α hj, ptY_mem_nhds E α hk] with q hqi hqj hqk
      have hcoc := Dmat_add E hqi hqj hqk
      rw [← smul_sub, ← hcoc, add_sub_cancel_right]
    · filter_upwards [E.hρ_supp k α p hk] with q hq
      simp [hq]
  have hall : ∀ᶠ q in 𝓝 p, ∀ k : Fin E.N,
      E.ρC k α q • Dmat E i k α q - E.ρC k α q • Dmat E j k α q = E.ρC k α q • Dmat E i j α q :=
    Filter.eventually_all.mpr hterm
  filter_upwards [hall] with q hq
  simp only [Smat, ← Finset.sum_sub_distrib]
  calc ∑ k : Fin E.N, (E.ρC k α q • Dmat E i k α q - E.ρC k α q • Dmat E j k α q)
      = ∑ k : Fin E.N, E.ρC k α q • Dmat E i j α q := Finset.sum_congr rfl fun k _ => hq k
    _ = (∑ k : Fin E.N, E.ρC k α q) • Dmat E i j α q := Finset.sum_smul.symm
    _ = Dmat E i j α q := by rw [E.hρ_sum α q, one_smul]

lemma dbar1_Smat_indep {i j : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (hj : ptY α p ∈ E.W j) :
    dbar1 (fun q => Smat E i α q 0 0) p.1 p.2 = dbar1 (fun q => Smat E j α q 0 0) p.1 p.2 := by
  have hev : (fun x' => Smat E i α (x', p.2) 0 0) =ᶠ[𝓝 p.1]
      fun x' => Smat E j α (x', p.2) 0 0 + Dmat E i j α (x', p.2) 0 0 := by
    have hc : Continuous (fun x' : ℂ => (x', p.2)) := continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually (Smat_sub_eventuallyEq E hi hj)] with x' hx'
    have h00 := congrFun (congrFun hx' 0) 0
    simp only [Matrix.sub_apply] at h00
    linear_combination h00
  have hSj : DifferentiableAt ℝ (fun x' => Smat E j α (x', p.2) 0 0) p.1 := by
    have h1 : ContDiffAt ℝ 1 (fun q => Smat E j α q 0 0) p :=
      (contDiffAt_Smat_real E hj 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
    have hin : DifferentiableAt ℝ (fun x' : ℂ => (x', p.2)) p.1 :=
      differentiableAt_id.prodMk (differentiableAt_const p.2)
    exact (h1.differentiableAt (by simp)).comp p.1 hin
  have hD_C : DifferentiableAt ℂ (fun x' => Dmat E i j α (x', p.2) 0 0) p.1 := by
    have h1 := (contDiffAt_Dmat E hi hj 0 0).differentiableAt (by simp)
    have hin : DifferentiableAt ℂ (fun x' : ℂ => (x', p.2)) p.1 :=
      differentiableAt_id.prodMk (differentiableAt_const p.2)
    exact h1.comp p.1 hin
  have hD_R : DifferentiableAt ℝ (fun x' => Dmat E i j α (x', p.2) 0 0) p.1 :=
    (hD_C.hasFDerivAt.restrictScalars ℝ).differentiableAt
  unfold dbar1
  rw [dbar_congr_eventuallyEq hev, dbar_add hSj hD_R, dbar_eq_zero_of_differentiableAt hD_C, add_zero]

lemma dbar2_Smat_indep {i j : Fin E.N} {α : Fin 4} {p : ℂ × ℂ}
    (hi : ptY α p ∈ E.W i) (hj : ptY α p ∈ E.W j) :
    dbar2 (fun q => Smat E i α q 0 0) p.1 p.2 = dbar2 (fun q => Smat E j α q 0 0) p.1 p.2 := by
  have hev : (fun y' => Smat E i α (p.1, y') 0 0) =ᶠ[𝓝 p.2]
      fun y' => Smat E j α (p.1, y') 0 0 + Dmat E i j α (p.1, y') 0 0 := by
    have hc : Continuous (fun y' : ℂ => (p.1, y')) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt.eventually (Smat_sub_eventuallyEq E hi hj)] with y' hy'
    have h00 := congrFun (congrFun hy' 0) 0
    simp only [Matrix.sub_apply] at h00
    linear_combination h00
  have hSj : DifferentiableAt ℝ (fun y' => Smat E j α (p.1, y') 0 0) p.2 := by
    have h1 : ContDiffAt ℝ 1 (fun q => Smat E j α q 0 0) p :=
      (contDiffAt_Smat_real E hj 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
    have hin : DifferentiableAt ℝ (fun y' : ℂ => (p.1, y')) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    exact (h1.differentiableAt (by simp)).comp p.2 hin
  have hD_C : DifferentiableAt ℂ (fun y' => Dmat E i j α (p.1, y') 0 0) p.2 := by
    have h1 := (contDiffAt_Dmat E hi hj 0 0).differentiableAt (by simp)
    have hin : DifferentiableAt ℂ (fun y' : ℂ => (p.1, y')) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    exact h1.comp p.2 hin
  have hD_R : DifferentiableAt ℝ (fun y' => Dmat E i j α (p.1, y') 0 0) p.2 :=
    (hD_C.hasFDerivAt.restrictScalars ℝ).differentiableAt
  unfold dbar2
  rw [dbar_congr_eventuallyEq hev, dbar_add hSj hD_R, dbar_eq_zero_of_differentiableAt hD_C, add_zero]

lemma θx_eq_of_mem {i : Fin E.N} {α : Fin 4} {p : ℂ × ℂ} (hi : ptY α p ∈ E.W i) :
    θx E α p = dbar1 (fun q => Smat E i α q 0 0) p.1 p.2 :=
  dbar1_Smat_indep E (ptY_mem_W_pickIdx E α p) hi

lemma θy_eq_of_mem {i : Fin E.N} {α : Fin 4} {p : ℂ × ℂ} (hi : ptY α p ∈ E.W i) :
    θy E α p = dbar2 (fun q => Smat E i α q 0 0) p.1 p.2 :=
  dbar2_Smat_indep E (ptY_mem_W_pickIdx E α p) hi

lemma θx_eventuallyEq {i : Fin E.N} {α : Fin 4} {p : ℂ × ℂ} (hi : ptY α p ∈ E.W i) :
    θx E α =ᶠ[𝓝 p] fun q => dbar1 (fun r => Smat E i α r 0 0) q.1 q.2 :=
  (ptY_mem_nhds E α hi).mono fun _ hq => θx_eq_of_mem E hq

lemma θy_eventuallyEq {i : Fin E.N} {α : Fin 4} {p : ℂ × ℂ} (hi : ptY α p ∈ E.W i) :
    θy E α =ᶠ[𝓝 p] fun q => dbar2 (fun r => Smat E i α r 0 0) q.1 q.2 :=
  (ptY_mem_nhds E α hi).mono fun _ hq => θy_eq_of_mem E hq

lemma contDiff_θx (α : Fin 4) : ContDiff ℝ 1 (θx E α) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let i := pickIdx E α p
  have hi := ptY_mem_W_pickIdx E α p
  have hS : ContDiffAt ℝ 2 (fun q => Smat E i α q 0 0) p :=
    (contDiffAt_Smat_real E hi 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiffAt_dbar1 (n := 1) hS).congr_of_eventuallyEq (θx_eventuallyEq E hi)

lemma contDiff_θy (α : Fin 4) : ContDiff ℝ 1 (θy E α) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let i := pickIdx E α p
  have hi := ptY_mem_W_pickIdx E α p
  have hS : ContDiffAt ℝ 2 (fun q => Smat E i α q 0 0) p :=
    (contDiffAt_Smat_real E hi 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiffAt_dbar2 (n := 1) hS).congr_of_eventuallyEq (θy_eventuallyEq E hi)

lemma dbar2_θx_eq_dbar1_θy (α : Fin 4) (x y : ℂ) :
    dbar2 (θx E α) x y = dbar1 (θy E α) x y := by
  let i := pickIdx E α (x, y)
  have hi := ptY_mem_W_pickIdx E α (x, y)
  have hS : ContDiffAt ℝ 2 (fun q => Smat E i α q 0 0) (x, y) :=
    (contDiffAt_Smat_real E hi 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
  have hev1 : (fun y' => θx E α (x, y')) =ᶠ[𝓝 y]
      fun y' => dbar1 (fun r => Smat E i α r 0 0) x y' :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually (θx_eventuallyEq E hi))
  have hev2 : (fun x' => θy E α (x', y)) =ᶠ[𝓝 x]
      fun x' => dbar2 (fun r => Smat E i α r 0 0) x' y :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually (θy_eventuallyEq E hi))
  unfold dbar1 dbar2
  rw [dbar_congr_eventuallyEq hev1, dbar_congr_eventuallyEq hev2]
  exact dbar1_dbar2_comm hS

/-- Helper: `ptY` invariance for Type 1 (`v4Mul α β = 1`). -/
lemma ptY_type1 {α β : Fin 4} (hmul : v4Mul α β = 1) {x y : ℂ} (hx : x ≠ 0) :
    ptY α (x, y) = ptY β (x⁻¹, y) := by
  have hsrc : embed23 (toCM2 x y) ∈ ((chartX α).symm.trans (chartX β)).source := by
    rw [mem_chartX_trans_source, hmul]; simpa [v4, vec0] using hx
  have htr : chartY β (ptY α (x, y)) = toCM2 x⁻¹ y := by
    change proj32 (chartX β ((chartX α).symm (embed23 (toCM2 x y)))) = toCM2 x⁻¹ y
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_1 (embed23 (toCM2 x y)) (by simpa using hx)]
    ext k; fin_cases k <;> simp
  change ptY α (x, y) = (chartY β).symm (toCM2 x⁻¹ y)
  rw [← htr, (chartY β).left_inv hsrc.2]

/-- Helper: `ptY` invariance for Type 2 (`v4Mul α β = 2`). -/
lemma ptY_type2 {α β : Fin 4} (hmul : v4Mul α β = 2) {x y : ℂ} (hy : y ≠ 0) :
    ptY α (x, y) = ptY β (x, y⁻¹) := by
  have hsrc : embed23 (toCM2 x y) ∈ ((chartX α).symm.trans (chartX β)).source := by
    rw [mem_chartX_trans_source, hmul]; simpa [v4, vec0] using hy
  have htr : chartY β (ptY α (x, y)) = toCM2 x y⁻¹ := by
    change proj32 (chartX β ((chartX α).symm (embed23 (toCM2 x y)))) = toCM2 x y⁻¹
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_2 (embed23 (toCM2 x y)) (by simpa using hy)]
    ext k; fin_cases k <;> simp
  change ptY α (x, y) = (chartY β).symm (toCM2 x y⁻¹)
  rw [← htr, (chartY β).left_inv hsrc.2]

/-- Helper: 3D chart transition for Type 1 (`v4Mul α β = 1`). -/
lemma chartX_symm_type1 {α β : Fin 4} (hmul : v4Mul α β = 1) {x y w : ℂ} (hx : x ≠ 0) :
    (chartX α).symm (toCM3 x y w) = (chartX β).symm (toCM3 x⁻¹ (y + w / x) (-w / x ^ 2)) := by
  have hsrc : toCM3 x y w ∈ ((chartX α).symm.trans (chartX β)).source := by
    rw [mem_chartX_trans_source, hmul]; simpa [v4, vec0] using hx
  have hmem : (chartX α).symm (toCM3 x y w) ∈ (chartX β).source := hsrc.2
  have htr : chartX β ((chartX α).symm (toCM3 x y w)) = toCM3 x⁻¹ (y + w / x) (-w / x ^ 2) := by
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_1 (toCM3 x y w) (by simpa using hx)]
    simp
  rw [← htr, (chartX β).left_inv hmem]

/-- Helper: 3D chart transition for Type 2 (`v4Mul α β = 2`). -/
lemma chartX_symm_type2 {α β : Fin 4} (hmul : v4Mul α β = 2) {x y w : ℂ} (hy : y ≠ 0) :
    (chartX α).symm (toCM3 x y w) = (chartX β).symm (toCM3 (x + w / y) y⁻¹ (-w / y ^ 2)) := by
  have hsrc : toCM3 x y w ∈ ((chartX α).symm.trans (chartX β)).source := by
    rw [mem_chartX_trans_source, hmul]; simpa [v4, vec0] using hy
  have hmem : (chartX α).symm (toCM3 x y w) ∈ (chartX β).source := hsrc.2
  have htr : chartX β ((chartX α).symm (toCM3 x y w)) = toCM3 (x + w / y) y⁻¹ (-w / y ^ 2) := by
    rw [chartX_comp_symm_eq α β, hmul, chartX_trans_2 (toCM3 x y w) (by simpa using hy)]
    simp
  rw [← htr, (chartX β).left_inv hmem]

/-- Inverse transition for `MmatInv` under Type 1 (`v4Mul α β = 1`). -/
lemma MmatInv_trans1 {i : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 1)
    {x y : ℂ} (hx : x ≠ 0) (hi : ptY α (x, y) ∈ E.W i) :
    E.MmatInv i α (x, y) = Matrix.of ![![-(x ^ 2), 0], ![0, 1]] * E.MmatInv i β (x⁻¹, y) := by
  have hi' : ptY β (x⁻¹, y) ∈ E.W i := ptY_type1 hmul hx ▸ hi
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(x⁻¹ ^ 2), 0], ![0, 1]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(x ^ 2), 0], ![0, 1]]
  have hGG : Ginv * G = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hx]
  have hM := E.hM_trans1 i α β hmul x y hx hi
  calc E.MmatInv i α (x, y)
      = (Ginv * E.MmatInv i β (x⁻¹, y)) * (E.Mmat i β (x⁻¹, y) * G) * E.MmatInv i α (x, y) := by
          have h1 : (Ginv * E.MmatInv i β (x⁻¹, y)) * (E.Mmat i β (x⁻¹, y) * G) = 1 := by
            calc (Ginv * E.MmatInv i β (x⁻¹, y)) * (E.Mmat i β (x⁻¹, y) * G)
                = Ginv * (E.MmatInv i β (x⁻¹, y) * E.Mmat i β (x⁻¹, y)) * G := by
                    simp only [Matrix.mul_assoc]
              _ = Ginv * G := by rw [E.hMinv_mul i β x⁻¹ y hi', mul_one]
              _ = 1 := hGG
          rw [h1, one_mul]
    _ = (Ginv * E.MmatInv i β (x⁻¹, y)) * (E.Mmat i α (x, y) * E.MmatInv i α (x, y)) := by
          rw [← hM]; simp only [Matrix.mul_assoc]
    _ = Ginv * E.MmatInv i β (x⁻¹, y) := by
          rw [E.hM_mul_inv i α x y hi, mul_one]

/-- Inverse transition for `MmatInv` under Type 2 (`v4Mul α β = 2`). -/
lemma MmatInv_trans2 {i : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 2)
    {x y : ℂ} (hy : y ≠ 0) (hi : ptY α (x, y) ∈ E.W i) :
    E.MmatInv i α (x, y) = Matrix.of ![![1, 0], ![0, -(y ^ 2)]] * E.MmatInv i β (x, y⁻¹) := by
  have hi' : ptY β (x, y⁻¹) ∈ E.W i := ptY_type2 hmul hy ▸ hi
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -(y⁻¹ ^ 2)]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -(y ^ 2)]]
  have hGG : Ginv * G = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hy]
  have hM := E.hM_trans2 i α β hmul x y hy hi
  calc E.MmatInv i α (x, y)
      = (Ginv * E.MmatInv i β (x, y⁻¹)) * (E.Mmat i β (x, y⁻¹) * G) * E.MmatInv i α (x, y) := by
          have h1 : (Ginv * E.MmatInv i β (x, y⁻¹)) * (E.Mmat i β (x, y⁻¹) * G) = 1 := by
            calc (Ginv * E.MmatInv i β (x, y⁻¹)) * (E.Mmat i β (x, y⁻¹) * G)
                = Ginv * (E.MmatInv i β (x, y⁻¹) * E.Mmat i β (x, y⁻¹)) * G := by
                    simp only [Matrix.mul_assoc]
              _ = Ginv * G := by rw [E.hMinv_mul i β x y⁻¹ hi', mul_one]
              _ = 1 := hGG
          rw [h1, one_mul]
    _ = (Ginv * E.MmatInv i β (x, y⁻¹)) * (E.Mmat i α (x, y) * E.MmatInv i α (x, y)) := by
          rw [← hM]; simp only [Matrix.mul_assoc]
    _ = Ginv * E.MmatInv i β (x, y⁻¹) := by
          rw [E.hM_mul_inv i α x y hi, mul_one]

/-- Type 1 connection identity: `γx α (x, y) + x⁻¹² γx β (x⁻¹, y) = -2 x⁻¹`. -/
lemma γx_trans1 {α β : Fin 4} (hmul : v4Mul α β = 1) (x y : ℂ) (hx : x ≠ 0) :
    γx E α (x, y) + x⁻¹ ^ 2 * γx E β (x⁻¹, y) = -2 * x⁻¹ := by
  have hterm : ∀ k : Fin E.N,
      E.ρC k α (x, y) * (E.MmatInv k α (x, y) * derivX E k α (x, y)) 0 0 +
        x⁻¹ ^ 2 * (E.ρC k β (x⁻¹, y) * (E.MmatInv k β (x⁻¹, y) * derivX E k β (x⁻¹, y)) 0 0) =
        E.ρC k α (x, y) * (-2 * x⁻¹) := by
    intro k
    rw [← E.hρ_trans1 k α β hmul x y hx]
    by_cases hk : ptY α (x, y) ∈ E.W k
    · have hk' : ptY β (x⁻¹, y) ∈ E.W k := ptY_type1 hmul hx ▸ hk
      -- Compute column 0 of `derivX E k α (x, y)` from `Mmat k α (x', y) r 0 = -(x'⁻¹)^2 * Mmat k β (x'⁻¹, y) r 0`
      have hcol0 : ∀ r : Fin 2,
          derivX E k α (x, y) r 0 =
            (2 * x⁻¹ ^ 3) * E.Mmat k β (x⁻¹, y) r 0 +
              x⁻¹ ^ 4 * derivX E k β (x⁻¹, y) r 0 := by
        intro r
        have hev : (fun x' : ℂ => E.Mmat k α (x', y) r 0) =ᶠ[𝓝 x]
            fun x' => -(x'⁻¹ ^ 2) * E.Mmat k β (x'⁻¹, y) r 0 := by
          have hc : Continuous (fun x' : ℂ => (x', y)) := continuous_id.prodMk continuous_const
          filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hk),
            isOpen_ne.mem_nhds hx] with x' hx' hne
          have htr := congrFun (congrFun (E.hM_trans1 k α β hmul x' y hne hx') r) 0
          simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, add_zero] at htr
          rw [htr]; ring
        have hM_diff : DifferentiableAt ℂ (fun u : ℂ => E.Mmat k β (u, y) r 0) x⁻¹ := by
          have h1 := (E.hM_holo k β x⁻¹ y hk' r 0).differentiableAt (by simp)
          exact h1.comp x⁻¹ ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const y))
        have hcomp_d : HasDerivAt (fun x' : ℂ => E.Mmat k β (x'⁻¹, y) r 0)
            (deriv (fun u : ℂ => E.Mmat k β (u, y) r 0) x⁻¹ * (-(x ^ 2)⁻¹)) x :=
          hM_diff.hasDerivAt.comp x (hasDerivAt_inv hx)
        have hpow_d : HasDerivAt (fun x' : ℂ => -(x'⁻¹ ^ 2)) (2 * x⁻¹ ^ 3) x := by
          have h1 : HasDerivAt (fun x' : ℂ => x'⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
          have h2 : HasDerivAt (fun x' : ℂ => -(x'⁻¹ ^ 2))
              (-((2 : ℕ) * x⁻¹ ^ (2 - 1) * -(x ^ 2)⁻¹)) x := (h1.pow 2).neg
          refine h2.congr_deriv ?_
          norm_num
          field_simp [hx]
        have hmul_d : HasDerivAt (fun x' : ℂ => -(x'⁻¹ ^ 2) * E.Mmat k β (x'⁻¹, y) r 0)
            (2 * x⁻¹ ^ 3 * E.Mmat k β (x⁻¹, y) r 0 +
              -(x⁻¹ ^ 2) * (deriv (fun u : ℂ => E.Mmat k β (u, y) r 0) x⁻¹ * -(x ^ 2)⁻¹)) x :=
          hpow_d.mul hcomp_d
        change deriv (fun x' : ℂ => E.Mmat k α (x', y) r 0) x = _
        rw [hev.deriv_eq, hmul_d.deriv]
        change (2 * x⁻¹ ^ 3) * E.Mmat k β (x⁻¹, y) r 0 +
            -(x⁻¹ ^ 2) * (derivX E k β (x⁻¹, y) r 0 * -(x ^ 2)⁻¹) = _
        field_simp [hx]
      have hMinv := MmatInv_trans1 E hmul hx hk
      have h00_id := congrFun (congrFun (E.hMinv_mul k β x⁻¹ y hk') 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00_id
      have hprod00 : (E.MmatInv k α (x, y) * derivX E k α (x, y)) 0 0 =
          (-2 * x⁻¹) - x⁻¹ ^ 2 * (E.MmatInv k β (x⁻¹, y) * derivX E k β (x⁻¹, y)) 0 0 := by
        rw [hMinv]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, add_zero, hcol0 0, hcol0 1]
        have hcancel1 : -(x ^ 2) * (2 * x⁻¹ ^ 3) = -2 * x⁻¹ := by field_simp [hx]
        have hcancel2 : -(x ^ 2) * x⁻¹ ^ 4 = -(x⁻¹ ^ 2) := by field_simp [hx]
        calc -(x ^ 2) * E.MmatInv k β (x⁻¹, y) 0 0 *
              (2 * x⁻¹ ^ 3 * E.Mmat k β (x⁻¹, y) 0 0 + x⁻¹ ^ 4 * derivX E k β (x⁻¹, y) 0 0) +
            -(x ^ 2) * E.MmatInv k β (x⁻¹, y) 0 1 *
              (2 * x⁻¹ ^ 3 * E.Mmat k β (x⁻¹, y) 1 0 + x⁻¹ ^ 4 * derivX E k β (x⁻¹, y) 1 0)
            = (-(x ^ 2) * (2 * x⁻¹ ^ 3)) *
                (E.MmatInv k β (x⁻¹, y) 0 0 * E.Mmat k β (x⁻¹, y) 0 0 +
                  E.MmatInv k β (x⁻¹, y) 0 1 * E.Mmat k β (x⁻¹, y) 1 0) +
              (-(x ^ 2) * x⁻¹ ^ 4) *
                (E.MmatInv k β (x⁻¹, y) 0 0 * derivX E k β (x⁻¹, y) 0 0 +
                  E.MmatInv k β (x⁻¹, y) 0 1 * derivX E k β (x⁻¹, y) 1 0) := by ring
          _ = (-2 * x⁻¹) * 1 + -(x⁻¹ ^ 2) *
                (E.MmatInv k β (x⁻¹, y) 0 0 * derivX E k β (x⁻¹, y) 0 0 +
                  E.MmatInv k β (x⁻¹, y) 0 1 * derivX E k β (x⁻¹, y) 1 0) := by
                rw [hcancel1, hcancel2, h00_id]
          _ = -2 * x⁻¹ - x⁻¹ ^ 2 *
                (E.MmatInv k β (x⁻¹, y) 0 0 * derivX E k β (x⁻¹, y) 0 0 +
                  E.MmatInv k β (x⁻¹, y) 0 1 * derivX E k β (x⁻¹, y) 1 0) := by ring
      rw [hprod00]; ring
    · have h0 : E.ρC k α (x, y) = 0 := Filter.EventuallyEq.eq_of_nhds (E.hρ_supp k α (x, y) hk)
      simp [h0]
  unfold γx
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc ∑ k : Fin E.N,
        (E.ρC k α (x, y) * (E.MmatInv k α (x, y) * derivX E k α (x, y)) 0 0 +
          x⁻¹ ^ 2 * (E.ρC k β (x⁻¹, y) * (E.MmatInv k β (x⁻¹, y) * derivX E k β (x⁻¹, y)) 0 0))
      = ∑ k : Fin E.N, E.ρC k α (x, y) * (-2 * x⁻¹) := Finset.sum_congr rfl fun k _ => hterm k
    _ = (∑ k : Fin E.N, E.ρC k α (x, y)) * (-2 * x⁻¹) := (Finset.sum_mul _ _ _).symm
    _ = -2 * x⁻¹ := by rw [E.hρ_sum α (x, y), one_mul]

/-- Type 2 connection identity: `γy α (x, y) + y⁻¹² γy β (x, y⁻¹) = 0`. -/
lemma γy_trans2 {α β : Fin 4} (hmul : v4Mul α β = 2) (x y : ℂ) (hy : y ≠ 0) :
    γy E α (x, y) + y⁻¹ ^ 2 * γy E β (x, y⁻¹) = 0 := by
  have hterm : ∀ k : Fin E.N,
      E.ρC k α (x, y) * (E.MmatInv k α (x, y) * derivY E k α (x, y)) 0 0 +
        y⁻¹ ^ 2 * (E.ρC k β (x, y⁻¹) * (E.MmatInv k β (x, y⁻¹) * derivY E k β (x, y⁻¹)) 0 0) = 0 := by
    intro k
    rw [← E.hρ_trans2 k α β hmul x y hy]
    by_cases hk : ptY α (x, y) ∈ E.W k
    · have hk' : ptY β (x, y⁻¹) ∈ E.W k := ptY_type2 hmul hy ▸ hk
      have hcol0 : ∀ r : Fin 2,
          derivY E k α (x, y) r 0 = -(y⁻¹ ^ 2) * derivY E k β (x, y⁻¹) r 0 := by
        intro r
        have hev : (fun y' : ℂ => E.Mmat k α (x, y') r 0) =ᶠ[𝓝 y]
            fun y' => E.Mmat k β (x, y'⁻¹) r 0 := by
          have hc : Continuous (fun y' : ℂ => (x, y')) := continuous_const.prodMk continuous_id
          filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hk),
            isOpen_ne.mem_nhds hy] with y' hy' hne
          have htr := congrFun (congrFun (E.hM_trans2 k α β hmul x y' hne hy') r) 0
          simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, mul_zero, add_zero] at htr
          exact htr
        have hM_diff : DifferentiableAt ℂ (fun u : ℂ => E.Mmat k β (x, u) r 0) y⁻¹ := by
          have h1 := (E.hM_holo k β x y⁻¹ hk' r 0).differentiableAt (by simp)
          exact h1.comp y⁻¹ ((differentiableAt_const x).prodMk (differentiableAt_id (𝕜 := ℂ)))
        have hcomp_d : HasDerivAt (fun y' : ℂ => E.Mmat k β (x, y'⁻¹) r 0)
            (deriv (fun u : ℂ => E.Mmat k β (x, u) r 0) y⁻¹ * (-(y ^ 2)⁻¹)) y :=
          hM_diff.hasDerivAt.comp y (hasDerivAt_inv hy)
        change deriv (fun y' : ℂ => E.Mmat k α (x, y') r 0) y = _
        rw [hev.deriv_eq, hcomp_d.deriv]
        change derivY E k β (x, y⁻¹) r 0 * -(y ^ 2)⁻¹ = _
        field_simp [hy]
      have hMinv := MmatInv_trans2 E hmul hy hk
      have hprod00 : (E.MmatInv k α (x, y) * derivY E k α (x, y)) 0 0 =
          -(y⁻¹ ^ 2) * (E.MmatInv k β (x, y⁻¹) * derivY E k β (x, y⁻¹)) 0 0 := by
        rw [hMinv]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, zero_mul, add_zero, hcol0 0, hcol0 1]
        ring
      rw [hprod00]; ring
    · have h0 : E.ρC k α (x, y) = 0 := Filter.EventuallyEq.eq_of_nhds (E.hρ_supp k α (x, y) hk)
      simp [h0]
  unfold γy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => hterm k

/-- Helper: under Type 1 (`v4Mul α β = 1`), `(M_k^{(α)}⁻¹ ∂_y M_k^{(α)})_{00} = (M_k^{(β)}⁻¹ ∂_y M_k^{(β)})_{00}`. -/
lemma MInv_derivY_trans1 {k : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 1)
    {x y : ℂ} (hx : x ≠ 0) (hk : ptY α (x, y) ∈ E.W k) :
    (E.MmatInv k α (x, y) * derivY E k α (x, y)) 0 0 =
      (E.MmatInv k β (x⁻¹, y) * derivY E k β (x⁻¹, y)) 0 0 := by
  have hcol0 : ∀ r : Fin 2,
      derivY E k α (x, y) r 0 = -(x⁻¹ ^ 2) * derivY E k β (x⁻¹, y) r 0 := by
    intro r
    have hev : (fun y' : ℂ => E.Mmat k α (x, y') r 0) =ᶠ[𝓝 y]
        fun y' => -(x⁻¹ ^ 2) * E.Mmat k β (x⁻¹, y') r 0 := by
      have hc : Continuous (fun y' : ℂ => (x, y')) := continuous_const.prodMk continuous_id
      filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hk)] with y' hy'
      have htr := congrFun (congrFun (E.hM_trans1 k α β hmul x y' hx hy') r) 0
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero] at htr
      rw [htr]; ring
    change deriv (fun y' : ℂ => E.Mmat k α (x, y') r 0) y = _
    rw [hev.deriv_eq, deriv_const_mul_field]
    rfl
  rw [MmatInv_trans1 E hmul hx hk]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, add_zero, hcol0 0, hcol0 1]
  have hcancel : -(x ^ 2) * -(x⁻¹ ^ 2) = 1 := by field_simp [hx]
  calc -(x ^ 2) * E.MmatInv k β (x⁻¹, y) 0 0 * (-(x⁻¹ ^ 2) * derivY E k β (x⁻¹, y) 0 0) +
        -(x ^ 2) * E.MmatInv k β (x⁻¹, y) 0 1 * (-(x⁻¹ ^ 2) * derivY E k β (x⁻¹, y) 1 0)
      = (-(x ^ 2) * -(x⁻¹ ^ 2)) *
          (E.MmatInv k β (x⁻¹, y) 0 0 * derivY E k β (x⁻¹, y) 0 0 +
            E.MmatInv k β (x⁻¹, y) 0 1 * derivY E k β (x⁻¹, y) 1 0) := by ring
    _ = E.MmatInv k β (x⁻¹, y) 0 0 * derivY E k β (x⁻¹, y) 0 0 +
          E.MmatInv k β (x⁻¹, y) 0 1 * derivY E k β (x⁻¹, y) 1 0 := by rw [hcancel, one_mul]

/-- Helper: under Type 2 (`v4Mul α β = 2`), `(M_k^{(α)}⁻¹ ∂_x M_k^{(α)})_{00} = (M_k^{(β)}⁻¹ ∂_x M_k^{(β)})_{00}`. -/
lemma MInv_derivX_trans2 {k : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 2)
    {x y : ℂ} (hy : y ≠ 0) (hk : ptY α (x, y) ∈ E.W k) :
    (E.MmatInv k α (x, y) * derivX E k α (x, y)) 0 0 =
      (E.MmatInv k β (x, y⁻¹) * derivX E k β (x, y⁻¹)) 0 0 := by
  have hcol0 : ∀ r : Fin 2, derivX E k α (x, y) r 0 = derivX E k β (x, y⁻¹) r 0 := by
    intro r
    have hev : (fun x' : ℂ => E.Mmat k α (x', y) r 0) =ᶠ[𝓝 x]
        fun x' => E.Mmat k β (x', y⁻¹) r 0 := by
      have hc : Continuous (fun x' : ℂ => (x', y)) := continuous_id.prodMk continuous_const
      filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hk)] with x' hx'
      have htr := congrFun (congrFun (E.hM_trans2 k α β hmul x' y hy hx') r) 0
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero] at htr
      exact htr
    exact hev.deriv_eq
  rw [MmatInv_trans2 E hmul hy hk]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero, hcol0 0, hcol0 1]

/-- Type 1 `Dmat` `(0,0)`-entry transition identity. -/
lemma Dmat_trans1_00 {i j : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 1)
    {x y : ℂ} (hx : x ≠ 0) (hi : ptY α (x, y) ∈ E.W i) (hj : ptY α (x, y) ∈ E.W j) :
    Dmat E i j α (x, y) 0 0 =
      -(x⁻¹ ^ 2) * Dmat E i j β (x⁻¹, y) 0 0 +
        x⁻¹ * ((E.MmatInv i β (x⁻¹, y) * derivY E i β (x⁻¹, y)) 0 0 -
          (E.MmatInv j β (x⁻¹, y) * derivY E j β (x⁻¹, y)) 0 0) := by
  have hi' : ptY β (x⁻¹, y) ∈ E.W i := ptY_type1 hmul hx ▸ hi
  have hj' : ptY β (x⁻¹, y) ∈ E.W j := ptY_type1 hmul hx ▸ hj
  let dYT : Matrix (Fin 2) (Fin 2) ℂ := derivMat (fun y' => E.Tmat i j β (x⁻¹, y', 0)) y
  -- Step 1: `derivW i j α (x, y) = x⁻¹ • dYT + (-(x⁻¹^2)) • derivW i j β (x⁻¹, y)`
  have hdW_eq : derivW E i j α (x, y) =
      x⁻¹ • dYT + (-(x⁻¹ ^ 2)) • derivW E i j β (x⁻¹, y) := by
    ext r c
    have hT_eq : ∀ w : ℂ, E.Tmat i j α (x, y, w) r c =
        E.Tmat i j β (x⁻¹, y + x⁻¹ * w, -(x⁻¹ ^ 2) * w) r c := by
      intro w
      have hch := E.hT_chart i j α β (x, y, w) (x⁻¹, y + w / x, -w / x ^ 2)
        (chartX_symm_type1 hmul hx)
      have harg1 : y + w / x = y + x⁻¹ * w := by ring
      have harg2 : -w / x ^ 2 = -(x⁻¹ ^ 2) * w := by field_simp [hx]
      rw [harg1, harg2] at hch
      exact congrFun (congrFun hch r) c
    have hF_diff : DifferentiableAt ℂ (fun q => E.Tmat i j β q r c) (x⁻¹, y, 0) :=
      (E.hT_holo i j β x⁻¹ y hi' hj' r c).differentiableAt (by simp)
    change deriv (fun w => E.Tmat i j α (x, y, w) r c) 0 = _
    simp_rw [hT_eq]
    rw [deriv_comp_type1 hF_diff]
    rfl
  -- Step 2: `M_i^{-1} * dYT * M_j = M_i^{-1} ∂_y M_i - M_j^{-1} ∂_y M_j` in chart `β` at `(x⁻¹, y)`
  have hdYT_eq : E.MmatInv i β (x⁻¹, y) * dYT * E.Mmat j β (x⁻¹, y) =
      E.MmatInv i β (x⁻¹, y) * derivY E i β (x⁻¹, y) -
        E.MmatInv j β (x⁻¹, y) * derivY E j β (x⁻¹, y) := by
    have hev : (fun y' : ℂ => E.Tmat i j β (x⁻¹, y', 0) * E.Mmat j β (x⁻¹, y')) =ᶠ[𝓝 y]
        fun y' => E.Mmat i β (x⁻¹, y') := by
      have hc : Continuous (fun y' : ℂ => (x⁻¹, y')) := continuous_const.prodMk continuous_id
      filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E β hi'),
        hc.continuousAt.eventually (ptY_mem_nhds E β hj')] with y' hyi hyj
      exact E.hTM i j β x⁻¹ y' hyi hyj
    have hT_d : ∀ r c, DifferentiableAt ℂ (fun y' => E.Tmat i j β (x⁻¹, y', 0) r c) y := by
      intro r c
      have h1 := (E.hT_holo i j β x⁻¹ y hi' hj' r c).differentiableAt (by simp)
      have hin : DifferentiableAt ℂ (fun y' : ℂ => (x⁻¹, y', (0 : ℂ))) y :=
        (differentiableAt_const x⁻¹).prodMk (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))
      exact h1.comp y hin
    have hM_d : ∀ r c, DifferentiableAt ℂ (fun y' => E.Mmat j β (x⁻¹, y') r c) y := by
      intro r c
      have h1 := (E.hM_holo j β x⁻¹ y hj' r c).differentiableAt (by simp)
      exact h1.comp y ((differentiableAt_const x⁻¹).prodMk (differentiableAt_id (𝕜 := ℂ)))
    have hpr : derivY E i β (x⁻¹, y) =
        dYT * E.Mmat j β (x⁻¹, y) + E.Tmat i j β (x⁻¹, y, 0) * derivY E j β (x⁻¹, y) := by
      change derivMat (fun y' => E.Mmat i β (x⁻¹, y')) y = _
      rw [← derivMat_congr hev, derivMat_mul hT_d hM_d]
      rfl
    have hMiT : E.MmatInv i β (x⁻¹, y) * E.Tmat i j β (x⁻¹, y, 0) = E.MmatInv j β (x⁻¹, y) := by
      calc E.MmatInv i β (x⁻¹, y) * E.Tmat i j β (x⁻¹, y, 0)
          = E.MmatInv i β (x⁻¹, y) * (E.Tmat i j β (x⁻¹, y, 0) * E.Mmat j β (x⁻¹, y)) *
              E.MmatInv j β (x⁻¹, y) := by
                simp only [Matrix.mul_assoc]; rw [E.hM_mul_inv j β x⁻¹ y hj', mul_one]
        _ = E.MmatInv i β (x⁻¹, y) * E.Mmat i β (x⁻¹, y) * E.MmatInv j β (x⁻¹, y) := by
              rw [E.hTM i j β x⁻¹ y hi' hj']
        _ = E.MmatInv j β (x⁻¹, y) := by rw [E.hMinv_mul i β x⁻¹ y hi', one_mul]
    have hmul := congrArg (E.MmatInv i β (x⁻¹, y) * ·) hpr
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMiT] at hmul
    exact eq_sub_of_add_eq hmul.symm
  -- Step 3: Conjugate by `G = diag(-x⁻¹², 1)` (preserves `(0, 0)` entry!)
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(x⁻¹ ^ 2), 0], ![0, 1]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(x ^ 2), 0], ![0, 1]]
  have hconj00 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (Ginv * A * G) 0 0 = A 0 0 := by
    intro A
    simp only [G, Ginv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    field_simp [hx]
  have hD_conj : Dmat E i j α (x, y) =
      Ginv * (x⁻¹ • (E.MmatInv i β (x⁻¹, y) * derivY E i β (x⁻¹, y) -
          E.MmatInv j β (x⁻¹, y) * derivY E j β (x⁻¹, y)) +
        (-(x⁻¹ ^ 2)) • Dmat E i j β (x⁻¹, y)) * G := by
    unfold Dmat
    rw [MmatInv_trans1 E hmul hx hi, E.hM_trans1 j α β hmul x y hx hj, hdW_eq]
    have hinner : E.MmatInv i β (x⁻¹, y) * (x⁻¹ • dYT + (-(x⁻¹ ^ 2)) • derivW E i j β (x⁻¹, y)) *
        E.Mmat j β (x⁻¹, y) =
        x⁻¹ • (E.MmatInv i β (x⁻¹, y) * derivY E i β (x⁻¹, y) -
            E.MmatInv j β (x⁻¹, y) * derivY E j β (x⁻¹, y)) +
          (-(x⁻¹ ^ 2)) • (E.MmatInv i β (x⁻¹, y) * derivW E i j β (x⁻¹, y) * E.Mmat j β (x⁻¹, y)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hdYT_eq]
    calc Ginv * E.MmatInv i β (x⁻¹, y) * (x⁻¹ • dYT + (-(x⁻¹ ^ 2)) • derivW E i j β (x⁻¹, y)) *
          (E.Mmat j β (x⁻¹, y) * G)
        = Ginv * (E.MmatInv i β (x⁻¹, y) * (x⁻¹ • dYT + (-(x⁻¹ ^ 2)) • derivW E i j β (x⁻¹, y)) *
            E.Mmat j β (x⁻¹, y)) * G := by simp only [Matrix.mul_assoc]
      _ = Ginv * (x⁻¹ • (E.MmatInv i β (x⁻¹, y) * derivY E i β (x⁻¹, y) -
            E.MmatInv j β (x⁻¹, y) * derivY E j β (x⁻¹, y)) +
          (-(x⁻¹ ^ 2)) • (E.MmatInv i β (x⁻¹, y) * derivW E i j β (x⁻¹, y) * E.Mmat j β (x⁻¹, y))) * G := by
            rw [hinner]
  rw [hD_conj, hconj00]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Type 2 `Dmat` `(0,0)`-entry transition identity. -/
lemma Dmat_trans2_00 {i j : Fin E.N} {α β : Fin 4} (hmul : v4Mul α β = 2)
    {x y : ℂ} (hy : y ≠ 0) (hi : ptY α (x, y) ∈ E.W i) (hj : ptY α (x, y) ∈ E.W j) :
    Dmat E i j α (x, y) 0 0 =
      -(y⁻¹ ^ 2) * Dmat E i j β (x, y⁻¹) 0 0 +
        y⁻¹ * ((E.MmatInv i β (x, y⁻¹) * derivX E i β (x, y⁻¹)) 0 0 -
          (E.MmatInv j β (x, y⁻¹) * derivX E j β (x, y⁻¹)) 0 0) := by
  have hi' : ptY β (x, y⁻¹) ∈ E.W i := ptY_type2 hmul hy ▸ hi
  have hj' : ptY β (x, y⁻¹) ∈ E.W j := ptY_type2 hmul hy ▸ hj
  let dXT : Matrix (Fin 2) (Fin 2) ℂ := derivMat (fun x' => E.Tmat i j β (x', y⁻¹, 0)) x
  have hdW_eq : derivW E i j α (x, y) =
      y⁻¹ • dXT + (-(y⁻¹ ^ 2)) • derivW E i j β (x, y⁻¹) := by
    ext r c
    have hT_eq : ∀ w : ℂ, E.Tmat i j α (x, y, w) r c =
        E.Tmat i j β (x + y⁻¹ * w, y⁻¹, -(y⁻¹ ^ 2) * w) r c := by
      intro w
      have hch := E.hT_chart i j α β (x, y, w) (x + w / y, y⁻¹, -w / y ^ 2)
        (chartX_symm_type2 hmul hy)
      have harg1 : x + w / y = x + y⁻¹ * w := by ring
      have harg2 : -w / y ^ 2 = -(y⁻¹ ^ 2) * w := by field_simp [hy]
      rw [harg1, harg2] at hch
      exact congrFun (congrFun hch r) c
    have hF_diff : DifferentiableAt ℂ (fun q => E.Tmat i j β q r c) (x, y⁻¹, 0) :=
      (E.hT_holo i j β x y⁻¹ hi' hj' r c).differentiableAt (by simp)
    change deriv (fun w => E.Tmat i j α (x, y, w) r c) 0 = _
    simp_rw [hT_eq]
    rw [deriv_comp_type2 hF_diff]
    rfl
  have hdXT_eq : E.MmatInv i β (x, y⁻¹) * dXT * E.Mmat j β (x, y⁻¹) =
      E.MmatInv i β (x, y⁻¹) * derivX E i β (x, y⁻¹) -
        E.MmatInv j β (x, y⁻¹) * derivX E j β (x, y⁻¹) := by
    have hev : (fun x' : ℂ => E.Tmat i j β (x', y⁻¹, 0) * E.Mmat j β (x', y⁻¹)) =ᶠ[𝓝 x]
        fun x' => E.Mmat i β (x', y⁻¹) := by
      have hc : Continuous (fun x' : ℂ => (x', y⁻¹)) := continuous_id.prodMk continuous_const
      filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E β hi'),
        hc.continuousAt.eventually (ptY_mem_nhds E β hj')] with x' hxi hxj
      exact E.hTM i j β x' y⁻¹ hxi hxj
    have hT_d : ∀ r c, DifferentiableAt ℂ (fun x' => E.Tmat i j β (x', y⁻¹, 0) r c) x := by
      intro r c
      have h1 := (E.hT_holo i j β x y⁻¹ hi' hj' r c).differentiableAt (by simp)
      exact h1.comp x ((differentiableAt_id (𝕜 := ℂ)).prodMk
        ((differentiableAt_const y⁻¹).prodMk (differentiableAt_const (0 : ℂ))))
    have hM_d : ∀ r c, DifferentiableAt ℂ (fun x' => E.Mmat j β (x', y⁻¹) r c) x := by
      intro r c
      have h1 := (E.hM_holo j β x y⁻¹ hj' r c).differentiableAt (by simp)
      exact h1.comp x ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const y⁻¹))
    have hpr : derivX E i β (x, y⁻¹) =
        dXT * E.Mmat j β (x, y⁻¹) + E.Tmat i j β (x, y⁻¹, 0) * derivX E j β (x, y⁻¹) := by
      change derivMat (fun x' => E.Mmat i β (x', y⁻¹)) x = _
      rw [← derivMat_congr hev, derivMat_mul hT_d hM_d]
      rfl
    have hMiT : E.MmatInv i β (x, y⁻¹) * E.Tmat i j β (x, y⁻¹, 0) = E.MmatInv j β (x, y⁻¹) := by
      calc E.MmatInv i β (x, y⁻¹) * E.Tmat i j β (x, y⁻¹, 0)
          = E.MmatInv i β (x, y⁻¹) * (E.Tmat i j β (x, y⁻¹, 0) * E.Mmat j β (x, y⁻¹)) *
              E.MmatInv j β (x, y⁻¹) := by
                simp only [Matrix.mul_assoc]; rw [E.hM_mul_inv j β x y⁻¹ hj', mul_one]
        _ = E.MmatInv i β (x, y⁻¹) * E.Mmat i β (x, y⁻¹) * E.MmatInv j β (x, y⁻¹) := by
              rw [E.hTM i j β x y⁻¹ hi' hj']
        _ = E.MmatInv j β (x, y⁻¹) := by rw [E.hMinv_mul i β x y⁻¹ hi', one_mul]
    have hmul := congrArg (E.MmatInv i β (x, y⁻¹) * ·) hpr
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMiT] at hmul
    exact eq_sub_of_add_eq hmul.symm
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -(y⁻¹ ^ 2)]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -(y ^ 2)]]
  have hconj00 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (Ginv * A * G) 0 0 = A 0 0 := by
    intro A
    simp only [G, Ginv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero]
  have hD_conj : Dmat E i j α (x, y) =
      Ginv * (y⁻¹ • (E.MmatInv i β (x, y⁻¹) * derivX E i β (x, y⁻¹) -
          E.MmatInv j β (x, y⁻¹) * derivX E j β (x, y⁻¹)) +
        (-(y⁻¹ ^ 2)) • Dmat E i j β (x, y⁻¹)) * G := by
    unfold Dmat
    rw [MmatInv_trans2 E hmul hy hi, E.hM_trans2 j α β hmul x y hy hj, hdW_eq]
    have hinner : E.MmatInv i β (x, y⁻¹) * (y⁻¹ • dXT + (-(y⁻¹ ^ 2)) • derivW E i j β (x, y⁻¹)) *
        E.Mmat j β (x, y⁻¹) =
        y⁻¹ • (E.MmatInv i β (x, y⁻¹) * derivX E i β (x, y⁻¹) -
            E.MmatInv j β (x, y⁻¹) * derivX E j β (x, y⁻¹)) +
          (-(y⁻¹ ^ 2)) • (E.MmatInv i β (x, y⁻¹) * derivW E i j β (x, y⁻¹) * E.Mmat j β (x, y⁻¹)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hdXT_eq]
    calc Ginv * E.MmatInv i β (x, y⁻¹) * (y⁻¹ • dXT + (-(y⁻¹ ^ 2)) • derivW E i j β (x, y⁻¹)) *
          (E.Mmat j β (x, y⁻¹) * G)
        = Ginv * (E.MmatInv i β (x, y⁻¹) * (y⁻¹ • dXT + (-(y⁻¹ ^ 2)) • derivW E i j β (x, y⁻¹)) *
            E.Mmat j β (x, y⁻¹)) * G := by simp only [Matrix.mul_assoc]
      _ = Ginv * (y⁻¹ • (E.MmatInv i β (x, y⁻¹) * derivX E i β (x, y⁻¹) -
            E.MmatInv j β (x, y⁻¹) * derivX E j β (x, y⁻¹)) +
          (-(y⁻¹ ^ 2)) • (E.MmatInv i β (x, y⁻¹) * derivW E i j β (x, y⁻¹) * E.Mmat j β (x, y⁻¹))) * G := by
            rw [hinner]
  rw [hD_conj, hconj00]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Type 1 `θy` transition identity: `θy α (x, y) + x⁻¹² θy β (x⁻¹, y) = -x⁻¹ ∂_ȳ(γy α)`. -/
lemma θy_trans1 {α β : Fin 4} (hmul : v4Mul α β = 1) (x y : ℂ) (hx : x ≠ 0) :
    θy E α (x, y) + x⁻¹ ^ 2 * θy E β (x⁻¹, y) = -x⁻¹ * dbar2 (γy E α) x y := by
  let i := pickIdx E α (x, y)
  have hi : ptY α (x, y) ∈ E.W i := ptY_mem_W_pickIdx E α (x, y)
  have hi' : ptY β (x⁻¹, y) ∈ E.W i := ptY_type1 hmul hx ▸ hi
  rw [θy_eq_of_mem E hi, θy_eq_of_mem E hi']
  have hev_S : (fun y' : ℂ => Smat E i α (x, y') 0 0) =ᶠ[𝓝 y]
      fun y' => -(x⁻¹ ^ 2) * Smat E i β (x⁻¹, y') 0 0 +
        x⁻¹ * (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0 -
        x⁻¹ * γy E α (x, y') := by
    have hc : Continuous (fun y' : ℂ => (x, y')) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hi)] with y' hy'
    have hsum : ∀ k : Fin E.N,
        E.ρC k α (x, y') * Dmat E i k α (x, y') 0 0 =
          -(x⁻¹ ^ 2) * (E.ρC k β (x⁻¹, y') * Dmat E i k β (x⁻¹, y') 0 0) +
          x⁻¹ * (E.ρC k α (x, y') * (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0) -
          x⁻¹ * (E.ρC k α (x, y') * (E.MmatInv k α (x, y') * derivY E k α (x, y')) 0 0) := by
      intro k
      rw [← E.hρ_trans1 k α β hmul x y' hx]
      by_cases hk : ptY α (x, y') ∈ E.W k
      · rw [Dmat_trans1_00 E hmul hx hy' hk, MInv_derivY_trans1 E hmul hx hk]; ring
      · have h0 : E.ρC k α (x, y') = 0 := Filter.EventuallyEq.eq_of_nhds (E.hρ_supp k α (x, y') hk)
        simp [h0]
    simp only [Smat, γy, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, E.hρ_sum α (x, y'),
        one_mul]
  have hSβ_R : DifferentiableAt ℝ (fun y' => Smat E i β (x⁻¹, y') 0 0) y := by
    have h1 : ContDiffAt ℝ 1 (fun q => Smat E i β q 0 0) (x⁻¹, y) :=
      (contDiffAt_Smat_real E hi' 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (h1.differentiableAt (by simp)).comp y ((differentiableAt_const x⁻¹).prodMk differentiableAt_id)
  have hM_C : DifferentiableAt ℂ (fun y' => (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0) y := by
    have h1 := (contDiffAt_MInv_derivY E hi' 0 0).differentiableAt (by simp)
    exact h1.comp y ((differentiableAt_const x⁻¹).prodMk (differentiableAt_id (𝕜 := ℂ)))
  have hM_R : DifferentiableAt ℝ (fun y' => (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0) y :=
    (hM_C.hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hγ_R : DifferentiableAt ℝ (fun y' => γy E α (x, y')) y := by
    have h1 := (contDiff_γy E α).differentiable (by simp) (x, y)
    exact h1.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
  have h1R : DifferentiableAt ℝ (fun y' => -(x⁻¹ ^ 2) * Smat E i β (x⁻¹, y') 0 0) y :=
    (differentiableAt_const _).mul hSβ_R
  have h2R : DifferentiableAt ℝ (fun y' => x⁻¹ * (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0) y :=
    (differentiableAt_const _).mul hM_R
  have h12R : DifferentiableAt ℝ (fun y' =>
      -(x⁻¹ ^ 2) * Smat E i β (x⁻¹, y') 0 0 +
        x⁻¹ * (E.MmatInv i β (x⁻¹, y') * derivY E i β (x⁻¹, y')) 0 0) y :=
    h1R.add h2R
  have h3R : DifferentiableAt ℝ (fun y' => x⁻¹ * γy E α (x, y')) y :=
    (differentiableAt_const _).mul hγ_R
  unfold dbar2
  rw [dbar_congr_eventuallyEq hev_S, dbar_sub h12R h3R, dbar_add h1R h2R,
      dbar_const_mul _ hSβ_R, dbar_const_mul _ hM_R, dbar_const_mul _ hγ_R,
      dbar_eq_zero_of_differentiableAt hM_C]
  ring

/-- Type 2 `θx` transition identity: `θx α (x, y) + y⁻¹² θx β (x, y⁻¹) = -y⁻¹ ∂_x̄(γx α)`. -/
lemma θx_trans2 {α β : Fin 4} (hmul : v4Mul α β = 2) (x y : ℂ) (hy : y ≠ 0) :
    θx E α (x, y) + y⁻¹ ^ 2 * θx E β (x, y⁻¹) = -y⁻¹ * dbar1 (γx E α) x y := by
  let i := pickIdx E α (x, y)
  have hi : ptY α (x, y) ∈ E.W i := ptY_mem_W_pickIdx E α (x, y)
  have hi' : ptY β (x, y⁻¹) ∈ E.W i := ptY_type2 hmul hy ▸ hi
  rw [θx_eq_of_mem E hi, θx_eq_of_mem E hi']
  have hev_S : (fun x' : ℂ => Smat E i α (x', y) 0 0) =ᶠ[𝓝 x]
      fun x' => -(y⁻¹ ^ 2) * Smat E i β (x', y⁻¹) 0 0 +
        y⁻¹ * (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0 -
        y⁻¹ * γx E α (x', y) := by
    have hc : Continuous (fun x' : ℂ => (x', y)) := continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually (ptY_mem_nhds E α hi)] with x' hx'
    have hsum : ∀ k : Fin E.N,
        E.ρC k α (x', y) * Dmat E i k α (x', y) 0 0 =
          -(y⁻¹ ^ 2) * (E.ρC k β (x', y⁻¹) * Dmat E i k β (x', y⁻¹) 0 0) +
          y⁻¹ * (E.ρC k α (x', y) * (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0) -
          y⁻¹ * (E.ρC k α (x', y) * (E.MmatInv k α (x', y) * derivX E k α (x', y)) 0 0) := by
      intro k
      rw [← E.hρ_trans2 k α β hmul x' y hy]
      by_cases hk : ptY α (x', y) ∈ E.W k
      · rw [Dmat_trans2_00 E hmul hy hx' hk, MInv_derivX_trans2 E hmul hy hk]; ring
      · have h0 : E.ρC k α (x', y) = 0 := Filter.EventuallyEq.eq_of_nhds (E.hρ_supp k α (x', y) hk)
        simp [h0]
    simp only [Smat, γx, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, E.hρ_sum α (x', y),
        one_mul]
  have hSβ_R : DifferentiableAt ℝ (fun x' => Smat E i β (x', y⁻¹) 0 0) x := by
    have h1 : ContDiffAt ℝ 1 (fun q => Smat E i β q 0 0) (x, y⁻¹) :=
      (contDiffAt_Smat_real E hi' 0 0).of_le (WithTop.coe_le_coe.mpr le_top)
    have hin : DifferentiableAt ℝ (fun x' : ℂ => (x', y⁻¹)) x :=
      differentiableAt_id.prodMk (differentiableAt_const y⁻¹)
    exact (h1.differentiableAt (by simp)).comp x hin
  have hM_C : DifferentiableAt ℂ (fun x' => (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0) x := by
    have h1 := (contDiffAt_MInv_derivX E hi' 0 0).differentiableAt (by simp)
    have hin : DifferentiableAt ℂ (fun x' : ℂ => (x', y⁻¹)) x :=
      differentiableAt_id.prodMk (differentiableAt_const y⁻¹)
    exact h1.comp x hin
  have hM_R : DifferentiableAt ℝ (fun x' => (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0) x :=
    (hM_C.hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hγ_R : DifferentiableAt ℝ (fun x' => γx E α (x', y)) x := by
    have h1 : DifferentiableAt ℝ (γx E α) (x, y) := (contDiff_γx E α).differentiable (by simp) (x, y)
    have hin : DifferentiableAt ℝ (fun x' : ℂ => (x', y)) x :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    exact DifferentiableAt.comp (f := fun x' : ℂ => (x', y)) (g := γx E α) x h1 hin
  have h1R : DifferentiableAt ℝ (fun x' => -(y⁻¹ ^ 2) * Smat E i β (x', y⁻¹) 0 0) x :=
    (differentiableAt_const _).mul hSβ_R
  have h2R : DifferentiableAt ℝ (fun x' => y⁻¹ * (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0) x :=
    (differentiableAt_const _).mul hM_R
  have h12R : DifferentiableAt ℝ (fun x' =>
      -(y⁻¹ ^ 2) * Smat E i β (x', y⁻¹) 0 0 +
        y⁻¹ * (E.MmatInv i β (x', y⁻¹) * derivX E i β (x', y⁻¹)) 0 0) x :=
    h1R.add h2R
  have h3R : DifferentiableAt ℝ (fun x' => y⁻¹ * γx E α (x', y)) x :=
    (differentiableAt_const _).mul hγ_R
  unfold dbar1
  rw [dbar_congr_eventuallyEq hev_S, dbar_sub h12R h3R, dbar_add h1R h2R,
      dbar_const_mul _ hSβ_R, dbar_const_mul _ hM_R, dbar_const_mul _ hγ_R,
      dbar_eq_zero_of_differentiableAt hM_C]
  ring

end GivenExtData

/-- No `ExtData` can exist for `T(Quadric) ⊂ CP3`. -/
theorem no_extData (E : ExtData) : False :=
  main_obstruction_contradiction (θx E) (θy E) (γx E) (γy E)
    (contDiff_θx E)
    (contDiff_θy E)
    (fun α => (contDiff_γx E α).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun α => (contDiff_γy E α).of_le (WithTop.coe_le_coe.mpr le_top))
    (dbar2_θx_eq_dbar1_θy E)
    (θx_trans2 E (α := 0) (β := 2) rfl)
    (θx_trans2 E (α := 1) (β := 3) rfl)
    (θy_trans1 E (α := 0) (β := 1) rfl)
    (θy_trans1 E (α := 2) (β := 3) rfl)
    (γx_trans1 E (α := 0) (β := 1) rfl)
    (γy_trans2 E (α := 0) (β := 2) rfl)

/-- Final geometric contradiction: `T(Quadric)` does not extend holomorphically to any open
neighborhood `U ⊇ Quadric` in `CP3`. -/
theorem no_holomorphic_extension
    (U : TopologicalSpace.Opens CP3) (hYU : Quadric ⊆ (U : Set CP3))
    (V : HolomorphicVectorBundle U (H := ComplexModel 3) (ComplexModel 2))
    (hRestrict : RestrictsToTangentBundle Quadric U hYU V) : False := by
  rcases exists_extData U hYU V hRestrict with ⟨E⟩
  exact no_extData E

end MO249050.BundleObstruction

end BundleObstructionModule


section MainModule

/-!
# Disproof of MO249050: Extending the Tangent Bundle of a Submanifold

Specializes `OMA.S_mo_249050.main` to the universe-lifted smooth quadric surface
`ULift.{u} Quadric ≅ ℙ¹ × ℙ¹` embedded in `ULift.{u} CP3 ≅ ℂP³`, pulls back any
hypothetical holomorphic extension of its tangent bundle down to `CP3`, and derives
`False` from `MO249050.BundleObstruction.no_holomorphic_extension`.
-/


namespace MO249050.ULiftBridge

open Bundle TopologicalSpace Topology
open scoped ContDiff Manifold
open OMA.S_mo_249050 MO249050.ProjectiveQuadric MO249050.BundleObstruction

universe u

/-- Universe-lifted `CP3`. -/
abbrev UCP3 : Type u := ULift.{u} CP3

/-- Universe-lifted quadric subset of `UCP3`. -/
def UQuadric : Set UCP3 := ULift.down ⁻¹' Quadric

/-- Homeomorphism `UQuadric ≃ₜ Quadric`. -/
def homeoUQuadric : UQuadric.{u} ≃ₜ Quadric where
  toFun q := ⟨q.val.down, q.property⟩
  invFun q := ⟨ULift.up q.val, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma isCompact_UQuadric : IsCompact UQuadric.{u} := by
  have heq : UQuadric.{u} = Homeomorph.ulift.symm '' Quadric := by
    ext p
    constructor
    · intro hp
      exact ⟨p.down, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq
  rw [heq]
  exact isCompact_quadric.image Homeomorph.ulift.symm.continuous

/-- Transfer a partial homeomorphism along a homeomorphism `e : A ≃ₜ B`. -/
def liftChart {A : Type*} {B : Type*} {H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    (e : A ≃ₜ B) (φ : OpenPartialHomeomorph B H) : OpenPartialHomeomorph A H :=
  e.toOpenPartialHomeomorph.trans φ

lemma liftChart_symm_trans {A : Type*} {B : Type*} {H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    (e : A ≃ₜ B) (φ ψ : OpenPartialHomeomorph B H) :
    (liftChart e φ).symm.trans (liftChart e ψ) = φ.symm.trans ψ := by
  apply OpenPartialHomeomorph.ext
  · intro x
    simp [liftChart]
  · intro x
    simp [liftChart]
  · ext x
    simp [liftChart]

/-- ChartedSpace transferred from `B` to `A` along `e : A ≃ₜ B`. -/
abbrev chartedSpaceOfHomeo {A : Type*} {B : Type*} {H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [ChartedSpace H B] (e : A ≃ₜ B) : ChartedSpace H A where
  atlas := liftChart e '' atlas H B
  chartAt x := liftChart e (chartAt H (e x))
  mem_chart_source x := by
    simp only [liftChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.univ_inter, Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply]
    exact mem_chart_source H (e x)
  chart_mem_atlas x := ⟨chartAt H (e x), chart_mem_atlas H (e x), rfl⟩

lemma isManifold_of_homeo {A : Type*} {B : Type*} {E H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : ModelWithCorners ℂ E H) [ChartedSpace H B] [IsManifold I ω B]
    (e : A ≃ₜ B) :
    letI : ChartedSpace H A := chartedSpaceOfHomeo e
    IsManifold I ω A := by
  let _ : ChartedSpace H A := chartedSpaceOfHomeo e
  refine @IsManifold.mk ℂ _ E _ _ H _ I ω A _ _ ?_
  constructor
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  rw [liftChart_symm_trans]
  exact HasGroupoid.compatible (G := contDiffGroupoid ω I) hφ hψ

lemma secondCountable_UCP3 : SecondCountableTopology UCP3.{u} :=
  Homeomorph.ulift.isInducing.secondCountableTopology

lemma contMDiff_homeo_fwd {A : Type*} {B : Type*} {E H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : ModelWithCorners ℂ E H) [I.Boundaryless] [ChartedSpace H B]
    (e : A ≃ₜ B) :
    letI : ChartedSpace H A := chartedSpaceOfHomeo e
    ContMDiff I I ω e := by
  let _ : ChartedSpace H A := chartedSpaceOfHomeo e
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hmem : extChartAt I (e x) (e x) ∈ (extChartAt I (e x)).target :=
    (extChartAt I (e x)).map_source (mem_extChartAt_source (e x))
  have heq : (extChartAt I (e x) ∘ e ∘ (extChartAt I x).symm) =ᶠ[𝓝[Set.range I] extChartAt I x x] id := by
    have hopen : IsOpen (extChartAt I (e x)).target := isOpen_extChartAt_target (e x)
    have hmem' : extChartAt I x x ∈ (extChartAt I (e x)).target := hmem
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem')] with z hz
    change extChartAt I (e x) (e ((extChartAt I x).symm z)) = z
    have hinv : e ((extChartAt I x).symm z) = (extChartAt I (e x)).symm z := by
      change e (e.symm ((chartAt H (e x)).symm (I.symm z))) = (chartAt H (e x)).symm (I.symm z)
      exact e.apply_symm_apply _
    rw [hinv]
    exact (extChartAt I (e x)).right_inv hz
  exact contDiffWithinAt_id.congr_of_eventuallyEq heq (by
    change extChartAt I (e x) (e ((extChartAt I x).symm (extChartAt I x x))) = extChartAt I x x
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    rfl)

lemma contMDiff_homeo_symm {A : Type*} {B : Type*} {E H : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : ModelWithCorners ℂ E H) [I.Boundaryless] [ChartedSpace H B]
    (e : A ≃ₜ B) :
    letI : ChartedSpace H A := chartedSpaceOfHomeo e
    ContMDiff I I ω e.symm := by
  let _ : ChartedSpace H A := chartedSpaceOfHomeo e
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have hmem : extChartAt I y y ∈ (extChartAt I y).target :=
    (extChartAt I y).map_source (mem_extChartAt_source y)
  have heq : (extChartAt I (e.symm y) ∘ e.symm ∘ (extChartAt I y).symm) =ᶠ[𝓝[Set.range I] extChartAt I y y] id := by
    have hopen : IsOpen (extChartAt I y).target := isOpen_extChartAt_target y
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
    change extChartAt I (e.symm y) (e.symm ((extChartAt I y).symm z)) = z
    have hstep : extChartAt I (e.symm y) (e.symm ((extChartAt I y).symm z)) =
        extChartAt I y ((extChartAt I y).symm z) := by
      change I (chartAt H (e (e.symm y)) (e (e.symm ((extChartAt I y).symm z)))) =
        I (chartAt H y ((extChartAt I y).symm z))
      simp only [e.apply_symm_apply]
    rw [hstep, (extChartAt I y).right_inv hz]
  exact contDiffWithinAt_id.congr_of_eventuallyEq heq (by
    change extChartAt I (e.symm y) (e.symm ((extChartAt I y).symm (extChartAt I y y))) = extChartAt I y y
    rw [(extChartAt I y).left_inv (mem_extChartAt_source y)]
    change I (chartAt H (e (e.symm y)) (e (e.symm y))) = I (chartAt H y y)
    simp only [e.apply_symm_apply])

lemma isImmersion_UQuadric :
    letI : ChartedSpace (ComplexModel 3) UCP3.{u} := chartedSpaceOfHomeo Homeomorph.ulift
    letI : IsManifold 𝓘(ℂ, ComplexModel 3) ω UCP3.{u} :=
      isManifold_of_homeo 𝓘(ℂ, ComplexModel 3) Homeomorph.ulift
    letI : ChartedSpace (ComplexModel 2) UQuadric.{u} := chartedSpaceOfHomeo homeoUQuadric
    letI : IsManifold 𝓘(ℂ, ComplexModel 2) ω UQuadric.{u} :=
      isManifold_of_homeo 𝓘(ℂ, ComplexModel 2) homeoUQuadric
    Manifold.IsImmersion 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 3) ω
      (Subtype.val : UQuadric.{u} → UCP3.{u}) := by
  let _ : ChartedSpace (ComplexModel 3) UCP3.{u} := chartedSpaceOfHomeo Homeomorph.ulift
  let _ : IsManifold 𝓘(ℂ, ComplexModel 3) ω UCP3.{u} :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 3) Homeomorph.ulift
  let _ : ChartedSpace (ComplexModel 2) UQuadric.{u} := chartedSpaceOfHomeo homeoUQuadric
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) ω UQuadric.{u} :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 2) homeoUQuadric
  refine ⟨ℂ, inferInstance, inferInstance, fun q => ?_⟩
  rcases chartY_source_cover (homeoUQuadric q) with ⟨α, hq⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts equivCM2ProdC
    (liftChart homeoUQuadric (chartY α)) (liftChart Homeomorph.ulift (chartX α))
    (by simpa [liftChart] using hq)
    (by
      simp only [liftChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Set.univ_inter, Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply]
      exact hq)
    (IsManifold.subset_maximalAtlas ⟨chartY α, ⟨α, rfl⟩, rfl⟩)
    (IsManifold.subset_maximalAtlas ⟨chartX α, ⟨α, rfl⟩, rfl⟩)
    (fun x hx => by
      simp only [liftChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Set.univ_inter, Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply] at hx ⊢
      exact hx) ?_
  intro u _
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq]
  change chartX α ((chartX α).symm (embed23 u)) = toCM3 (u 0) (u 1) 0
  rw [(chartX α).right_inv (by rw [chartX_target]; exact Set.mem_univ _), embed23_apply]

/-- Pulling back a `HolomorphicVectorBundle` over `U' ⊆ UCP3` to `U ⊆ CP3` along `ULift.up`. -/
lemma no_extension_UCP3 :
    letI : ChartedSpace (ComplexModel 3) UCP3.{u} := chartedSpaceOfHomeo Homeomorph.ulift
    letI : IsManifold 𝓘(ℂ, ComplexModel 3) ω UCP3.{u} :=
      isManifold_of_homeo 𝓘(ℂ, ComplexModel 3) Homeomorph.ulift
    letI : ChartedSpace (ComplexModel 2) UQuadric.{u} := chartedSpaceOfHomeo homeoUQuadric
    letI : IsManifold 𝓘(ℂ, ComplexModel 2) ω UQuadric.{u} :=
      isManifold_of_homeo 𝓘(ℂ, ComplexModel 2) homeoUQuadric
    ∀ (U' : Opens UCP3.{u}) (hYU' : UQuadric.{u} ⊆ (U' : Set UCP3.{u}))
      (V' : HolomorphicVectorBundle U' (H := ComplexModel 3) (ComplexModel 2)),
      RestrictsToTangentBundle UQuadric.{u} U' hYU' V' → False := by
  let _ : ChartedSpace (ComplexModel 3) UCP3.{u} := chartedSpaceOfHomeo Homeomorph.ulift
  let _ : IsManifold 𝓘(ℂ, ComplexModel 3) ω UCP3.{u} :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 3) Homeomorph.ulift
  let _ : ChartedSpace (ComplexModel 2) UQuadric.{u} := chartedSpaceOfHomeo homeoUQuadric
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) ω UQuadric.{u} :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 2) homeoUQuadric
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) 1 Quadric := IsManifold.of_le (n := ω) le_top
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) 1 UQuadric.{u} := IsManifold.of_le (n := ω) le_top
  intro U' hYU' V' hRestrict'
  let _ := V'.addCommMonoid
  let _ := V'.module
  let _ := V'.fiberTopology
  let _ := V'.totalSpaceTopology
  let _ := V'.fiberBundle
  let _ := V'.vectorBundle
  let _ := V'.contMDiffVectorBundle
  -- Pull back `U'` to an open subset `U ⊆ CP3`
  let U : Opens CP3 := ⟨Homeomorph.ulift.symm ⁻¹' (U' : Set UCP3.{u}),
    U'.isOpen.preimage Homeomorph.ulift.symm.continuous⟩
  have hYU : Quadric ⊆ (U : Set CP3) := fun q hq => hYU' hq
  let f : C(U, U') :=
    ⟨fun x => ⟨ULift.up x.val, x.property⟩,
      (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf_mdiff : ContMDiff 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 3) ω f := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨f.continuous.continuousAt, ?_⟩
    have hmem : extChartAt 𝓘(ℂ, ComplexModel 3) x x ∈ (extChartAt 𝓘(ℂ, ComplexModel 3) x).target :=
      (extChartAt 𝓘(ℂ, ComplexModel 3) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt 𝓘(ℂ, ComplexModel 3) x).target := isOpen_extChartAt_target x
    have hchart_eq : ∀ y : U,
        extChartAt 𝓘(ℂ, ComplexModel 3) (f x) (f y) = extChartAt 𝓘(ℂ, ComplexModel 3) x y :=
      fun _ => rfl
    have heq : (extChartAt 𝓘(ℂ, ComplexModel 3) (f x) ∘ f ∘ (extChartAt 𝓘(ℂ, ComplexModel 3) x).symm) =ᶠ[
        𝓝[Set.range 𝓘(ℂ, ComplexModel 3)] extChartAt 𝓘(ℂ, ComplexModel 3) x x] id := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      change extChartAt 𝓘(ℂ, ComplexModel 3) (f x) (f ((extChartAt 𝓘(ℂ, ComplexModel 3) x).symm z)) = z
      rw [hchart_eq, (extChartAt 𝓘(ℂ, ComplexModel 3) x).right_inv hz]
    exact contDiffWithinAt_id.congr_of_eventuallyEq heq (by
      change extChartAt 𝓘(ℂ, ComplexModel 3) (f x) (f ((extChartAt 𝓘(ℂ, ComplexModel 3) x).symm
        (extChartAt 𝓘(ℂ, ComplexModel 3) x x))) = extChartAt 𝓘(ℂ, ComplexModel 3) x x
      rw [hchart_eq, (extChartAt 𝓘(ℂ, ComplexModel 3) x).left_inv (mem_extChartAt_source x)])
  -- Pull back `V'` along `f : U → U'`
  let fM : ContMDiffMap 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 3) U U' ω := ⟨f, hf_mdiff⟩
  let _ : ContMDiffVectorBundle ω (ComplexModel 2) (Bundle.Pullback (f : U → U') V'.fiber)
      𝓘(ℂ, ComplexModel 3) :=
    ContMDiffVectorBundle.pullback (ComplexModel 2) V'.fiber 𝓘(ℂ, ComplexModel 3) fM
  let V : HolomorphicVectorBundle U (H := ComplexModel 3) (ComplexModel 2) :=
    { fiber := Bundle.Pullback (f : U → U') V'.fiber }
  -- Transport `hRestrict'` to `RestrictsToTangentBundle Quadric U hYU V`
  rcases hRestrict' with ⟨e', he'_fwd, he'_inv⟩
  let inc : C(Quadric, U) :=
    ⟨fun y => ⟨y.val, hYU y.property⟩,
      continuous_subtype_val.subtype_mk (fun y : Quadric => hYU y.property)⟩
  let inc' : C(UQuadric.{u}, U') :=
    ⟨fun y => ⟨y.val, hYU' y.property⟩,
      continuous_subtype_val.subtype_mk (fun y : UQuadric.{u} => hYU' y.property)⟩
  let e : ∀ y : Quadric,
      TangentSpace 𝓘(ℂ, ComplexModel 2) y ≃L[ℂ] (Bundle.Pullback (inc : Quadric → U) V.fiber) y :=
    fun y => e' (homeoUQuadric.symm y)
  have heY_fwd_mdiff : ContMDiff 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 2) ω homeoUQuadric :=
    contMDiff_homeo_fwd 𝓘(ℂ, ComplexModel 2) homeoUQuadric
  have heY_symm_mdiff : ContMDiff 𝓘(ℂ, ComplexModel 2) 𝓘(ℂ, ComplexModel 2) ω homeoUQuadric.symm :=
    contMDiff_homeo_symm 𝓘(ℂ, ComplexModel 2) homeoUQuadric
  -- Tangent bundle lift `T(homeoUQuadric.symm)` is `ContMDiff`
  have hT_symm : ContMDiff (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2))
      (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) ω
      (fun v : TangentBundle 𝓘(ℂ, ComplexModel 2) Quadric =>
        (TotalSpace.mk (homeoUQuadric.symm v.proj) v.snd :
          TangentBundle 𝓘(ℂ, ComplexModel 2) UQuadric.{u})) := by
    intro v
    rw [contMDiffAt_totalSpace]
    refine ⟨(heY_symm_mdiff v.proj).comp v (contMDiffAt_proj _), ?_⟩
    have htr : ContMDiffAt (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) 𝓘(ℂ, ComplexModel 2) ω
        (fun w : TangentBundle 𝓘(ℂ, ComplexModel 2) Quadric =>
          (trivializationAt (ComplexModel 2) (TangentSpace 𝓘(ℂ, ComplexModel 2)) v.proj w).2) v :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine htr.congr_of_eventuallyEq ?_
    filter_upwards with w
    simp only [TangentBundle.trivializationAt_apply, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, fderivWithin_univ,
      Function.id_comp, Function.comp_id]
    rfl
  -- Tangent bundle lift `T(homeoUQuadric)` is `ContMDiff`
  have hT_fwd : ContMDiff (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2))
      (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) ω
      (fun v : TangentBundle 𝓘(ℂ, ComplexModel 2) UQuadric.{u} =>
        (TotalSpace.mk (homeoUQuadric v.proj) v.snd :
          TangentBundle 𝓘(ℂ, ComplexModel 2) Quadric)) := by
    intro v
    rw [contMDiffAt_totalSpace]
    refine ⟨(heY_fwd_mdiff v.proj).comp v (contMDiffAt_proj _), ?_⟩
    have htr : ContMDiffAt (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) 𝓘(ℂ, ComplexModel 2) ω
        (fun w : TangentBundle 𝓘(ℂ, ComplexModel 2) UQuadric.{u} =>
          (trivializationAt (ComplexModel 2) (TangentSpace 𝓘(ℂ, ComplexModel 2)) v.proj w).2) v :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine htr.congr_of_eventuallyEq ?_
    filter_upwards with w
    simp only [TangentBundle.trivializationAt_apply, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, fderivWithin_univ,
      Function.id_comp, Function.comp_id]
    rfl
  -- Pullback total-space transport `inc' *ᵖ V' → inc *ᵖ (f *ᵖ V')`
  have hP_fwd : ContMDiff (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2))
      (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) ω
      (fun v : TotalSpace (ComplexModel 2) (Bundle.Pullback (inc' : UQuadric.{u} → U') V'.fiber) =>
        (TotalSpace.mk (homeoUQuadric v.proj) v.snd :
          TotalSpace (ComplexModel 2) (Bundle.Pullback (inc : Quadric → U) V.fiber))) := by
    intro v
    rw [contMDiffAt_totalSpace]
    refine ⟨(heY_fwd_mdiff v.proj).comp v (contMDiffAt_proj _), ?_⟩
    exact (contMDiffAt_totalSpace.mp contMDiffAt_id).2
  -- Pullback total-space transport `inc *ᵖ (f *ᵖ V') → inc' *ᵖ V'`
  have hP_symm : ContMDiff (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2))
      (𝓘(ℂ, ComplexModel 2).prod 𝓘(ℂ, ComplexModel 2)) ω
      (fun v : TotalSpace (ComplexModel 2) (Bundle.Pullback (inc : Quadric → U) V.fiber) =>
        (TotalSpace.mk (homeoUQuadric.symm v.proj) v.snd :
          TotalSpace (ComplexModel 2) (Bundle.Pullback (inc' : UQuadric.{u} → U') V'.fiber))) := by
    intro v
    rw [contMDiffAt_totalSpace]
    refine ⟨(heY_symm_mdiff v.proj).comp v (contMDiffAt_proj _), ?_⟩
    exact (contMDiffAt_totalSpace.mp contMDiffAt_id).2
  have hRestrict : RestrictsToTangentBundle Quadric U hYU V := by
    refine ⟨e, ?_, ?_⟩
    · exact hP_fwd.comp (he'_fwd.comp hT_symm)
    · exact hT_fwd.comp (he'_inv.comp hP_symm)
  exact no_holomorphic_extension U hYU V hRestrict

lemma disproof_main : ¬ (type_of% @OMA.S_mo_249050.main) := by
  intro h
  let _ : ChartedSpace (ComplexModel 3) UCP3 :=
    chartedSpaceOfHomeo Homeomorph.ulift
  let _ : IsManifold 𝓘(ℂ, ComplexModel 3) ω UCP3 :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 3) Homeomorph.ulift
  let _ : SecondCountableTopology UCP3 :=
    secondCountable_UCP3
  let _ : ChartedSpace (ComplexModel 2) UQuadric :=
    chartedSpaceOfHomeo homeoUQuadric
  let _ : IsManifold 𝓘(ℂ, ComplexModel 2) ω UQuadric :=
    isManifold_of_homeo 𝓘(ℂ, ComplexModel 2) homeoUQuadric
  rcases h UCP3 3 UQuadric 2 isCompact_UQuadric isImmersion_UQuadric with ⟨U', hYU', V', hRestrict'⟩
  exact no_extension_UCP3 U' hYU' V' hRestrict'

end MO249050.ULiftBridge

end MainModule

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249050.main) :=
  MO249050.ULiftBridge.disproof_main
