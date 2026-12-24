import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
/- Portions adapted from rkirov/jacobian-claude at 73212f7ef2 (Apache-2.0)
   and tangentstorm/JacobianChallenge (MIT), Copyright (c) 2026 Michal J Wallace. -/

/- === Dbar/DbarDisk.lean === -/
/-
  DbarDisk.lean

  ∂̄-on-a-disk solvability (the Cauchy transform) — a standalone, Mathlib-only
  probe toward the Dolbeault wall.

  We define the Wirtinger ∂̄ operator on `ℂ → ℂ` and aim to prove the
  inhomogeneous Cauchy–Riemann solvability statement:

    for `g` continuous on the closed disk of radius `r`, there is an ℝ-differentiable
    `f` on the open disk with `∂̄ f = g` there.

  The classical witness is the **Cauchy transform**
    f(z) = -(1/π) ∬_{|ζ|≤r} g(ζ)/(ζ - z) dA(ζ),
  whose ∂̄ recovers `g` (Cauchy–Pompeiu).  This file isolates exactly the
  Mathlib gap on that route; see `dbar_disk_solvable` below.
-/
open scoped Real Topology ENNReal
open Complex MeasureTheory

namespace DbarDisk

/-- The Wirtinger anti-holomorphic derivative `∂̄f = ½(∂ₓf + i ∂_y f)`, written via
the real Fréchet derivative `fderiv ℝ f` evaluated at the basis directions `1` and `I`.
`f` is holomorphic at `z` iff `dbar f z = 0` (see `dbar_eq_zero_of_differentiableAt`). -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

@[simp] theorem dbar_const (c : ℂ) (z : ℂ) : dbar (fun _ => c) z = 0 := by
  simp [dbar]

/-! ## D0 — the Cauchy kernel is locally integrable

The kernel `K ζ = -(1/(π·ζ))` has `‖K ζ‖ = (1/π)·‖ζ‖⁻¹`, which is `~ 1/r` in 2D and hence
locally integrable (`∫ r·(1/r) dr dθ < ∞`).  We synthesize this via polar coordinates; the
isolated ’`‖x‖⁻¹` loc-integrable on ℝ²’ lemma is absent from Mathlib. -/

/-- The Cauchy-transform kernel `K ζ = 1/(π·ζ)`, so that the convolution
`u(z) = (g ⋆ K)(z) = (1/π)∬ g(ζ)/(z-ζ) dA(ζ)` satisfies `∂̄u = g` (Cauchy–Pompeiu, with this
sign convention; see `cauchyPompeiu` / `dbar_cauchyTransform`). -/
noncomputable def cauchyKernel (ζ : ℂ) : ℂ := 1 / (π * ζ)

/-- The inverse function `ζ ↦ ζ⁻¹` is integrable on every closed ball of `ℂ`: in polar
coordinates the area element `r dr dθ` exactly cancels the `1/r` singularity. -/
theorem integrableOn_inv_closedBall (R : ℝ) :
    IntegrableOn (fun ζ : ℂ => ζ⁻¹) (Metric.closedBall 0 R) volume := by
  refine ⟨(measurable_inv).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  -- The set-lintegral of `‖ζ⁻¹‖ₑ` over the ball, expressed on the whole space via an indicator,
  -- then transported to polar coordinates where the `r`-Jacobian cancels the `r⁻¹` singularity.
  rw [← lintegral_indicator measurableSet_closedBall,
    ← Complex.lintegral_comp_polarCoord_symm]
  -- Bound the polar integrand pointwise by the indicator (value `1`) of the finite-measure
  -- box `B = Ioc 0 R ×ˢ Ioo (-π) π`, then integrate the constant.
  set B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-π) π with hB
  have hbound : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.closedBall (0 : ℂ) R).indicator (fun ζ => ‖ζ⁻¹‖ₑ)
          (Complex.polarCoord.symm p)
        ≤ Set.indicator B (fun _ => (1 : ℝ≥0∞)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    -- `r > 0` and `θ ∈ Ioo (-π) π`; `‖symm (r,θ)‖ = r`.
    simp only [Set.mem_Ioi] at hr
    by_cases hrR : r ≤ R
    · -- inside the ball: the indicator is `‖(symm p)⁻¹‖ₑ = ofReal r⁻¹`,
      -- so `ofReal r * ofReal r⁻¹ = 1`.
      have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
        exact hrR
      have hpB : (r, θ) ∈ B := ⟨⟨hr, hrR⟩, hθ⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpB]
      have hne : Complex.polarCoord.symm (r, θ) ≠ 0 := by
        rw [← norm_ne_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr.ne'
      rw [enorm_inv hne, ← ofReal_norm, Complex.norm_polarCoord_symm, abs_of_pos hr,
        smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul hr.le,
        mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
    · -- outside the ball: the closedBall indicator vanishes.
      have hnmem : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
        exact hrR
      rw [Set.indicator_of_notMem hnmem, smul_zero]; exact zero_le
  calc
    ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 • (Metric.closedBall (0 : ℂ) R).indicator
            (fun ζ => ‖ζ⁻¹‖ₑ) (Complex.polarCoord.symm p)
        ≤ ∫⁻ p, Set.indicator B (fun _ => (1 : ℝ≥0∞)) p := by
          rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet]
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ Complex.polarCoord.target
          · simpa [Set.indicator_of_mem hp] using hbound p hp
          · rw [Set.indicator_of_notMem hp]; exact zero_le
      _ = volume B := by
          rw [lintegral_indicator (by exact (measurableSet_Ioc.prod measurableSet_Ioo)),
            setLIntegral_const, one_mul]
      _ < ∞ := by
          rw [hB, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioo])

/-- **D0.** The Cauchy kernel `K ζ = -(1/(π·ζ))` is locally integrable on `ℂ`. -/
theorem locallyIntegrable_cauchyKernel : LocallyIntegrable cauchyKernel volume := by
  -- `K = (-(1/π) : ℂ) • (·⁻¹)`, and `·⁻¹` is integrable on every compact set (⊆ some closed ball).
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  have hinv : IntegrableOn (fun ζ : ℂ => ζ⁻¹) k volume :=
    (integrableOn_inv_closedBall R).mono_set hR
  have : cauchyKernel = fun ζ : ℂ => ((1 / π) : ℂ) • ζ⁻¹ := by
    funext ζ; simp only [cauchyKernel, smul_eq_mul, one_div, mul_inv]
  rw [this]
  exact hinv.smul ((1 / π) : ℂ)

/-! ## D1 — regularity of the Cauchy transform, derivative onto the smooth factor

For `g ∈ C^∞_c`, the Cauchy transform `u = g ⋆ K` (with the kernel `K`) is `C^∞`, and its
Fréchet derivative is the convolution of `fderiv g` against `K`.  The derivative transfers to
the *smooth* factor `g`, so the rough kernel `K` is never differentiated; we need only
`LocallyIntegrable K` (D0).  We use `L = ContinuousLinearMap.mul ℝ ℂ` (complex multiplication
as an `ℝ`-bilinear map), so `(g ⋆[L] K) x = ∫ t, g t * K (x - t)`. -/

open scoped Convolution in
/-- The Cauchy transform of `g`: `u = g ⋆ K` with `K` the Cauchy kernel, computed against
complex multiplication.  Pointwise `u(x) = ∫ g(t)·K(x−t) dt = -(1/π)∬ g(ζ)/(x−ζ) dA(ζ)`. -/
noncomputable def cauchyTransform (g : ℂ → ℂ) : ℂ → ℂ :=
  g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] cauchyKernel

open scoped Convolution in
/-- **D1 (regularity).** For `g ∈ C^∞_c`, the Cauchy transform `u = g ⋆ K` is `C^∞`. -/
theorem contDiff_cauchyTransform {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : HasCompactSupport g) : ContDiff ℝ (⊤ : ℕ∞) (cauchyTransform g) :=
  hgsupp.contDiff_convolution_left _ hg locallyIntegrable_cauchyKernel

/-! ### Linearity of the Cauchy transform

The Cauchy transform `g ↦ g ⋆ K` is `ℝ`-linear: `smul` pulls out of the convolution integral with no
hypothesis, and additivity splits the integral whenever both convolutions exist (e.g. for
compactly-supported continuous inputs). These are the linearity primitives used to make the
Dolbeault → Čech cocycle operator an honest `ℝ`-linear map. -/

open scoped Convolution in
/-- **`ℝ`-homogeneity of the Cauchy transform** (free — `smul` commutes with the convolution
integral; no integrability needed). -/
theorem cauchyTransform_smul (c : ℝ) (g : ℂ → ℂ) :
    cauchyTransform (c • g) = c • cauchyTransform g := by
  show (c • g) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] cauchyKernel
      = c • (g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] cauchyKernel)
  exact smul_convolution

open scoped Convolution in
/-- **Additivity of the Cauchy transform** on compactly-supported continuous functions: both
convolution integrands are integrable (`HasCompactSupport.convolutionExists_left` against the
locally
integrable kernel), so the integral of the sum splits (`ConvolutionExists.add_distrib`). -/
theorem cauchyTransform_add {f g : ℂ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    cauchyTransform (f + g) = cauchyTransform f + cauchyTransform g :=
  ConvolutionExists.add_distrib
    (hfs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) hf locallyIntegrable_cauchyKernel)
    (hgs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) hg locallyIntegrable_cauchyKernel)

open scoped Convolution in
/-- **D1 (derivative).** For `g ∈ C^∞_c`, the Fréchet derivative of `u = g ⋆ K` is
`(fderiv ℝ g) ⋆ K` (with the precomposed bilinear map), evaluated at each point. -/
theorem hasFDerivAt_cauchyTransform {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : HasCompactSupport g) (x : ℂ) :
    HasFDerivAt (cauchyTransform g)
      (((fderiv ℝ g) ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompL ℂ, volume] cauchyKernel) x) x :=
  hgsupp.hasFDerivAt_convolution_left _ (hg.of_le (by exact_mod_cast le_top))
    locallyIntegrable_cauchyKernel x

open scoped Convolution in
/-- **D3 bridge.** `∂̄` commutes through the Cauchy transform onto the *smooth* factor:
`∂̄(g ⋆ K) = (∂̄g) ⋆ K`.  Combined with D1's derivative formula and the fact that the
evaluation maps `T ↦ T 1`, `T ↦ T I` (and hence `dbar`) commute with the Bochner integral. -/
theorem dbar_cauchyTransform {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : HasCompactSupport g) (z : ℂ) :
    dbar (cauchyTransform g) z
      = (dbar g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] cauchyKernel) z := by
  set L := ContinuousLinearMap.mul ℝ ℂ
  -- The CLM-valued convolution integrand (D1's derivative) is integrable: `fderiv g` is
  -- continuous with compact support, `K` is locally integrable.
  have hfd_supp : HasCompactSupport (fderiv ℝ g) := hgsupp.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ g) :=
    (hg.continuous_fderiv (by norm_num))
  have hint : Integrable
      (fun t => (L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) volume :=
    hfd_supp.convolutionExists_left (L.precompL ℂ) hfd_cont locallyIntegrable_cauchyKernel z
  -- Integrability of the two scalar integrands (evaluations of the CLM integrand at `1`, `I`).
  have hi1 : Integrable
      (fun t => ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) (1 : ℂ)) volume :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hint
  have hiI : Integrable
      (fun t => ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) Complex.I) volume :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hint
  -- Pull `dbar` (an evaluation-at-`1`/`I` combination) through the convolution integral.
  rw [dbar, (hasFDerivAt_cauchyTransform hg hgsupp z).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply hint,
    convolution_def]
  -- Merge the two scalar integrals into one (linearity), then compare integrands pointwise.
  have hmul : (Complex.I * ∫ t, ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) Complex.I)
      = ∫ t, Complex.I * ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) Complex.I :=
    (integral_const_mul _ _).symm
  rw [hmul, ← integral_add hi1 (hiI.const_mul Complex.I)]
  have hhalf : (2⁻¹ : ℂ) * ∫ t, (((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) 1
        + Complex.I * ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) Complex.I)
      = ∫ t, (2⁻¹ : ℂ) * (((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) 1
        + Complex.I * ((L.precompL ℂ) (fderiv ℝ g t) (cauchyKernel (z - t))) Complex.I) :=
    (integral_const_mul _ _).symm
  rw [hhalf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.precompL_apply, L, ContinuousLinearMap.mul_apply', dbar]
  ring

/-- A function that is `ℂ`-differentiable (holomorphic) at `z` satisfies the
homogeneous Cauchy–Riemann equation `∂̄ f = 0` there.  This is the Wirtinger
characterization and validates the definition of `dbar`. -/
theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  -- For a `ℂ`-differentiable `f`, the real Fréchet derivative is multiplication by the
  -- complex derivative `f'(z)`: `fderiv ℝ f z = f'(z) • (1 : ℂ →L[ℝ] ℂ)`.
  -- (`HasDerivAt.complexToReal_fderiv` avoids the `restrictScalars` instance-synthesis snag.)
  have hr : fderiv ℝ f z = (deriv f z) • (1 : ℂ →L[ℝ] ℂ) :=
    hf.hasDerivAt.complexToReal_fderiv.fderiv
  -- Evaluate `∂̄f = ½(D 1 + I · D I)` with `D = f'(z) • 1`: `D 1 = f'`, `D I = f'·I`,
  -- so `∂̄f = ½(f' + I·(f'·I)) = ½(f' + I²·f') = 0`.
  rw [dbar, hr]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  have hII : Complex.I * (deriv f z * Complex.I) = - deriv f z := by
    rw [show Complex.I * (deriv f z * Complex.I) = deriv f z * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  rw [hII]; ring

/-! ## D2 — the fundamental-solution identity (Cauchy–Pompeiu)

The genuine content: for `g ∈ C^∞_c`, `(∂̄g) ⋆ K = g`, i.e. `∫ t, (∂̄g)(t)·K(z−t) dt = g(z)`.
With `K ζ = 1/(πζ)` this is the Cauchy–Pompeiu formula with NO boundary term (compact support
kills it).  Proof = the complex Green / divergence theorem applied to `ζ ↦ g(ζ)/(ζ−z)` on the
annulus `ε ≤ |ζ−z| ≤ R`: the outer boundary vanishes by support, the inner circle tends to
`2πi·g(z)` as `ε→0` (the residue brick), and the area integral converges by D0. -/

/-- `dbar g` is continuous when `g` is `C^∞` (it is a fixed continuous-linear combination of the
first Fréchet derivative, which is itself continuous). -/
theorem continuous_dbar {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Continuous (dbar g) := by
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  unfold dbar
  fun_prop

/-- `dbar g` has compact support when `g` does (`dbar` is built from `fderiv g`, whose support
is contained in `tsupport g`). -/
theorem hasCompactSupport_dbar {g : ℂ → ℂ}
    (hgsupp : HasCompactSupport g) : HasCompactSupport (dbar g) := by
  apply HasCompactSupport.intro (hgsupp.fderiv ℝ).isCompact
  intro z hz
  have : fderiv ℝ g z = 0 := image_eq_zero_of_notMem_tsupport hz
  simp [dbar, this]

open scoped Convolution in
/-- Integrability of the area integrand `ζ ↦ (∂̄g)(ζ)·K(z−ζ)`: `∂̄g` is continuous with compact
support and `K(z−·)` is locally integrable (a reflection/translation of the kernel `K`). -/
theorem integrable_dbar_mul_cauchyKernel {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgsupp : HasCompactSupport g) (z : ℂ) :
    Integrable (fun ζ => dbar g ζ * cauchyKernel (z - ζ)) volume := by
  have h := (hasCompactSupport_dbar hgsupp).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
    (continuous_dbar hg) locallyIntegrable_cauchyKernel z
  simpa only [ConvolutionExistsAt,ContinuousLinearMap.mul_apply'] using h

/-- Evaluate the ℝ-linear map `fderiv ℝ g w` at a complex direction `a + b·I` in the `{1, I}`
basis: `(fderiv ℝ g w)(a + b·I) = a·(fderiv … 1) + b·(fderiv … I)` for real `a, b`. -/
theorem fderiv_apply_basis (g : ℂ → ℂ) (w : ℂ) (a b : ℝ) :
    (fderiv ℝ g w) (a + b * I) = (a : ℂ) * (fderiv ℝ g w) 1 + (b : ℂ) * (fderiv ℝ g w) I := by
  have h1 : ((a : ℂ) + b * I) = a • (1 : ℂ) + b • (I : ℂ) := by
    simp only [Complex.real_smul]; ring
  rw [h1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- **Polar–Wirtinger identity** (purely algebraic, from ℝ-linearity of `fderiv ℝ g`).
With `c = cos θ + sin θ·I = e^{iθ}`, the anti-radial Wirtinger derivative decomposes into the
radial (`fderiv … c`) and angular (`fderiv … (I·c)`) directional derivatives:
`e^{−iθ}·(2·∂̄g w) = (fderiv ℝ g w) c + I·(fderiv ℝ g w) (I·c)`. -/
theorem dbar_polar_identity (g : ℂ → ℂ) (w : ℂ) (θ : ℝ) :
    (Real.cos θ - Real.sin θ * I) * ((2 : ℂ) * dbar g w)
      = (fderiv ℝ g w) (Real.cos θ + Real.sin θ * I)
        + I * (fderiv ℝ g w) (I * (Real.cos θ + Real.sin θ * I)) := by
  set A := (fderiv ℝ g w) 1 with hA
  set B := (fderiv ℝ g w) I with hB
  -- The radial direction `c = cos θ + sin θ·I`.
  have hbasis : (fderiv ℝ g w) (Real.cos θ + Real.sin θ * I)
      = (Real.cos θ : ℂ) * A + (Real.sin θ : ℂ) * B := fderiv_apply_basis g w _ _
  -- The angular direction `I·c = -sin θ + cos θ·I`.
  have hIc : I * (Real.cos θ + Real.sin θ * I)
      = ((-Real.sin θ : ℝ) : ℂ) + (Real.cos θ : ℝ) * I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hbasisI : (fderiv ℝ g w) (I * (Real.cos θ + Real.sin θ * I))
      = (-Real.sin θ : ℂ) * A + (Real.cos θ : ℂ) * B := by
    rw [hIc, fderiv_apply_basis g w _ _]; push_cast; ring
  rw [hbasis, hbasisI, dbar, ← hA, ← hB]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The radial map `r ↦ z + r•c : ℝ → ℂ` (real scalar multiple), as the building block of the
radial slice.  `C^∞` and, for `c ≠ 0`, a closed embedding (proper affine). -/
private noncomputable def radialMap (z c : ℂ) : ℝ → ℂ := fun r => z + r • c

theorem contDiff_radialMap (z c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (radialMap z c) := by
  unfold radialMap; fun_prop

/-- The radial slice `r ↦ g(z + r•c)` is `C^∞`. -/
theorem contDiff_radial {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => g (radialMap z c r)) :=
  hg.comp (contDiff_radialMap z c)

theorem hasCompactSupport_radial {g : ℂ → ℂ} (hgsupp : HasCompactSupport g) {c : ℂ}
    (hc : c ≠ 0) (z : ℂ) : HasCompactSupport (fun r : ℝ => g (radialMap z c r)) := by
  -- `r ↦ z + r•c` is antilipschitz + (uniformly) continuous ⟹ closed embedding; support pulls back.
  have hdist : ∀ a b : ℝ, dist (radialMap z c a) (radialMap z c b) = ‖c‖ * dist a b := by
    intro a b
    have h1 : radialMap z c a - radialMap z c b = ((a - b : ℝ) : ℂ) * c := by
      simp only [radialMap, Complex.real_smul]
      push_cast; ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, mul_comm]
  have hcpos : (0 : ℝ) < ‖c‖ := by positivity
  have hanti : AntilipschitzWith ⟨‖c‖⁻¹, by positivity⟩ (radialMap z c) := by
    refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
    rw [hdist a b]
    show dist a b ≤ ‖c‖⁻¹ * (‖c‖ * dist a b)
    rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
  have hlip : LipschitzWith ⟨‖c‖, norm_nonneg c⟩ (radialMap z c) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [hdist a b]
    show ‖c‖ * dist a b ≤ ‖c‖ * dist a b
    rfl
  exact hgsupp.comp_isClosedEmbedding (hanti.isClosedEmbedding hlip.uniformContinuous)

/-- The radial derivative `deriv (fun r => g(z + r•c)) r = (fderiv ℝ g (z + r•c)) c`. -/
theorem deriv_radial {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z c : ℂ) (r : ℝ) :
    deriv (fun r : ℝ => g (radialMap z c r)) r = (fderiv ℝ g (radialMap z c r)) c := by
  have hg' : DifferentiableAt ℝ g (radialMap z c r) :=
    hg.differentiable (by norm_num) _
  have hmap : HasDerivAt (radialMap z c) c r := by
    show HasDerivAt (fun r : ℝ => z + r • c) c r
    simpa using ((hasDerivAt_id r).smul_const c).const_add z
  exact (hg'.hasFDerivAt.comp_hasDerivAt r hmap).deriv

/-- **The radial integral** produces the answer: `∫_{r>0} (fderiv ℝ g (z+r•c)) c dr = −g(z)`
for `c ≠ 0` (1D fundamental theorem of calculus, compact support kills the `r→∞` endpoint). -/
theorem radial_integral {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : HasCompactSupport g)
    {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    ∫ r in Set.Ioi (0 : ℝ), (fderiv ℝ g (radialMap z c r)) c = -g z := by
  have hkey := (hasCompactSupport_radial hgsupp hc z).integral_Ioi_deriv_eq
    ((contDiff_radial hg z c).of_le (by exact_mod_cast le_top)) 0
  simp only [deriv_radial hg z c] at hkey
  rw [hkey]
  simp [radialMap]

/-- The angular slice `θ ↦ z + r·(cos θ + sin θ·I)` (fixed radius `r`). -/
private noncomputable def angularMap (z : ℂ) (r : ℝ) : ℝ → ℂ :=
  fun θ => z + (r : ℂ) * (Real.cos θ + Real.sin θ * I)

theorem contDiff_angularMap (z : ℂ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (angularMap z r) := by
  unfold angularMap
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (Real.cos θ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (Real.sin θ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  have : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (Real.cos θ : ℂ) + Real.sin θ * I) :=
    hcos.add (hsin.mul contDiff_const)
  fun_prop

/-- The angular derivative `deriv (fun θ => g(z + r·c(θ))) θ = (fderiv ℝ g w)(r·I·c(θ))`,
where `w = z + r·c(θ)` and `c(θ) = cos θ + sin θ·I`, since `d/dθ c(θ) = I·c(θ)`. -/
theorem deriv_angular {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) (r : ℝ) (θ : ℝ) :
    deriv (fun θ : ℝ => g (angularMap z r θ)) θ
      = (fderiv ℝ g (angularMap z r θ))
          ((r : ℂ) * (I * (Real.cos θ + Real.sin θ * I))) := by
  have hg' : DifferentiableAt ℝ g (angularMap z r θ) :=
    hg.differentiable (by norm_num) _
  -- d/dθ [r·(cos θ + sin θ·I)] = r·(-sin θ + cos θ·I) = r·I·(cos θ + sin θ·I).
  have hcderiv : HasDerivAt (fun θ : ℝ => (r : ℂ) * (Real.cos θ + Real.sin θ * I))
      ((r : ℂ) * (I * (Real.cos θ + Real.sin θ * I))) θ := by
    have hcos : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).ofReal_comp
    have hsin : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) ((Real.cos θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_sin θ).ofReal_comp
    have hbase : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ) + Real.sin θ * I)
        (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * I) θ :=
      hcos.add (hsin.mul_const I)
    have hval : (r : ℂ) * (I * (Real.cos θ + Real.sin θ * I)) =
        (r : ℂ) * (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hval]
    exact hbase.const_mul (r : ℂ)
  have hmap : HasDerivAt (angularMap z r)
      ((r : ℂ) * (I * (Real.cos θ + Real.sin θ * I))) θ := by
    show HasDerivAt (fun θ : ℝ => z + (r : ℂ) * (Real.cos θ + Real.sin θ * I)) _ θ
    simpa using hcderiv.const_add z
  exact (hg'.hasFDerivAt.comp_hasDerivAt θ hmap).deriv

/-- **The angular integral vanishes**: `∫_{θ∈(−π,π)} (fderiv ℝ g w)(I·c(θ)) dθ = 0`, where
`w = z + r·c(θ)`, `c(θ) = cos θ + sin θ·I`.  By the angular FTC, the integral of the directional
derivative collapses to the endpoints `θ=±π`, and `c(π)=c(−π)=−1`, so they cancel. -/
theorem angular_integral {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (-π)..π, (fderiv ℝ g (angularMap z r θ)) (I * (Real.cos θ + Real.sin θ * I)) = 0 := by
  -- `deriv (g ∘ angularMap) θ = r·(fderiv g w)(I·c(θ))`, so the integrand is `r⁻¹·deriv(…)`.
  have hintegrand : ∀ θ, (fderiv ℝ g (angularMap z r θ)) (I * (Real.cos θ + Real.sin θ * I))
      = (r : ℂ)⁻¹ * deriv (fun θ : ℝ => g (angularMap z r θ)) θ := by
    intro θ
    rw [deriv_angular hg z r θ]
    rw [show ((r : ℂ) * (I * (Real.cos θ + Real.sin θ * I)))
          = (r : ℝ) • (I * (Real.cos θ + Real.sin θ * I)) from by rw [Complex.real_smul],
      map_smul, Complex.real_smul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hr), one_mul]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => g (angularMap z r θ)) :=
    hg.comp (contDiff_angularMap z r)
  simp only [hintegrand]
  -- Pull out `r⁻¹` and apply the angular FTC over `(−π)..π`.
  have hcm : ∫ θ in (-π)..π, (r : ℂ)⁻¹ * deriv (fun θ : ℝ => g (angularMap z r θ)) θ
      = (r : ℂ)⁻¹ * ∫ θ in (-π)..π, deriv (fun θ : ℝ => g (angularMap z r θ)) θ :=
    intervalIntegral.integral_const_mul _ _
  rw [hcm, intervalIntegral.integral_deriv_eq_sub
    (fun θ _ => (hcd.differentiable (by norm_num)).differentiableAt)
    ((hcd.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  -- `angularMap z r π = z − r = angularMap z r (−π)`, so the difference vanishes.
  have hπ : angularMap z r π = z - r := by
    simp only [angularMap, Real.cos_pi, Real.sin_pi]; push_cast; ring
  have hmπ : angularMap z r (-π) = z - r := by
    simp only [angularMap, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]; push_cast; ring
  rw [hπ, hmπ, sub_self, mul_zero]

/-- A bound `M` beyond which the radial slice leaves `tsupport (fderiv ℝ g)`: there is `M` with
`∀ r > M, ∀ θ, fderiv ℝ g (z + r·c(θ)) = 0` (where `‖c(θ)‖ = 1`). -/
theorem exists_radius_fderiv_eq_zero {g : ℂ → ℂ} (hgsupp : HasCompactSupport g) (z : ℂ) :
    ∃ M : ℝ, ∀ r : ℝ, M < r → ∀ θ : ℝ,
      fderiv ℝ g (z + (r : ℂ) * (Real.cos θ + Real.sin θ * I)) = 0 := by
  obtain ⟨M, hM⟩ := (hgsupp.fderiv ℝ).isBounded.subset_closedBall z
  refine ⟨M, fun r hr θ => ?_⟩
  -- `‖(z + r·c(θ)) − z‖ = r > M`, so the point is outside the closed ball ⊇ tsupport.
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hM hmem
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul] at this
  have hc : ‖(Real.cos θ + Real.sin θ * I : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [hc, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
  have : r ≤ M := le_trans (le_abs_self r) this
  linarith

/-- Integrability on the polar target `Ioi 0 ×ˢ Ioo (−π) π` for a continuous integrand that
vanishes for `r = p.1 > M`: it then lives on the compact `Icc 0 M ×ˢ Icc (−π) π`. -/
theorem integrableOn_target_of_continuous_of_vanishing {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    {M : ℝ} (hvanish : ∀ p : ℝ × ℝ, M < p.1 → f p = 0) :
    IntegrableOn f (Set.Ioi 0 ×ˢ Set.Ioo (-π) π) volume := by
  -- `f` is integrable on the compact box `K = Icc 0 M ×ˢ Icc (−π) π`.
  have hKcompact : IsCompact (Set.Icc (0:ℝ) M ×ˢ Set.Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hintK : IntegrableOn f (Set.Icc (0:ℝ) M ×ˢ Set.Icc (-π) π) volume :=
    hf.continuousOn.integrableOn_compact hKcompact
  -- It suffices to integrate over `target ∩ support f ⊆ box`.
  refine IntegrableOn.of_inter_support (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  refine hintK.mono_set fun p hp => ?_
  obtain ⟨⟨hr, hθ⟩, hsupp⟩ := hp
  refine ⟨⟨le_of_lt hr, ?_⟩, ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩⟩
  -- `p.1 ≤ M`: else `f p = 0`, contradicting `p ∈ support f`.
  by_contra h
  exact hsupp (hvanish p (lt_of_not_ge h))

/-- **D2 core — the Cauchy–Pompeiu area-integral identity.**  For `g ∈ C^∞_c`,
`∬_ℂ (∂̄g)(ζ)/(ζ−z) dA(ζ) = −π·g(z)`.

This is THE genuine mathematical content of the ∂̄-disk atom and the single remaining gap.

PLANNED PROOF — polar coordinates (NOT Green's theorem; this route avoids the unscaffolded
annulus-divergence theorem entirely):
1. Translate `ζ ↦ z + w` (`integral_add_left_eq_self`): `∫ (∂̄g)(ζ)/(ζ−z) = ∫ (∂̄g)(z+w)/w`.
2. Polar change of variables (`Complex.integral_comp_polarCoord_symm`): the Jacobian factor `r`
   cancels `1/w` (`r/(r e^{iθ}) = e^{−iθ}`), giving
   `∫_{(r,θ)∈(0,∞)×(−π,π)} e^{−iθ}·(∂̄g)(z + r e^{iθ}) dr dθ`.
3. The polar-Wirtinger identity `dbar_polar_identity`: rewrites the integrand as a
   ½-combination of the radial directional derivative `(fderiv g w) c` and the angular one
   `(fderiv g w)(I·c)`, where `c = e^{iθ}`, `w = z + r·c`.
4. The radial part integrates over `r∈(0,∞)` to `−g(z)` (`radial_integral`), then over
   `θ` to `−2π·g(z)`.  The angular part integrates over `θ∈(−π,π)` to `0` (`angular_integral`,
   with `c(π)=c(−π)=−1`).  Net `½·(−2π·g(z)) = −π·g(z)`.

BOTH genuine analytic pieces — the radial FTC (`radial_integral`) and the angular vanishing
(`angular_integral`).  Steps 1–4 below handle translation,
polar CoV, the `e^{−iθ}` simplification, and the `dbar_polar_identity` rewrite), reducing the goal
to `∫_{target} ½·(R(p) + I·A(p)) = −π·g(z)` with `R = (fderiv g w) c` (radial), `A = (fderiv g
w)(I·c)`
(angular), `w = radialMap z (c θ) r`.  REMAINING GAP: only the final split + Fubini interchange:
`½[∫_target R + I·∫_target A]`, with `∫_target R = ∫_θ (∫_r R) = ∫_θ (−g z) = −2π·g(z)` (Fubini,
`radial_integral`) and `∫_target A = ∫_r (∫_θ A) = ∫_r 0 = 0` (Fubini-swapped, `angular_integral`).
The blocker is the Fubini integrability side-conditions on `target = Ioi 0 ×ˢ Ioo(−π) π` (no
packaged polar-integrability transport in Mathlib).  ~50–100 LoC.  See the probe report. -/
theorem cauchyPompeiu_area {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : HasCompactSupport g)
    (z : ℂ) : ∫ ζ, dbar g ζ / (ζ - z) = -π * g z := by
  -- Step 1: translate `ζ = z + w`.
  have htrans : ∫ ζ, dbar g ζ / (ζ - z) = ∫ w, dbar g (z + w) / w := by
    rw [← integral_add_left_eq_self (fun ζ => dbar g ζ / (ζ - z)) z]
    simp only [add_sub_cancel_left]
  -- Step 2: polar change of variables `w = symm (r,θ) = r·(cos θ + sin θ·I)`.
  rw [htrans, ← Complex.integral_comp_polarCoord_symm (fun w => dbar g (z + w) / w)]
  -- Step 3: simplify the integrand on `target` (where `r = p.1 > 0`): the Jacobian `r` cancels
  -- the `1/w`, leaving `(cos θ − sin θ·I)·dbar g(z + r·c(θ))`.
  have hsimp : ∀ p ∈ Complex.polarCoord.target,
      p.1 • (dbar g (z + Complex.polarCoord.symm p) / Complex.polarCoord.symm p)
        = (Real.cos p.2 - Real.sin p.2 * I)
            * dbar g (z + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I)) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [Complex.polarCoord_symm_apply, Set.mem_Ioi] at hr ⊢
    rw [Complex.real_smul]
    have hcne : (Real.cos θ + Real.sin θ * I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.normSq h
      rw [Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq] at this
      simp at this
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    -- `(cos − sin·I)·(cos + sin·I) = cos² + sin² = 1`, the key scalar cancellation.
    have hconj : (Real.cos θ - Real.sin θ * I) * (Real.cos θ + Real.sin θ * I) = 1 := by
      rw [show (Real.cos θ - Real.sin θ * I : ℂ) * (Real.cos θ + Real.sin θ * I)
          = (Real.cos θ : ℂ)^2 - (Real.sin θ : ℂ)^2 * (Complex.I)^2 by ring, Complex.I_sq]
      rw [show ((Real.cos θ : ℂ)^2 - (Real.sin θ : ℂ)^2 * (-1))
          = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    -- Factor `dbar g(arg)` out and cancel.
    generalize dbar g (z + (r : ℂ) * (Real.cos θ + Real.sin θ * I)) = D
    rw [mul_div_assoc']
    rw [div_eq_iff (mul_ne_zero hrne hcne)]
    rw [show (Real.cos θ - Real.sin θ * I : ℂ) * D * ((r : ℂ) * (Real.cos θ + Real.sin θ * I))
        = (r : ℂ) * ((Real.cos θ - Real.sin θ * I) * (Real.cos θ + Real.sin θ * I)) * D by ring,
      hconj]
    ring
  refine Eq.trans (MeasureTheory.setIntegral_congr_fun (μ := volume)
    Complex.polarCoord.open_target.measurableSet hsimp) ?_
  -- Step 4: apply the polar–Wirtinger identity, rewriting the integrand as a ½-combination of the
  -- radial and angular directional derivatives at `w = z + r·c(θ) = radialMap z (c θ) r`.
  have hpw : ∀ p : ℝ × ℝ,
      (Real.cos p.2 - Real.sin p.2 * I) * dbar g (z + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I))
        = (2 : ℂ)⁻¹ * ((fderiv ℝ g (radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1))
              (Real.cos p.2 + Real.sin p.2 * I)
            + I * (fderiv ℝ g (radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1))
              (I * (Real.cos p.2 + Real.sin p.2 * I))) := by
    intro p
    have hwarg : z + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I)
        = radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1 := by
      rw [radialMap, Complex.real_smul]
    rw [hwarg]
    have := dbar_polar_identity g (radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1) p.2
    rw [show (Real.cos p.2 - Real.sin p.2 * I : ℂ)
          * dbar g (radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1)
        = (2 : ℂ)⁻¹ * ((Real.cos p.2 - Real.sin p.2 * I)
          * ((2 : ℂ) * dbar g (radialMap z (Real.cos p.2 + Real.sin p.2 * I) p.1))) by ring,
      this]
  refine Eq.trans (MeasureTheory.setIntegral_congr_fun (μ := volume)
    Complex.polarCoord.open_target.measurableSet (fun p _ => hpw p)) ?_
  -- Name the integrands and the polar target (`polarCoord.target = Ioi 0 ×ˢ Ioo (−π) π` by `rfl`).
  set c : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * I with hc
  set Rfun : ℝ × ℝ → ℂ := fun p => (fderiv ℝ g (radialMap z (c p.2) p.1)) (c p.2) with hR
  set Afun : ℝ × ℝ → ℂ := fun p => (fderiv ℝ g (radialMap z (c p.2) p.1)) (I * c p.2) with hA
  set T : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo (-π) π with hT
  show ∫ p in T, (2 : ℂ)⁻¹ * (Rfun p + I * Afun p) = -π * g z
  -- Continuity of the integrands (`fderiv g` is continuous, `radialMap`/`c` are smooth, and the
  -- CLM-evaluation `(L, v) ↦ L v` is continuous).
  have hfdcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hccont : Continuous c := by rw [hc]; fun_prop
  have hradcont : Continuous (fun p : ℝ × ℝ => radialMap z (c p.2) p.1) := by
    have : (fun p : ℝ × ℝ => radialMap z (c p.2) p.1)
        = fun p => z + (p.1 : ℂ) * c p.2 := by
      funext p; rw [radialMap, Complex.real_smul]
    rw [this]
    fun_prop
  have hRcont : Continuous Rfun :=
    isBoundedBilinearMap_apply.continuous.comp ((hfdcont.comp hradcont).prodMk
      (hccont.comp continuous_snd))
  have hAcont : Continuous Afun :=
    isBoundedBilinearMap_apply.continuous.comp ((hfdcont.comp hradcont).prodMk
      (continuous_const.mul (hccont.comp continuous_snd)))
  -- Both integrands vanish for `r = p.1 > M` (the radial slice leaves `tsupport (fderiv g)`).
  obtain ⟨M, hMvanish⟩ := exists_radius_fderiv_eq_zero hgsupp z
  have hwval : ∀ p : ℝ × ℝ, radialMap z (c p.2) p.1
      = z + (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) := fun p => by
    rw [radialMap, hc, Complex.real_smul]
  have hRvanish : ∀ p : ℝ × ℝ, M < p.1 → Rfun p = 0 := fun p hp => by
    rw [hR]; simp only; rw [hwval p, hMvanish p.1 hp p.2]; rfl
  have hAvanish : ∀ p : ℝ × ℝ, M < p.1 → Afun p = 0 := fun p hp => by
    rw [hA]; simp only; rw [hwval p, hMvanish p.1 hp p.2]; rfl
  have hRint : IntegrableOn Rfun T volume :=
    integrableOn_target_of_continuous_of_vanishing hRcont hRvanish
  have hAint : IntegrableOn Afun T volume :=
    integrableOn_target_of_continuous_of_vanishing hAcont hAvanish
  -- Split: `∫ ½(R + I·A) = ½(∫R + I·∫A)`.
  have haddint : ∫ p in T, (Rfun p + I * Afun p)
      = (∫ p in T, Rfun p) + ∫ p in T, I * Afun p :=
    integral_add hRint (hAint.const_mul I)
  have hcmI : ∫ p in T, I * Afun p = I * ∫ p in T, Afun p := integral_const_mul _ _
  have hcmhalf : ∫ p in T, (2 : ℂ)⁻¹ * (Rfun p + I * Afun p)
      = (2 : ℂ)⁻¹ * ∫ p in T, (Rfun p + I * Afun p) := integral_const_mul _ _
  rw [hcmhalf, haddint, hcmI]
  -- For each fixed `θ`, `c θ ≠ 0` (since `‖c θ‖ = 1`).
  have hcne : ∀ θ : ℝ, c θ ≠ 0 := fun θ => by
    rw [hc]; intro h
    have := congrArg Complex.normSq h
    rw [Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq] at this; simp at this
  -- Radial term: `∫_T R = ∫_θ (∫_r R) = ∫_θ (−g z) = −2π·g z` (Fubini, `radial_integral`).
  have hRval : (∫ p in T, Rfun p) = -π * (2 * g z) := by
    have hRint' : IntegrableOn Rfun (Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]; rw [hT] at hRint; exact hRint
    rw [hT, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      ← setIntegral_prod_swap (Set.Ioi (0:ℝ)) (Set.Ioo (-π) π) Rfun]
    rw [setIntegral_prod (fun z => Rfun z.swap) hRint'.swap]
    -- Inner integral over `r` is `radial_integral` (= −g z); then integrate the constant over θ.
    rw [show (fun θ => ∫ r in Set.Ioi (0:ℝ), Rfun (Prod.swap (θ, r)))
          = fun _ : ℝ => -g z from funext fun θ => by
        simp only [Prod.swap]
        exact radial_integral hg hgsupp (hcne θ) z]
    have hpi : (0:ℝ) ≤ π - -π := by nlinarith [Real.pi_pos]
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left hpi]
    -- `(π−−π) • (−g z) = −π·(2·g z)`: `setIntegral_const`'s `ℝ•ℂ` is a defeq-but-not-syntactic
    -- instance vs `Complex.real_smul` (a `SMul ℝ ℂ` diamond), so `rw`/`simp [real_smul]` miss it.
    -- `show` the mul-form (defeq unfolds the smul instance), then `push_cast; ring`.
    show ((π - -π : ℝ) : ℂ) * (-g z) = -↑π * (2 * g z)
    push_cast; ring
  -- Angular term: `∫_T A = ∫_r (∫_θ A) = ∫_r 0 = 0` (Fubini, `angular_integral`).
  have hAval : (∫ p in T, Afun p) = 0 := by
    have hAint' : IntegrableOn Afun (Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod ℝ ℝ]; rw [hT] at hAint; exact hAint
    rw [hT, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod Afun hAint']
    -- Inner `θ`-integral vanishes for each `r ∈ Ioi 0` (angular FTC, `c(π)=c(−π)=−1`).
    rw [MeasureTheory.setIntegral_congr_fun (μ := volume) measurableSet_Ioi
      (g := fun _ : ℝ => (0 : ℂ)) (fun r hr => ?_), integral_zero]
    -- For `r > 0`: the inner `θ`-integral over `Ioo (−π) π` equals the interval integral over
    -- `(−π)..π` (a.e.-equal endpoints), which is `angular_integral`'s `0`.
    -- (Isolated `Ioo`-vs-`Ioc` set/interval reconciliation; see report.)
    have hra : ∀ θ, Afun (r, θ) = (fderiv ℝ g (angularMap z r θ))
        (I * (Real.cos θ + Real.sin θ * I)) := fun θ => by
      rw [hA]; simp only
      congr 2
    have hang := angular_integral hg z (show (0:ℝ) < r by simpa using hr).ne'
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hang
    simp only [hra]
    -- Close the residual `∫_Ioo F = ∫_Ioc F ∂volume`: the two sets differ only by `{π}`
    -- (measure zero), so the set-integrals agree (`volume` has `NoAtoms`).
    rw [← hang, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hRval, hAval, mul_zero, add_zero]
  field_simp

open scoped Convolution in
/-- **D2 (Cauchy–Pompeiu).** For `g ∈ C^∞_c`, `(∂̄g) ⋆ K = g`.  Reduces by elementary algebra to
the area-integral identity `cauchyPompeiu_area`. -/
theorem cauchyPompeiu {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : HasCompactSupport g)
    (z : ℂ) : (dbar g ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] cauchyKernel) z = g z := by
  -- Unfold the convolution and rewrite the kernel: `(∂̄g ⋆ K) z = ∫ (∂̄g ζ)·K(z−ζ)`.
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', cauchyKernel]
  -- `K(z−ζ) = 1/(π(z−ζ)) = -(1/π)·(1/(ζ−z))`, so the integral is `-(1/π)·∫ (∂̄g ζ)/(ζ−z)`.
  have hker : ∀ ζ, dbar g ζ * (1 / (↑π * (z - ζ))) = (-(1 / ↑π)) * (dbar g ζ / (ζ - z)) := by
    intro ζ
    rcases eq_or_ne (ζ - z) 0 with h | h
    · have hzζ : z - ζ = 0 := by linear_combination -h
      simp [h, hzζ]
    · have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hzζ : z - ζ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h).symm
      field_simp
      ring
  have hfun : (fun ζ => dbar g ζ * (1 / (↑π * (z - ζ))))
      = (fun ζ => (-(1 / ↑π)) * (dbar g ζ / (ζ - z))) := funext hker
  rw [hfun]
  have hcm : ∫ ζ, (-(1 / ↑π)) * (dbar g ζ / (ζ - z))
      = (-(1 / ↑π)) * ∫ ζ, dbar g ζ / (ζ - z) := integral_const_mul _ _
  rw [hcm, cauchyPompeiu_area hg hgsupp z]
  field_simp

/-! ## D3 — assemble: the ∂̄-solvability atom -/

/-- **Main theorem (∂̄-on-a-disk solvability atom).** For `g ∈ C^∞_c(ℂ)`, the Cauchy transform
`u = g ⋆ K` is a `C^∞` solution of the inhomogeneous Cauchy–Riemann equation `∂̄u = g`
everywhere.  Combines D1 (regularity), the D3 bridge `∂̄(g⋆K) = (∂̄g)⋆K`, and D2 (Cauchy–Pompeiu
`(∂̄g)⋆K = g`). -/
theorem dbar_solvable_of_compactSupport {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgsupp : HasCompactSupport g) :
    ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ z, dbar u z = g z := by
  refine ⟨cauchyTransform g, contDiff_cauchyTransform hg hgsupp, fun z => ?_⟩
  rw [dbar_cauchyTransform hg hgsupp z, cauchyPompeiu hg hgsupp z]

end DbarDisk

/- === Dbar/DbarLocal.lean === -/
/-
  DbarLocal.lean

  Local ∂̄-solvability — the first rung of the Dolbeault comparison (the kernel of
  the `D = 0` Serre-duality input).

  From the compactly-supported ∂̄-solvability atom `DbarDisk.dbar_solvable_of_compactSupport`
  (the Cauchy transform, `DbarDisk.lean`), we deduce that *any* smooth
  `g : ℂ → ℂ` can be ∂̄-solved on a neighborhood of an arbitrary point: multiply `g` by a
  smooth cutoff `χ` (a `ContDiffBump`) that equals `1` near `z₀` and has compact support, solve
  the compactly-supported problem for `χ · g`, and restrict to the inner ball where `χ ≡ 1`.

  Main result: `DbarLocal.dbar_solvable_locally`.
-/

open Complex MeasureTheory
open scoped Topology

namespace DbarLocal

/-- The smooth cutoff `χ` is `1` on the open inner ball `Metric.ball z₀ χ.rIn` (not just on the
closed ball), since `ball ⊆ closedBall` and `ContDiffBump.one_of_mem_closedBall`. -/
theorem contDiffBump_eq_one_on_ball {z₀ z : ℂ} (χ : ContDiffBump z₀)
    (hz : z ∈ Metric.ball z₀ χ.rIn) : (χ : ℂ → ℝ) z = 1 :=
  χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)

/-- The ℝ→ℂ coercion of a smooth compactly-supported cutoff `χ : ContDiffBump z₀` is itself a
smooth, compactly-supported function `ℂ → ℂ`.  Returned as a conjunction so callers get both
facts from one cutoff. -/
theorem contDiff_hasCompactSupport_ofReal_contDiffBump {z₀ : ℂ} (χ : ContDiffBump z₀) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ((χ z : ℝ) : ℂ)) ∧
      HasCompactSupport (fun z => ((χ z : ℝ) : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp χ.contDiff, ?_⟩
  -- `fun z => ((χ z : ℝ) : ℂ) = ofReal ∘ χ`, and `ofReal 0 = 0`, so compact support transfers.
  exact (show (fun z => ((χ z : ℝ) : ℂ)) = (fun r : ℝ => (r : ℂ)) ∘ (χ : ℂ → ℝ) from rfl) ▸
    χ.hasCompactSupport.comp_left (by simp)

/-- **Local ∂̄-solvability (the first Dolbeault rung).**  Any smooth `g : ℂ → ℂ` can be
∂̄-solved on an open neighborhood `V` of an arbitrary point `z₀`: there is a smooth `u` with
`∂̄u = g` on `V`.

Proof: cut off `g` by a smooth bump `χ` that is `1` near `z₀` and compactly supported, solve the
compactly-supported equation `∂̄u = χ·g` everywhere via `DbarDisk.dbar_solvable_of_compactSupport`,
and observe `χ·g = g` on the inner ball `V` where `χ ≡ 1`. -/
theorem dbar_solvable_locally {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z₀ : ℂ) :
    ∃ (V : Set ℂ) (u : ℂ → ℂ), IsOpen V ∧ z₀ ∈ V ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      ∀ z ∈ V, DbarDisk.dbar u z = g z := by
  -- A smooth cutoff bump centered at `z₀` (the default instance has `rIn = 1`, `rOut = 2`).
  set χ : ContDiffBump z₀ := default with hχ
  -- Its ℝ→ℂ coercion `χℂ`, smooth with compact support.
  set χℂ : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) with hχℂ
  obtain ⟨hχℂ_smooth, hχℂ_supp⟩ := contDiff_hasCompactSupport_ofReal_contDiffBump χ
  -- The cutoff product `G = χℂ · g` is smooth with compact support.
  set G : ℂ → ℂ := fun z => χℂ z * g z with hG
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := hχℂ_smooth.mul hg
  have hG_supp : HasCompactSupport G :=
    (show G = χℂ * g from rfl) ▸ hχℂ_supp.mul_right
  -- Solve `∂̄u = G` everywhere via the compactly-supported atom.
  obtain ⟨u, hu_smooth, hu_dbar⟩ := DbarDisk.dbar_solvable_of_compactSupport hG_smooth hG_supp
  -- On `V = ball z₀ rIn`, the cutoff is `1`, so `G = g`; ship `⟨V, u, …⟩`.
  refine ⟨Metric.ball z₀ χ.rIn, u, Metric.isOpen_ball, Metric.mem_ball_self χ.rIn_pos,
    hu_smooth, fun z hz => ?_⟩
  rw [hu_dbar z]
  show ((χ z : ℝ) : ℂ) * g z = g z
  rw [contDiffBump_eq_one_on_ball χ hz]
  simp

end DbarLocal

/- === Dbar/DbarDiskCohomology.lean === -/
/-
  DbarDiskCohomology.lean

  ∂̄-solvability on a disk (full-ball solvability) and the disk-acyclicity it produces.

  The first Dolbeault rung `DbarLocal.dbar_solvable_locally` solves `∂̄u = g` only on a
  *neighborhood* of a point.  Here we upgrade to solvability on a whole **ball** `ball c r`:
  because the *closure* of a bounded ball is compact, a single smooth cutoff `χ` that equals `1`
  on `closedBall c r` already has compact support, so the compactly-supported atom
  `DbarDisk.dbar_solvable_of_compactSupport` solves `∂̄u = χ·g` globally, and `χ·g = g` on the ball.
  No Mittag-Leffler exhaustion is needed — boundedness of the ball does the work.

  `dbar_holo_splitting_ball` is the Čech↔Dolbeault dictionary on a ball: a *holomorphic*
  difference `f = h₂ - h₁` of smooth functions whose `∂̄`s agree can be re-split as a
  *holomorphic* difference of *holomorphic* functions, by solving `∂̄u = ∂̄h₁` on the
  ball (`dbar_solvable_ball`) and subtracting `u`.  This is the local engine behind
  `H¹(disk, 𝒪) = 0`.  The `∂̄ = 0 ⇒ holomorphic` direction is supplied by the Wirtinger
  characterisation `differentiableAt_complex_iff_differentiableAt_real`.
-/

open Complex MeasureTheory Metric
open scoped Topology

namespace Jacobians.Dolbeault.DbarDiskCohomology

/-- **∂̄-solvability on a ball (full-disk solvability).** For `g : ℂ → ℂ` smooth on all of `ℂ` and
any ball `ball c r` (`r > 0`), there is a smooth `u : ℂ → ℂ` with `∂̄u = g` on `ball c r`.

Proof: take a smooth bump `χ` with `χ.rIn = r`, `χ.rOut = r + 1`, so `χ ≡ 1` on the *compact*
`closedBall c r ⊇ ball c r` and `χ` has compact support.  The product `χ·g` is smooth with compact
support, so `DbarDisk.dbar_solvable_of_compactSupport` gives a global smooth `u` with `∂̄u = χ·g`
everywhere; on `ball c r` the cutoff is `1`, so `∂̄u = g` there.

Strictly stronger than the local rung `DbarLocal.dbar_solvable_locally` (it solves on the *whole*
ball, not just a neighborhood of the center).  The crucial point making this elementary — no
exhaustion — is that a bounded ball has *compact* closure, so a single compactly-supported cutoff
suffices. -/
theorem dbar_solvable_ball {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℂ) {r : ℝ}
    (hr : 0 < r) :
    ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ z ∈ Metric.ball c r, DbarDisk.dbar u z = g z := by
  -- A bump `= 1` on `closedBall c r` (so on `ball c r`) with compact support.
  set χ : ContDiffBump c :=
    { rIn := r, rOut := r + 1, rIn_pos := hr, rIn_lt_rOut := by linarith } with hχ
  set χℂ : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) with hχℂ
  obtain ⟨hχℂ_smooth, hχℂ_supp⟩ := DbarLocal.contDiff_hasCompactSupport_ofReal_contDiffBump χ
  -- The cutoff product `G = χℂ·g` is smooth with compact support.
  set G : ℂ → ℂ := fun z => χℂ z * g z with hG
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := hχℂ_smooth.mul hg
  have hG_supp : HasCompactSupport G := (show G = χℂ * g from rfl) ▸ hχℂ_supp.mul_right
  -- Solve `∂̄u = G` everywhere via the compactly-supported atom.
  obtain ⟨u, hu_smooth, hu_dbar⟩ := DbarDisk.dbar_solvable_of_compactSupport hG_smooth hG_supp
  refine ⟨u, hu_smooth, fun z hz => ?_⟩
  rw [hu_dbar z]
  show ((χ z : ℝ) : ℂ) * g z = g z
  -- `z ∈ ball c r ⊆ closedBall c χ.rIn`, where the cutoff is `1`.
  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  simp

/-- **`∂̄ = 0 ⇒ holomorphic` (Wirtinger).** A function smooth on `ℂ` whose Wirtinger `∂̄` vanishes
at `x` is complex-differentiable at `x`.  `dbar g x = ½((fderiv 1) + I·(fderiv I)) = 0`
rearranges to `fderiv I = I·(fderiv 1)`, the Cauchy–Riemann condition of
`differentiableAt_complex_iff_differentiableAt_real`. -/
theorem differentiableAt_of_dbar_eq_zero {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {x : ℂ}
    (hdb : DbarDisk.dbar g x = 0) : DifferentiableAt ℂ g x := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hg.differentiable (by norm_num) x, ?_⟩
  have h2 : (fderiv ℝ g x) 1 + Complex.I * (fderiv ℝ g x) Complex.I = 0 := by
    have := hdb
    rw [DbarDisk.dbar] at this
    field_simp at this
    linear_combination this
  have hD1 : (fderiv ℝ g x) 1 = -(Complex.I * (fderiv ℝ g x) Complex.I) := by linear_combination h2
  rw [hD1, smul_eq_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]; ring

end Jacobians.Dolbeault.DbarDiskCohomology

/- === Dbar/DbarOpenDisk.lean === -/
/-
  **Forster 13.2**: `∂̄`-solvability on an *open* disk.

  This is the analytic engine of the Čech finiteness argument.  It builds on:

    * `DbarDisk.dbar_solvable_of_compactSupport` (Forster 13.1, Cauchy transform), and
    * `DbarDiskCohomology.dbar_solvable_ball` — solving `∂̄u = g` on a ball, but only for a
      **globally** smooth datum `g`.

  Forster 13.2 removes the global-smoothness requirement: it solves `∂̄u = g` on an open disk for a
  datum `g` smooth on the *open disk only*.  This is exactly what the genuine disk-acyclicity
  `H¹(disk, 𝒪) = 0` (Forster 13.4 — required by Leray's theorem 12.8) needs: there the datum is the
  glued `∂̄(smooth split)`, smooth on the union's chart-image ball but not globally, leaving no room
  for a cutoff bump.

  **Proof (Forster p.106, exhaustion).** Exhaust `ball c R` by `ball c ρₙ`, `ρₙ ↑ R`. Cutoffs `χₙ`
  (`= 1` on `closedBall c ρₙ`, supported in `ball c ρₙ₊₁ ⋐ ball c R`) make `χₙ·g` globally smooth
  with compact support, so 13.1 gives `fₙ` with `∂̄fₙ = χₙ·g = g` on `ball c ρₙ`. Inductively
  correct `f̃ₙ` by a holomorphic polynomial `Pₙ` (Taylor partial sum of the holomorphic
  `fₙ₊₁ − f̃ₙ`) so that `‖f̃ₙ₊₁ − f̃ₙ‖ ≤ 2⁻ⁿ` on `closedBall c ρₙ`; the limit `u` converges locally
  uniformly, is smooth, and the holomorphic corrections preserve `∂̄u = g`.

  Mathlib ingredients: `DifferentiableOn.hasFPowerSeriesOnBall`,
  `HasFPowerSeriesOnBall.tendstoUniformlyOn'` (partial sums = polynomials → `f` uniformly on
  subdisks), `TendstoLocallyUniformlyOn.differentiableOn` (locally-uniform limit of holomorphic is
  holomorphic), `ContDiffBump`.
-/

open Complex Metric Filter Topology
open scoped NNReal ENNReal

-- The transparency option resolves the `IsScalarTower ℝ ℂ ℂ` diamond (the documented `Module ℝ`
-- clash) so `restrictScalars`/`ContDiff.restrict_scalars` from `ℂ` to `ℝ` elaborate; the repo's
-- other Dolbeault files set the same option.

namespace Jacobians.Dolbeault
namespace DbarOpenDisk

/-! ### Keystone lemmas -/

/-- Power-series partial sums (centred at `c`) are entire — they are polynomials. -/
theorem diff_partialSum (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (c : ℂ) :
    Differentiable ℂ (fun y => p.partialSum n (y - c)) := by
  unfold FormalMultilinearSeries.partialSum
  apply Differentiable.fun_sum
  intro k _
  have hcmm : ContDiff ℂ (⊤ : ℕ∞) (p k) := (p k).contDiff
  exact (hcmm.differentiable (by norm_num)).comp (by fun_prop)

/-- **Runge/Taylor approximation on a closed subdisk.**  A function holomorphic on `ball c R'` is,
on any closed subdisk `closedBall c r` (`r < R'`), uniformly approximated to within `ε` by an
*entire* function (a Taylor partial sum). -/
theorem exists_holo_approx (φ : ℂ → ℂ) (c : ℂ) (R' : ℝ)
    (hφ : DifferentiableOn ℂ φ (ball c R')) (r : ℝ) (hr0 : 0 ≤ r) (hrR : r < R')
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z ∈ closedBall c r, ‖φ z - P z‖ ≤ ε := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs0 : 0 < s := hr0.trans_lt hrs
  set R₀ : ℝ≥0 := s.toNNReal with hR₀
  have hR₀pos : 0 < R₀ := Real.toNNReal_pos.mpr hs0
  have hR₀coe : (R₀ : ℝ) = s := Real.coe_toNNReal s hs0.le
  have hsub : closedBall c (R₀ : ℝ) ⊆ ball c R' := by
    rw [hR₀coe]; exact closedBall_subset_ball hsR
  have hball := (hφ.mono hsub).hasFPowerSeriesOnBall hR₀pos
  set r' : ℝ≥0 := ((r + s) / 2).toNNReal with hr'
  have hr'coe : (r' : ℝ) = (r + s) / 2 := Real.coe_toNNReal _ (by positivity)
  have hr'lt : (r' : ℝ≥0∞) < (R₀ : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hr'coe, hR₀coe]; linarith
  have htu := hball.tendstoUniformlyOn' hr'lt
  rw [Metric.tendstoUniformlyOn_iff] at htu
  obtain ⟨N, hN⟩ := (htu ε hε).exists
  refine ⟨fun y => (cauchyPowerSeries φ c R₀).partialSum N (y - c), diff_partialSum _ _ _, ?_⟩
  intro z hz
  have hzin : z ∈ ball c (r' : ℝ) := by
    rw [mem_ball, hr'coe]; rw [mem_closedBall] at hz; linarith
  have := hN z hzin
  rw [dist_eq_norm] at this
  exact this.le

/-- **Cutoff × open-disk-smooth datum is globally smooth.**  If `g` is smooth on the open set `U`,
`ψ` is globally smooth, and `tsupport ψ ⊆ U`, then `ψ·g` is globally smooth (it is `ψ·g` on `U` and
`0` off `tsupport ψ`). -/
theorem contDiff_cutoff_mul {g ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : tsupport ψ ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hψ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
  · have hxs : x ∉ tsupport ψ := fun h => hx (hsupp h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxs] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- `∂̄` is subtractive at a point where both functions are real-differentiable. -/
theorem dbar_sub {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    DbarDisk.dbar (fun x => f x - h x) z = DbarDisk.dbar f z - DbarDisk.dbar h z := by
  unfold DbarDisk.dbar
  rw [fderiv_fun_sub hf hh]
  simp only [ContinuousLinearMap.sub_apply]
  ring

/-- `∂̄` is additive at a point where both functions are real-differentiable. -/
theorem dbar_add {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    DbarDisk.dbar (fun x => f x + h x) z = DbarDisk.dbar f z + DbarDisk.dbar h z := by
  unfold DbarDisk.dbar
  rw [fderiv_fun_add hf hh]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- An entire function is `ℝ`-smooth (holomorphic ⟹ `ℝ`-analytic ⟹ `C^∞`). -/
theorem entire_contDiffR {P : ℂ → ℂ} (hP : Differentiable ℂ P) : ContDiff ℝ (⊤ : ℕ∞) P := by
  have hC : AnalyticOnNhd ℂ P Set.univ := hP.differentiableOn.analyticOnNhd isOpen_univ
  exact (hC.restrictScalars (𝕜 := ℝ)).contDiff

/-- A holomorphic function on an open set is `ℝ`-smooth there. -/
theorem holo_contDiffOnR {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℝ (⊤ : ℕ∞) f s :=
  ((hf.analyticOnNhd hs).restrictScalars (𝕜 := ℝ)).contDiffOn hs.uniqueDiffOn

/-! ### Exhaustion radii and the per-ball solve -/

/-- The exhaustion radii `ρₙ = R(1 − 2⁻⁽ⁿ⁺¹⁾) ↑ R`. -/
noncomputable def rho (R : ℝ) (n : ℕ) : ℝ := R * (1 - (1 / 2) ^ (n + 1))

/-- The exhaustion radii are positive, strictly increasing, bounded by `R`, and tend to `R`. -/
theorem rho_props {R : ℝ} (hR : 0 < R) :
    (∀ n, 0 < rho R n) ∧ StrictMono (rho R) ∧ (∀ n, rho R n < R) ∧
      Tendsto (rho R) atTop (nhds R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have h1 : (1 / 2 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have : (0 : ℝ) < 1 - (1 / 2) ^ (n + 1) := by linarith
    rw [rho]; positivity
  · intro a b hab
    have : (1 / 2 : ℝ) ^ (b + 1) < (1 / 2) ^ (a + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simp only [rho]; nlinarith
  · intro n
    have h1 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    simp only [rho]; nlinarith
  · have h1 : Tendsto (fun n => (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have hrw : rho R = fun n => R * (1 - (1 / 2) ^ (n + 1)) := rfl
    rw [hrw]; simpa using h2

/-- **The per-ball solve.** With the open-disk datum `g`, solve `∂̄u = g` on `ball c a` for radii
`0 < a < b < R`: cut off `g` by a bump (`= 1` on `closedBall c a`, supported in `closedBall c b ⊆
ball c R`) so `χ·g` is globally smooth with compact support, then apply Forster 13.1. -/
theorem solve_on_ball (c : ℂ) {R : ℝ} {g : ℂ → ℂ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball c R))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b < R) :
    ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ z ∈ ball c a, DbarDisk.dbar u z = g z := by
  set χ : ContDiffBump c := { rIn := a, rOut := b, rIn_pos := ha, rIn_lt_rOut := hab } with hχ
  set χℂ : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) with hχℂ
  obtain ⟨hχℂ_smooth, hχℂ_supp⟩ := DbarLocal.contDiff_hasCompactSupport_ofReal_contDiffBump χ
  have htsupp : tsupport χℂ ⊆ ball c R := by
    have h1 : tsupport χℂ ⊆ tsupport (fun z => (χ z : ℝ)) := by
      apply closure_mono; intro z hz
      simp only [Function.mem_support, hχℂ, ne_eq] at hz ⊢
      intro h0; exact hz (by rw [h0]; rfl)
    exact (χ.tsupport_eq ▸ h1).trans (closedBall_subset_ball hbR)
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z => χℂ z * g z) :=
    contDiff_cutoff_mul isOpen_ball hg hχℂ_smooth htsupp
  have hG_supp : HasCompactSupport (fun z => χℂ z * g z) := hχℂ_supp.mul_right
  obtain ⟨u, hu_smooth, hu_dbar⟩ := DbarDisk.dbar_solvable_of_compactSupport hG_smooth hG_supp
  refine ⟨u, hu_smooth, fun z hz => ?_⟩
  rw [hu_dbar z]
  show ((χ z : ℝ) : ℂ) * g z = g z
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  simp only [Complex.ofReal_one, one_mul]

/-! ### Forster 13.2 — the main theorem -/

/-- **Forster 13.2 — `∂̄`-solvability on an open disk.**  For `g` smooth on the *open* ball
`ball c R`, there is `u` smooth on `ball c R` with `∂̄u = g` there.  Unlike
`DbarDiskCohomology.dbar_solvable_ball`, the datum need not be globally smooth — this is the version
required by genuine disk-acyclicity (Forster 13.4 / Leray 12.8). -/
theorem dbar_solvable_open_disk (c : ℂ) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (ball c R)) :
    ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball c R) ∧
      ∀ z ∈ ball c R, DbarDisk.dbar u z = g z := by
  obtain ⟨ρpos, ρmono, ρltR, ρtend⟩ := rho_props hR
  set ρ := rho R with hρ
  -- **Base case.**  Solve on `ball c (ρ 1)`.
  obtain ⟨φ0, hφ0_smooth, hφ0_dbar⟩ :=
    solve_on_ball c hg (a := ρ 1) (b := ρ 2) (ρpos 1) (ρmono (by norm_num)) (ρltR 2)
  -- **Step.** Correct a solution on `ball c (ρ (n+1))` to one on `ball c (ρ (n+2))`, controlling
  -- the change on `closedBall c (ρ n)` by `2⁻ⁿ` via a holomorphic (Taylor) correction.
  have step : ∀ (n : ℕ) (φ : ℂ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ z ∈ ball c (ρ (n + 1)), DbarDisk.dbar φ z = g z) →
      ∃ φ' : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ' ∧
        (∀ z ∈ ball c (ρ (n + 2)), DbarDisk.dbar φ' z = g z) ∧
        ∀ z ∈ closedBall c (ρ n), ‖φ' z - φ z‖ ≤ (1 / 2) ^ n := by
    intro n φ hφ_smooth hφ_dbar
    obtain ⟨f, hf_smooth, hf_dbar⟩ :=
      solve_on_ball c hg (a := ρ (n + 2)) (b := ρ (n + 3)) (ρpos _) (ρmono (by omega)) (ρltR _)
    have hfφ_holo : DifferentiableOn ℂ (fun z => f z - φ z) (ball c (ρ (n + 1))) := by
      intro z hz
      have hdb : DbarDisk.dbar (fun x => f x - φ x) z = 0 := by
        rw [dbar_sub (hf_smooth.differentiable (by norm_num) z)
              (hφ_smooth.differentiable (by norm_num) z),
          hf_dbar z (ball_subset_ball (ρmono (by omega)).le hz), hφ_dbar z hz, sub_self]
      exact (DbarDiskCohomology.differentiableAt_of_dbar_eq_zero (hf_smooth.sub hφ_smooth)
        hdb).differentiableWithinAt
    obtain ⟨P, hP_diff, hP_approx⟩ :=
      exists_holo_approx (fun z => f z - φ z) c (ρ (n + 1)) hfφ_holo (ρ n) (ρpos n).le
        (ρmono (by omega)) ((1 / 2) ^ n) (by positivity)
    refine ⟨fun z => f z - P z, hf_smooth.sub (entire_contDiffR hP_diff), ?_, ?_⟩
    · intro z hz
      rw [dbar_sub (hf_smooth.differentiable (by norm_num) z)
          ((entire_contDiffR hP_diff).differentiable (by norm_num) z),
        hf_dbar z hz, DbarDisk.dbar_eq_zero_of_differentiableAt (hP_diff z), sub_zero]
    · intro z hz
      have heq : f z - P z - φ z = f z - φ z - P z := by ring
      rw [heq]; exact hP_approx z hz
  -- **Build the corrected sequence** `φₙ` by recursion (`choose!` removes the proof-dependence).
  choose! nxt hnxt_smooth hnxt_dbar hnxt_bd using step
  set seq : ℕ → ℂ → ℂ := fun n => Nat.rec φ0 (fun k φ => nxt k φ) n with hseqdef
  have hseq0 : seq 0 = φ0 := rfl
  have hseqS : ∀ n, seq (n + 1) = nxt n (seq n) := fun n => rfl
  have hseq_inv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (seq n) ∧
      ∀ z ∈ ball c (ρ (n + 1)), DbarDisk.dbar (seq n) z = g z := by
    intro n
    induction n with
    | zero => exact ⟨hφ0_smooth, hφ0_dbar⟩
    | succ k ih =>
      rw [hseqS k]
      exact ⟨hnxt_smooth k (seq k) ih.1 ih.2, hnxt_dbar k (seq k) ih.1 ih.2⟩
  have hseq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (seq n) := fun n => (hseq_inv n).1
  have hseq_dbar : ∀ n, ∀ z ∈ ball c (ρ (n + 1)), DbarDisk.dbar (seq n) z = g z :=
    fun n => (hseq_inv n).2
  have hseq_bd : ∀ n, ∀ z ∈ closedBall c (ρ n), ‖seq (n + 1) z - seq n z‖ ≤ (1 / 2) ^ n := by
    intro n; rw [hseqS n]; exact hnxt_bd n (seq n) (hseq_smooth n) (hseq_dbar n)
  -- **Differences.**  `D k = φₖ₊₁ − φₖ`; each is holomorphic on `ball c (ρ (k+1))`.
  set D : ℕ → ℂ → ℂ := fun k z => seq (k + 1) z - seq k z with hD
  have hDholo : ∀ k, DifferentiableOn ℂ (D k) (ball c (ρ (k + 1))) := by
    intro k z hz
    have hdb : DbarDisk.dbar (D k) z = 0 := by
      have h := dbar_sub (hseq_smooth (k + 1) |>.differentiable (by norm_num) z)
        (hseq_smooth k |>.differentiable (by norm_num) z)
      rw [show D k = (fun x => seq (k + 1) x - seq k x) from rfl, h,
        hseq_dbar (k + 1) z (ball_subset_ball (ρmono (by omega)).le hz), hseq_dbar k z hz, sub_self]
    exact (DbarDiskCohomology.differentiableAt_of_dbar_eq_zero
      ((hseq_smooth (k + 1)).sub (hseq_smooth k)) hdb).differentiableWithinAt
  -- **Pointwise bound** of the shifted differences on `closedBall c (ρ m)`.
  have hDbd : ∀ m k, ∀ z ∈ closedBall c (ρ m), ‖D (k + m) z‖ ≤ (1 / 2) ^ (k + m) := by
    intro m k z hz
    exact hseq_bd (k + m) z (closedBall_subset_closedBall (ρmono.le_iff_le.mpr (by omega)) hz)
  have hgeom : ∀ m, Summable (fun k => (1 / 2 : ℝ) ^ (k + m)) := by
    intro m; simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  -- **Summability** of the difference series at points of `ball c R`.
  have hsummable : ∀ z ∈ ball c R, Summable (fun k => D k z) := by
    intro z hz
    obtain ⟨m, hm⟩ := (ρtend.eventually (Ioi_mem_nhds (mem_ball.mp hz))).exists
    rw [← summable_nat_add_iff m]
    refine Summable.of_norm_bounded (hgeom m) (fun k => ?_)
    exact hDbd m k z (mem_closedBall.mpr (le_of_lt hm))
  -- **The tail series** `T m = ∑' k, D (k+m)` is holomorphic on `ball c (ρ m)` (M-test +
  -- locally-uniform limit of holomorphic partial sums).
  set T : ℕ → ℂ → ℂ := fun m z => ∑' k, D (k + m) z with hT
  have hTm_holo : ∀ m, DifferentiableOn ℂ (T m) (ball c (ρ m)) := by
    intro m
    have hMtest := tendstoUniformlyOn_tsum (hgeom m)
      (s := closedBall c (ρ m)) (fun k z hz => hDbd m k z hz)
    have hlu : TendstoLocallyUniformlyOn (fun t z => ∑ k ∈ t, D (k + m) z) (T m) atTop
        (ball c (ρ m)) :=
      (hMtest.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
    refine hlu.differentiableOn (Filter.Eventually.of_forall (fun t => ?_)) isOpen_ball
    exact DifferentiableOn.fun_sum (fun k _ =>
      (hDholo (k + m)).mono (ball_subset_ball (ρmono.le_iff_le.mpr (by omega))))
  -- **Local representation** `u = seq m + T m` on `ball c (ρ m)` (telescope + tsum split).
  have hrepr : ∀ m, ∀ w ∈ ball c (ρ m), seq 0 w + ∑' k, D k w = seq m w + T m w := by
    intro m w hw
    have hsw : Summable (fun k => D k w) := hsummable w (ball_subset_ball (ρltR m).le hw)
    have h1 : ∑' k, D k w = (∑ i ∈ Finset.range m, D i w) + ∑' k, D (k + m) w :=
      (hsw.sum_add_tsum_nat_add m).symm
    have h2 : ∑ i ∈ Finset.range m, D i w = seq m w - seq 0 w :=
      Finset.sum_range_sub (fun k => seq k w) m
    rw [h1, h2]
    show seq 0 w + ((seq m w - seq 0 w) + T m w) = seq m w + T m w
    ring
  -- **The candidate solution** `u = seq 0 + ∑' D`.
  refine ⟨fun z => seq 0 z + ∑' k, D k z, ?_, ?_⟩
  · -- `ContDiffOn`: locally `u = seq m + T m`, both `ℝ`-smooth.
    intro z hz
    obtain ⟨m, hm⟩ := (ρtend.eventually (Ioi_mem_nhds (mem_ball.mp hz))).exists
    have hzm : z ∈ ball c (ρ m) := mem_ball.mpr hm
    have heq : (fun w => seq 0 w + ∑' k, D k w) =ᶠ[𝓝 z] (fun w => seq m w + T m w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzm) (hrepr m)
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => seq m w + T m w) z :=
      (hseq_smooth m).contDiffAt.add
        ((holo_contDiffOnR isOpen_ball (hTm_holo m)).contDiffAt (isOpen_ball.mem_nhds hzm))
    exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
  · -- The `∂̄` equation: locally `∂̄u = ∂̄(seq m) + ∂̄(T m) = g + 0`.
    intro z hz
    obtain ⟨m, hm⟩ := (ρtend.eventually (Ioi_mem_nhds (mem_ball.mp hz))).exists
    have hzm : z ∈ ball c (ρ m) := mem_ball.mpr hm
    have heq : (fun w => seq 0 w + ∑' k, D k w) =ᶠ[𝓝 z] (fun w => seq m w + T m w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzm) (hrepr m)
    have hTm_diffC : DifferentiableAt ℂ (T m) z := (hTm_holo m z hzm).differentiableAt
      (isOpen_ball.mem_nhds hzm)
    have hcongr : DbarDisk.dbar (fun w => seq 0 w + ∑' k, D k w) z
        = DbarDisk.dbar (fun w => seq m w + T m w) z := by
      simp only [DbarDisk.dbar, heq.fderiv_eq]
    rw [hcongr, dbar_add ((hseq_smooth m).differentiable (by norm_num) z)
        (hTm_diffC.restrictScalars ℝ), DbarDisk.dbar_eq_zero_of_differentiableAt hTm_diffC,
      add_zero, hseq_dbar m z (ball_subset_ball (ρmono (by omega)).le hzm)]

end DbarOpenDisk
end Jacobians.Dolbeault

/- === SchwartzFiniteness === -/
/-
  The abstract Schwartz / Riesz–Schauder finiteness lemma (Forster *Lectures on Riemann Surfaces*
  Lemma 14.8) — the functional-analysis core of the `H¹(X, 𝒪_D)` finiteness theorem (14.9).

  Standalone (Banach-space functional analysis; no manifold / Čech dependency). Mathlib has the
  spectral Fredholm alternative (`IsCompactOperator.hasEigenvalue_or_mem_resolventSet`) and Riesz's
  lemma but NOT this packaged ’compact perturbation of a surjection has finite-codimensional image’.
-/
namespace Jacobians.SchwartzFiniteness

open Metric Filter Topology Finset

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Successive-approximation surjectivity.** If a continuous linear map `g : E →L[ℂ] G` between
Banach spaces admits, for every target `y`, an *approximate* preimage `x` within distance
`(1/2)‖y‖` and with norm `≤ C‖y‖`, then `g` is (exactly) surjective. This is the iterative second
half of the Banach open mapping theorem (`ContinuousLinearMap.exists_preimage_norm_le`), abstracted
so it can be applied to a small perturbation of a surjection. -/
theorem surjective_of_approx [CompleteSpace E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (g : E →L[ℂ] G) {C : ℝ}
    (h : ∀ y : G, ∃ x : E, dist (g x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective g := by
  choose f hdist hnorm using h
  intro y
  set r : G → G := fun y => y - g (f y) with hr
  have hrle : ∀ z, ‖r z‖ ≤ 1 / 2 * ‖z‖ := by
    intro z
    show ‖z - g (f z)‖ ≤ 1 / 2 * ‖z‖
    rw [← dist_eq_norm, dist_comm]
    exact hdist z
  have hrnle : ∀ n : ℕ, ‖r^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Function.iterate_succ']
      calc ‖r (r^[n] y)‖ ≤ 1 / 2 * ‖r^[n] y‖ := hrle _
        _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖y‖) := by gcongr
        _ = (1 / 2) ^ (n + 1) * ‖y‖ := by ring
  set u : ℕ → E := fun n => f (r^[n] y) with hu
  have hunorm : ∀ n, ‖u n‖ ≤ (|C| * ‖y‖) * (1 / 2) ^ n := by
    intro n
    calc ‖u n‖ ≤ C * ‖r^[n] y‖ := hnorm _
      _ ≤ |C| * ‖r^[n] y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hrnle n
      _ = (|C| * ‖y‖) * (1 / 2) ^ n := by ring
  have hcauchy : CauchySeq (fun n => ∑ k ∈ range (n + 1), u k) :=
    NormedAddCommGroup.cauchy_series_of_le_geometric' (by norm_num : (1:ℝ)/2 < 1) hunorm
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, ?_⟩
  have hgu : ∀ k, g (u k) = r^[k] y - r^[k + 1] y := by
    intro k
    show g (f (r^[k] y)) = r^[k] y - r^[k + 1] y
    rw [Function.iterate_succ']
    show g (f (r^[k] y)) = r^[k] y - (r^[k] y - g (f (r^[k] y)))
    abel
  have hpartial : ∀ n, g (∑ k ∈ range (n + 1), u k) = y - r^[n + 1] y := by
    intro n
    rw [map_sum, Finset.sum_congr rfl (fun k _ => hgu k)]
    rw [Finset.sum_range_sub' (fun k => r^[k] y) (n + 1)]
    simp
  have hlim1 : Tendsto (fun n => g (∑ k ∈ range (n + 1), u k)) atTop (𝓝 (g x)) :=
    (g.continuous.tendsto x).comp hx
  have hr0 : Tendsto (fun n => r^[n + 1] y) atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ‖y‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).comp (tendsto_add_atTop_nat 1)
      simpa using this.mul_const ‖y‖
    exact squeeze_zero_norm (fun n => hrnle (n + 1)) htend
  have hlim2 : Tendsto (fun n => y - r^[n + 1] y) atTop (𝓝 (y - 0)) :=
    tendsto_const_nhds.sub hr0
  rw [sub_zero] at hlim2
  apply tendsto_nhds_unique hlim1
  simpa only [hpartial] using hlim2

/-- **Finite-dimensional `δ`-net for a compact operator.** A compact operator `K` admits a
finite-dimensional subspace `S ≤ F` that `δ`-approximates the image of the unit ball: every `K x`
with `‖x‖ ≤ 1` lies within distance `δ` of `S`. The subspace is the span of a finite `δ`-net of the
(relatively compact) image of the closed unit ball. -/
theorem exists_finiteDim_approx
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Submodule ℂ F, FiniteDimensional ℂ S ∧
      ∀ x : E, ‖x‖ ≤ 1 → infDist (K x) (S : Set F) ≤ δ := by
  have hcompact : IsCompact (closure (K '' closedBall 0 1)) :=
    hK.isCompact_closure_image_closedBall 1
  obtain ⟨t, _ht_sub, ht_fin, ht_cover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hcompact hδ
  refine ⟨Submodule.span ℂ t, FiniteDimensional.span_of_finite ℂ ht_fin, ?_⟩
  intro x hx
  have hKx : K x ∈ K '' closedBall 0 1 := ⟨x, by simpa using hx, rfl⟩
  obtain ⟨y, hy_mem, hy_dist⟩ := Set.mem_iUnion₂.mp (ht_cover hKx)
  calc infDist (K x) (Submodule.span ℂ t : Set F)
      ≤ dist (K x) y := infDist_le_dist_of_mem (Submodule.subset_span hy_mem)
    _ ≤ δ := (mem_ball.mp hy_dist).le

/-- **Schwartz finiteness (Forster 14.8).** A compact perturbation of a surjection between Banach
spaces has finite-codimensional image: if `A : E →L[ℂ] F` is surjective and `K : E →L[ℂ] F` is a
compact operator, then `F ⧸ range (A + K)` is finite-dimensional. (`K = 0` ⟹ codim 0; `A = id` ⟹
Riesz–Schauder for `1 + K`.) This is the functional-analysis core of Forster 14.9. -/
theorem finiteDimensional_quotient_range_add_compact [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] F) (hA : Function.Surjective A)
    (K : E →L[ℂ] F) (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (F ⧸ LinearMap.range (A + K).toLinearMap) := by
  -- `A` is quantitatively surjective (Banach open mapping theorem): preimages with `‖x‖ ≤ C‖y‖`.
  obtain ⟨C, hCpos, hAC⟩ := ContinuousLinearMap.exists_preimage_norm_le A hA
  -- Choose `δ` so that, after the `2×` lift through the quotient, `q ∘ K` shrinks by a
  -- factor `1/2`.
  set δ : ℝ := 1 / (4 * C) with hδdef
  have hδpos : 0 < δ := by positivity
  -- A finite-dimensional `S` whose `δ`-neighbourhood absorbs `K` of the unit ball.
  obtain ⟨S, hSfin, hSnet⟩ := exists_finiteDim_approx K hK hδpos
  haveI : FiniteDimensional ℂ S := hSfin
  haveI hSclosed : IsClosed (S : Set F) := S.closed_of_finiteDimensional
  -- The continuous quotient map `q : F →L[ℂ] F ⧸ S` (well-defined since `S` is closed).
  set q : F →L[ℂ] (F ⧸ S) := S.mkQ.mkContinuous 1 (fun w => by
    simpa using (Submodule.Quotient.norm_mk_le S w)) with hqdef
  have hqmk : ∀ z : F, q z = Submodule.Quotient.mk z := fun _ => rfl
  have hqnorm : ∀ z : F, ‖q z‖ = infDist z (S : Set F) := fun z =>
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) z
  -- `q ∘ K` has operator norm `≤ δ`, hence `‖q (K x)‖ ≤ δ‖x‖` pointwise.
  have hqKbound : ∀ x : E, ‖q (K x)‖ ≤ δ * ‖x‖ := by
    set qK : E →L[ℂ] (F ⧸ S) := q.comp K with hqKdef
    have hqKnorm : ‖qK‖ ≤ δ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hδpos.le
      intro x hx
      rw [show ‖qK x‖ = infDist (K x) (S : Set F) from hqnorm (K x)]
      exact hSnet x hx.le
    intro x
    simpa [hqKdef] using qK.le_of_opNorm_le hqKnorm x
  -- `q ∘ (A + K)` is surjective: a `< δ`-perturbation of the `δ`-open surjection `q ∘ A`.
  have hsurj : Function.Surjective (q.comp (A + K)) := by
    refine surjective_of_approx (C := 2 * C) (q.comp (A + K)) ?_
    intro w
    rcases eq_or_ne w 0 with hzero | hne
    · exact ⟨0, by simp [hzero], by simp [hzero]⟩
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
      obtain ⟨y, hy_mk, hy_norm⟩ := Submodule.Quotient.norm_mk_lt w hwpos
      have hqy : q y = w := by rw [hqmk]; exact hy_mk
      have hy_norm' : ‖y‖ < 2 * ‖w‖ := by linarith
      obtain ⟨x, hAx, hx_norm⟩ := hAC y
      refine ⟨x, ?_, ?_⟩
      · have hcompute : (q.comp (A + K)) x = w + q (K x) := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply]
          rw [map_add, hAx, hqy]
        rw [hcompute, dist_eq_norm, show w + q (K x) - w = q (K x) from by abel]
        calc ‖q (K x)‖ ≤ δ * ‖x‖ := hqKbound x
          _ ≤ δ * (C * ‖y‖) := by
              apply mul_le_mul_of_nonneg_left hx_norm; rw [hδdef]; positivity
          _ ≤ δ * (C * (2 * ‖w‖)) := by
              apply mul_le_mul_of_nonneg_left _ (by rw [hδdef]; positivity)
              exact mul_le_mul_of_nonneg_left hy_norm'.le hCpos.le
          _ = 1 / 2 * ‖w‖ := by rw [hδdef]; field_simp; ring
      · calc ‖x‖ ≤ C * ‖y‖ := hx_norm
          _ ≤ C * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hy_norm'.le hCpos.le
          _ = 2 * C * ‖w‖ := by ring
  -- Surjectivity of `q ∘ (A + K)` means `range (A + K) ⊔ S = ⊤`; then the quotient `F ⧸ range`
  -- is the surjective image of the finite-dimensional `S`, hence finite-dimensional.
  set T := (A + K).toLinearMap with hT
  have hrange_top : LinearMap.range (S.mkQ.comp T) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨x, hx⟩ := hsurj w
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, show S.mkQ (T x) = q (T x) from (hqmk (T x)).symm]
    exact hx
  have hmap : Submodule.map S.mkQ (LinearMap.range T) = ⊤ := by
    rw [← LinearMap.range_comp]; exact hrange_top
  have hsup : S ⊔ LinearMap.range T = ⊤ := (Submodule.map_mkQ_eq_top S _).mp hmap
  have hsup' : LinearMap.range T ⊔ S = ⊤ := by rw [sup_comm]; exact hsup
  have hrange2 : LinearMap.range ((LinearMap.range T).mkQ.comp S.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact (Submodule.map_mkQ_eq_top _ _).mpr hsup'
  exact FiniteDimensional.of_surjective ((LinearMap.range T).mkQ.comp S.subtype)
    (LinearMap.range_eq_top.mp hrange2)

end Jacobians.SchwartzFiniteness

/- === CechFinitenessAbstract === -/
/-
  The abstract Forster-14.9 reduction: Čech `H¹` is finite-dimensional once the cochain restriction
  to a shrinking is compact (Montel) and the Leray-combined map is surjective. Cochain Banach
  spaces appear here as abstract Banach spaces — no manifold/Čech dependency — so this is the
  logical core of the finiteness argument, built directly on the Schwartz lemma (Forster 14.8).

  The two manifold-side inputs it consumes are the compactness of `ρ` (Montel; from
  `CechFiniteness.isCompact_closure_restrict_bddHolo` + `BddHol`) and the Leray surjectivity
  (`H¹(disk,𝒪)=0`); together they yield `DolbeaultLadder.finiteDimensional_cechH1`.
-/

open Jacobians.SchwartzFiniteness ContinuousLinearMap

namespace Jacobians.Dolbeault.CechFiniteness

/-- **Abstract finiteness reduction (Forster 14.9 core).** Let `δ : C0 →L Z1V` (the coboundary
`C⁰(𝔙) → Z¹(𝔙)`) and `ρ : Z1U →L Z1V` (the restriction `Z¹(𝔘) → Z¹(𝔙)`) be maps of Banach spaces
such that the combined map `(η,ξ) ↦ δη + ρξ` is surjective (the **Leray** condition — restriction is
onto on `H¹`) and `ρ` is a **compact** operator (**Montel**). Then `Z1V ⧸ range δ` (i.e. `H¹(𝔙)`) is
finite-dimensional.

Proof: with `A := δ⊕ρ` (surjective) and `K := 0⊕(−ρ)` (compact), `A + K = δ⊕0` so
`range (A+K) = range δ = B¹`; the Schwartz lemma gives `Z1V ⧸ range δ` finite-dimensional. -/
theorem finiteDimensional_h1_of_leray_compact
    {C0 Z1U Z1V : Type*}
    [NormedAddCommGroup C0] [NormedSpace ℂ C0] [CompleteSpace C0]
    [NormedAddCommGroup Z1U] [NormedSpace ℂ Z1U] [CompleteSpace Z1U]
    [NormedAddCommGroup Z1V] [NormedSpace ℂ Z1V] [CompleteSpace Z1V]
    (δ : C0 →L[ℂ] Z1V) (ρ : Z1U →L[ℂ] Z1V)
    (hsurj : Function.Surjective (fun p : C0 × Z1U => δ p.1 + ρ p.2))
    (hρ : IsCompactOperator ρ) :
    FiniteDimensional ℂ (Z1V ⧸ LinearMap.range δ.toLinearMap) := by
  set A : (C0 × Z1U) →L[ℂ] Z1V := δ.comp (fst ℂ C0 Z1U) + ρ.comp (snd ℂ C0 Z1U) with hA
  set K : (C0 × Z1U) →L[ℂ] Z1V := -(ρ.comp (snd ℂ C0 Z1U)) with hK
  have hAsurj : Function.Surjective A := hsurj
  have hKcompact : IsCompactOperator K := (hρ.comp_clm (snd ℂ C0 Z1U)).neg
  have hfd := finiteDimensional_quotient_range_add_compact A hAsurj K hKcompact
  have hAK : A + K = δ.comp (fst ℂ C0 Z1U) := by rw [hA, hK]; abel
  rw [hAK] at hfd
  have hrange : LinearMap.range (δ.comp (fst ℂ C0 Z1U)).toLinearMap
      = LinearMap.range δ.toLinearMap := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.1,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(z,0),rfl⟩
  rwa [hrange] at hfd

/-- **Finite product of compact operators is compact.** For a finite index `ι`, the product map
`Πᵢ Kᵢ : (∀ i, E i) →L (∀ i, F i)` of compact operators `Kᵢ` is compact (it is the finite sum
`∑ᵢ single_i ∘ Kᵢ ∘ proj_i`). This makes the cochain restriction `C^q(𝔘) → C^q(𝔙)` (componentwise
over the finite pair-index of the cover) a compact operator from the per-overlap
`BddHol.isCompactOperator_restrictCLM`, providing the `ρ` input of
`finiteDimensional_h1_of_leray_compact`. -/
theorem isCompactOperator_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (K : ∀ i, E i →L[ℂ] F i) (hK : ∀ i, IsCompactOperator (K i)) :
    IsCompactOperator (pi (fun i => (K i).comp (proj i)) : (∀ i, E i) →L[ℂ] (∀ i, F i)) := by
  have hsum : (pi (fun i => (K i).comp (proj i)) : (∀ i, E i) →L[ℂ] (∀ i, F i))
      = ∑ i : ι, (single ℂ F i).comp ((K i).comp (proj i)) := by
    ext x j
    simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.single_apply, Finset.sum_apply]
  rw [hsum, ContinuousLinearMap.coe_sum']
  refine Finset.sum_induction _ IsCompactOperator (fun _ _ ha hb => ha.add hb)
    isCompactOperator_zero (fun i _ => ?_)
  exact ((hK i).comp_clm (proj i)).clm_comp (single ℂ F i)

/-- **A compact operator into a closed subspace is compact.** If `g : E →L p` (into a *closed*
submodule `p ≤ F`) becomes compact after including into `F` (`p.subtypeL ∘ g` compact), then `g` is
compact. Needed so the cochain restriction `ρ`, viewed as landing in the closed cocycle subspace
`Z¹(𝔙)`, is a compact operator (the `ρ` input of `finiteDimensional_h1_of_leray_compact`). -/
theorem isCompactOperator_of_subtypeL_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : Submodule ℂ F} (hp : IsClosed (p : Set F)) (g : E →L[ℂ] p)
    (h : IsCompactOperator (p.subtypeL.comp g)) : IsCompactOperator g := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image] at h ⊢
  obtain ⟨V, hV, hcpt⟩ := h
  refine ⟨V, hV, ?_⟩
  have hind : Topology.IsInducing (Subtype.val : p → F) :=
    Topology.IsEmbedding.subtypeVal.isInducing
  have hrange : IsClosed (Set.range (Subtype.val : p → F)) := by
    rw [Subtype.range_coe_subtype]; exact hp
  have key : (⇑(p.subtypeL.comp g)) '' V = Subtype.val '' (g '' V) := by
    simp only [ContinuousLinearMap.coe_comp', Submodule.coe_subtypeL, Submodule.coe_subtype,
      Set.image_comp]
  have hcpt' : IsCompact ((Subtype.val : p → F) ⁻¹' closure (Subtype.val '' (g '' V))) := by
    rw [← key]; exact hind.isCompact_preimage hrange hcpt
  apply hcpt'.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro y hy
  exact subset_closure ⟨y, hy, rfl⟩

end Jacobians.Dolbeault.CechFiniteness

/- === MontelCore === -/
namespace Jacobians.Montel

theorem exists_cauchy_deriv_bound
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : ℂ → ℂ), AnalyticOn ℂ f U → ∀ C : ℝ,
      (∀ z ∈ U, ‖f z‖ ≤ C) → ∀ z ∈ K, ‖deriv f z‖ ≤ L * C := by
  obtain ⟨δ, hδpos, hδsub⟩ := hKcpt.exists_cthickening_subset_open hU hKU
  refine ⟨1 / δ, by positivity, fun f hf C hfb z hz => ?_⟩
  have hclosedBall : Metric.closedBall z δ ⊆ U := by
    have h1 : Metric.closedBall z δ ⊆ Metric.cthickening δ K := by
      intro w hw
      rw [hKcpt.cthickening_eq_biUnion_closedBall hδpos.le]
      exact Set.mem_biUnion hz hw
    exact h1.trans hδsub
  have hAnalBall : AnalyticOn ℂ f (Metric.closedBall z δ) := hf.mono hclosedBall
  have hdcoc : DiffContOnCl ℂ f (Metric.ball z δ) :=
    ⟨(hAnalBall.mono Metric.ball_subset_closedBall).differentiableOn,
     by rw [closure_ball z hδpos.ne']; exact hAnalBall.continuousOn⟩
  have hsphere : ∀ w ∈ Metric.sphere z δ, ‖f w‖ ≤ C := fun w hw =>
    hfb w (hclosedBall (Metric.sphere_subset_closedBall hw))
  have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδpos hdcoc hsphere
  calc ‖deriv f z‖ ≤ C / δ := hcd
    _ = 1 / δ * C := by ring

theorem analyticOn_of_tendstoLocallyUniformlyOn
    {ι : Type*} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {φ : Filter ι} [φ.NeBot]
    (hU : IsOpen U)
    (hlim : TendstoLocallyUniformlyOn F f φ U)
    (hF : ∀ᶠ n in φ, AnalyticOn ℂ (F n) U) :
    AnalyticOn ℂ f U := by
  have h_diff : DifferentiableOn ℂ f U :=
    TendstoLocallyUniformlyOn.differentiableOn hlim
      (by filter_upwards [hF] with n hn using hn.differentiableOn) hU
  exact h_diff.analyticOn hU

end Jacobians.Montel

/- === BddHol === -/
/-
  Čech finiteness (Forster 14.9) — bounded holomorphic functions as a Banach space.

  The Banach space `BddHol U` of bounded holomorphic functions on an open `U ⊆ ℂ`, and the fact
  that restriction to a relatively-compact convex inner set `K ⋐ U` is a COMPACT operator
  `BddHol U →L[ℂ] (K →ᵇ ℂ)`. This is the Montel-compactness input to the abstract Schwartz
  finiteness lemma (Forster 14.8), which forces `H¹(X, 𝒪_D)` finite-dimensional.

  The compact-operator statement reduces, via the standard characterization
  `isCompactOperator_iff_isCompact_closure_image_closedBall`, to the Montel lemma
  `Jacobians.Dolbeault.CechFiniteness.isCompact_closure_restrict_bddHolo`.

  Encoding: `BddHol U` is the `ℂ`-subspace of `ℂ → ℂ` of functions that are analytic on `U`, vanish
  off `U` (a canonical normal form pinning junk values, making the sup-`U` seminorm a genuine norm
  and the bcf-embedding injective), and bounded on `U`. The norm `‖f‖ = ⨆ z, ‖f z‖` over `↥U` is
  induced by the isometric embedding into the Banach space `↥U →ᵇ ℂ`; completeness comes from
  closedness of the holomorphic subspace under `analyticOn_of_tendstoLocallyUniformlyOn`.
-/

open Metric Topology BoundedContinuousFunction
open Jacobians.Montel

namespace Jacobians.Dolbeault

variable {U : Set ℂ}

/-! ### The carrier submodule -/

/-- The `ℂ`-submodule of `ℂ → ℂ` consisting of functions analytic on `U`, vanishing off `U`, and
bounded on `U`. The ’vanishing off `U`’ clause is a canonical normal form: it does not affect the
analytic/bounded content (which only sees `U`) but makes the sup-`U` seminorm definite and the
embedding into `↥U →ᵇ ℂ` injective. -/
def BddHolCarrier (U : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {g | AnalyticOn ℂ g U ∧ (∀ z ∉ U, g z = 0) ∧ ∃ C, ∀ z ∈ U, ‖g z‖ ≤ C}
  add_mem' := by
    rintro f g ⟨hfa, hf0, Cf, hfb⟩ ⟨hga, hg0, Cg, hgb⟩
    refine ⟨hfa.add hga, fun z hz => ?_, Cf + Cg, fun z hz => ?_⟩
    · rw [Pi.add_apply, hf0 z hz, hg0 z hz, add_zero]
    · calc ‖(f + g) z‖ = ‖f z + g z‖ := rfl
        _ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
        _ ≤ Cf + Cg := add_le_add (hfb z hz) (hgb z hz)
  zero_mem' := ⟨analyticOn_const, fun _ _ => rfl, 0, fun z _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨hfa, hf0, Cf, hfb⟩
    refine ⟨?_, fun z hz => ?_, ‖c‖ * Cf, fun z hz => ?_⟩
    · exact (analyticOn_const (v := c)).smul hfa
    · rw [Pi.smul_apply, hf0 z hz, smul_zero]
    · calc ‖(c • f) z‖ = ‖c‖ * ‖f z‖ := by rw [Pi.smul_apply, norm_smul]
        _ ≤ ‖c‖ * Cf := by gcongr; exact hfb z hz

/-- The Banach space of bounded holomorphic functions on the open set `U ⊆ ℂ`.

Implemented as the subtype `↥(BddHolCarrier U)`, but kept *opaque* (non-`reducible`) so that the
ambient subtype `UniformSpace`/`TopologicalSpace` instances do not leak and clash with the
sup-`U`-norm `NormedAddCommGroup` we install below. -/
def BddHol (U : Set ℂ) : Type := ↥(BddHolCarrier U)

namespace BddHol

noncomputable instance : AddCommGroup (BddHol U) :=
  inferInstanceAs (AddCommGroup ↥(BddHolCarrier U))
noncomputable instance : Module ℂ (BddHol U) := inferInstanceAs (Module ℂ ↥(BddHolCarrier U))

/-- Reinterpret `f : BddHol U` as the underlying subtype element. Definitional identity. -/
def toCarrier (f : BddHol U) : ↥(BddHolCarrier U) := f

/-- The underlying `ℂ → ℂ` function of an element of `BddHol U`. -/
def toFun (f : BddHol U) : ℂ → ℂ := (f.toCarrier : ℂ → ℂ)

theorem analyticOn (f : BddHol U) : AnalyticOn ℂ f.toFun U := f.toCarrier.2.1

theorem zero_off (f : BddHol U) : ∀ z ∉ U, f.toFun z = 0 := f.toCarrier.2.2.1

theorem bddOn (f : BddHol U) : ∃ C, ∀ z ∈ U, ‖f.toFun z‖ ≤ C := f.toCarrier.2.2.2

@[simp] theorem toFun_add (f g : BddHol U) : (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] theorem toFun_smul (c : ℂ) (f : BddHol U) : (c • f).toFun = c • f.toFun := rfl

theorem toFun_injective : Function.Injective (toFun : BddHol U → (ℂ → ℂ)) :=
  fun _ _ h => Subtype.ext h

/-! ### The isometric embedding into `↥U →ᵇ ℂ` and the induced norm

An element of `BddHol U`, restricted to the subtype `↥U`, is a bounded continuous function. The
embedding `f ↦ U.restrict f.toFun` is `ℂ`-linear and injective (thanks to the vanishing-off-`U`
normal form), so it induces a `NormedAddCommGroup`/`NormedSpace` on `BddHol U`, with norm
`‖f‖ = ⨆ z : ↥U, ‖f z‖` (the bcf sup norm). Completeness then follows from closedness of the
holomorphic subspace in the Banach space `↥U →ᵇ ℂ`. -/

/-- The restriction of `f : BddHol U` to `↥U`, as a bounded continuous function. -/
noncomputable def toBcf (f : BddHol U) : ↥U →ᵇ ℂ :=
  ⟨⟨fun z => f.toFun z.1, f.analyticOn.continuousOn.restrict⟩,
    2 * f.bddOn.choose, fun x y => by
      have hC := f.bddOn.choose_spec
      calc dist (f.toFun x.1) (f.toFun y.1) ≤ ‖f.toFun x.1‖ + ‖f.toFun y.1‖ :=
            dist_le_norm_add_norm _ _
        _ ≤ f.bddOn.choose + f.bddOn.choose := add_le_add (hC x.1 x.2) (hC y.1 y.2)
        _ = 2 * f.bddOn.choose := by ring⟩

@[simp] theorem toBcf_apply (f : BddHol U) (z : ↥U) : f.toBcf z = f.toFun z.1 := rfl

/-- The bcf embedding as a `ℂ`-linear map. -/
noncomputable def toBcfₗ : BddHol U →ₗ[ℂ] (↥U →ᵇ ℂ) where
  toFun := toBcf
  map_add' f g := by
    ext z
    show (f + g).toFun z.1 = f.toFun z.1 + g.toFun z.1
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z
    show (c • f).toFun z.1 = c • f.toFun z.1
    rw [toFun_smul]; rfl

theorem toBcf_injective : Function.Injective (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  intro f g h
  apply toFun_injective
  funext z
  by_cases hz : z ∈ U
  · have := congrArg (fun φ => φ (⟨z, hz⟩ : ↥U)) h
    simpa [toBcf_apply] using this
  · rw [f.zero_off z hz, g.zero_off z hz]

/-- The `NormedAddCommGroup` on `BddHol U` induced by the bcf embedding: `‖f‖ = ‖f.toBcf‖`. -/
noncomputable instance : NormedAddCommGroup (BddHol U) :=
  NormedAddCommGroup.induced (BddHol U) (↥U →ᵇ ℂ) toBcfₗ toBcf_injective

/-- `BddHol U` is a normed `ℂ`-space (induced from the bcf embedding). -/
noncomputable instance : NormedSpace ℂ (BddHol U) :=
  NormedSpace.induced ℂ (BddHol U) (↥U →ᵇ ℂ) toBcfₗ

theorem norm_def (f : BddHol U) : ‖f‖ = ‖f.toBcf‖ := rfl

/-! ### Completeness

`toBcf` is an isometry into the Banach space `↥U →ᵇ ℂ`; `BddHol U` is therefore complete once we
know its image is closed. Closedness uses that a uniform limit of functions analytic on `U` is
analytic on `U` (`analyticOn_of_tendstoLocallyUniformlyOn`). -/

theorem toBcf_sub (f g : BddHol U) : (f - g).toBcf = f.toBcf - g.toBcf :=
  map_sub toBcfₗ f g

theorem isometry_toBcf : Isometry (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm, norm_def, ← toBcf_sub]

theorem isUniformInducing_toBcf : IsUniformInducing (toBcf : BddHol U → (↥U →ᵇ ℂ)) :=
  isometry_toBcf.isUniformInducing

/-- Extend a bounded continuous function `φ : ↥U →ᵇ ℂ` to all of `ℂ` by zero off `U`. -/
noncomputable def extend (φ : ↥U →ᵇ ℂ) : ℂ → ℂ := fun z =>
  @dite _ (z ∈ U) (Classical.propDecidable _) (fun hz => φ ⟨z, hz⟩) (fun _ => 0)

theorem extend_mem (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∈ U) : extend φ z = φ ⟨z, hz⟩ := by
  classical
  unfold extend
  exact dif_pos hz

theorem extend_notMem (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∉ U) : extend φ z = 0 := by
  classical
  unfold extend
  exact dif_neg hz

theorem extend_comp_coe (φ : ↥U →ᵇ ℂ) : extend φ ∘ (Subtype.val : ↥U → ℂ) = ⇑φ := by
  funext z; exact extend_mem φ z.2

/-- The limit (in `↥U →ᵇ ℂ`) of `toBcf`-images of `BddHol U` elements is analytic on `U`, after
extending by zero. The uniform-on-`↥U` convergence transfers to uniform-on-`U` (functions on `ℂ`),
hence locally uniform, so the uniform-limit lemma applies. -/
theorem analyticOn_extend_of_tendsto (hU : IsOpen U) {ι : Type*} {p : Filter ι} [p.NeBot]
    (g : ι → BddHol U) (φ : ↥U →ᵇ ℂ) (hφ : Filter.Tendsto (fun n => (g n).toBcf) p (nhds φ)) :
    AnalyticOn ℂ (extend φ) U := by
  -- bcf convergence ⇒ uniform convergence of the coe functions on `↥U`
  have hunif : TendstoUniformly (fun n => ⇑((g n).toBcf)) (⇑φ) p :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ
  -- transfer to `TendstoUniformlyOn` of the `ℂ → ℂ` functions on `U`
  have huon : TendstoUniformlyOn (fun n => (g n).toFun) (extend φ) p U := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rw [extend_comp_coe]
    exact hunif
  -- locally uniform ⇒ analytic limit (each `(g n).toFun` is analytic on `U`)
  exact analyticOn_of_tendstoLocallyUniformlyOn hU huon.tendstoLocallyUniformlyOn
    (Filter.Eventually.of_forall fun n => (g n).analyticOn)

/-- `extend φ` is bounded on `U` by `‖φ‖`. -/
theorem norm_extend_le (φ : ↥U →ᵇ ℂ) {z : ℂ} (hz : z ∈ U) : ‖extend φ z‖ ≤ ‖φ‖ := by
  rw [extend_mem φ hz]
  exact φ.norm_coe_le_norm ⟨z, hz⟩

/-- The membership criterion for the image of `toBcf`: if `φ` is the `p`-limit of `toBcf`-images of
`BddHol U` elements (for `U` open), then `φ` lies in the range — its extension by zero is a genuine
element of `BddHol U`. -/
theorem mem_range_toBcf_of_tendsto (hU : IsOpen U) {ι : Type*} {p : Filter ι} [p.NeBot]
    (g : ι → BddHol U) (φ : ↥U →ᵇ ℂ) (hφ : Filter.Tendsto (fun n => (g n).toBcf) p (nhds φ)) :
    φ ∈ Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ)) := by
  -- the extension by zero is a member of the carrier
  have hmem : extend φ ∈ BddHolCarrier U :=
    ⟨analyticOn_extend_of_tendsto hU g φ hφ, fun z hz => extend_notMem φ hz,
      ‖φ‖, fun z hz => norm_extend_le φ hz⟩
  refine ⟨(⟨extend φ, hmem⟩ : ↥(BddHolCarrier U)), ?_⟩
  -- `toBcf` of this element is `φ`
  ext z
  show extend φ z.1 = φ z
  rw [extend_mem φ z.2]

/-- The image of `toBcf` is closed in `↥U →ᵇ ℂ` (uniform limits of bounded-holomorphic restrictions
are bounded-holomorphic restrictions). -/
theorem isClosed_range_toBcf (hU : IsOpen U) :
    IsClosed (Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xs φ hxs hlim
  -- each `xs n` is `toBcf (g n)` for some `g n`
  choose g hg using hxs
  refine mem_range_toBcf_of_tendsto (p := Filter.atTop) hU g φ ?_
  simpa only [hg] using hlim

/-- The image of `toBcf` is complete (closed in the Banach space `↥U →ᵇ ℂ`). -/
theorem isComplete_range_toBcf (hU : IsOpen U) :
    IsComplete (Set.range (toBcf : BddHol U → (↥U →ᵇ ℂ))) :=
  (isClosed_range_toBcf hU).isComplete

/-- **`BddHol U` is a Banach space.** Completeness follows from the isometric embedding into the
complete `↥U →ᵇ ℂ` whose image is closed. -/
theorem completeSpace (hU : IsOpen U) : CompleteSpace (BddHol U) :=
  isUniformInducing_toBcf.completeSpace (isComplete_range_toBcf hU)

/-- Pointwise bound: the sup-`U` norm dominates `|f|` at every point of `U`. -/
theorem norm_toFun_le (f : BddHol U) {z : ℂ} (hz : z ∈ U) : ‖f.toFun z‖ ≤ ‖f‖ := by
  rw [norm_def]
  exact f.toBcf.norm_coe_le_norm ⟨z, hz⟩

/-! ### The compact-restriction operator `BddHol U →L[ℂ] (K →ᵇ ℂ)`

For a compact `K ⊆ U`, restricting a bounded-holomorphic function to `K` gives a bounded continuous
function on the compact `K`. This restriction is `ℂ`-linear and norm-nonincreasing (operator norm
`≤ 1`). When `K` is moreover convex and `K ⋐ U`, it is a *compact* operator (Montel). -/

variable {K : Set ℂ} [CompactSpace K]

/-- Restriction of `f : BddHol U` to a compact `K ⊆ U`, as a bounded continuous function on `K`.
This is the exact element form consumed by the Montel lemma
`CechFiniteness.isCompact_closure_restrict_bddHolo`. -/
noncomputable def restrict (hKU : K ⊆ U) (f : BddHol U) : K →ᵇ ℂ :=
  mkOfCompact ⟨K.restrict f.toFun, (f.analyticOn.continuousOn.mono hKU).restrict⟩

@[simp] theorem restrict_apply (hKU : K ⊆ U) (f : BddHol U) (z : K) :
    restrict hKU f z = f.toFun z.1 := rfl

/-- Restriction to `K ⊆ U` as a `ℂ`-linear map. -/
noncomputable def restrictₗ (hKU : K ⊆ U) : BddHol U →ₗ[ℂ] (K →ᵇ ℂ) where
  toFun := restrict hKU
  map_add' f g := by
    ext z
    show (f + g).toFun z.1 = f.toFun z.1 + g.toFun z.1
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z
    show (c • f).toFun z.1 = c • f.toFun z.1
    rw [toFun_smul]; rfl

/-- **Restriction continuous-linear map** `BddHol U →L[ℂ] (K →ᵇ ℂ)` for `K ⊆ U` compact, with
operator norm `≤ 1`. -/
noncomputable def restrictCLM (hKU : K ⊆ U) : BddHol U →L[ℂ] (K →ᵇ ℂ) :=
  (restrictₗ hKU).mkContinuous 1 fun f => by
    rw [one_mul]
    -- `‖restrict f‖ ≤ ‖f‖`: every value `|f z|` for `z ∈ K ⊆ U` is `≤ ‖f‖`
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z => ?_
    show ‖f.toFun z.1‖ ≤ ‖f‖
    exact f.norm_toFun_le (hKU z.2)

@[simp] theorem restrictCLM_apply (hKU : K ⊆ U) (f : BddHol U) :
    restrictCLM hKU f = restrict hKU f := rfl

/-! ### Precomposition with a continuous reindexing `τ : K → U`

The cross-chart Čech `δ⁰`/`δ¹` transport a cochain component holomorphic on one chart-image to a
neighbouring chart-image through the holomorphic transition `τ = φ_b ∘ φ_a⁻¹`. At the
functional-analysis level this is **precomposition**: `g ↦ (z ↦ g(τ z))`, where `τ` is continuous on
a compact `K ⊆ ℂ` and maps `K` into the open `U` where `g : BddHol U` lives. The result is a
bounded-continuous function on `K` (NOT a `BddHol`, since `τ`'s image need not be open), with
operator norm `≤ 1` (precomposition cannot increase the sup-norm). The manifold side supplies `τ`
together with its `ContinuousOn`/`MapsTo` witnesses (from the analytic transition
`transition_analyticAt_of_mem`); this section is pure one-variable analysis. (`restrictCLM` is the
special case `τ = id`.) -/

/-- Bounded-continuous precomposition `g ↦ (z ↦ g(τ z))` on the compact `K`, for `τ` continuous
on `K` mapping into the open `U` where `g` lives. Continuity of the composite is `g.toFun`
continuous on `U` composed with `τ : K → U`. -/
noncomputable def precompBcf {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K) (hτmaps : Set.MapsTo τ K U)
    (g : BddHol U) : K →ᵇ ℂ :=
  mkOfCompact ⟨fun z => g.toFun (τ z.1), by
    exact g.analyticOn.continuousOn.comp_continuous hτcont.restrict (fun z => hτmaps z.2)⟩

@[simp] theorem precompBcf_apply {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K) (hτmaps : Set.MapsTo τ K U)
    (g : BddHol U) (z : K) : precompBcf hτcont hτmaps g z = g.toFun (τ z.1) := rfl

/-- Precomposition as a `ℂ`-linear map `BddHol U →ₗ[ℂ] (K →ᵇ ℂ)`. -/
noncomputable def precompₗ {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K) (hτmaps : Set.MapsTo τ K U) :
    BddHol U →ₗ[ℂ] (K →ᵇ ℂ) where
  toFun := precompBcf hτcont hτmaps
  map_add' f g := by
    ext z; show (f + g).toFun (τ z.1) = f.toFun (τ z.1) + g.toFun (τ z.1)
    rw [toFun_add]; rfl
  map_smul' c f := by
    ext z; show (c • f).toFun (τ z.1) = c • f.toFun (τ z.1)
    rw [toFun_smul]; rfl

/-- **Precomposition continuous-linear map** `BddHol U →L[ℂ] (K →ᵇ ℂ)` for `τ` continuous `K → U`,
operator norm `≤ 1`. The cross-chart transport of a sup-norm cochain component: a function
bounded-holomorphic on chart-`b`'s image, read on the compact `K` (a chart-`a` overlap shrinking)
through the transition `τ = φ_b ∘ φ_a⁻¹`. -/
noncomputable def precompCLM {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K) (hτmaps : Set.MapsTo τ K U) :
    BddHol U →L[ℂ] (K →ᵇ ℂ) :=
  (precompₗ hτcont hτmaps).mkContinuous 1 fun g => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun z => ?_
    show ‖g.toFun (τ z.1)‖ ≤ ‖g‖
    exact g.norm_toFun_le (hτmaps z.2)

@[simp] theorem precompCLM_apply {τ : ℂ → ℂ} (hτcont : ContinuousOn τ K) (hτmaps : Set.MapsTo τ K U)
    (g : BddHol U) : precompCLM hτcont hτmaps g = precompBcf hτcont hτmaps g := rfl

end BddHol

end Jacobians.Dolbeault

/- === CechModelBridge === -/
/-
  Čech finiteness — the germ ↔ sup-norm comparison (’K-bridge’), upstream atoms.

  Part of discharging `exists_cechModel` (Forster 14.9). The comparison `cechH1 𝔘 D ≃ supH1`
  translates germ-class `𝒪_D` cochains (the `cechH1` representation) into `BddHol` cochains on
  chart-images (the `supH1`/Montel representation). Its most upstream atom is the **codomain
  constructor**: every analytic bounded function on an open `U ⊆ ℂ` is a `BddHol U` element.

  This file is pure one-variable complex analysis on the `BddHol` side — complete, depends on no
  unproved obligation. The manifold side (chart-pullback of an `𝒪_D` section is analytic) reuses the
  `CechH0.analyticAt_chart_change`.
-/

open Metric Topology BoundedContinuousFunction

namespace Jacobians.Dolbeault

/-! ### Bounded-continuous precomposition as a continuous-linear map (the shrinking-side transport)

The shrinking-side Čech differentials `δ⁰`/`δ¹` transport a 1-cochain component living in `(K →ᵇ ℂ)`
(bounded-continuous on a compact overlap shrinking) to a SMALLER compact (a finer overlap shrinking)
through a continuous reindexing — either a holomorphic chart transition `τ` or an inclusion. At the
bounded-continuous level this is precomposition with a `C(K', K)`, which Mathlib provides as
`BoundedContinuousFunction.compContinuous`; it is `ℂ`-linear (`add_compContinuous`, `smul`) and
norm-nonincreasing (`norm_compContinuous_le`). We bundle it as a `(K →ᵇ ℂ) →L[ℂ] (K' →ᵇ ℂ)`. -/

/-- Bounded-continuous precomposition `f ↦ f ∘ g` as a `ℂ`-linear map `(α →ᵇ ℂ) →ₗ[ℂ] (β →ᵇ ℂ)` for
`g : C(β, α)`. -/
noncomputable def bcfCompContinuousₗ {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (g : C(β, α)) : (α →ᵇ ℂ) →ₗ[ℂ] (β →ᵇ ℂ) where
  toFun f := f.compContinuous g
  map_add' f₁ f₂ := by ext z; simp [BoundedContinuousFunction.compContinuous_apply]
  map_smul' c f := by ext z; simp [BoundedContinuousFunction.compContinuous_apply]

@[simp] theorem bcfCompContinuousₗ_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (g : C(β, α)) (f : α →ᵇ ℂ) : bcfCompContinuousₗ g f = f.compContinuous g := rfl

/-- **Bounded-continuous precomposition continuous-linear map** `(α →ᵇ ℂ) →L[ℂ] (β →ᵇ ℂ)` for
`g : C(β, α)`, operator norm `≤ 1`.  The shrinking-side transport of a sup-norm cochain component
(through a chart transition or an inclusion of compacts). -/
noncomputable def bcfCompContinuousCLM {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (g : C(β, α)) : (α →ᵇ ℂ) →L[ℂ] (β →ᵇ ℂ) :=
  (bcfCompContinuousₗ g).mkContinuous 1 fun f => by
    rw [one_mul]; exact (bcfCompContinuousₗ_apply g f).symm ▸ f.norm_compContinuous_le g

@[simp] theorem bcfCompContinuousCLM_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (g : C(β, α)) (f : α →ᵇ ℂ) : bcfCompContinuousCLM g f = f.compContinuous g := rfl

namespace BddHol

variable {U : Set ℂ}

@[simp] theorem toFun_neg (f : BddHol U) : (-f).toFun = -f.toFun := rfl
@[simp] theorem toFun_sub (f g : BddHol U) : (f - g).toFun = f.toFun - g.toFun := rfl

/-- **The `BddHol` codomain constructor (most-upstream K-bridge atom).** An analytic, bounded
function on an open `U ⊆ ℂ` gives a `BddHol U` element, via the canonical extend-by-zero normal form
off `U` (which `BddHolCarrier` requires and which changes nothing on `U`). -/
noncomputable def ofAnalyticOn (g : ℂ → ℂ) (ha : AnalyticOn ℂ g U)
    (hb : ∃ C, ∀ z ∈ U, ‖g z‖ ≤ C) : BddHol U :=
  ⟨Set.indicator U g, by
    refine ⟨?_, ?_, ?_⟩
    · exact ha.congr (fun z hz => Set.indicator_of_mem hz g)
    · intro z hz
      exact Set.indicator_of_notMem hz g
    · obtain ⟨C, hC⟩ := hb
      refine ⟨C, fun z hz => ?_⟩
      rw [Set.indicator_of_mem hz g]
      exact hC z hz⟩

@[simp] theorem ofAnalyticOn_toFun_of_mem (g : ℂ → ℂ) (ha : AnalyticOn ℂ g U)
    (hb : ∃ C, ∀ z ∈ U, ‖g z‖ ≤ C) {z : ℂ} (hz : z ∈ U) :
    (ofAnalyticOn g ha hb).toFun z = g z :=
  Set.indicator_of_mem hz g

/-- **Boundedness on a relatively-compact piece.**  An analytic function on `U` is bounded on any
compact `K ⊆ U` (it is continuous, hence bounded on the compact).  This supplies the `BddHol`
boundedness hypothesis: a cochain holomorphic on a cover-open is bounded on the (relatively-compact)
shrinking. -/
theorem bddOn_of_analyticOn_subset_compact {g : ℂ → ℂ} {U K : Set ℂ}
    (hg : AnalyticOn ℂ g U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ z ∈ K, ‖g z‖ ≤ C :=
  hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)

/-- **The practical K-bridge constructor.**  A function analytic on an open `U`, restricted to an
open `U'` whose closure is a compact subset of `U` (`U' ⋐ U`), is a `BddHol U'` element — the
boundedness is automatic on the relatively-compact piece. This is the shape the germ→`BddHol`
cochain map uses: cover-cochains are holomorphic on the cover-open `U`, the model lives on the
shrinking `U' ⋐ U`. -/
noncomputable def ofAnalyticOnOfRelCompact {g : ℂ → ℂ} {U U' : Set ℂ} (hg : AnalyticOn ℂ g U)
    (hsub : closure U' ⊆ U) (hcpt : IsCompact (closure U')) : BddHol U' :=
  ofAnalyticOn g (hg.mono (subset_closure.trans hsub))
    (by
      obtain ⟨C, hC⟩ := bddOn_of_analyticOn_subset_compact hg hcpt hsub
      exact ⟨C, fun z hz => hC z (subset_closure hz)⟩)

@[simp] theorem ofAnalyticOnOfRelCompact_toFun_of_mem {g : ℂ → ℂ} {U U' : Set ℂ}
    (hg : AnalyticOn ℂ g U) (hsub : closure U' ⊆ U) (hcpt : IsCompact (closure U'))
    {z : ℂ} (hz : z ∈ U') :
    (ofAnalyticOnOfRelCompact hg hsub hcpt).toFun z = g z :=
  ofAnalyticOn_toFun_of_mem g _ _ hz

/-! ### Cross-chart transport `BddHol U → BddHol U'` (the open-set, analytic counterpart of
`precompCLM`)

The cross-chart Čech differentials on the COVER side (`δ¹cov`) and the δ-square of the
`cechH1 ≃ supH1` comparison transport a cochain component holomorphic on one chart-image to a
neighbouring chart-image and must land back in `BddHol` (analytic on an OPEN set), not merely `→ᵇ`
on a compact. This is precomposition with an **analytic** reindexing `τ : U' → U` (the holomorphic
chart transition): `g ∘ τ` is analytic on `U'` (`AnalyticOn.comp`), bounded there by `‖g‖`, hence a
`BddHol U'`. The map `g ↦ g ∘ τ` is `ℂ`-linear with operator norm `≤ 1` (precomposition cannot
increase the sup-norm). The manifold side supplies `τ` analytic on `U'` mapping into `U` (from
`transition_analyticAt_of_mem`). Cf. `precompCLM`, which lands in `→ᵇ` on a compact and needs only
`ContinuousOn`. -/

/-- Transport `g : BddHol U` across an **analytic** reindexing `τ : U' → U`, landing in `BddHol U'`
(value `g ∘ τ`, extended by zero off `U'`). The cross-chart cover-side transport of a sup-norm
cochain component. -/
noncomputable def precompHol {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) (g : BddHol U) : BddHol U' :=
  ofAnalyticOn (g.toFun ∘ τ) (g.analyticOn.comp hτ hτmaps)
    ⟨‖g‖, fun _ hz => g.norm_toFun_le (hτmaps hz)⟩

@[simp] theorem precompHol_toFun_of_mem {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) (g : BddHol U) {z : ℂ} (hz : z ∈ U') :
    (precompHol hτ hτmaps g).toFun z = g.toFun (τ z) :=
  ofAnalyticOn_toFun_of_mem _ _ _ hz

theorem precompHol_add {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) (g₁ g₂ : BddHol U) :
    precompHol hτ hτmaps (g₁ + g₂) = precompHol hτ hτmaps g₁ + precompHol hτ hτmaps g₂ := by
  refine toFun_injective (funext fun z => ?_)
  by_cases hz : z ∈ U'
  · rw [precompHol_toFun_of_mem _ _ _ hz, toFun_add, Pi.add_apply, toFun_add, Pi.add_apply,
      precompHol_toFun_of_mem _ _ _ hz, precompHol_toFun_of_mem _ _ _ hz]
  · rw [toFun_add, Pi.add_apply, (precompHol hτ hτmaps (g₁ + g₂)).zero_off z hz,
      (precompHol hτ hτmaps g₁).zero_off z hz, (precompHol hτ hτmaps g₂).zero_off z hz, add_zero]

theorem precompHol_smul {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) (c : ℂ) (g : BddHol U) :
    precompHol hτ hτmaps (c • g) = c • precompHol hτ hτmaps g := by
  refine toFun_injective (funext fun z => ?_)
  by_cases hz : z ∈ U'
  · rw [precompHol_toFun_of_mem _ _ _ hz, toFun_smul, Pi.smul_apply, toFun_smul, Pi.smul_apply,
      precompHol_toFun_of_mem _ _ _ hz]
  · rw [toFun_smul, Pi.smul_apply, (precompHol hτ hτmaps (c • g)).zero_off z hz,
      (precompHol hτ hτmaps g).zero_off z hz, smul_zero]

/-- Cross-chart transport as a `ℂ`-linear map `BddHol U →ₗ[ℂ] BddHol U'`. -/
noncomputable def precompHolₗ {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) : BddHol U →ₗ[ℂ] BddHol U' where
  toFun := precompHol hτ hτmaps
  map_add' := precompHol_add hτ hτmaps
  map_smul' c g := precompHol_smul hτ hτmaps c g

/-- **Cross-chart transport continuous-linear map** `BddHol U →L[ℂ] BddHol U'` for `τ` analytic
`U' → U`, operator norm `≤ 1`. The open-set (analytic) counterpart of `precompCLM`, used to
transport cover-side sup-norm cochain components across the holomorphic chart transitions. -/
noncomputable def precompHolCLM {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) : BddHol U →L[ℂ] BddHol U' :=
  (precompHolₗ hτ hτmaps).mkContinuous 1 fun g => by
    rw [one_mul, norm_def]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun z => ?_
    show ‖(precompHol hτ hτmaps g).toFun z.1‖ ≤ ‖g‖
    rw [precompHol_toFun_of_mem _ _ _ z.2]
    exact g.norm_toFun_le (hτmaps z.2)

@[simp] theorem precompHolCLM_apply {U U' : Set ℂ} {τ : ℂ → ℂ} (hτ : AnalyticOn ℂ τ U')
    (hτmaps : Set.MapsTo τ U' U) (g : BddHol U) :
    precompHolCLM hτ hτmaps g = precompHol hτ hτmaps g := rfl

/-! ### Open-subset restriction `BddHol U → BddHol U'` (the diagonal cover-side transport)

The cross-chart Čech differentials on the COVER side also need the *same-chart* (diagonal)
component: restricting a cochain holomorphic on `U` to a smaller OPEN subset `U' ⊆ U`, landing back
in `BddHol U'` (analytic on the OPEN `U'`). This is `precompHol` with the identity reindexing
`τ = id` (`g ∘ id = g`, analytic on `U'`, mapping `U' → U` by `U' ⊆ U`), but we expose it as a
dedicated atom because the diagonal δ¹/δ⁰ pieces read more clearly as ’restrict to the smaller
open’. -/

/-- Open-subset restriction `g ↦ g|_{U'}` as a `BddHol U →L[ℂ] BddHol U'` (`U' ⊆ U` open),
operator norm `≤ 1`. The same-chart (diagonal) cover-side transport of a sup-norm cochain component:
`precompHol` with the identity reindexing. -/
noncomputable def restrictOpenCLM {U U' : Set ℂ} (hsub : U' ⊆ U) : BddHol U →L[ℂ] BddHol U' :=
  precompHolCLM (τ := id) analyticOnNhd_id.analyticOn (fun _ hz => hsub hz)

@[simp] theorem restrictOpenCLM_toFun_of_mem {U U' : Set ℂ} (hsub : U' ⊆ U) (g : BddHol U)
    {z : ℂ} (hz : z ∈ U') : (restrictOpenCLM hsub g).toFun z = g.toFun z := by
  exact precompHol_toFun_of_mem (τ := id) analyticOnNhd_id.analyticOn (fun _ hx => hsub hx) g hz

end BddHol

/-! ### Non-convex restriction compactness — Step 1: finite convex-disk cover

Toward generalizing `BddHol.isCompactOperator_restrictCLM` to a non-convex compact `K` (needed so a
`DiskOverlapData` can use chart-images of overlaps, which are not convex across charts). Step 1: any
compact `K ⊆ U` (open) is covered by finitely many *closed balls* (convex compact) each `⊆ U`. -/

/-! ### Non-convex restriction compactness — Step 2: equicontinuity on a non-convex compact

The convex equicontinuity lemma `Montel.uniformEquicontinuousOn_of_bounded_analyticOn` needs a
global mean-value inequality, which fails on a non-convex `K` (segments may leave `U`). We recover
uniform equicontinuity by a *local* mean-value argument with a **uniform Cauchy derivative bound**:
thicken `K` to a compact `K' = cthickening (δ/2) K ⋐ U`, where `δ` satisfies `cthickening δ K ⊆ U`.
The repo's `Montel.exists_cauchy_deriv_bound` (which needs no convexity) gives `‖(f i)' z‖ ≤ L·C` on
all of `K'`. For `x, y ∈ K` with `dist x y < δ/2`, the convex ball `closedBall x (δ/2) ⊆ K'`
contains both, so the 1-dim mean-value inequality on that ball yields
`‖f i x − f i y‖ ≤ L·C·dist x y` — a single equicontinuity modulus valid across the whole
(non-convex) `K`. This is exactly the Arzelà–Ascoli input. -/

/-- **Uniform equicontinuity of a bounded analytic family on a non-convex compact.** A family of
functions analytic on an open `U ⊆ ℂ` and uniformly bounded by `C` on `U` is uniformly
equicontinuous on *any* compact `K ⊆ U`, with no convexity assumption (cf.
`Montel.uniformEquicontinuousOn_of_bounded_analyticOn` which requires `Convex ℝ K`). -/
theorem uniformEquicontinuousOn_of_bounded_analyticOn_of_compact
    {ι : Type*} {U K : Set ℂ} {f : ι → ℂ → ℂ} {C : ℝ}
    (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) (hCnn : 0 ≤ C)
    (hf : ∀ i, AnalyticOn ℂ (f i) U)
    (hfb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f K := by
  -- thicken K to a compact K' ⋐ U, so the Cauchy derivative bound is uniform on a neighborhood of K
  obtain ⟨δ, hδpos, hδsub⟩ := hKcpt.exists_cthickening_subset_open hU hKU
  set K' := Metric.cthickening (δ / 2) K with hK'def
  have hK'cpt : IsCompact K' := hKcpt.cthickening
  have hK'U : K' ⊆ U := (Metric.cthickening_mono (by linarith) K).trans hδsub
  obtain ⟨L, hLpos, hLbd⟩ := Jacobians.Montel.exists_cauchy_deriv_bound hU hK'cpt hK'U
  have hLC_nn : 0 ≤ L * C := mul_nonneg hLpos.le hCnn
  -- local mean-value Lipschitz bound on the convex ball `closedBall x (δ/2) ⊆ K'`
  have hmvt : ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ / 2 → ‖f i x - f i y‖ ≤ L * C * dist x y := by
    intro i x hx y hy hxy
    set s := Metric.closedBall x (δ / 2) with hsdef
    have hsK' : s ⊆ K' := Metric.closedBall_subset_cthickening hx (δ / 2)
    have hsU : s ⊆ U := hsK'.trans hK'U
    have hxs : x ∈ s := Metric.mem_closedBall_self (by linarith)
    have hys : y ∈ s := by rw [hsdef, Metric.mem_closedBall, dist_comm]; linarith
    have hconv : Convex ℝ s := convex_closedBall x (δ / 2)
    have hderBnd : ∀ z ∈ s, ‖deriv (f i) z‖ ≤ L * C := fun z hz =>
      hLbd (f i) (hf i) C (hfb i) z (hsK' hz)
    have hhasDer : ∀ z ∈ s, HasDerivWithinAt (f i) (deriv (f i) z) s z := by
      intro z hz
      have hz_in_U : z ∈ U := hsU hz
      have hdiff : DifferentiableAt ℂ (f i) z :=
        ((hf i).differentiableOn z hz_in_U).differentiableAt (hU.mem_nhds hz_in_U)
      exact hdiff.hasDerivAt.hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhasDer hderBnd hconv hxs hys
    calc ‖f i x - f i y‖ = ‖f i y - f i x‖ := norm_sub_rev _ _
      _ ≤ L * C * ‖y - x‖ := hmv
      _ = L * C * dist x y := by rw [← dist_eq_norm, dist_comm]
  -- assemble `UniformEquicontinuousOn` via the metric ε-δ criterion on the subtype `↥K`
  rw [← uniformEquicontinuous_restrict_iff, Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨min (δ / 2) (ε / (L * C + 1)), lt_min (by linarith) (by positivity), ?_⟩
  intro x y hxy i
  have hxy2 : dist (x : ℂ) (y : ℂ) < δ / 2 :=
    lt_of_lt_of_le (by rwa [Subtype.dist_eq] at hxy) (min_le_left _ _)
  have hxyε : dist (x : ℂ) (y : ℂ) < ε / (L * C + 1) :=
    lt_of_lt_of_le (by rwa [Subtype.dist_eq] at hxy) (min_le_right _ _)
  have hbd := hmvt i x.1 x.2 y.1 y.2 hxy2
  show dist (f i x.1) (f i y.1) < ε
  rw [dist_eq_norm]
  have hpos1 : (0 : ℝ) < L * C + 1 := by positivity
  calc ‖f i x.1 - f i y.1‖ ≤ L * C * dist (x : ℂ) (y : ℂ) := hbd
    _ ≤ (L * C + 1) * dist (x : ℂ) (y : ℂ) := by gcongr; linarith
    _ < (L * C + 1) * (ε / (L * C + 1)) := mul_lt_mul_of_pos_left hxyε hpos1
    _ = ε := by field_simp

/-- **Non-convex Montel atom.** A sup-`M`-bounded family of functions holomorphic on an open
`U ⊆ ℂ`, restricted to *any* compact `K ⋐ U`, is relatively compact in `K →ᵇ ℂ` — the convexity-free
analogue of `CechFiniteness.isCompact_closure_restrict_bddHolo`. Convexity is no longer needed
thanks to `uniformEquicontinuousOn_of_bounded_analyticOn_of_compact`. -/
theorem isCompact_closure_restrict_bddHolo_of_compact
    {U K : Set ℂ} (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U)
    {M : ℝ} (hMnn : 0 ≤ M)
    {S : Type*} (g : S → ℂ → ℂ)
    (hg_an : ∀ s, AnalyticOn ℂ (g s) U) (hg_bd : ∀ s, ∀ z ∈ U, ‖g s z‖ ≤ M)
    (hg_cont : ∀ s, ContinuousOn (g s) U) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
    IsCompact (closure (Set.range (fun s : S =>
      mkOfCompact ⟨K.restrict (g s), ((hg_cont s).mono hKU).restrict⟩))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall _ _)
  · -- bounded: every value lies in `closedBall 0 M`
    rintro f y ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, mkOfCompact_apply]
    exact hg_bd s y.1 (hKU y.2)
  · -- equicontinuous: the non-convex equicontinuity lemma + subtype transfer
    classical
    set F_bcf : S → (K →ᵇ ℂ) :=
      fun s => mkOfCompact ⟨K.restrict (g s), ((hg_cont s).mono hKU).restrict⟩ with hFbcf
    have hequi_on : UniformEquicontinuousOn g K :=
      uniformEquicontinuousOn_of_bounded_analyticOn_of_compact hU hKcpt hKU hMnn hg_an hg_bd
    have hFbcf_fn : Equicontinuous (fun s : S => (⇑(F_bcf s) : K → ℂ)) :=
      (equicontinuous_restrict_iff g).mpr hequi_on.equicontinuousOn
    let u : ↥(Set.range F_bcf) → S := fun x => Classical.choose x.2
    have hu_spec : ∀ x : ↥(Set.range F_bcf), F_bcf (u x) = x.val :=
      fun x => Classical.choose_spec x.2
    have hcomp : (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) =
        (fun s : S => (⇑(F_bcf s) : K → ℂ)) ∘ u := by
      funext x y; simp only [Function.comp]; rw [hu_spec x]
    have hrange : Equicontinuous (fun x : ↥(Set.range F_bcf) => (⇑x.val : K → ℂ)) := by
      rw [hcomp]; exact hFbcf_fn.comp u
    exact hrange

namespace BddHol

/-- **Restriction is a compact operator for a general (non-convex) compact `K ⋐ U`.** The
convexity-free generalization of `BddHol.isCompactOperator_restrictCLM`: for `U` open and `K ⊆ U`
compact (no `Convex ℝ K`), `restrictCLM : BddHol U →L[ℂ] (K →ᵇ ℂ)` is a compact operator. Same
Montel reduction (`isCompactOperator_iff_isCompact_closure_image_closedBall`), now feeding the
non-convex atom `isCompact_closure_restrict_bddHolo_of_compact`. This unblocks `DiskOverlapData` for
cross-chart overlaps, whose chart-images are not convex. -/
theorem isCompactOperator_restrictCLM_of_compact {U K : Set ℂ} [CompactSpace K]
    (hU : IsOpen U) (hKcpt : IsCompact K) (hKU : K ⊆ U) :
    IsCompactOperator (restrictCLM (U := U) hKU) := by
  show IsCompactOperator (⇑(restrictCLM (U := U) hKU).toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (restrictCLM (U := U) hKU).toLinearMap (one_pos)]
  have hatom := isCompact_closure_restrict_bddHolo_of_compact hU hKcpt hKU
    (M := (1 : ℝ)) zero_le_one
    (S := ↥(Metric.closedBall (0 : BddHol U) 1))
    (g := fun s => (s : BddHol U).toFun)
    (hg_an := fun s => (s : BddHol U).analyticOn)
    (hg_bd := fun s z hz => by
      have hs : ‖(s : BddHol U)‖ ≤ 1 := by
        have := s.2
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact le_trans ((s : BddHol U).norm_toFun_le hz) hs)
    (hg_cont := fun s => (s : BddHol U).analyticOn.continuousOn)
  convert hatom using 3
  ext φ
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s : BddHol U), by
      have := s.2
      rwa [Metric.mem_closedBall, dist_zero_right] at this, rfl⟩

/-- Restriction to a relatively compact open, viewed as a bounded-continuous function on `U'`, is
compact via the compact closure `closure U'`. This is the corrected-model bridge: first restrict to
the compact closure, then postcompose by inclusion `U' ↪ closure U'`. -/
theorem isCompactOperator_restrictCLM_toBcf_of_compact {U U' : Set ℂ} [CompactSpace (closure U')]
    (hU : IsOpen U) (hKcpt : IsCompact (closure U')) (hsub : closure U' ⊆ U) :
    IsCompactOperator (fun f : BddHol U =>
      (restrictCLM (U := U) (K := closure U') hsub f).compContinuous
        (ContinuousMap.inclusion (subset_closure : U' ⊆ closure U'))) := by
  have hρK : IsCompactOperator (restrictCLM (U := U) (K := closure U') hsub) :=
    isCompactOperator_restrictCLM_of_compact (U := U) (K := closure U') hU hKcpt hsub
  have hcomp :
      IsCompactOperator
        ((bcfCompContinuousCLM (ContinuousMap.inclusion (subset_closure : U' ⊆ closure U'))) ∘
          (restrictCLM (U := U) (K := closure U') hsub)) :=
    hρK.clm_comp (bcfCompContinuousCLM (ContinuousMap.inclusion (subset_closure : U' ⊆ closure U')))
  exact hcomp

/-- The `U'`-level bounded-continuous restriction obtained by restricting to `closure U'` and then
including `U' ↪ closure U'` is the same as the direct open restriction `BddHol U → BddHol U'`
followed by `toBcf`. This is the exact bridge a corrected holomorphic-shrinking model will consume.
-/
@[simp] theorem restrictCLM_toBcf_eq_restrictOpenCLM_toBcf {U U' : Set ℂ}
    [CompactSpace (closure U')] (hsub : closure U' ⊆ U) (f : BddHol U) :
    (bcfCompContinuousCLM (ContinuousMap.inclusion (subset_closure : U' ⊆ closure U')))
      (restrictCLM (U := U) (K := closure U') hsub f) =
      (restrictOpenCLM (U := U) (U' := U') (subset_closure.trans hsub) f).toBcf := by
  ext z
  simp [ContinuousMap.inclusion, Set.inclusion, BddHol.restrictCLM_apply, BddHol.toBcf_apply,
    restrictOpenCLM_toFun_of_mem]

/-- The open-to-open holomorphic restriction `BddHol U → BddHol U'` is compact when `U' ⋐ U`.
We prove compactness after embedding into `U' →ᵇ ℂ` via `toBcf`, then pull compactness back
through the closed embedding `toBcf`. -/
theorem isCompactOperator_restrictOpenCLM_of_compact {U U' : Set ℂ}
    (hU : IsOpen U) (hU' : IsOpen U') (hKcpt : IsCompact (closure U')) (hsub : closure U' ⊆ U) :
    IsCompactOperator (restrictOpenCLM (U := U) (U' := U') (subset_closure.trans hsub)) := by
  letI : CompactSpace (closure U') := isCompact_iff_compactSpace.mp hKcpt
  letI : CompleteSpace (BddHol U') := BddHol.completeSpace (hU := hU')
  let r : BddHol U →L[ℂ] BddHol U' :=
    restrictOpenCLM (U := U) (U' := U') (subset_closure.trans hsub)
  let e : BddHol U' → (↥U' →ᵇ ℂ) := toBcf
  have he : IsClosedEmbedding e := (isometry_toBcf).isClosedEmbedding
  have hcomp : IsCompactOperator (fun f : BddHol U => e (r f)) := by
    convert (isCompactOperator_restrictCLM_toBcf_of_compact (U := U) (U' := U') hU hKcpt hsub)
        using 1
    funext f
    simpa [r, e, Function.comp] using
      (restrictCLM_toBcf_eq_restrictOpenCLM_toBcf (U := U) (U' := U') hsub f).symm
  rcases hcomp with ⟨K, hK, hKpre⟩
  refine ⟨e ⁻¹' K, he.isCompact_preimage hK, ?_⟩
  exact hKpre

end BddHol

end Jacobians.Dolbeault

/- === FrameCore === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

def transport (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j x : M) : ℂ :=
  L.transition j i x ^ m

lemma trans_self (L : HolomorphicLineBundle 1 M) (i x : M) (hi : x ∈ (L.chart i).source) :
    L.transition i i x = 1 := by
  have h := L.transition_comp i i i x hi hi hi
  exact mul_left_cancel₀ (L.transition_ne i i x hi hi) (h.trans (mul_one _).symm)

lemma transport_reverse (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    transport L m i j x = (L.transition i j x ^ m)⁻¹ := by
  have h := L.transition_comp i j i x hi hj hi
  rw [trans_self L i x hi] at h
  change _ ^ m = _
  rw [eq_inv_of_mul_eq_one_left h,inv_pow]

lemma transport_comp (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j k x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) (hk : x ∈ (L.chart k).source) :
    transport L m j k x * transport L m i j x = transport L m i k x := by
  simpa only [transport,← mul_pow,mul_comm (L.transition k j x)] using
    congrArg (· ^ m) (L.transition_comp k j i x hk hj hi)

lemma analytic_chart_change (L : HolomorphicLineBundle 1 M) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    AnalyticAt ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x) := by
  let U := (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source
  have hU : IsOpen U := (L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source
  have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)
  have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
  have hd : ContDiffOn ℂ ω (L.chart i ∘ (L.chart j).symm) U := hcd
  exact (hd.contDiffAt (hU.mem_nhds ⟨(L.chart j).map_source hj,
    by simpa [(L.chart j).left_inv hj] using hi⟩)).analyticAt

lemma analytic_in_chart (L : HolomorphicLineBundle 1 M) (i j x : M) (f : M → ℂ)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source)
    (hf : AnalyticAt ℂ (f ∘ (L.chart i).symm) (L.chart i x)) :
    AnalyticAt ℂ (f ∘ (L.chart j).symm) (L.chart j x) := by
  have hz : (L.chart i ∘ (L.chart j).symm) (L.chart j x) = L.chart i x := by simp [(L.chart j).left_inv hj]
  apply ((hz.symm ▸ hf).comp (analytic_chart_change L i j x hi hj)).congr
  have hn := ((L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source).mem_nhds
    (show L.chart j x ∈ _ from ⟨(L.chart j).map_source hj,by simpa [(L.chart j).left_inv hj] using hi⟩)
  filter_upwards [hn] with z h
  simp only [Function.comp_apply,(L.chart i).left_inv h.2]

end
end FujitaMeromorphicFrame

/- === CousinPartition.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

def bumpOnCurve (L : HolomorphicLineBundle 1 M) (x : M) (B : ContDiffBump (L.chart x x)) (y : M) : ℝ := by
  classical
  exact if y ∈ (L.chart x).source then B (L.chart x y) else 0

def bumpDisk (L : HolomorphicLineBundle 1 M) (x : M) (B : ContDiffBump (L.chart x x)) : Set M :=
  (L.chart x).symm '' closedBall (L.chart x x) B.rOut

lemma support_bump (L : HolomorphicLineBundle 1 M) (x : M) (B : ContDiffBump (L.chart x x))
    (hB : closedBall (L.chart x x) B.rOut ⊆ (L.chart x).target) :
    tsupport (bumpOnCurve L x B) ⊆ bumpDisk L x B := by
  have hc : IsClosed (bumpDisk L x B) :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((L.chart x).continuousOn_symm.mono hB)).isClosed
  apply closure_minimal _ hc
  intro y hy
  by_contra hn
  apply hy
  by_cases hs : y ∈ (L.chart x).source
  · have hb : B.rOut ≤ dist (L.chart x y) (L.chart x x) := by
      by_contra! h
      exact hn ⟨L.chart x y,mem_closedBall.mpr h.le,(L.chart x).left_inv hs⟩
    simp [bumpOnCurve,hs,B.zero_of_le_dist hb]
  · simp [bumpOnCurve,hs]

lemma smooth_bump (L : HolomorphicLineBundle 1 M) (x : M) (B : ContDiffBump (L.chart x x))
    (hB : closedBall (L.chart x x) B.rOut ⊆ (L.chart x).target) (i y : M) (hi : y ∈ (L.chart i).source) :
    ContDiffAt ℝ ∞ (bumpOnCurve L x B ∘ (L.chart i).symm) (L.chart i y) := by
  by_cases hy : y ∈ tsupport (bumpOnCurve L x B)
  · obtain ⟨z,hz,he⟩ := support_bump L x B hB hy
    have hsource : y ∈ (L.chart x).source := he ▸ (L.chart x).map_target (hB hz)
    have h : ContDiffAt ℝ ∞ (B ∘ (L.chart x ∘ (L.chart i).symm)) (L.chart i y) := B.contDiffAt.comp (L.chart i y) ((analytic_chart_change L x i y hsource hi).contDiffAt.restrict_scalars ℝ)
    apply h.congr_of_eventuallyEq
    filter_upwards [((L.chart i).tendsto_symm hi).eventually ((L.chart x).open_source.mem_nhds hsource)] with z hz
    change (L.chart i).symm z ∈ (L.chart x).source at hz
    simp [Function.comp_apply,bumpOnCurve,hz]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [((L.chart i).tendsto_symm hi).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)] with z hz
    exact image_eq_zero_of_notMem_tsupport (f := bumpOnCurve L x B) hz

/-- Smooth finite weights subordinate to any open cover of the compact curve,
with regularity given in every chart of the original target atlas. -/
theorem finite_weights [CompactSpace M] (L : HolomorphicLineBundle 1 M)
    {A : Type} (V : A → Set M) (hV : ∀ a, IsOpen (V a)) (hcov : ∀ x, ∃ a, x ∈ V a) :
    ∃ (s : Finset M) (a : s → A) (ρ : s → M → ℝ),
      (∀ k, tsupport (ρ k) ⊆ V (a k)) ∧ (∀ x, ∑ k, ρ k x = 1) ∧ (∀ k x, 0 ≤ ρ k x) ∧
      ∀ k i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (ρ k ∘ (L.chart i).symm) (L.chart i x) := by
  classical
  choose a ha using hcov
  have hrad (x : M) : ∃ B : ContDiffBump (L.chart x x),
      closedBall (L.chart x x) B.rOut ⊆ (L.chart x).target ∩ (L.chart x).symm ⁻¹' V (a x) := by
    have hn := ((L.chart x).isOpen_inter_preimage_symm (hV (a x))).mem_nhds
      (show L.chart x x ∈ _ from ⟨(L.chart x).map_source (L.mem_source x),
        by simpa [(L.chart x).left_inv (L.mem_source x)] using ha x⟩)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
    let B : ContDiffBump (L.chart x x) := ⟨r/4,r/2,by positivity,by linarith⟩
    exact ⟨B,(closedBall_subset_ball (show B.rOut < r by change r/2 < r; linarith)).trans hb⟩
  choose B hB using hrad
  let U := fun x : M => (L.chart x).source ∩ (L.chart x) ⁻¹' ball (L.chart x x) (B x).rIn
  have hopen (x : M) : IsOpen (U x) := (L.chart x).isOpen_inter_preimage isOpen_ball
  have hall : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,L.mem_source x,mem_ball_self (B x).rIn_pos⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hall
  let b := fun (k : s) => bumpOnCurve L k (B k)
  let d := fun x => ∑ k, b k x
  have hnon (k : s) (x : M) : 0 ≤ b k x := by
    unfold b bumpOnCurve
    split
    · exact (B k).nonneg
    · exact le_rfl
  have hpos (x : M) : 0 < d x := by
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    let j : s := ⟨k,hk⟩
    have hj : b j x = 1 := by
      simp only [b,bumpOnCurve,j,if_pos hx.1]
      exact (B k).one_of_mem_closedBall (ball_subset_closedBall hx.2)
    exact lt_of_lt_of_le zero_lt_one (hj ▸ Finset.single_le_sum (f := fun k => b k x)
      (fun k _ => hnon k x) (Finset.mem_univ j))
  let ρ := fun (k : s) (x : M) => b k x / d x
  have hdisk (k : s) : closedBall (L.chart k k) (B k).rOut ⊆ (L.chart k).target :=
    fun z hz => (hB k hz).1
  refine ⟨s,fun k => a k,ρ,?_,?_,fun k x => div_nonneg (hnon k x) (hpos x).le,?_⟩
  · intro k
    apply Subset.trans _ ((support_bump L k (B k) (hdisk k)).trans ?_)
    · apply closure_mono
      intro x hx hb
      exact hx (by change b k x / d x = 0; change b k x = 0 at hb; rw [hb,zero_div])
    · rintro x ⟨z,hz,rfl⟩
      exact (hB k hz).2
  · intro x
    simp only [ρ,← Finset.sum_div]
    exact div_self (hpos x).ne'
  · intro k i x hi
    have hsm (k : s) := smooth_bump L k (B k) (hdisk k) i x hi
    exact (hsm k).div (ContDiffAt.sum (fun k _ => hsm k))
      (by simpa only [Function.comp_apply,(L.chart i).left_inv hi] using (hpos x).ne')

/-- Every holomorphic twisted additive cocycle admits smooth local primitives.
This is the partition-of-unity step in the disk-cover Leray argument. -/
theorem smooth_cocycle_primitives [CompactSpace M] (L : HolomorphicLineBundle 1 M) (m : ℕ) {A : Type}
    (j : A → M) (V : A → Set M) (hV : ∀ a, IsOpen (V a))
    (fits : ∀ a, V a ⊆ (L.chart (j a)).source) (cov : ∀ x, ∃ a, x ∈ V a)
    (g : A → A → M → ℂ)
    (han : ∀ a b x, x ∈ V a → x ∈ V b →
      AnalyticAt ℂ (g a b ∘ (L.chart (j b)).symm) (L.chart (j b) x))
    (coc : ∀ a b c x, x ∈ V a → x ∈ V b → x ∈ V c →
      g a c x = g b c x + transport L m (j b) (j c) x * g a b x) :
    ∃ v : A → M → ℂ, (∀ a x, x ∈ V a →
      ContDiffAt ℝ ∞ (v a ∘ (L.chart (j a)).symm) (L.chart (j a) x)) ∧
      (∀ a b x, x ∈ V a → x ∈ V b →
        v b x = g a b x + transport L m (j a) (j b) x * v a x) ∧
      ∀ C : ℝ, (∀ a b x, x ∈ V a → x ∈ V b → ‖g a b x‖ ≤ C) →
        ∀ a x, x ∈ V a → ‖v a x‖ ≤ C := by
  obtain ⟨s,t,ρ,hsupp,hsum,hnon,hsm⟩ := finite_weights L V hV cov
  let v := fun b x => ∑ k, (ρ k x : ℂ) * g (t k) b x
  refine ⟨v,?_,?_,?_⟩
  · intro b x hx
    apply ContDiffAt.sum
    intro k _
    have hi := fits b hx
    by_cases hk : x ∈ tsupport (ρ k)
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hsm k (j b) x hi)).mul
        ((han (t k) b x (hsupp k hk) hx).contDiffAt.restrict_scalars ℝ)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((L.chart (j b)).tendsto_symm hi).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hk)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  · intro a b x ha hb
    have hsum' : ∑ k, (ρ k x : ℂ) = 1 := by exact_mod_cast hsum x
    have ht (k : s) : (ρ k x : ℂ) * g (t k) b x = (ρ k x : ℂ) * g a b x +
        transport L m (j a) (j b) x * ((ρ k x : ℂ) * g (t k) a x) := by
      by_cases hk : x ∈ tsupport (ρ k)
      · rw [coc (t k) a b x (hsupp k hk) ha hb]; ring
      · simp [image_eq_zero_of_notMem_tsupport hk]
    simp only [v,ht,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum',one_mul]

  · intro C hC a x hx
    calc
      ‖v a x‖ ≤ ∑ k, ‖(ρ k x : ℂ) * g (t k) a x‖ := norm_sum_le _ _
      _ ≤ ∑ k, ρ k x * C := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : x ∈ tsupport (ρ k)
        · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon k x)]
          exact mul_le_mul_of_nonneg_left (hC (t k) a x (hsupp k hk) hx) (hnon k x)
        · simp [image_eq_zero_of_notMem_tsupport hk]
      _ = C := by rw [← Finset.sum_mul,hsum,one_mul]

end
end FujitaMeromorphicFrame

/- === DiskLeray.lean === -/
namespace FujitaDiskLeray
open Complex Filter Set Metric Jacobians.Dolbeault
open scoped Topology ContDiff

lemma smooth_dbar {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (DbarDisk.dbar f) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := h.fderiv_right (by simp)
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

lemma holomorphic_of_equal_dbar {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (he : ∀ z ∈ U, DbarDisk.dbar f z = DbarDisk.dbar g z) :
    AnalyticOnNhd ℂ (fun z => f z-g z) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hdf := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdg := (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hdf.sub hdg,?_⟩
  have hh := DbarOpenDisk.dbar_sub hdf hdg
  rw [he z hz,sub_self] at hh
  unfold DbarDisk.dbar at hh
  have h0 := (mul_eq_zero.mp hh).resolve_left (by norm_num)
  linear_combination (norm := ring_nf <;> simp) -I * h0

/-- Smooth local primitives on any open cover of a disk can be replaced by
one smooth primitive, modulo holomorphic functions on the individual sets. -/
theorem match_primitives {A : Type*} (c : ℂ) {R : ℝ} (hR : 0 < R)
    (U : A → Set ℂ) (hU : ∀ a, IsOpen (U a)) (cover : ∀ z ∈ ball c R, ∃ a, z ∈ U a)
    (f : A → ℂ → ℂ) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (ball c R ∩ U a))
    (hfg : ∀ a b, DifferentiableOn ℂ (fun z => f a z - f b z) (ball c R ∩ U a ∩ U b)) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (ball c R) ∧
      ∀ a, AnalyticOnNhd ℂ (fun z => w z - f a z) (ball c R ∩ U a) := by
  classical
  let G := fun z => if h : z ∈ ball c R then DbarDisk.dbar (f (cover z h).choose) z else 0
  have eq (a : A) (z : ℂ) (hz : z ∈ ball c R ∩ U a) : G z = DbarDisk.dbar (f a) z := by
    let b := (cover z hz.1).choose
    have hb : z ∈ U b := (cover z hz.1).choose_spec
    have hdiff := (hfg b a z ⟨⟨hz.1,hb⟩,hz.2⟩).differentiableAt
      (((isOpen_ball.inter (hU b)).inter (hU a)).mem_nhds ⟨⟨hz.1,hb⟩,hz.2⟩)
    have h := DbarDisk.dbar_eq_zero_of_differentiableAt hdiff
    rw [DbarOpenDisk.dbar_sub
      (((hf b).contDiffAt ((isOpen_ball.inter (hU b)).mem_nhds ⟨hz.1,hb⟩)).differentiableAt (by simp))
      (((hf a).contDiffAt ((isOpen_ball.inter (hU a)).mem_nhds hz)).differentiableAt (by simp))] at h
    simpa only [G,dif_pos hz.1,b] using sub_eq_zero.mp h
  have hG : ContDiffOn ℝ ∞ G (ball c R) := by
    intro z hz
    obtain ⟨a,ha⟩ := cover z hz
    have hn := (isOpen_ball.inter (hU a)).mem_nhds (show z ∈ _ from ⟨hz,ha⟩)
    apply ContDiffAt.contDiffWithinAt
    apply (smooth_dbar ((hf a).contDiffAt hn)).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem hn (fun z hz => eq a z hz)
  obtain ⟨w,hw,he⟩ := DbarOpenDisk.dbar_solvable_open_disk c hR hG
  refine ⟨w,hw,fun a => holomorphic_of_equal_dbar (isOpen_ball.inter (hU a))
    (hw.mono inter_subset_left) (hf a) (fun z hz => (he z hz.1).trans (eq a z hz))⟩

end FujitaDiskLeray

/- === CousinDiskLift.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

abbrev scalarCoord : Coordinates 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

/-- Scalar representation of an original coordinate chart. -/
def scalarChart (L : HolomorphicLineBundle 1 M) (i : M) : OpenPartialHomeomorph M ℂ :=
  (L.chart i).transHomeomorph scalarCoord.toHomeomorph

lemma scalar_analytic (L : HolomorphicLineBundle 1 M) (i x : M) (f : M → ℂ)
    (h : AnalyticAt ℂ (f ∘ (L.chart i).symm) (L.chart i x)) :
    AnalyticAt ℂ (f ∘ (scalarChart L i).symm) (scalarChart L i x) := by
  exact h.comp_of_eq (scalarCoord.symm.analyticAt _) (scalarCoord.symm_apply_apply _)

lemma of_scalar_analytic (L : HolomorphicLineBundle 1 M) (i x : M) (f : M → ℂ)
    (h : AnalyticAt ℂ (f ∘ (scalarChart L i).symm) (scalarChart L i x)) :
    AnalyticAt ℂ (f ∘ (L.chart i).symm) (L.chart i x) := by
  change AnalyticAt ℂ _ (scalarCoord (L.chart i x)) at h
  have hh := h.comp (scalarCoord.analyticAt (L.chart i x))
  apply hh.congr
  exact Eventually.of_forall (fun z => congrArg (fun w => f ((L.chart i).symm w)) (scalarCoord.symm_apply_apply z))

lemma chart_smooth (L : HolomorphicLineBundle 1 M) (i j x : M) (f : M → ℂ)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source)
    (hf : ContDiffAt ℝ ∞ (f ∘ (L.chart i).symm) (L.chart i x)) :
    ContDiffAt ℝ ∞ (f ∘ (L.chart j).symm) (L.chart j x) := by
  have ht := (analytic_chart_change L i j x hi hj).contDiffAt (n := (∞ : ℕ∞ω))
  have hz : (L.chart i ∘ (L.chart j).symm) (L.chart j x) = L.chart i x := by simp [(L.chart j).left_inv hj]
  apply ((hz.symm ▸ hf).comp _ (ht.restrict_scalars ℝ)).congr_of_eventuallyEq
  have hn := ((L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source).mem_nhds
    (show L.chart j x ∈ _ from ⟨(L.chart j).map_source hj,by simpa [(L.chart j).left_inv hj] using hi⟩)
  filter_upwards [hn] with z h
  simp only [Function.comp_apply,(L.chart i).left_inv h.2]

lemma analytic_transport (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    AnalyticAt ℂ (transport L m i j ∘ (L.chart j).symm) (L.chart j x) :=
  ((L.transition_holomorphic j i) _ ⟨(L.chart j).map_source hj,
      by simpa [(L.chart j).left_inv hj] using hi⟩).pow m

/-- Extend small-cover smooth primitives across a whole larger disk,
modulo a holomorphic correction on every old overlap. This matches the
inhomogeneous Cauchy–Riemann derivatives in the receiving frame. -/
theorem lift_to_disk (L : HolomorphicLineBundle 1 M) (m : ℕ) {A : Type}
    (j : A → M) (V : A → Set M) (hV : ∀ a, IsOpen (V a))
    (fits : ∀ a, V a ⊆ (L.chart (j a)).source) (cov : ∀ x, ∃ a, x ∈ V a)
    (g : A → A → M → ℂ)
    (han : ∀ a b x, x ∈ V a → x ∈ V b →
      AnalyticAt ℂ (g a b ∘ (L.chart (j b)).symm) (L.chart (j b) x))
    (v : A → M → ℂ)
    (hv : ∀ a x, x ∈ V a → ContDiffAt ℝ ∞ (v a ∘ (L.chart (j a)).symm) (L.chart (j a) x))
    (he : ∀ a b x, x ∈ V a → x ∈ V b →
      v b x = g a b x + transport L m (j a) (j b) x * v a x)
    (i : M) (c : ℂ) {R : ℝ} (hR : 0 < R) (disk : ball c R ⊆ (scalarChart L i).target) :
    ∃ w : M → ℂ, (∀ x, x ∈ (L.chart i).source → scalarChart L i x ∈ ball c R →
      ContDiffAt ℝ ∞ (w ∘ (L.chart i).symm) (L.chart i x)) ∧ ∀ a x, x ∈ V a →
      x ∈ (L.chart i).source → scalarChart L i x ∈ ball c R →
      AnalyticAt ℂ ((fun y => w y - transport L m (j a) i y * v a y) ∘ (L.chart i).symm) (L.chart i x) := by
  let e := scalarChart L i
  let U := fun a => e.target ∩ e.symm ⁻¹' V a
  let f := fun (a : A) (z : ℂ) => transport L m (j a) i (e.symm z) * v a (e.symm z)
  have hopen (a : A) : IsOpen (U a) := e.isOpen_inter_preimage_symm (hV a)
  have cover (z : ℂ) (hz : z ∈ ball c R) : ∃ a, z ∈ U a := by
    obtain ⟨a,ha⟩ := cov (e.symm z)
    exact ⟨a,disk hz,ha⟩
  have smooth (a : A) : ContDiffOn ℝ ∞ (f a) (ball c R ∩ U a) := by
    intro z hz
    let x := e.symm z
    have hi : x ∈ (L.chart i).source := e.map_target hz.2.1
    have ha := fits a hz.2.2
    have h₁ := (analytic_transport L m (j a) i x ha hi).contDiffAt (n := (∞ : ℕ∞ω))
    have h₂ := chart_smooth L (j a) i x (v a) ha hi (hv a x hz.2.2)
    have hcoord : scalarCoord.symm z = L.chart i x := by
      exact ((L.chart i).right_inv (show scalarCoord.symm z ∈ _ from hz.2.1)).symm
    exact (((hcoord.symm ▸ ((h₁.restrict_scalars ℝ).mul h₂)).comp z
      ((scalarCoord.symm.analyticAt z).contDiffAt.restrict_scalars ℝ))).contDiffWithinAt
  have diff (a b : A) : DifferentiableOn ℂ (fun z => f a z - f b z) (ball c R ∩ U a ∩ U b) := by
    intro z hz
    let x := e.symm z
    have hi : x ∈ (L.chart i).source := e.map_target hz.2.1
    have ha := fits a hz.1.2.2
    have hb := fits b hz.2.2
    have hpre := (analytic_transport L m (j b) i x hb hi).mul
      (analytic_in_chart L (j b) i x (g a b) hb hi (han a b x hz.1.2.2 hz.2.2))
    have hA := scalar_analytic L i x (fun y => -(transport L m (j b) i y * g a b y)) hpre.neg
    have hez : scalarChart L i x = z := e.right_inv hz.2.1
    rw [hez] at hA
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.congr_of_eventuallyEq hA.differentiableAt
    filter_upwards [((hopen a).inter (hopen b)).mem_nhds (show z ∈ _ from ⟨hz.1.2,hz.2⟩)] with q hq
    have h₁ := he a b (e.symm q) hq.1.2 hq.2.2
    have h₂ := transport_comp L m (j a) (j b) i (e.symm q) (fits a hq.1.2) (fits b hq.2.2) (e.map_target hq.2.1)
    change _ - _ = -(_ * _)
    dsimp only [f,Function.comp_apply]
    rw [h₁,←h₂]
    ring
  obtain ⟨W,hW,hWa⟩ := FujitaDiskLeray.match_primitives c hR U hopen cover f smooth diff
  refine ⟨W ∘ e,?_,?_⟩
  · intro x hi hx
    have hW' : ContDiffAt ℝ ∞ W (scalarCoord (L.chart i x)) := hW.contDiffAt (isOpen_ball.mem_nhds hx)
    have hs := hW'.comp (L.chart i x)
      ((scalarCoord.analyticAt (L.chart i x)).contDiffAt.restrict_scalars ℝ)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(L.chart i).open_target.mem_nhds ((L.chart i).map_source hi)] with z hz
    exact congrArg (fun q => W (scalarCoord q)) ((L.chart i).right_inv hz)
  · intro a x ha hi hx
    have heq : e.symm (e x) = x := e.left_inv hi
    have hz : e x ∈ U a := ⟨e.map_source hi,by simpa [heq] using ha⟩
    apply of_scalar_analytic
    apply (hWa a (e x) ⟨hx,hz⟩).congr
    filter_upwards [e.open_target.mem_nhds (e.map_source hi)] with z hzt
    dsimp only [Function.comp_apply,f]
    change W z - _ = W (e (e.symm z)) - _
    rw [e.right_inv hzt]

end
end FujitaMeromorphicFrame

/- === TwistedLeray.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] [CompactSpace M]

/-- Every twisted holomorphic one-cocycle on a shrinking differs from
the restriction of a cocycle on the larger coordinate disks by a
holomorphic coboundary on the shrinking. -/
theorem disk_leray (L : HolomorphicLineBundle 1 M) (m : ℕ) {A : Type}
    (j : A → M) (V : A → Set M) (hV : ∀ a, IsOpen (V a))
    (fits : ∀ a, V a ⊆ (L.chart (j a)).source) (cov : ∀ x, ∃ a, x ∈ V a)
    (c : A → ℂ) (R : A → ℝ) (hR : ∀ a, 0 < R a)
    (disk : ∀ a, ball (c a) (R a) ⊆ (scalarChart L (j a)).target)
    (inside : ∀ a x, x ∈ V a → scalarChart L (j a) x ∈ ball (c a) (R a))
    (g : A → A → M → ℂ)
    (han : ∀ a b x, x ∈ V a → x ∈ V b →
      AnalyticAt ℂ (g a b ∘ (L.chart (j b)).symm) (L.chart (j b) x))
    (coc : ∀ a b c x, x ∈ V a → x ∈ V b → x ∈ V c →
      g a c x = g b c x + transport L m (j b) (j c) x * g a b x) :
    let W := fun a => (L.chart (j a)).source ∩ (scalarChart L (j a)) ⁻¹' ball (c a) (R a)
    ∃ (G : A → A → M → ℂ) (η : A → M → ℂ),
      (∀ a b x, x ∈ W a → x ∈ W b →
        AnalyticAt ℂ (G a b ∘ (L.chart (j b)).symm) (L.chart (j b) x)) ∧
      (∀ a b c x, x ∈ W a → x ∈ W b → x ∈ W c →
        G a c x = G b c x + transport L m (j b) (j c) x * G a b x) ∧
      (∀ a x, x ∈ V a → AnalyticAt ℂ (η a ∘ (L.chart (j a)).symm) (L.chart (j a) x)) ∧
      (∀ a b x, x ∈ V a → x ∈ V b →
        g a b x = G a b x + η b x - transport L m (j a) (j b) x * η a x) ∧
      ∀ C : ℝ, (∀ a b x, x ∈ V a → x ∈ V b → ‖g a b x‖ ≤ C) →
        ∀ a, closure (V a) ⊆ W a → ∃ B : ℝ, ∀ x ∈ V a, ‖η a x‖ ≤ B := by
  intro W
  obtain ⟨v,hv,he,hbound⟩ := smooth_cocycle_primitives L m j V hV fits cov g han coc
  choose w hw hwa using fun a => lift_to_disk L m j V hV fits cov g han v hv he
    (j a) (c a) (hR a) (disk a)
  let G := fun a b x => w b x - transport L m (j a) (j b) x * w a x
  let η := fun a x => v a x - w a x
  refine ⟨G,η,?_,?_,?_,?_,?_⟩
  · intro a b x ha hb
    obtain ⟨d,hd⟩ := cov x
    have H₁ := hwa b d x hd hb.1 hb.2
    have H₂ := hwa a d x hd ha.1 ha.2
    have H₃ := analytic_in_chart L (j a) (j b) x _ ha.1 hb.1 H₂
    have H₄ := analytic_transport L m (j a) (j b) x ha.1 hb.1
    apply (H₁.sub (H₄.mul H₃)).congr
    have hn := ((L.chart (j b)).isOpen_inter_preimage_symm
      (((L.chart (j a)).open_source.inter (L.chart (j b)).open_source).inter (hV d))).mem_nhds
      (show L.chart (j b) x ∈ _ from ⟨(L.chart (j b)).map_source hb.1,
        by simpa [(L.chart (j b)).left_inv hb.1] using And.intro (And.intro ha.1 hb.1) hd⟩)
    filter_upwards [hn] with z hz
    let y := (L.chart (j b)).symm z
    have h := transport_comp L m (j d) (j a) (j b) y (fits d hz.2.2) hz.2.1.1 hz.2.1.2
    change w b y - transport L m (j d) (j b) y * v d y - transport L m (j a) (j b) y *
      (w a y - transport L m (j d) (j a) y * v d y) = w b y - transport L m (j a) (j b) y * w a y
    rw [←h]
    ring
  · intro a b c x ha hb hc
    have h := transport_comp L m (j a) (j b) (j c) x ha.1 hb.1 hc.1
    simp only [G,←h]
    ring
  · intro a x hx
    have hi := fits a hx
    have h := (hwa a a x hx hi (inside a x hx)).neg
    apply h.congr
    have hn := ((L.chart (j a)).open_target.mem_nhds ((L.chart (j a)).map_source hi))
    filter_upwards [hn] with z hz
    let y := (L.chart (j a)).symm z
    have htr : transport L m (j a) (j a) y = 1 := by simp [transport,y,trans_self L _ _ ((L.chart (j a)).map_target hz)]
    change -(w a y - transport L m (j a) (j a) y * v a y) = v a y - w a y
    rw [htr]
    ring
  · intro a b x ha hb
    simp only [G,η,he a b x ha hb]
    ring

  · intro C hC a hsub
    have hc : ContinuousOn (w a) (closure (V a)) := by
      intro x hx
      have hh := hsub hx
      have h := (hw a x hh.1 hh.2).continuousAt
      have hh' := h.comp_continuousWithinAt ((L.chart (j a)).continuousOn.mono
        (fun y hy => (hsub hy).1) x hx)
      apply hh'.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp [Function.comp_apply,(L.chart (j a)).left_inv (hsub hy).1]
      · simp [Function.comp_apply,(L.chart (j a)).left_inv hh.1]
    obtain ⟨B,hB⟩ := (show IsCompact (closure (V a)) from isClosed_closure.isCompact).exists_bound_of_continuousOn hc
    exact ⟨C+B,fun x hx => (norm_sub_le _ _).trans (add_le_add (hbound C hC a x hx) (hB x (subset_closure hx)))⟩

end
end FujitaMeromorphicFrame

/- === BoundedCocycles.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Filter Metric Jacobians.Dolbeault
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

variable {M A : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] [Fintype A]

def chartOverlap (L : HolomorphicLineBundle 1 M) (j : A → M) (V : A → Set M) (i : A × A) : Set ℂ :=
  scalarChart L (j i.2) '' (V i.1 ∩ V i.2)

abbrev OverlapCochain (L : HolomorphicLineBundle 1 M) (j : A → M) (V : A → Set M) :=
  (i : A × A) → BddHol (chartOverlap L j V i)

def readCochain {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M}
    (f : OverlapCochain L j V) (a b : A) (x : M) : ℂ :=
  (f (a,b)).toFun (scalarChart L (j b) x)

theorem read_continuous {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M}
    (a b : A) (x : M) (ha : x ∈ V a) (hb : x ∈ V b) :
    Continuous (fun f : OverlapCochain L j V => readCochain f a b x) := by
  let z : chartOverlap L j V (a,b) := ⟨_,x,⟨ha,hb⟩,rfl⟩
  let ev : BddHol (chartOverlap L j V (a,b)) →ₗ[ℂ] ℂ := {
    toFun := fun f => f.toFun z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let T := ev.mkContinuous 1 (fun f => by rw [one_mul]; exact f.norm_toFun_le z.2)
  exact T.continuous.comp (continuous_apply (a,b))

/-- This is the actual closed space of twisted cocycles on pairwise chart
overlaps, with the triple equations imposed pointwise. -/
def boundedCocycles (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) (V : A → Set M) :
    Submodule ℂ (OverlapCochain L j V) where
  carrier := {f | ∀ a b c x, x ∈ V a → x ∈ V b → x ∈ V c →
    readCochain f a c x = readCochain f b c x + transport L m (j b) (j c) x * readCochain f a b x}
  zero_mem' := by
    intro a b c x _ _ _
    change (0:ℂ) = 0 + _ * 0
    ring
  add_mem' := by
    intro f g hf hg a b c x ha hb hc
    change readCochain f a c x + readCochain g a c x = _ + _ * _
    rw [hf a b c x ha hb hc,hg a b c x ha hb hc]
    simp only [readCochain,Pi.add_apply,BddHol.toFun_add]
    ring
  smul_mem' := by
    intro t f hf a b c x ha hb hc
    change t * readCochain f a c x = _ + _ * _
    rw [hf a b c x ha hb hc]
    simp only [readCochain,Pi.smul_apply,BddHol.toFun_smul,smul_eq_mul]
    ring

theorem boundedCocycles_closed (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) (V : A → Set M) :
    IsClosed (boundedCocycles L m j V : Set (OverlapCochain L j V)) := by
  change IsClosed {f | ∀ a b c x, ∀ _ : x ∈ V a, ∀ _ : x ∈ V b, ∀ _ : x ∈ V c, _}
  simp only [setOf_forall]
  iterate 7 apply isClosed_iInter <;> intro
  rename_i a b c x ha hb hc
  exact isClosed_eq (read_continuous a c x ha hc)
    ((read_continuous b c x hb hc).add (continuous_const.mul (read_continuous a b x ha hb)))

theorem chartOverlap_open (L : HolomorphicLineBundle 1 M) (j : A → M) (V : A → Set M)
    (openV : ∀ a, IsOpen (V a)) (fits : ∀ a, V a ⊆ (L.chart (j a)).source) (i : A × A) :
    IsOpen (chartOverlap L j V i) :=
  (scalarChart L (j i.2)).isOpen_image_of_subset_source ((openV _).inter (openV _))
    (fun x hx => fits i.2 hx.2)

def restrictCochain (L : HolomorphicLineBundle 1 M) (j : A → M) {V W : A → Set M}
    (h : ∀ a, V a ⊆ W a) : OverlapCochain L j W →L[ℂ] OverlapCochain L j V :=
  ContinuousLinearMap.pi (fun i => (BddHol.restrictOpenCLM
    (image_mono (inter_subset_inter (h i.1) (h i.2)) :
      chartOverlap L j V i ⊆ chartOverlap L j W i)).comp (ContinuousLinearMap.proj i))

lemma restrict_reads (L : HolomorphicLineBundle 1 M) (j : A → M) {V W : A → Set M}
    (h : ∀ a, V a ⊆ W a) (f : OverlapCochain L j W) (a b : A) (x : M)
    (ha : x ∈ V a) (hb : x ∈ V b) :
    readCochain (restrictCochain L j h f) a b x = readCochain f a b x :=
  BddHol.restrictOpenCLM_toFun_of_mem (image_mono (inter_subset_inter (h a) (h b))) (f (a,b)) ⟨x,⟨ha,hb⟩,rfl⟩

def restrictCocycle (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) {V W : A → Set M}
    (h : ∀ a, V a ⊆ W a) : boundedCocycles L m j W →L[ℂ] boundedCocycles L m j V :=
  ((restrictCochain L j h).comp (boundedCocycles L m j W).subtypeL).codRestrict _ (by
    intro f a b c x ha hb hc
    change readCochain (restrictCochain L j h f.val) a c x = readCochain (restrictCochain L j h f.val) b c x +
      transport L m (j b) (j c) x * readCochain (restrictCochain L j h f.val) a b x
    rw [restrict_reads L j h _ a c x ha hc,restrict_reads L j h _ b c x hb hc,restrict_reads L j h _ a b x ha hb]
    exact f.property a b c x (h a ha) (h b hb) (h c hc))

/-- Montel compactness on the actual closed space of twisted analytic cocycles. -/
theorem compact_restrictCocycle (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) {V W : A → Set M}
    (h : ∀ a, V a ⊆ W a) (openV : ∀ a, IsOpen (V a)) (openW : ∀ a, IsOpen (W a))
    (fits : ∀ a, W a ⊆ (L.chart (j a)).source)
    (compact : ∀ i, IsCompact (closure (chartOverlap L j V i)))
    (inner : ∀ i, closure (chartOverlap L j V i) ⊆ chartOverlap L j W i) :
    IsCompactOperator (restrictCocycle L m j h) := by
  classical
  have hK (i : A × A) : IsCompactOperator
      (BddHol.restrictOpenCLM (image_mono (inter_subset_inter (h i.1) (h i.2)) :
        chartOverlap L j V i ⊆ chartOverlap L j W i)) :=
    BddHol.isCompactOperator_restrictOpenCLM_of_compact (chartOverlap_open L j W openW fits i)
      (chartOverlap_open L j V openV (fun a => (h a).trans (fits a)) i) (compact i) (inner i)
  have hc : IsCompactOperator (restrictCochain L j h) :=
    CechFiniteness.isCompactOperator_pi _ hK
  apply CechFiniteness.isCompactOperator_of_subtypeL_comp (boundedCocycles_closed L m j V)
  exact hc.comp_clm (boundedCocycles L m j W).subtypeL

end
end FujitaMeromorphicFrame

/- === CochainGraph.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Jacobians.Dolbeault
open scoped Manifold ContDiff Topology
noncomputable section

variable {M A : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] [Fintype A]

def chartFunction (L : HolomorphicLineBundle 1 M) (i : M) (K : Set M)
    (fits : K ⊆ (L.chart i).source) (f : M → ℂ)
    (h : ∀ x ∈ K, AnalyticAt ℂ (f ∘ (L.chart i).symm) (L.chart i x))
    (hb : ∃ B, ∀ x ∈ K, ‖f x‖ ≤ B) :
    BddHol (scalarChart L i '' K) :=
  BddHol.ofAnalyticOn (f ∘ (scalarChart L i).symm) (by
    rintro z ⟨x,hx,rfl⟩
    exact (scalar_analytic L i x f (h x hx)).analyticWithinAt) (by
    obtain ⟨B,hB⟩ := hb
    refine ⟨B,?_⟩
    rintro z ⟨x,hx,rfl⟩
    simpa only [Function.comp_apply,(scalarChart L i).left_inv (fits hx)] using hB x hx)

lemma chartFunction_read (L : HolomorphicLineBundle 1 M) (i : M) (K : Set M)
    (fits : K ⊆ (L.chart i).source) (f : M → ℂ) (h hb) (x : M) (hx : x ∈ K) :
    (chartFunction L i K fits f h hb).toFun (scalarChart L i x) = f x := by
  change (scalarChart L i '' K).indicator (f ∘ (scalarChart L i).symm) (scalarChart L i x) = f x
  rw [Set.indicator_of_mem (mem_image_of_mem _ hx)]
  exact congrArg f ((scalarChart L i).left_inv (fits hx))

abbrev SectionCochain (L : HolomorphicLineBundle 1 M) (j : A → M) (V : A → Set M) :=
  (a : A) → BddHol (scalarChart L (j a) '' V a)

def readSection {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M}
    (v : SectionCochain L j V) (a : A) (x : M) : ℂ :=
  (v a).toFun (scalarChart L (j a) x)

lemma continuous_readSection {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M}
    (a : A) (x : M) (ha : x ∈ V a) : Continuous (fun v : SectionCochain L j V => readSection v a x) := by
  let z : scalarChart L (j a) '' V a := ⟨_,x,ha,rfl⟩
  let ev : BddHol (scalarChart L (j a) '' V a) →ₗ[ℂ] ℂ := {
    toFun := fun f => f.toFun z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let T := ev.mkContinuous 1 (fun f => by rw [one_mul]; exact f.norm_toFun_le z.2)
  exact T.continuous.comp (continuous_apply a)

/-- The graph norm on zero-cochains controls the cochain and its
coboundary simultaneously. The differential is the second projection. -/
def differenceGraph (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) (V : A → Set M) :
    Submodule ℂ (SectionCochain L j V × boundedCocycles L m j V) where
  carrier := {u | ∀ a b x, x ∈ V a → x ∈ V b →
    readCochain u.2.val a b x = readSection u.1 b x - transport L m (j a) (j b) x * readSection u.1 a x}
  zero_mem' := by intro a b x _ _; change (0:ℂ) = 0 - _ * 0; ring
  add_mem' := by
    intro u v hu hv a b x ha hb
    change readCochain u.2.val a b x + readCochain v.2.val a b x =
      (readSection u.1 b x + readSection v.1 b x) - _ * (readSection u.1 a x + readSection v.1 a x)
    rw [hu a b x ha hb,hv a b x ha hb]
    ring
  smul_mem' := by
    intro t u hu a b x ha hb
    change t * readCochain u.2.val a b x = t * readSection u.1 b x - _ * (t * readSection u.1 a x)
    rw [hu a b x ha hb]
    ring

theorem differenceGraph_closed (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) (V : A → Set M) :
    IsClosed (differenceGraph L m j V : Set (SectionCochain L j V × boundedCocycles L m j V)) := by
  change IsClosed {u | ∀ a b x, ∀ _ : x ∈ V a, ∀ _ : x ∈ V b, _}
  simp only [Set.setOf_forall]
  iterate 5 apply isClosed_iInter <;> intro
  rename_i a b x ha hb
  exact isClosed_eq ((read_continuous a b x ha hb).comp (continuous_subtype_val.comp continuous_snd))
    (((continuous_readSection b x hb).comp continuous_fst).sub
      (continuous_const.mul ((continuous_readSection a x ha).comp continuous_fst)))

def differenceMap (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M) (V : A → Set M) :
    differenceGraph L m j V →L[ℂ] boundedCocycles L m j V :=
  (ContinuousLinearMap.snd ℂ _ _).comp (differenceGraph L m j V).subtypeL

theorem cochain_ext {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M} {f g : OverlapCochain L j V}
    (h : ∀ a b x, x ∈ V a → x ∈ V b → readCochain f a b x = readCochain g a b x) : f = g := by
  funext i
  apply BddHol.toFun_injective
  funext z
  by_cases hz : z ∈ chartOverlap L j V i
  · obtain ⟨x,hx,rfl⟩ := hz
    exact h i.1 i.2 x hx.1 hx.2
  · rw [(f i).zero_off z hz,(g i).zero_off z hz]

lemma read_analytic {L : HolomorphicLineBundle 1 M} {j : A → M} {V : A → Set M}
    (hV : ∀ a, IsOpen (V a)) (fits : ∀ a, V a ⊆ (L.chart (j a)).source)
    (f : OverlapCochain L j V) (a b : A) (x : M) (ha : x ∈ V a) (hb : x ∈ V b) :
    AnalyticAt ℂ (readCochain f a b ∘ (L.chart (j b)).symm) (L.chart (j b) x) := by
  apply of_scalar_analytic
  let e := scalarChart L (j b)
  have hz : e x ∈ chartOverlap L j V (a,b) := ⟨x,⟨ha,hb⟩,rfl⟩
  have hn := (chartOverlap_open L j V hV fits (a,b)).mem_nhds hz
  have h := (f (a,b)).analyticOn.differentiableOn.analyticOnNhd (chartOverlap_open L j V hV fits (a,b)) (e x) hz
  apply h.congr
  filter_upwards [e.open_target.mem_nhds (e.map_source (fits b hb))] with z hzt
  exact congrArg (f (a,b)).toFun (e.right_inv hzt).symm

end
end FujitaMeromorphicFrame

/- === CocycleLifting.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Jacobians.Dolbeault Metric
open scoped Manifold ContDiff Topology
noncomputable section

variable {M A : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] [CompactSpace M] [Fintype A]

lemma analytic_bounded_on_inner (L : HolomorphicLineBundle 1 M) (i : M) (K W : Set M)
    (hsub : closure K ⊆ W) (fits : W ⊆ (L.chart i).source) (f : M → ℂ)
    (h : ∀ x ∈ W, AnalyticAt ℂ (f ∘ (L.chart i).symm) (L.chart i x)) :
    ∃ B, ∀ x ∈ K, ‖f x‖ ≤ B := by
  have hc : ContinuousOn f (closure K) := by
    intro x hx
    have hh := (h x (hsub hx)).continuousAt.comp_continuousWithinAt
      ((L.chart i).continuousOn.mono (hsub.trans fits) x hx)
    apply hh.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [Function.comp_apply,(L.chart i).left_inv (fits (hsub hy))]
    · simp [Function.comp_apply,(L.chart i).left_inv (fits (hsub hx))]
  obtain ⟨B,hB⟩ := (show IsCompact (closure K) from isClosed_closure.isCompact).exists_bound_of_continuousOn hc
  exact ⟨B,fun x hx => hB x (subset_closure hx)⟩

set_option maxHeartbeats 300000 in
theorem bounded_leray_surjective (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M)
    (V W : A → Set M) (hV : ∀ a, IsOpen (V a)) (hW : ∀ a, IsOpen (W a))
    (h : ∀ a, V a ⊆ W a) (cov : ∀ x, ∃ a, x ∈ V a)
    (c : A → ℂ) (R : A → ℝ) (hR : ∀ a, 0 < R a)
    (disk : ∀ a, ball (c a) (R a) ⊆ (scalarChart L (j a)).target)
    (outer : ∀ a, closure (W a) ⊆ (L.chart (j a)).source ∩ (scalarChart L (j a)) ⁻¹' ball (c a) (R a))
    (compact : ∀ i, IsCompact (closure (chartOverlap L j V i)))
    (inner : ∀ i, closure (chartOverlap L j V i) ⊆ chartOverlap L j W i) :
    Function.Surjective (fun t : differenceGraph L m j V × boundedCocycles L m j W =>
      differenceMap L m j V t.1 + restrictCocycle L m j (V := V) (W := W) h t.2) := by
  classical
  let D := fun a => (L.chart (j a)).source ∩ (scalarChart L (j a)) ⁻¹' ball (c a) (R a)
  have wf (a : A) : W a ⊆ (L.chart (j a)).source := fun _ hx => (outer a (subset_closure hx)).1
  have vf (a : A) : V a ⊆ (L.chart (j a)).source := (h a).trans (wf a)
  intro z
  let g := readCochain z.val
  have hnorm (a b : A) (x : M) (ha : x ∈ V a) (hb : x ∈ V b) : ‖g a b x‖ ≤ ‖z.val‖ := by
    exact ((z.val (a,b)).norm_toFun_le (show scalarChart L (j b) x ∈ chartOverlap L j V (a,b) from
      ⟨x,⟨ha,hb⟩,rfl⟩)).trans (norm_le_pi_norm z.val (a,b))
  obtain ⟨G,η,hGa,hGc,hη,he,hηb⟩ := disk_leray L m j V hV vf cov c R hR disk
    (fun a x hx => (outer a (subset_closure (h a hx))).2) g (read_analytic hV vf z.val) z.property
  have sub (a b : A) : closure (W a ∩ W b) ⊆ D a ∩ D b := fun _ hx =>
    ⟨outer a (closure_mono inter_subset_left hx),outer b (closure_mono inter_subset_right hx)⟩
  let F : OverlapCochain L j W := fun i =>
    chartFunction L (j i.2) (W i.1 ∩ W i.2) (fun _ hx => wf _ hx.2) (G i.1 i.2)
      (fun x hx => hGa _ _ x (outer _ (subset_closure hx.1)) (outer _ (subset_closure hx.2)))
      (analytic_bounded_on_inner L (j i.2) _ (D i.1 ∩ D i.2) (sub _ _) (fun _ hx => hx.2.1)
        _ (fun x hx => hGa _ _ x hx.1 hx.2))
  have hF (a b : A) (x : M) (ha : x ∈ W a) (hb : x ∈ W b) : readCochain F a b x = G a b x :=
    chartFunction_read _ _ _ _ _ _ _ _ ⟨ha,hb⟩
  let Z : boundedCocycles L m j W := ⟨F,by
    intro a b d x ha hb hd
    rw [hF a d x ha hd,hF b d x hb hd,hF a b x ha hb]
    exact hGc a b d x (outer _ (subset_closure ha)) (outer _ (subset_closure hb)) (outer _ (subset_closure hd))⟩
  let E : SectionCochain L j V := fun a => chartFunction L (j a) (V a) (vf a) (η a) (hη a)
    (hηb ‖z.val‖ hnorm a ((closure_mono (h a)).trans (outer a)))
  have hE (a : A) (x : M) (hx : x ∈ V a) : readSection E a x = η a x :=
    chartFunction_read _ _ _ _ _ _ _ _ hx
  let r := restrictCocycle L m j (V := V) (W := W) h Z
  let y := z - r
  have hread (a b : A) (x : M) (ha : x ∈ V a) (hb : x ∈ V b) :
      readCochain r.val a b x = G a b x :=
    (restrict_reads L j h F a b x ha hb).trans (hF a b x (h _ ha) (h _ hb))
  have hm : (E,y) ∈ differenceGraph L m j V := by
    intro a b x ha hb
    change g a b x - readCochain r.val a b x = readSection E b x - _ * readSection E a x
    rw [hread a b x ha hb,hE b x hb,hE a x ha,he a b x ha hb]
    ring
  exact ⟨(⟨(E,y),hm⟩,Z),sub_add_cancel z r⟩

end
end FujitaMeromorphicFrame

/- === TwistedFiniteness.lean === -/
namespace FujitaMeromorphicFrame
open OMA.S_wp_fujita_conjecture Set Jacobians.Dolbeault Metric
open scoped Manifold ContDiff Topology
noncomputable section



variable {M A : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] [CompactSpace M] [Fintype A]

theorem cocycle_complete (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M)
    (V : A → Set M) (hV : ∀ a, IsOpen (V a)) (vf : ∀ a, V a ⊆ (L.chart (j a)).source) :
    CompleteSpace (boundedCocycles L m j V) := by
  letI (i : A × A) : CompleteSpace (BddHol (chartOverlap L j V i)) :=
    BddHol.completeSpace (hU := chartOverlap_open L j V hV vf i)
  exact (boundedCocycles_closed L m j V).completeSpace_coe

theorem graph_complete (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M)
    (V : A → Set M) (hV : ∀ a, IsOpen (V a)) (vf : ∀ a, V a ⊆ (L.chart (j a)).source) :
    CompleteSpace (differenceGraph L m j V) := by
  letI : CompleteSpace (boundedCocycles L m j V) := cocycle_complete L m j V hV vf
  letI (a : A) : CompleteSpace (BddHol (scalarChart L (j a) '' V a)) :=
    BddHol.completeSpace (hU := (scalarChart L (j a)).isOpen_image_of_subset_source (hV a) (vf a))
  exact (differenceGraph_closed L m j V).completeSpace_coe

set_option maxHeartbeats 300000 in
theorem finite_bounded_cohomology (L : HolomorphicLineBundle 1 M) (m : ℕ) (j : A → M)
    (V W : A → Set M) (hV : ∀ a, IsOpen (V a)) (hW : ∀ a, IsOpen (W a))
    (h : ∀ a, V a ⊆ W a) (cov : ∀ x, ∃ a, x ∈ V a)
    (c : A → ℂ) (R : A → ℝ) (hR : ∀ a, 0 < R a)
    (disk : ∀ a, ball (c a) (R a) ⊆ (scalarChart L (j a)).target)
    (outer : ∀ a, closure (W a) ⊆ (L.chart (j a)).source ∩ (scalarChart L (j a)) ⁻¹' ball (c a) (R a))
    (compact : ∀ i, IsCompact (closure (chartOverlap L j V i)))
    (inner : ∀ i, closure (chartOverlap L j V i) ⊆ chartOverlap L j W i) :
    FiniteDimensional ℂ (boundedCocycles L m j V ⧸ (differenceMap L m j V).toLinearMap.range) := by
  classical
  have wf (a : A) : W a ⊆ (L.chart (j a)).source := fun _ hx => (outer a (subset_closure hx)).1
  have vf (a : A) : V a ⊆ (L.chart (j a)).source := (h a).trans (wf a)
  exact @CechFiniteness.finiteDimensional_h1_of_leray_compact
    (↥(differenceGraph L m j V)) (↥(boundedCocycles L m j W)) (↥(boundedCocycles L m j V))
    (inferInstanceAs (NormedAddCommGroup ↥(differenceGraph L m j V))) (inferInstanceAs (NormedSpace ℂ ↥(differenceGraph L m j V))) (graph_complete L m j V hV vf) (inferInstanceAs (NormedAddCommGroup ↥(boundedCocycles L m j W))) (inferInstanceAs (NormedSpace ℂ ↥(boundedCocycles L m j W))) (cocycle_complete L m j W hW wf)
    (inferInstanceAs (NormedAddCommGroup ↥(boundedCocycles L m j V))) (inferInstanceAs (NormedSpace ℂ ↥(boundedCocycles L m j V))) (cocycle_complete L m j V hV vf)
    (differenceMap L m j V) (restrictCocycle L m j (V := V) (W := W) h)
    (bounded_leray_surjective L m j V W hV hW h cov c R hR disk outer compact inner)
    (compact_restrictCocycle L m j (V := V) (W := W) h hV hW wf compact inner)

end
end FujitaMeromorphicFrame

/-! ### Planar Wirtinger Calculus, Compact-Support Stokes, Change of Variables, and Annulus Pairing -/

namespace DbarDisk
open Complex Filter Metric Topology

theorem dbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  unfold dbar
  rw [h.fderiv_eq]

theorem dbar_fun_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  unfold dbar
  rw [fderiv_fun_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem dbar_fun_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  unfold dbar
  rw [fderiv_fun_sub hf hg]
  simp only [ContinuousLinearMap.sub_apply]
  ring

theorem dbar_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, dbar (f i) z := by
  unfold dbar
  rw [fderiv_fun_sum hf]
  simp only [ContinuousLinearMap.sum_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

theorem dbar_fun_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = f z * dbar g z + g z * dbar f z := by
  have h : HasFDerivAt (fun w => f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold dbar
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dbar_fun_const_mul (a : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => a * f w) z = a * dbar f z := by
  rw [dbar_fun_mul (differentiableAt_const a) hf, dbar_const]
  ring

/-- A function that is complex-differentiable on a punctured open ball has `dbar f z = 0`
at EVERY point of the open ball, including the center (either `f` is real-differentiable at `c`,
hence continuous and holomorphic by Riemann removable singularity, or `fderiv ℝ f c = 0`). -/
theorem dbar_eq_zero_of_punctured_holo {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ ball c r, w ≠ c → DifferentiableAt ℂ f w) :
    ∀ z ∈ ball c r, dbar f z = 0 := by
  intro z hz
  by_cases hzc : z = c
  · subst hzc
    by_cases hdf : DifferentiableAt ℝ f z
    · have hpunc : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
          self_mem_nhdsWithin] with w hw hne
        exact hf w hw hne
      have han : AnalyticAt ℂ f z :=
        Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunc hdf.continuousAt
      exact dbar_eq_zero_of_differentiableAt han.differentiableAt
    · unfold dbar
      rw [fderiv_zero_of_not_differentiableAt hdf]
      simp
  · exact dbar_eq_zero_of_differentiableAt (hf z hz hzc)

end DbarDisk

namespace Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff

theorem integrable_fderiv_apply_of_compactSupport (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (v : ℂ) :
    Integrable (fun z : ℂ => fderiv ℝ φ z v) volume := by
  have hcont : Continuous fun z : ℂ => fderiv ℝ φ z v :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hsupp' : HasCompactSupport fun z : ℂ => fderiv ℝ φ z v :=
    (hsupp.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) (by simp)
  exact hcont.integrable_of_hasCompactSupport hsupp'

theorem integral_fderiv_apply_eq_zero (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (v : ℂ) :
    ∫ z : ℂ, fderiv ℝ φ z v = 0 := by
  have h1 : Integrable (fun x : ℂ => fderiv ℝ (fun _ : ℂ => (1 : ℂ)) x v * φ x) volume := by
    have heq : (fun x : ℂ => fderiv ℝ (fun _ : ℂ => (1 : ℂ)) x v * φ x) = fun _ => 0 := by
      ext x; simp
    rw [heq]; exact integrable_zero _ _ _
  have h2 : Integrable (fun x : ℂ => (1 : ℂ) * fderiv ℝ φ x v) volume := by
    simpa using integrable_fderiv_apply_of_compactSupport φ hφ hsupp v
  have h3 : Integrable (fun x : ℂ => (1 : ℂ) * φ x) volume := by
    simpa using hφ.continuous.integrable_of_hasCompactSupport hsupp
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℂ)) (g := φ) (v := v) h1 h2 h3
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hφ.differentiable one_ne_zero).differentiableAt)
  simpa using key

theorem integral_dbar_eq_zero (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ z : ℂ, DbarDisk.dbar φ z = 0 := by
  have h1 := integrable_fderiv_apply_of_compactSupport φ hφ hsupp 1
  have hI := integrable_fderiv_apply_of_compactSupport φ hφ hsupp Complex.I
  have e1 : ∫ z : ℂ, DbarDisk.dbar φ z
      = (2 : ℂ)⁻¹ * ∫ z : ℂ, (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) :=
    MeasureTheory.integral_const_mul _ _
  have e2 : ∫ z : ℂ, (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I)
      = (∫ z : ℂ, fderiv ℝ φ z 1) + ∫ z : ℂ, Complex.I * fderiv ℝ φ z Complex.I :=
    MeasureTheory.integral_add h1 (hI.const_mul Complex.I)
  have e3 : ∫ z : ℂ, Complex.I * fderiv ℝ φ z Complex.I
      = Complex.I * ∫ z : ℂ, fderiv ℝ φ z Complex.I :=
    MeasureTheory.integral_const_mul _ _
  rw [e1, e2, e3, integral_fderiv_apply_eq_zero φ hφ hsupp 1,
    integral_fderiv_apply_eq_zero φ hφ hsupp Complex.I]
  ring

theorem det_restrictScalars_smulRight (d : ℂ) :
    (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det
      = Complex.normSq d := by
  show LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem integral_image_holomorphic {U : Set ℂ} (hU : MeasurableSet U) {T : ℂ → ℂ}
    (hT : ∀ z ∈ U, DifferentiableAt ℂ T z) (hinj : Set.InjOn T U) (F : ℂ → ℂ) :
    ∫ w in T '' U, F w = ∫ z in U, Complex.normSq (deriv T z) • F (T z) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) hU
    (f' := fun z => ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).restrictScalars ℝ)
    (fun z hz => (((hT z hz).hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt)
    hinj F
  rw [h]
  refine setIntegral_congr_fun hU (fun z hz => ?_)
  rw [det_restrictScalars_smulRight, abs_of_nonneg (Complex.normSq_nonneg _)]

theorem dbar_comp_holomorphic {g T : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (T z)) (hT : DifferentiableAt ℂ T z) :
    DbarDisk.dbar (g ∘ T) z = DbarDisk.dbar g (T z) * (starRingEnd ℂ) (deriv T z) := by
  have hTr : DifferentiableAt ℝ T z := hT.restrictScalars ℝ
  have hcomp : fderiv ℝ (g ∘ T) z = (fderiv ℝ g (T z)).comp (fderiv ℝ T z) :=
    fderiv_comp z hg hTr
  have hfd : fderiv ℝ T z = ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).restrictScalars ℝ :=
    ((hT.hasDerivAt.hasFDerivAt).restrictScalars ℝ).fderiv
  set c := deriv T z with hc
  set M := fderiv ℝ g (T z) with hM
  have hc_decomp : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    exact (Complex.re_add_im c).symm
  have hIc_decomp : Complex.I * c = (-c.im) • (1 : ℂ) + c.re • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    apply Complex.ext <;> simp
  have hMc : M c = c.re • M 1 + c.im • M Complex.I := by
    conv_lhs => rw [hc_decomp]
    rw [map_add, map_smul, map_smul]
  have hMIc : M (Complex.I * c) = (-c.im) • M 1 + c.re • M Complex.I := by
    conv_lhs => rw [hIc_decomp]
    rw [map_add, map_smul, map_smul]
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  unfold DbarDisk.dbar
  rw [hcomp, hfd]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, one_mul]
  rw [show Complex.I * c = (Complex.I : ℂ) * c from rfl] at hMIc
  rw [← hM, hMc, hMIc, hconj]
  simp only [Complex.real_smul]
  push_cast
  linear_combination ((c.im : ℂ) * M Complex.I / 2) * Complex.I_sq

theorem hasFDerivAt_normSq_sub (c z : ℂ) :
    HasFDerivAt (fun w : ℂ => Complex.normSq (w - c))
      ((z - c).re • (Complex.reCLM : ℂ →L[ℝ] ℝ) + (z - c).re • (Complex.reCLM : ℂ →L[ℝ] ℝ)
        + ((z - c).im • (Complex.imCLM : ℂ →L[ℝ] ℝ)
          + (z - c).im • (Complex.imCLM : ℂ →L[ℝ] ℝ))) z := by
  have hre : HasFDerivAt (fun w : ℂ => (w - c).re) (Complex.reCLM : ℂ →L[ℝ] ℝ) z := by
    have h := (Complex.reCLM.hasFDerivAt (x := z - c)).comp z (hasFDerivAt_sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have him : HasFDerivAt (fun w : ℂ => (w - c).im) (Complex.imCLM : ℂ →L[ℝ] ℝ) z := by
    have h := (Complex.imCLM.hasFDerivAt (x := z - c)).comp z (hasFDerivAt_sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  refine HasFDerivAt.congr_of_eventuallyEq ((hre.mul hre).add (him.mul him)) ?_
  exact Filter.Eventually.of_forall fun w => by
    simp [Complex.normSq_apply]

theorem contDiff_normSq_sub (c : ℂ) :
    ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq (w - c)) := by
  have hre : ContDiff ℝ ∞ (fun w : ℂ => (w - c).re) :=
    Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have him : ContDiff ℝ ∞ (fun w : ℂ => (w - c).im) :=
    Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hfun : (fun w : ℂ => Complex.normSq (w - c)) =
      fun w : ℂ => (w - c).re * (w - c).re + (w - c).im * (w - c).im := by
    funext w; simp [Complex.normSq_apply]
  rw [hfun]
  exact (hre.mul hre).add (him.mul him)

theorem dbar_comp_normSq {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (c z : ℂ) :
    DbarDisk.dbar (fun w => (η (Complex.normSq (w - c)) : ℂ)) z
      = Complex.ofReal (deriv η (Complex.normSq (z - c))) * (z - c) := by
  have hη' : HasDerivAt η (deriv η (Complex.normSq (z - c))) (Complex.normSq (z - c)) :=
    ((hη.differentiable one_ne_zero) _).hasDerivAt
  have hcomp := hη'.comp_hasFDerivAt z (hasFDerivAt_normSq_sub c z)
  have hC : HasFDerivAt (fun w : ℂ => (η (Complex.normSq (w - c)) : ℂ))
      (Complex.ofRealCLM.comp (deriv η (Complex.normSq (z - c)) •
        ((z - c).re • (Complex.reCLM : ℂ →L[ℝ] ℝ) + (z - c).re • (Complex.reCLM : ℂ →L[ℝ] ℝ)
          + ((z - c).im • (Complex.imCLM : ℂ →L[ℝ] ℝ)
            + (z - c).im • (Complex.imCLM : ℂ →L[ℝ] ℝ))))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hcomp
  rw [DbarDisk.dbar, hC.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  linear_combination (Complex.ofReal (deriv η (Complex.normSq (z - c))))
    * (Complex.re_add_im (z - c))

theorem differentiableAt_comp_normSq {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (c z : ℂ) :
    DifferentiableAt ℝ (fun w => (η (Complex.normSq (w - c)) : ℂ)) z := by
  have hη' : HasDerivAt η (deriv η (Complex.normSq (z - c))) (Complex.normSq (z - c)) :=
    ((hη.differentiable one_ne_zero) _).hasDerivAt
  exact (Complex.ofRealCLM.hasFDerivAt.comp z
    (hη'.comp_hasFDerivAt z (hasFDerivAt_normSq_sub c z))).differentiableAt

/-- Explicit smooth radial cutoff profile: `1` on `(-∞, 1/4]`, `0` on `[1, ∞)`. -/
noncomputable def unitRadialProfile (s : ℝ) : ℝ :=
  Real.smoothTransition ((4 / 3 : ℝ) * (1 - s))

theorem contDiff_unitRadialProfile : ContDiff ℝ ∞ unitRadialProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem unitRadialProfile_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : unitRadialProfile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem unitRadialProfile_eq_zero {s : ℝ} (hs : 1 ≤ s) : unitRadialProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_unitRadialProfile_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 4) :
    deriv unitRadialProfile s = 0 := by
  by_cases hlt : s < 1 / 4
  · have hev : unitRadialProfile =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact unitRadialProfile_eq_one ht.le
    rw [hev.deriv_eq, deriv_const]
  · have heq : s = 1 / 4 := le_antisymm hs (not_lt.mp hlt)
    subst heq
    have hcont : Continuous (deriv unitRadialProfile) :=
      contDiff_unitRadialProfile.continuous_deriv (by simp)
    have htend : Tendsto (deriv unitRadialProfile) (𝓝[<] (1 / 4 : ℝ))
        (𝓝 (deriv unitRadialProfile (1 / 4))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv unitRadialProfile) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hev : unitRadialProfile =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        exact unitRadialProfile_eq_one hu.le
      rw [hev.deriv_eq, deriv_const]
    haveI : (𝓝[<] (1 / 4 : ℝ)).NeBot := nhdsLT_neBot (1 / 4 : ℝ)
    exact tendsto_nhds_unique htend htend0

theorem deriv_unitRadialProfile_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) :
    deriv unitRadialProfile s = 0 := by
  by_cases hgt : 1 < s
  · have hev : unitRadialProfile =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact unitRadialProfile_eq_zero ht.le
    rw [hev.deriv_eq, deriv_const]
  · have heq : s = 1 := le_antisymm (not_lt.mp hgt) hs
    subst heq
    have hcont : Continuous (deriv unitRadialProfile) :=
      contDiff_unitRadialProfile.continuous_deriv (by simp)
    have htend : Tendsto (deriv unitRadialProfile) (𝓝[>] (1 : ℝ))
        (𝓝 (deriv unitRadialProfile 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv unitRadialProfile) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hev : unitRadialProfile =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        exact unitRadialProfile_eq_zero hu.le
      rw [hev.deriv_eq, deriv_const]
    haveI : (𝓝[>] (1 : ℝ)).NeBot := nhdsGT_neBot (1 : ℝ)
    exact tendsto_nhds_unique htend htend0

end Jacobians.Dolbeault

namespace FujitaStep1
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-- Smooth radial cutoff on `ℂ` equal to `1` on `closedBall c (r / 2)` and `0` outside `ball c r`. -/
def scaledCutoff (c : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  Complex.ofReal (unitRadialProfile (Complex.normSq (w - c) / r ^ 2))

lemma contDiff_scaledCutoff (c : ℂ) {r : ℝ} (_hr : 0 < r) :
    ContDiff ℝ ∞ (scaledCutoff c r) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_unitRadialProfile.comp ((contDiff_normSq_sub c).div_const (r ^ 2)))

lemma scaledCutoff_eq_one {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ∈ closedBall c (r / 2)) :
    scaledCutoff c r w = 1 := by
  unfold scaledCutoff
  have hdist : ‖w - c‖ ≤ r / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
  have hns : Complex.normSq (w - c) ≤ (r / 2) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - c)]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : Complex.normSq (w - c) / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ hr2]
    linarith
  rw [unitRadialProfile_eq_one hdiv, Complex.ofReal_one]

lemma scaledCutoff_eq_zero {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : r ≤ dist w c) :
    scaledCutoff c r w = 0 := by
  unfold scaledCutoff
  have hdist : r ≤ ‖w - c‖ := by simpa [dist_eq_norm] using hw
  have hns : r ^ 2 ≤ Complex.normSq (w - c) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w - c)]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : 1 ≤ Complex.normSq (w - c) / r ^ 2 := by
    rw [le_div_iff₀ hr2]
    linarith
  rw [unitRadialProfile_eq_zero hdiv, Complex.ofReal_zero]

lemma dbar_scaledCutoff (c : ℂ) {r : ℝ} (_hr : 0 < r) (z : ℂ) :
    DbarDisk.dbar (scaledCutoff c r) z =
      Complex.ofReal (deriv unitRadialProfile (Complex.normSq (z - c) / r ^ 2) / r ^ 2) * (z - c) := by
  let η : ℝ → ℝ := fun s => unitRadialProfile (s / r ^ 2)
  have hη : ContDiff ℝ 1 η :=
    (contDiff_unitRadialProfile.comp (contDiff_id.div_const (r ^ 2))).of_le (by simp)
  have hd : ∀ s : ℝ, deriv η s = deriv unitRadialProfile (s / r ^ 2) / r ^ 2 := by
    intro s
    have h1 : HasDerivAt unitRadialProfile (deriv unitRadialProfile (s / r ^ 2)) (s / r ^ 2) :=
      ((contDiff_unitRadialProfile.differentiable (by simp)) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t / r ^ 2) (1 / r ^ 2) s := by
      simpa using (hasDerivAt_id s).div_const (r ^ 2)
    have hc : HasDerivAt η (deriv unitRadialProfile (s / r ^ 2) * (1 / r ^ 2)) s :=
      HasDerivAt.comp (h := fun t : ℝ => t / r ^ 2) s h1 h2
    rw [hc.deriv, mul_one_div]
  change DbarDisk.dbar (fun w => (η (Complex.normSq (w - c)) : ℂ)) z = _
  rw [dbar_comp_normSq hη c z, hd]

/-- Closed-form formula for `∂̄(scaledCutoff c r · G)` valid at EVERY `z : ℂ` (including `z = c`),
when `G` is holomorphic on `ball c (2 * ρ) \ {c}` and `0 < r ≤ ρ`. -/
lemma dbar_scaledCutoff_mul_eq {c : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) {G : ℂ → ℂ}
    (hG : ∀ w ∈ ball c (2 * ρ), w ≠ c → DifferentiableAt ℂ G w) (z : ℂ) :
    DbarDisk.dbar (fun w => scaledCutoff c r w * G w) z =
      Complex.ofReal (deriv unitRadialProfile (Complex.normSq (z - c) / r ^ 2) / r ^ 2) *
        (z - c) * G z := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  by_cases h1 : z ∈ ball c (r / 2)
  · have hev : (fun w => scaledCutoff c r w * G w) =ᶠ[𝓝 z] G := by
      filter_upwards [isOpen_ball.mem_nhds h1] with w hw
      rw [scaledCutoff_eq_one hr (ball_subset_closedBall hw), one_mul]
    rw [DbarDisk.dbar_congr hev]
    have hzero : DbarDisk.dbar G z = 0 :=
      DbarDisk.dbar_eq_zero_of_punctured_holo (half_pos hr)
        (fun w hw hne => hG w (ball_subset_ball (by linarith) hw) hne) z h1
    have hdist : ‖z - c‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp h1
    have hdiv : Complex.normSq (z - c) / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hr2, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z - c)]
    rw [hzero, deriv_unitRadialProfile_eq_zero_of_le hdiv]
    simp
  · by_cases h2 : r < dist z c
    · have hopen : IsOpen {w : ℂ | r < dist w c} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : (fun w => scaledCutoff c r w * G w) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds h2] with w hw
        rw [scaledCutoff_eq_zero hr (le_of_lt hw), zero_mul]
      rw [DbarDisk.dbar_congr hev, DbarDisk.dbar_const]
      have hdist : r < ‖z - c‖ := by simpa [dist_eq_norm] using h2
      have hdiv : 1 ≤ Complex.normSq (z - c) / r ^ 2 := by
        rw [le_div_iff₀ hr2, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z - c)]
      rw [deriv_unitRadialProfile_eq_zero_of_ge hdiv]
      simp
    · have hge : r / 2 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using h1)
      have hle : dist z c ≤ r := not_lt.mp h2
      have hzc : z ≠ c := by
        intro heq
        rw [heq, dist_self] at hge
        linarith
      have hzb : z ∈ ball c (2 * ρ) := Metric.mem_ball.mpr (by linarith)
      have hGz : DifferentiableAt ℂ G z := hG z hzb hzc
      have hcz : DifferentiableAt ℝ (scaledCutoff c r) z :=
        ((contDiff_scaledCutoff c hr).differentiable (by simp)) z
      rw [DbarDisk.dbar_fun_mul hcz (hGz.restrictScalars ℝ),
        DbarDisk.dbar_eq_zero_of_differentiableAt hGz, mul_zero, zero_add,
        dbar_scaledCutoff c hr z]
      ring

lemma contDiff_dbar_scaledCutoff_mul {c : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) {G : ℂ → ℂ}
    (hG : ∀ w ∈ ball c (2 * ρ), w ≠ c → DifferentiableAt ℂ G w) :
    ContDiff ℝ ∞ (DbarDisk.dbar (fun w => scaledCutoff c r w * G w)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h1 : z ∈ ball c (r / 2)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h1] with w hw
    rw [dbar_scaledCutoff_mul_eq hr hrρ hG w]
    have hdist : ‖w - c‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hdiv : Complex.normSq (w - c) / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hr2, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w - c)]
    rw [deriv_unitRadialProfile_eq_zero_of_le hdiv]
    simp
  · by_cases h2 : r < dist z c
    · have hopen : IsOpen {w : ℂ | r < dist w c} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h2] with w hw
      rw [dbar_scaledCutoff_mul_eq hr hrρ hG w]
      have hdist : r < ‖w - c‖ := by simpa [dist_eq_norm] using hw
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hdiv : 1 ≤ Complex.normSq (w - c) / r ^ 2 := by
        rw [le_div_iff₀ hr2, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (w - c)]
      rw [deriv_unitRadialProfile_eq_zero_of_ge hdiv]
      simp
    · have hge : r / 2 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using h1)
      have hle : dist z c ≤ r := not_lt.mp h2
      have hzc : z ≠ c := by
        intro heq; rw [heq, dist_self] at hge; linarith
      let U : Set ℂ := ball c (2 * ρ) ∩ {w | w ≠ c}
      have hU : IsOpen U := isOpen_ball.inter (isOpen_ne (x := c))
      have hzU : z ∈ U := ⟨Metric.mem_ball.mpr (by linarith), hzc⟩
      have hGdiff : DifferentiableOn ℂ G U :=
        fun w hw => (hG w hw.1 hw.2).differentiableWithinAt
      have hGsmooth : ContDiffAt ℝ ∞ G z :=
        (DbarOpenDisk.holo_contDiffOnR hU hGdiff).contDiffAt (hU.mem_nhds hzU)
      exact FujitaDiskLeray.smooth_dbar (((contDiff_scaledCutoff c hr).contDiffAt).mul hGsmooth)

lemma hasCompactSupport_dbar_scaledCutoff_mul {c : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    {G : ℂ → ℂ} (hG : ∀ w ∈ ball c (2 * ρ), w ≠ c → DifferentiableAt ℂ G w) :
    HasCompactSupport (DbarDisk.dbar (fun w => scaledCutoff c r w * G w)) := by
  refine HasCompactSupport.intro (isCompact_closedBall c r) fun z hz => ?_
  have hgt : r < dist z c := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
  rw [dbar_scaledCutoff_mul_eq hr hrρ hG z]
  have hdist : r < ‖z - c‖ := by simpa [dist_eq_norm] using hgt
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : 1 ≤ Complex.normSq (z - c) / r ^ 2 := by
    rw [le_div_iff₀ hr2, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z - c)]
  rw [deriv_unitRadialProfile_eq_zero_of_ge hdiv]
  simp

/-- Cutoff independence: shrinking the annulus cutoff radius from `r₂` to `r₁` (`0 < r₁ ≤ r₂ ≤ ρ`)
does not change `∫_ℂ ∂̄(scaledCutoff · G)`. -/
theorem integral_dbar_scaledCutoff_eq {c : ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ ρ) {G : ℂ → ℂ}
    (hG : ∀ w ∈ ball c (2 * ρ), w ≠ c → DifferentiableAt ℂ G w) :
    (∫ z : ℂ, DbarDisk.dbar (fun w => scaledCutoff c r₂ w * G w) z) =
      ∫ z : ℂ, DbarDisk.dbar (fun w => scaledCutoff c r₁ w * G w) z := by
  have hr₂pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  let Φ : ℂ → ℂ := fun w => (scaledCutoff c r₂ w - scaledCutoff c r₁ w) * G w
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h1 : z ∈ ball c (r₁ / 2)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h1] with w hw
      have hw1 : w ∈ closedBall c (r₁ / 2) := ball_subset_closedBall hw
      have hw2 : w ∈ closedBall c (r₂ / 2) :=
        closedBall_subset_closedBall (by linarith) hw1
      simp only [Φ, scaledCutoff_eq_one hr₂pos hw2, scaledCutoff_eq_one hr₁ hw1, sub_self, zero_mul]
    · have hge : r₁ / 2 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using h1)
      have hzc : z ≠ c := by intro heq; rw [heq, dist_self] at hge; linarith
      by_cases h2 : r₂ < dist z c
      · have hopen : IsOpen {w : ℂ | r₂ < dist w c} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds h2] with w hw
        have hw2 : r₂ ≤ dist w c := le_of_lt hw
        have hw1 : r₁ ≤ dist w c := h12.trans hw2
        simp only [Φ, scaledCutoff_eq_zero hr₂pos hw2, scaledCutoff_eq_zero hr₁ hw1, sub_self, zero_mul]
      · have hle : dist z c ≤ r₂ := not_lt.mp h2
        let U : Set ℂ := ball c (2 * ρ) ∩ {w | w ≠ c}
        have hU : IsOpen U := isOpen_ball.inter (isOpen_ne (x := c))
        have hzU : z ∈ U := ⟨Metric.mem_ball.mpr (by linarith), hzc⟩
        have hGdiff : DifferentiableOn ℂ G U :=
          fun w hw => (hG w hw.1 hw.2).differentiableWithinAt
        have hGsmooth : ContDiffAt ℝ ∞ G z :=
          (DbarOpenDisk.holo_contDiffOnR hU hGdiff).contDiffAt (hU.mem_nhds hzU)
        exact (((contDiff_scaledCutoff c hr₂pos).contDiffAt).sub
          ((contDiff_scaledCutoff c hr₁).contDiffAt)).mul hGsmooth
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.intro (isCompact_closedBall c r₂) fun z hz => ?_
    have hgt : r₂ < dist z c := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
    simp only [Φ, scaledCutoff_eq_zero hr₂pos hgt.le, scaledCutoff_eq_zero hr₁ (h12.trans hgt.le),
      sub_self, zero_mul]
  have hdbar_eq : ∀ z : ℂ, DbarDisk.dbar Φ z =
      DbarDisk.dbar (fun w => scaledCutoff c r₂ w * G w) z -
        DbarDisk.dbar (fun w => scaledCutoff c r₁ w * G w) z := by
    intro z
    by_cases h1 : z ∈ ball c (r₁ / 2)
    · have hev0 : Φ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds h1] with w hw
        have hw1 : w ∈ closedBall c (r₁ / 2) := ball_subset_closedBall hw
        have hw2 : w ∈ closedBall c (r₂ / 2) := closedBall_subset_closedBall (by linarith) hw1
        simp only [Φ, scaledCutoff_eq_one hr₂pos hw2, scaledCutoff_eq_one hr₁ hw1, sub_self, zero_mul]
      rw [DbarDisk.dbar_congr hev0, DbarDisk.dbar_const]
      have hdist : ‖z - c‖ < r₁ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp h1
      have hdiv1 : Complex.normSq (z - c) / r₁ ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hr₁), Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z - c)]
      have hdiv2 : Complex.normSq (z - c) / r₂ ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hr₂pos), Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z - c)]
      rw [dbar_scaledCutoff_mul_eq hr₂pos hr₂ hG z, dbar_scaledCutoff_mul_eq hr₁ (h12.trans hr₂) hG z,
        deriv_unitRadialProfile_eq_zero_of_le hdiv2, deriv_unitRadialProfile_eq_zero_of_le hdiv1]
      simp
    · by_cases h2 : r₂ < dist z c
      · have hopen : IsOpen {w : ℂ | r₂ < dist w c} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        have hev0 : Φ =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds h2] with w hw
          simp only [Φ, scaledCutoff_eq_zero hr₂pos hw.le,
            scaledCutoff_eq_zero hr₁ (h12.trans hw.le), sub_self, zero_mul]
        rw [DbarDisk.dbar_congr hev0, DbarDisk.dbar_const]
        have hdist : r₂ < ‖z - c‖ := by simpa [dist_eq_norm] using h2
        have hdiv2 : 1 ≤ Complex.normSq (z - c) / r₂ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hr₂pos), Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg (z - c)]
        have hdiv1 : 1 ≤ Complex.normSq (z - c) / r₁ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hr₁), Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg (z - c)]
        rw [dbar_scaledCutoff_mul_eq hr₂pos hr₂ hG z, dbar_scaledCutoff_mul_eq hr₁ (h12.trans hr₂) hG z,
          deriv_unitRadialProfile_eq_zero_of_ge hdiv2, deriv_unitRadialProfile_eq_zero_of_ge hdiv1]
        simp
      · have hge : r₁ / 2 ≤ dist z c := not_lt.mp (by simpa [Metric.mem_ball] using h1)
        have hle : dist z c ≤ r₂ := not_lt.mp h2
        have hzc : z ≠ c := by intro heq; rw [heq, dist_self] at hge; linarith
        have hzb : z ∈ ball c (2 * ρ) := Metric.mem_ball.mpr (by linarith)
        have hGz : DifferentiableAt ℝ G z := (hG z hzb hzc).restrictScalars ℝ
        have hc2 : DifferentiableAt ℝ (scaledCutoff c r₂) z :=
          ((contDiff_scaledCutoff c hr₂pos).differentiable (by simp)) z
        have hc1 : DifferentiableAt ℝ (scaledCutoff c r₁) z :=
          ((contDiff_scaledCutoff c hr₁).differentiable (by simp)) z
        have hfun : Φ = fun w => scaledCutoff c r₂ w * G w - scaledCutoff c r₁ w * G w := by
          funext w; simp only [Φ]; ring
        rw [hfun, DbarDisk.dbar_fun_sub (f := fun w => scaledCutoff c r₂ w * G w)
          (g := fun w => scaledCutoff c r₁ w * G w) (hc2.mul hGz) (hc1.mul hGz)]
  have hint2 : Integrable (DbarDisk.dbar (fun w => scaledCutoff c r₂ w * G w)) volume :=
    (contDiff_dbar_scaledCutoff_mul hr₂pos hr₂ hG).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dbar_scaledCutoff_mul hr₂pos hr₂ hG)
  have hint1 : Integrable (DbarDisk.dbar (fun w => scaledCutoff c r₁ w * G w)) volume :=
    (contDiff_dbar_scaledCutoff_mul hr₁ (h12.trans hr₂) hG).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dbar_scaledCutoff_mul hr₁ (h12.trans hr₂) hG)
  have hzero : ∫ z : ℂ, DbarDisk.dbar Φ z = 0 :=
    integral_dbar_eq_zero Φ (hΦ_smooth.of_le (by simp)) hΦ_supp
  simp_rw [hdbar_eq] at hzero
  rw [MeasureTheory.integral_sub hint2 hint1] at hzero
  exact sub_eq_zero.mp hzero

/-- Angular `(-π, π)` integral of `r * e^{iθ} * G(c + r * e^{iθ})` equals `(-I) * ∮_{C(c, r)} G`. -/
lemma angular_integral_eq_neg_I_mul_circleIntegral (c : ℂ) {r : ℝ} (_hr : 0 < r) (G : ℂ → ℂ) :
    (∫ θ in Ioo (-π) π, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        G (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (-Complex.I) * (∮ z in C(c, r), G z) := by
  let h : ℝ → ℂ := fun θ => deriv (circleMap c r) θ • G (circleMap c r θ)
  have hpt : ∀ θ : ℝ, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      G (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (-Complex.I) * h θ := by
    intro θ
    dsimp only [h]
    rw [deriv_circleMap, circleMap, circleMap, zero_add, smul_eq_mul]
    linear_combination G (c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_sq
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  have hper : Function.Periodic h (2 * π) := by
    intro θ
    dsimp only [h]
    have hc1 : circleMap c r (θ + 2 * π) = circleMap c r θ := periodic_circleMap c r θ
    have hc0 : circleMap 0 r (θ + 2 * π) = circleMap 0 r θ := periodic_circleMap 0 r θ
    rw [deriv_circleMap, deriv_circleMap, hc1, hc0]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  have hleft : (-π : ℝ) + 2 * π = π := by ring
  have hright : (0 : ℝ) + 2 * π = 2 * π := by ring
  rw [hleft, hright] at hshift
  exact hshift

/-- Sum of annulus `∂̄`-integrals vanishes when the sum of circle integrals vanishes for all small radii. -/
theorem sum_integral_dbar_scaledCutoff_eq_zero {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (ρ r₀ : ι → ℝ) (hr₀ : ∀ p, 0 < r₀ p) (hrρ : ∀ p, r₀ p ≤ ρ p)
    (G : ι → ℂ → ℂ)
    (hG : ∀ p, ∀ w ∈ ball (c p) (2 * ρ p), w ≠ c p → DifferentiableAt ℂ (G p) w)
    (hcirc : ∀ t : ℝ, 0 < t → t ≤ 1 → (∑ p : ι, ∮ z in C(c p, t * r₀ p), G p z) = 0) :
    (∑ p : ι, ∫ z : ℂ, DbarDisk.dbar (fun w => scaledCutoff (c p) (r₀ p) w * G p w) z) = 0 := by
  let Φ : ι → ℂ → ℂ := fun p w =>
    Complex.ofReal (deriv unitRadialProfile (Complex.normSq w)) * ((r₀ p : ℂ) * w) *
      G p (c p + (r₀ p : ℂ) * w)
  have hscale : ∀ p : ι,
      (∫ z : ℂ, DbarDisk.dbar (fun w => scaledCutoff (c p) (r₀ p) w * G p w) z) =
        ∫ w : ℂ, Φ p w := by
    intro p
    let T : ℂ → ℂ := fun w => c p + (r₀ p : ℂ) * w
    have hrp : (r₀ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr₀ p).ne'
    have hTdiff : ∀ w ∈ (Set.univ : Set ℂ), DifferentiableAt ℂ T w := fun w _ =>
      (differentiableAt_id.const_mul (r₀ p : ℂ)).const_add (c p)
    have hTderiv : ∀ w : ℂ, deriv T w = (r₀ p : ℂ) := fun w => by
      have hd : HasDerivAt T (0 + (r₀ p : ℂ) * 1) w :=
        (hasDerivAt_const w (c p)).add ((hasDerivAt_id w).const_mul (r₀ p : ℂ))
      simpa using hd.deriv
    have hTinj : Set.InjOn T Set.univ := by
      intro w₁ _ w₂ _ heq
      exact mul_left_cancel₀ hrp (add_left_cancel heq)
    have hTimg : T '' Set.univ = Set.univ := by
      ext z
      refine ⟨fun _ => trivial, fun _ => ⟨(z - c p) / (r₀ p : ℂ), trivial, ?_⟩⟩
      dsimp only [T]
      rw [mul_div_cancel₀ _ hrp, add_sub_cancel]
    have hcov := integral_image_holomorphic MeasurableSet.univ hTdiff hTinj
      (DbarDisk.dbar (fun w => scaledCutoff (c p) (r₀ p) w * G p w))
    rw [hTimg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hcov
    rw [hcov]
    congr 1; funext w
    rw [hTderiv w, dbar_scaledCutoff_mul_eq (hr₀ p) (hrρ p) (hG p) (T w)]
    have hsub : T w - c p = (r₀ p : ℂ) * w := by dsimp only [T]; ring
    have hns : Complex.normSq (T w - c p) / (r₀ p) ^ 2 = Complex.normSq w := by
      rw [hsub, Complex.normSq_mul, Complex.normSq_ofReal]
      have hr1 : r₀ p ≠ 0 := (hr₀ p).ne'
      field_simp [hr1]
    rw [hns, hsub, Complex.normSq_ofReal, Complex.real_smul]
    push_cast
    have hr1c : (r₀ p : ℂ) ≠ 0 := hrp
    dsimp only [Φ, T]
    field_simp [hr1c]
  have hΦ_cont : ∀ p : ι, Continuous (Φ p) := by
    intro p
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw1 : w ∈ ball (0 : ℂ) (1 / 2)
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hw1] with ζ hζ
      have hd : ‖ζ‖ < 1 / 2 := by simpa using Metric.mem_ball.mp hζ
      have hns : Complex.normSq ζ ≤ 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
      simp only [Φ, deriv_unitRadialProfile_eq_zero_of_le hns, Complex.ofReal_zero, zero_mul]
    · by_cases hw2 : 1 < ‖w‖
      · have hopen : IsOpen {ζ : ℂ | 1 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
        refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [hopen.mem_nhds hw2] with ζ hζ
        have hd : 1 < ‖ζ‖ := hζ
        have hns : 1 ≤ Complex.normSq ζ := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
        simp only [Φ, deriv_unitRadialProfile_eq_zero_of_ge hns, Complex.ofReal_zero, zero_mul]
      · have hge : 1 / 2 ≤ ‖w‖ := not_lt.mp (by simpa using hw1)
        have hle : ‖w‖ ≤ 1 := not_lt.mp hw2
        have hwnz : w ≠ 0 := by intro heq; rw [heq, norm_zero] at hge; linarith
        have hTw_in : c p + (r₀ p : ℂ) * w ∈ ball (c p) (2 * ρ p) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr₀ p)]
          nlinarith [hr₀ p, hrρ p]
        have hTw_ne : c p + (r₀ p : ℂ) * w ≠ c p := by
          simp [Complex.ofReal_ne_zero.mpr (hr₀ p).ne', hwnz]
        have hlin_cont : Continuous (fun ζ : ℂ => c p + (r₀ p : ℂ) * ζ) :=
          continuous_const.add (continuous_const.mul continuous_id)
        have hGcont : ContinuousAt (fun ζ => G p (c p + (r₀ p : ℂ) * ζ)) w :=
          ContinuousAt.comp (g := G p) (f := fun ζ : ℂ => c p + (r₀ p : ℂ) * ζ)
            (hG p _ hTw_in hTw_ne).continuousAt hlin_cont.continuousAt
        have h1 : ContinuousAt (fun ζ : ℂ =>
            Complex.ofReal (deriv unitRadialProfile (Complex.normSq ζ)) * ((r₀ p : ℂ) * ζ)) w :=
          ((Complex.continuous_ofReal.comp
            ((contDiff_unitRadialProfile.continuous_deriv (by simp)).comp
              Complex.continuous_normSq)).mul (continuous_const.mul continuous_id)).continuousAt
        exact h1.mul hGcont
  have hΦ_supp : ∀ p : ι, HasCompactSupport (Φ p) := by
    intro p
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun w hw => ?_
    have hgt : 1 < ‖w‖ := not_le.mp (by simpa using hw)
    have hns : 1 ≤ Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    simp only [Φ, deriv_unitRadialProfile_eq_zero_of_ge hns, Complex.ofReal_zero, zero_mul]
  have hΦ_int : ∀ p : ι, Integrable (Φ p) volume :=
    fun p => (hΦ_cont p).integrable_of_hasCompactSupport (hΦ_supp p)
  simp_rw [hscale]
  rw [← MeasureTheory.integral_finset_sum Finset.univ (fun p _ => hΦ_int p)]
  let S : ℂ → ℂ := fun w => ∑ p : ι, Φ p w
  change ∫ w : ℂ, S w = 0
  have hS_cont : Continuous S := continuous_finset_sum _ fun p _ => hΦ_cont p
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hS_cont.continuousOn
  have hS_zero : ∀ w : ℂ, 1 < ‖w‖ → S w = 0 := by
    intro w hw
    have hns : 1 ≤ Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    exact Finset.sum_eq_zero fun p _ => by
      simp only [Φ, deriv_unitRadialProfile_eq_zero_of_ge hns, Complex.ofReal_zero, zero_mul]
  have hpol_cont : Continuous (⇑Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have hfun : (⇑Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun q => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
      funext ⟨r, θ⟩
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let P : ℝ × ℝ → ℂ := fun q => q.1 • S (Complex.polarCoord.symm q)
  change ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, P q = 0
  have hP_int : IntegrableOn P (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    have hP_meas : AEStronglyMeasurable P (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) :=
      (continuous_fst.smul (hS_cont.comp hpol_cont)).aestronglyMeasurable
    refine ⟨hP_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let B : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π
    let C0 : ℝ := max M 0
    have hC0 : 0 ≤ C0 := le_max_right M 0
    have hbd : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ‖P q‖ₑ ≤ Set.indicator B (fun _ => ENNReal.ofReal C0) q := by
      rintro ⟨t, θ⟩ ⟨ht, hθ⟩
      simp only [Set.mem_Ioi] at ht
      by_cases ht1 : t ≤ 1
      · have hqB : (t, θ) ∈ B := ⟨⟨ht, ht1⟩, hθ⟩
        rw [Set.indicator_of_mem hqB, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hmem : Complex.polarCoord.symm (t, θ) ∈ closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos ht]
          exact ht1
        dsimp only [P]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hSle : ‖S (Complex.polarCoord.symm (t, θ))‖ ≤ C0 :=
          (hM _ hmem).trans (le_max_left M 0)
        nlinarith [norm_nonneg (S (Complex.polarCoord.symm (t, θ)))]
      · have hnB : (t, θ) ∉ B := fun h => ht1 h.1.2
        have hnorm : 1 < ‖Complex.polarCoord.symm (t, θ)‖ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos ht]; exact not_le.mp ht1
        dsimp only [P]
        rw [hS_zero _ hnorm, smul_zero, enorm_zero, Set.indicator_of_notMem hnB]
    calc
      ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ‖P q‖ₑ
          ≤ ∫⁻ q, Set.indicator B (fun _ => ENNReal.ofReal C0) q := by
            rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
            refine lintegral_mono fun q => ?_
            by_cases hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
            · simpa [Set.indicator_of_mem hq] using hbd q hq
            · rw [Set.indicator_of_notMem hq]; simp
      _ = ENNReal.ofReal C0 * volume B := by
            rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), setLIntegral_const]
      _ < ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioo]))
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod P hP_int]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  simp only [Set.mem_Ioi] at ht
  by_cases ht1 : 1 ≤ t
  · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
    have hns : 1 ≤ Complex.normSq (Complex.polarCoord.symm (t, θ)) := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, abs_of_pos ht]
      nlinarith
    dsimp only [P, S]
    have h0 : (∑ p : ι, Φ p (Complex.polarCoord.symm (t, θ))) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        simp only [Φ, deriv_unitRadialProfile_eq_zero_of_ge hns, Complex.ofReal_zero, zero_mul]
    rw [h0, smul_zero]
  · have ht_lt : t < 1 := not_le.mp ht1
    have hpt : ∀ θ : ℝ, P (t, θ) = ∑ p : ι,
        (Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) *
          (((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            G p (c p + ((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
      intro θ
      have hsymm : Complex.polarCoord.symm (t, θ) = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have hns : Complex.normSq (Complex.polarCoord.symm (t, θ)) = t ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, abs_of_pos ht]
      dsimp only [P, S, Φ]
      rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hns, hsymm]
      push_cast
      ring
    simp_rw [hpt]
    have hint_θ : ∀ p : ι, IntegrableOn (fun θ : ℝ =>
        Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) *
          (((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            G p (c p + ((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (Ioo (-π) π) volume := by
      intro p
      have hgθ_cont : Continuous (fun θ : ℝ => (t : ℂ) * Φ p (Complex.polarCoord.symm (t, θ))) :=
        continuous_const.mul ((hΦ_cont p).comp (hpol_cont.comp (continuous_const.prodMk continuous_id)))
      have hgθ_eq : (fun θ : ℝ => (t : ℂ) * Φ p (Complex.polarCoord.symm (t, θ))) =
          fun θ : ℝ => Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) *
            (((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
              G p (c p + ((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        funext θ
        have hsymm : Complex.polarCoord.symm (t, θ) = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have hns : Complex.normSq (Complex.polarCoord.symm (t, θ)) = t ^ 2 := by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, abs_of_pos ht]
        dsimp only [Φ]
        rw [hns, hsymm]
        push_cast; ring
      have hcont_θ : Continuous (fun θ : ℝ =>
          Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) *
            (((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
              G p (c p + ((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        rwa [← hgθ_eq]
      exact (hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun p _ => hint_θ p)]
    have heval : ∀ p : ι,
        (∫ θ in Ioo (-π) π, Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) *
          (((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            G p (c p + ((t * r₀ p : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        (Complex.ofReal (t * deriv unitRadialProfile (t ^ 2)) * (-Complex.I)) *
          (∮ z in C(c p, t * r₀ p), G p z) := by
      intro p
      rw [MeasureTheory.integral_const_mul,
        angular_integral_eq_neg_I_mul_circleIntegral (c p) (mul_pos ht (hr₀ p)) (G p)]
      ring
    simp_rw [heval]
    rw [← Finset.mul_sum, hcirc t ht ht_lt.le, mul_zero]

/-- In dimension `1` (`Coordinates 1`), `adjointTransition L m i j x` is `deriv T z * L.transition i j x ^ m`
where `T = scalarChart L i ∘ (scalarChart L j).symm` and `z = scalarChart L j x`. -/
theorem adjointTransition_eq_deriv_mul {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    adjointTransition L m i j x =
      deriv (scalarChart L i ∘ (scalarChart L j).symm) (scalarChart L j x) *
        L.transition i j x ^ m := by
  unfold adjointTransition
  congr 1
  let T : ℂ → ℂ := scalarChart L i ∘ (scalarChart L j).symm
  let z : ℂ := scalarChart L j x
  have han : AnalyticAt ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x) :=
    analytic_chart_change L i j x hi hj
  have hzeq : scalarCoord.symm z = L.chart j x := scalarCoord.symm_apply_apply (L.chart j x)
  have hTan : DifferentiableAt ℂ T z := by
    have h1 : AnalyticAt ℂ ((L.chart i ∘ (L.chart j).symm) ∘ scalarCoord.symm) z :=
      (hzeq.symm ▸ han).comp (scalarCoord.symm.analyticAt z)
    exact ((scalarCoord.analyticAt _).comp h1).differentiableAt
  have hfdT : HasFDerivAt T ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)) z :=
    hTan.hasDerivAt.hasFDerivAt
  have hcomp : HasFDerivAt (scalarCoord.symm ∘ T ∘ scalarCoord)
      (scalarCoord.symm.toContinuousLinearMap.comp
        (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).comp scalarCoord.toContinuousLinearMap))
      (L.chart j x) := by
    have h1 : HasFDerivAt (T ∘ scalarCoord)
        (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).comp scalarCoord.toContinuousLinearMap)
        (L.chart j x) :=
      hfdT.comp (L.chart j x) scalarCoord.hasFDerivAt
    exact scalarCoord.symm.hasFDerivAt.comp (L.chart j x) h1
  have heq_fun : (L.chart i ∘ (L.chart j).symm) = fun w => (scalarCoord.symm ∘ T ∘ scalarCoord) w := by
    funext w
    dsimp only [T, scalarChart, Function.comp_apply, OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.transHomeomorph_symm_apply]
    change L.chart i ((L.chart j).symm w) =
      scalarCoord.symm (scalarCoord (L.chart i ((L.chart j).symm (scalarCoord.symm (scalarCoord w)))))
    rw [scalarCoord.symm_apply_apply, scalarCoord.symm_apply_apply]
  rw [heq_fun, hcomp.fderiv]
  have hclm : scalarCoord.symm.toContinuousLinearMap.comp
      (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv T z)).comp scalarCoord.toContinuousLinearMap) =
      deriv T z • ContinuousLinearMap.id ℂ (Coordinates 1) := by
    ext v k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul, one_mul,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply]
    change v 0 * deriv T z = deriv T z * v 0
    ring
  rw [hclm]
  change LinearMap.det (deriv T z • LinearMap.id) = deriv T z
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun, pow_one]

end
end FujitaStep1

namespace FujitaStep1
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-- A globally smooth `(0,1)`-form with values in `L⁻ᵐ`, represented in scalar chart coordinates. -/
structure Smooth01Form {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) where
  val : M → ℂ → ℂ
  smooth : ∀ i : M, ContDiffOn ℝ ∞ (val i) (scalarChart L i).target
  trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
    val j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ *
      (val i (scalarChart L i x) *
        (starRingEnd ℂ) (deriv (scalarChart L i ∘ (scalarChart L j).symm) (scalarChart L j x)))

/-- A finite smooth partition of unity on `M`, subordinate to charts `L.chart (idx k)`. -/
structure WeightSystem {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) where
  pts : Finset M
  idx : pts → M
  ρ : pts → M → ℝ
  supp : ∀ k, tsupport (ρ k) ⊆ (L.chart (idx k)).source
  sum_one : ∀ x, ∑ k, ρ k x = 1
  smooth : ∀ k i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (ρ k ∘ (L.chart i).symm) (L.chart i x)

/-- Chart expression of a real weight `φ : M → ℝ`, extended by `0` off `(scalarChart L i).target`. -/
def weightInChart {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (φ : M → ℝ) (i : M) (z : ℂ) : ℂ :=
  Set.indicator (scalarChart L i).target (fun z => Complex.ofReal (φ ((scalarChart L i).symm z))) z

lemma contDiff_weightInChart {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {φ : M → ℝ} {i : M}
    (hsupp : tsupport φ ⊆ (L.chart i).source)
    (hsm : ∀ x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (φ ∘ (L.chart i).symm) (L.chart i x)) :
    ContDiff ℝ ∞ (weightInChart L φ i) := by
  let e := scalarChart L i
  let K : Set ℂ := e '' tsupport φ
  have hK_cpt : IsCompact K :=
    (isClosed_tsupport φ).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp)
  have hK_sub : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsupp hx)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ e.target
  · have hx : e.symm z ∈ (L.chart i).source := e.map_target hz
    have h1 : ContDiffAt ℝ ∞ (φ ∘ (L.chart i).symm) (L.chart i (e.symm z)) := hsm (e.symm z) hx
    have hcoord : L.chart i (e.symm z) = scalarCoord.symm z :=
      (L.chart i).right_inv (show scalarCoord.symm z ∈ (L.chart i).target from hz)
    rw [hcoord] at h1
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.ofReal (φ ((scalarChart L i).symm w))) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (h1.comp z ((scalarCoord.symm.analyticAt z).contDiffAt.restrict_scalars ℝ))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact Set.indicator_of_mem hw _
  · have hzK : z ∉ K := fun h => hz (hK_sub h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    by_cases hwt : w ∈ e.target
    · rw [weightInChart, Set.indicator_of_mem hwt]
      have hnot : (scalarChart L i).symm w ∉ tsupport φ := by
        intro hmem
        apply hw
        exact ⟨e.symm w, hmem, e.right_inv hwt⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
    · exact Set.indicator_of_notMem hwt _

lemma hasCompactSupport_weightInChart {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {φ : M → ℝ} {i : M}
    (hsupp : tsupport φ ⊆ (L.chart i).source) :
    HasCompactSupport (weightInChart L φ i) := by
  let e := scalarChart L i
  let K : Set ℂ := e '' tsupport φ
  have hK_cpt : IsCompact K :=
    (isClosed_tsupport φ).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp)
  refine HasCompactSupport.intro hK_cpt fun z hz => ?_
  by_cases hzt : z ∈ e.target
  · rw [weightInChart, Set.indicator_of_mem hzt]
    have hnot : (scalarChart L i).symm z ∉ tsupport φ := fun hmem => hz ⟨e.symm z, hmem, e.right_inv hzt⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
  · exact Set.indicator_of_notMem hzt _

/-- Global Serre-duality pairing `∬_M om ∧ s` defined via any smooth partition of unity `W`. -/
def globalPair {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {m : ℕ}
    (W : WeightSystem L) (om : M → ℂ → ℂ) (s : GlobalSection L (adjointTransition L m)) : ℂ :=
  ∑ k : W.pts, ∫ z : ℂ, weightInChart L (W.ρ k) (W.idx k) z * om (W.idx k) z *
    s.val (W.idx k) (scalarCoord.symm z)

/-- Isolating punctured-holomorphy radii around each point of `D.support`. -/
lemma exists_isolating_radii {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (D : M →₀ ℕ) (u : M → Coordinates 1 → ℂ)
    (hpunc : ∀ p : D.support, ∀ᶠ z in 𝓝[≠] (L.chart p p), DifferentiableAt ℂ (u p) z) :
    ∃ ρ : D.support → ℝ, (∀ p : D.support, 0 < ρ p) ∧
      (∀ p : D.support, closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target) ∧
      (∀ p : D.support, ∀ w ∈ closedBall (scalarChart L p p) (2 * ρ p),
        ∀ q : D.support, (scalarChart L p).symm w = q → q = p) ∧
      (∀ p : D.support, ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
        DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w) := by
  classical
  have hex : ∀ p : D.support, ∃ r : ℝ, 0 < r ∧
      closedBall (scalarChart L p p) (2 * r) ⊆ (scalarChart L p).target ∧
      (∀ w ∈ closedBall (scalarChart L p p) (2 * r),
        ∀ q : D.support, (scalarChart L p).symm w = q → q = p) ∧
      (∀ w ∈ ball (scalarChart L p p) (2 * r), w ≠ scalarChart L p p →
        DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w) := by
    intro p
    let e := scalarChart L p
    let zp := e p
    let V : Set M := ((D.support.erase (p : M) : Finset M) : Set M)ᶜ
    have hV : IsOpen V := (D.support.erase (p : M)).finite_toSet.isClosed.isOpen_compl
    have hpV : (p : M) ∈ V := by simp [V]
    have hzp_mem : zp ∈ e.target ∩ e.symm ⁻¹' V :=
      ⟨e.map_source (L.mem_source p), by simpa [zp, e.left_inv (L.mem_source p)] using hpV⟩
    obtain ⟨r₁, hr₁, hsub₁⟩ :=
      Metric.mem_nhds_iff.mp ((e.isOpen_inter_preimage_symm hV).mem_nhds hzp_mem)
    have hmap : Tendsto scalarCoord.symm (𝓝[≠] zp) (𝓝[≠] (L.chart p p)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := (scalarCoord.symm.continuousAt (x := zp)).tendsto
        have hzeq : scalarCoord.symm zp = L.chart p p := scalarCoord.symm_apply_apply _
        rw [hzeq] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw heq
        apply hw
        have := congrArg scalarCoord heq
        exact this
    have hpunc' : ∀ᶠ w in 𝓝[≠] zp, DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w := by
      filter_upwards [hmap.eventually (hpunc p)] with w hw
      exact hw.comp w scalarCoord.symm.differentiableAt
    rw [eventually_nhdsWithin_iff] at hpunc'
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hpunc'
    let r := min r₁ r₂ / 3
    have hr : 0 < r := by positivity [lt_min hr₁ hr₂]
    have h2r_1 : 2 * r < r₁ := by dsimp [r]; linarith [min_le_left r₁ r₂]
    have h2r_2 : 2 * r ≤ r₂ := by dsimp [r]; linarith [min_le_right r₁ r₂]
    have hcb : closedBall zp (2 * r) ⊆ e.target ∩ e.symm ⁻¹' V :=
      (closedBall_subset_ball h2r_1).trans hsub₁
    refine ⟨r, hr, fun w hw => (hcb hw).1, ?_, ?_⟩
    · intro w hw q heq
      apply Subtype.ext
      by_contra hne
      have hfree : e.symm w ∉ D.support.erase (p : M) := (hcb hw).2
      exact hfree (heq ▸ Finset.mem_erase.mpr ⟨hne, q.property⟩)
    · intro w hw hne
      exact hsub₂ (ball_subset_ball h2r_2 hw) hne
  choose ρ hρ htarget hexcl hdiff using hex
  exact ⟨ρ, hρ, htarget, hexcl, hdiff⟩

/-- Single-puncture cutoff singular term transported to frame `i` at `x : M`. -/
def singTerm {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (i x : M) : ℂ :=
  @dite _ (x ∈ (L.chart (p : M)).source) (Classical.propDecidable _)
    (fun _ => (L.transition p i x ^ m)⁻¹ *
      scaledCutoff (scalarChart L p p) (ρ p) (scalarChart L p x) * u p (L.chart p x))
    (fun _ => 0)

lemma singTerm_of_mem {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (i x : M) (hs : x ∈ (L.chart (p : M)).source) :
    singTerm L m u ρ p i x = (L.transition p i x ^ m)⁻¹ *
      scaledCutoff (scalarChart L p p) (ρ p) (scalarChart L p x) * u p (L.chart p x) := by
  classical
  unfold singTerm
  exact dif_pos hs

lemma singTerm_of_notMem {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (i x : M) (hs : x ∉ (L.chart (p : M)).source) :
    singTerm L m u ρ p i x = 0 := by
  classical
  unfold singTerm
  exact dif_neg hs

def singDisk {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {D : M →₀ ℕ} (ρ : D.support → ℝ) (p : D.support) : Set M :=
  (scalarChart L p).symm '' closedBall (scalarChart L p p) (ρ p)

lemma isClosed_singDisk {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {D : M →₀ ℕ} (ρ : D.support → ℝ) (p : D.support)
    (hρ : 0 < ρ p) (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target) :
    IsClosed (singDisk L ρ p) := by
  have hsub : closedBall (scalarChart L p p) (ρ p) ⊆ (scalarChart L p).target :=
    (closedBall_subset_closedBall (by linarith)).trans htgt
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    ((scalarChart L p).continuousOn_symm.mono hsub)).isClosed

lemma singTerm_eq_zero_of_notMem {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p) (i x : M)
    (hx : x ∉ singDisk L ρ p) :
    singTerm L m u ρ p i x = 0 := by
  classical
  unfold singTerm
  by_cases hs : x ∈ (L.chart (p : M)).source
  · rw [dif_pos hs]
    have hdist : ρ p ≤ dist (scalarChart L p x) (scalarChart L p p) := by
      by_contra! hlt
      exact hx ⟨scalarChart L p x, Metric.mem_closedBall.mpr hlt.le,
        (scalarChart L p).left_inv hs⟩
    rw [scaledCutoff_eq_zero hρ hdist]
    ring
  · exact dif_neg hs

lemma singTerm_glue {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (i j x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    singTerm L m u ρ p j x = (L.transition i j x ^ m)⁻¹ * singTerm L m u ρ p i x := by
  classical
  unfold singTerm
  by_cases hp : x ∈ (L.chart (p : M)).source
  · rw [dif_pos hp, dif_pos hp, ← L.transition_comp p i j x hp hi hj, mul_pow, mul_inv_rev]
    ring
  · rw [dif_neg hp, dif_neg hp, mul_zero]

lemma singTerm_smooth_away {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target)
    (hdiff : ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
      DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w)
    (i x : M) (hi : x ∈ (L.chart i).source) (hxp : x ≠ p) :
    ContDiffAt ℝ ∞ (fun z : Coordinates 1 => singTerm L m u ρ p i ((L.chart i).symm z))
      (L.chart i x) := by
  classical
  let ei := L.chart i
  let ep := scalarChart L p
  have hcont : Tendsto ei.symm (𝓝 (ei x)) (𝓝 x) := ei.tendsto_symm hi
  by_cases hxin : x ∈ singDisk L ρ p
  · obtain ⟨w, hw, hw_eq⟩ := hxin
    have hwt : w ∈ ep.target := htgt (closedBall_subset_closedBall (by linarith) hw)
    have hp : x ∈ (L.chart (p : M)).source := hw_eq ▸ ep.map_target hwt
    have hw_val : ep x = w := by rw [← hw_eq]; exact ep.right_inv hwt
    have hw_ne : w ≠ ep p := by
      intro heq
      apply hxp
      rw [← hw_eq, heq, ep.left_inv (L.mem_source p)]
    have htr := L.transition_holomorphic i p (ei x)
      ⟨ei.map_source hi, by change (L.chart i).symm (ei x) ∈ (L.chart (p : M)).source; rwa [(L.chart i).left_inv hi]⟩
    have hch := analytic_chart_change L p i x hp hi
    have hsch : ContDiffAt ℝ ∞ (ep ∘ ei.symm) (ei x) :=
      (scalarCoord.analyticAt _).contDiffAt.restrict_scalars ℝ |>.comp (ei x)
        (hch.contDiffAt.restrict_scalars ℝ)
    let U : Set ℂ := ball (ep p) (2 * ρ p) ∩ {ζ | ζ ≠ ep p}
    have hU : IsOpen U := isOpen_ball.inter (isOpen_ne (x := ep p))
    have hwU : w ∈ U := ⟨closedBall_subset_ball (by linarith) hw, hw_ne⟩
    have hu_holo : DifferentiableOn ℂ (fun ζ => u p (scalarCoord.symm ζ)) U :=
      fun ζ hζ => (hdiff ζ hζ.1 hζ.2).differentiableWithinAt
    have hu_sm : ContDiffAt ℝ ∞ (fun ζ => u p (scalarCoord.symm ζ)) (ep (ei.symm (ei x))) := by
      rw [ei.left_inv hi, hw_val]
      exact (DbarOpenDisk.holo_contDiffOnR hU hu_holo).contDiffAt (hU.mem_nhds hwU)
    have hprod : ContDiffAt ℝ ∞ (fun z : Coordinates 1 =>
        (L.transition i p (ei.symm z)) ^ m *
          scaledCutoff (ep p) (ρ p) (ep (ei.symm z)) *
          u p (scalarCoord.symm (ep (ei.symm z)))) (ei x) :=
      (((htr.pow m).contDiffAt.restrict_scalars ℝ).mul
        ((contDiff_scaledCutoff (ep p) hρ).contDiffAt.comp (ei x) hsch)).mul
        (ContDiffAt.comp (g := fun ζ => u (p : M) (scalarCoord.symm ζ)) (f := ep ∘ ei.symm)
          (ei x) hu_sm hsch)
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually ((L.chart (p : M)).open_source.mem_nhds hp),
      hcont.eventually (ei.open_source.mem_nhds hi)] with z hzp hzi
    let y := ei.symm z
    change singTerm L m u ρ p i y = _
    have hinv : (L.transition p i y ^ m)⁻¹ = L.transition i p y ^ m :=
      (transport_reverse L m p i y hzp hzi).symm
    have hsc : scalarCoord.symm (ep y) = L.chart p y :=
      scalarCoord.symm_apply_apply (L.chart p y)
    rw [singTerm_of_mem L m u ρ p i y hzp, hinv, hsc]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually
      ((isClosed_singDisk L ρ p hρ htgt).isOpen_compl.mem_nhds hxin)] with z hz
    exact singTerm_eq_zero_of_notMem L m u ρ p hρ i _ hz

/-- Local `(0,1)`-form component coming from a single puncture `p : D.support`. -/
def omegaTerm {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (i : M) (z : ℂ) : ℂ :=
  DbarDisk.dbar (fun ζ => singTerm L m u ρ p i ((scalarChart L i).symm ζ)) z

lemma omegaTerm_eq_zero_near_p {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (hdiff : ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
      DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w)
    (i : M) (hip : (p : M) ∈ (L.chart i).source) :
    ∀ᶠ z in 𝓝 (scalarChart L i p), omegaTerm L m u ρ p i z = 0 := by
  let ei := scalarChart L i
  let ep := scalarChart L p
  let z₀ := ei p
  let W : Set M := ep.source ∩ ep ⁻¹' ball (ep p) (ρ p / 2)
  have hW : IsOpen W := ep.isOpen_inter_preimage isOpen_ball
  have hpW : (p : M) ∈ W := ⟨L.mem_source p, mem_ball_self (half_pos hρ)⟩
  have hz₀ : z₀ ∈ ei.target ∩ ei.symm ⁻¹' W :=
    ⟨ei.map_source hip, by simpa [z₀, ei.left_inv hip] using hpW⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((ei.isOpen_inter_preimage_symm hW).mem_nhds hz₀)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
  refine DbarDisk.dbar_eq_zero_of_punctured_holo hδ (fun w hw hwne => ?_) z hz
  have hwW := hball hw
  let y := ei.symm w
  have hyi : y ∈ (L.chart i).source := ei.map_target hwW.1
  have hyp : y ∈ (L.chart (p : M)).source := hwW.2.1
  have hyp_ne : y ≠ p := by
    intro heq
    apply hwne
    change w = ei p
    rw [← heq, ei.right_inv hwW.1]
  have hw_p_ne : ep y ≠ ep p := fun heq => hyp_ne (ep.injOn hyp (L.mem_source p) heq)
  have hw_p_ball : ep y ∈ ball (ep p) (2 * ρ p) :=
    ball_subset_ball (by linarith) hwW.2.2
  -- Show `singTerm` agrees near `w` with `(L.transition i p (ei.symm ·) ^ m) * u p (scalarCoord.symm (ep (ei.symm ·)))`.
  have htr_an : AnalyticAt ℂ (fun ζ => (L.transition i p (ei.symm ζ)) ^ m) w := by
    have h1 := (L.transition_holomorphic i p (L.chart i y)
      ⟨(L.chart i).map_source hyi, by simpa [(L.chart i).left_inv hyi] using hyp⟩).pow m
    have hcoord : L.chart i y = scalarCoord.symm w :=
      (L.chart i).right_inv (show scalarCoord.symm w ∈ (L.chart i).target from hwW.1)
    rw [hcoord] at h1
    exact h1.comp (scalarCoord.symm.analyticAt w)
  have hch_an : AnalyticAt ℂ (ep ∘ ei.symm) w := by
    have h1 := analytic_chart_change L p i y hyp hyi
    have hcoord : L.chart i y = scalarCoord.symm w :=
      (L.chart i).right_inv (show scalarCoord.symm w ∈ (L.chart i).target from hwW.1)
    rw [hcoord] at h1
    exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w))
  have hu_diff : DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm (ep (ei.symm ζ)))) w :=
    DifferentiableAt.comp (g := fun ζ => u (p : M) (scalarCoord.symm ζ)) (f := ep ∘ ei.symm) w
      (hdiff (ep y) hw_p_ball hw_p_ne) hch_an.differentiableAt
  have hprod_diff : DifferentiableAt ℂ (fun ζ =>
      (L.transition i p (ei.symm ζ)) ^ m * u p (scalarCoord.symm (ep (ei.symm ζ)))) w :=
    htr_an.differentiableAt.mul hu_diff
  refine hprod_diff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
  have hζW := hball hζ
  let q := ei.symm ζ
  have hqi : q ∈ (L.chart i).source := ei.map_target hζW.1
  have hqp : q ∈ (L.chart (p : M)).source := hζW.2.1
  have hcut : scaledCutoff (ep p) (ρ p) (ep q) = 1 :=
    scaledCutoff_eq_one hρ (ball_subset_closedBall hζW.2.2)
  have hinv : (L.transition p i q ^ m)⁻¹ = L.transition i p q ^ m :=
    (transport_reverse L m p i q hqp hqi).symm
  have hsc : scalarCoord.symm (ep q) = L.chart p q :=
    scalarCoord.symm_apply_apply (L.chart p q)
  change singTerm L m u ρ p i q = _
  rw [singTerm_of_mem L m u ρ p i q hqp, hcut, mul_one, hinv, hsc]

lemma omegaTerm_smooth {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target)
    (hdiff : ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
      DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w)
    (i : M) :
    ContDiffOn ℝ ∞ (omegaTerm L m u ρ p i) (scalarChart L i).target := by
  let ei := scalarChart L i
  intro z hz
  let x := ei.symm z
  have hxi : x ∈ (L.chart i).source := ei.map_target hz
  by_cases hxp : x = p
  · have hz_eq : z = ei p := by rw [← hxp]; exact (ei.right_inv hz).symm
    rw [hz_eq]
    have hev0 : omegaTerm L m u ρ p i =ᶠ[𝓝 (ei p)] fun _ : ℂ => (0 : ℂ) :=
      omegaTerm_eq_zero_near_p L m u ρ p hρ hdiff i (hxp ▸ hxi)
    exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev0).contDiffWithinAt
  · have hsm := singTerm_smooth_away L m u ρ p hρ htgt hdiff i x hxi hxp
    have hcoord : L.chart i x = scalarCoord.symm z :=
      (L.chart i).right_inv (show scalarCoord.symm z ∈ (L.chart i).target from hz)
    rw [hcoord] at hsm
    have hsm' : ContDiffAt ℝ ∞ (fun ζ => singTerm L m u ρ p i (ei.symm ζ)) z :=
      hsm.comp z ((scalarCoord.symm.analyticAt z).contDiffAt.restrict_scalars ℝ)
    exact (FujitaDiskLeray.smooth_dbar hsm').contDiffWithinAt

lemma omegaTerm_trans {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target)
    (hdiff : ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
      DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w)
    (i j x : M) (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) :
    omegaTerm L m u ρ p j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ *
      (omegaTerm L m u ρ p i (scalarChart L i x) *
        (starRingEnd ℂ) (deriv (scalarChart L i ∘ (scalarChart L j).symm) (scalarChart L j x))) := by
  by_cases hxp : x = p
  · rw [hxp]
    have h0j : omegaTerm L m u ρ p j (scalarChart L j p) = 0 :=
      Filter.Eventually.self_of_nhds (p := fun z => omegaTerm L m u ρ p j z = 0)
        (omegaTerm_eq_zero_near_p L m u ρ p hρ hdiff j (hxp ▸ hj))
    have h0i : omegaTerm L m u ρ p i (scalarChart L i p) = 0 :=
      Filter.Eventually.self_of_nhds (p := fun z => omegaTerm L m u ρ p i z = 0)
        (omegaTerm_eq_zero_near_p L m u ρ p hρ hdiff i (hxp ▸ hi))
    rw [h0j, h0i]
    ring
  · let ei := scalarChart L i
    let ej := scalarChart L j
    let T : ℂ → ℂ := ei ∘ ej.symm
    let w₀ := ej x
    have hw₀ : w₀ ∈ ej.target := ej.map_source hj
    have hTw₀ : T w₀ = ei x := by dsimp [T, w₀]; rw [ej.left_inv hj]
    have hTan : AnalyticAt ℂ T w₀ := by
      have h1 := analytic_chart_change L i j x hi hj
      have hcoord : L.chart j x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w₀))
    have htr_an : AnalyticAt ℂ (fun ζ => (L.transition j i (ej.symm ζ)) ^ m) w₀ := by
      have h1 := (L.transition_holomorphic j i (L.chart j x)
        ⟨(L.chart j).map_source hj, by simpa [(L.chart j).left_inv hj] using hi⟩).pow m
      have hcoord : L.chart j x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt w₀)
    have hgi_sm : ContDiffAt ℝ ∞ (fun ζ => singTerm L m u ρ p i (ei.symm ζ)) (T w₀) := by
      rw [hTw₀]
      have hsm := singTerm_smooth_away L m u ρ p hρ htgt hdiff i x hi hxp
      have hcoord : L.chart i x = scalarCoord.symm (ei x) :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at hsm
      exact hsm.comp (ei x) ((scalarCoord.symm.analyticAt _).contDiffAt.restrict_scalars ℝ)
    have hev : (fun ζ => singTerm L m u ρ p j (ej.symm ζ)) =ᶠ[𝓝 w₀]
        fun ζ => (L.transition j i (ej.symm ζ)) ^ m * singTerm L m u ρ p i (ei.symm (T ζ)) := by
      have hopen := ej.isOpen_inter_preimage_symm (L.chart i).open_source
      have hmem : w₀ ∈ ej.target ∩ ej.symm ⁻¹' (L.chart i).source :=
        ⟨hw₀, by simpa [w₀, ej.left_inv hj] using hi⟩
      filter_upwards [hopen.mem_nhds hmem] with ζ hζ
      let y := ej.symm ζ
      have hyj : y ∈ (L.chart j).source := ej.map_target hζ.1
      have hyi : y ∈ (L.chart i).source := hζ.2
      have hglue := singTerm_glue L m u ρ p i j y hyi hyj
      have hinv : (L.transition i j y ^ m)⁻¹ = L.transition j i y ^ m :=
        (transport_reverse L m i j y hyi hyj).symm
      have hTy : ei.symm (T ζ) = y := by
        dsimp only [T, Function.comp_apply]
        exact ei.left_inv hyi
      rw [hTy, hglue, hinv]
    unfold omegaTerm
    change DbarDisk.dbar (fun ζ => singTerm L m u ρ p j (ej.symm ζ)) w₀ = _
    rw [DbarDisk.dbar_congr hev,
      DbarDisk.dbar_fun_mul (f := fun ζ => (L.transition j i (ej.symm ζ)) ^ m)
        (g := fun ζ => singTerm L m u ρ p i (ei.symm (T ζ)))
        (htr_an.differentiableAt.restrictScalars ℝ)
        ((hgi_sm.differentiableAt (by simp)).comp w₀ (hTan.differentiableAt.restrictScalars ℝ)),
      DbarDisk.dbar_eq_zero_of_differentiableAt htr_an.differentiableAt, mul_zero, add_zero]
    have hcomp := dbar_comp_holomorphic (g := fun ζ => singTerm L m u ρ p i (ei.symm ζ))
      (T := T) (z := w₀) (hgi_sm.differentiableAt (by simp)) hTan.differentiableAt
    change (L.transition j i (ej.symm w₀)) ^ m *
      DbarDisk.dbar ((fun ζ => singTerm L m u ρ p i (ei.symm ζ)) ∘ T) w₀ = _
    rw [hcomp, hTw₀, ej.left_inv hj]
    have hinv : L.transition j i x ^ m = (L.transition i j x ^ m)⁻¹ :=
      transport_reverse L m i j x hi hj
    rw [hinv]

lemma omegaTerm_zero_off_singDisk {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target)
    (i : M) {z : ℂ} (hz : z ∈ (scalarChart L i).target)
    (hx : (scalarChart L i).symm z ∉ singDisk L ρ p) :
    omegaTerm L m u ρ p i z = 0 := by
  let ei := scalarChart L i
  have hev : (fun ζ => singTerm L m u ρ p i (ei.symm ζ)) =ᶠ[𝓝 z] fun _ => 0 := by
    have hcont : Tendsto ei.symm (𝓝 z) (𝓝 (ei.symm z)) :=
      (ei.continuousOn_symm.continuousAt (ei.open_target.mem_nhds hz)).tendsto
    filter_upwards [hcont.eventually ((isClosed_singDisk L ρ p hρ htgt).isOpen_compl.mem_nhds hx)]
      with ζ hζ
    exact singTerm_eq_zero_of_notMem L m u ρ p hρ i _ hζ
  unfold omegaTerm
  rw [DbarDisk.dbar_congr hev, DbarDisk.dbar_const]

/-- For a single puncture `p`, the global pairing `globalPair L W (omegaTerm ... p) s` reduces to
the single planar annulus integral at `p` in chart `p`. -/
lemma globalPair_omegaTerm_eq {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) {D : M →₀ ℕ} (u : M → Coordinates 1 → ℂ)
    (ρ : D.support → ℝ) (p : D.support) (hρ : 0 < ρ p)
    (htgt : closedBall (scalarChart L p p) (2 * ρ p) ⊆ (scalarChart L p).target)
    (hdiff : ∀ w ∈ ball (scalarChart L p p) (2 * ρ p), w ≠ scalarChart L p p →
      DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ)) w)
    (W : WeightSystem L) (s : GlobalSection L (adjointTransition L m)) :
    globalPair L W (omegaTerm L m u ρ p) s =
      ∫ w : ℂ, DbarDisk.dbar (fun ζ => scaledCutoff (scalarChart L p p) (ρ p) ζ *
        (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w := by
  classical
  let ep := scalarChart L p
  let zp := ep p
  have hterm : ∀ k : W.pts,
      (∫ z : ℂ, weightInChart L (W.ρ k) (W.idx k) z * omegaTerm L m u ρ p (W.idx k) z *
        s.val (W.idx k) (scalarCoord.symm z)) =
      ∫ w : ℂ, weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w *
        s.val p (scalarCoord.symm w) := by
    intro k
    let i := W.idx k
    let ei := scalarChart L i
    let U_ip : Set ℂ := ei.target ∩ ei.symm ⁻¹' (L.chart (p : M)).source
    let U_pi : Set ℂ := ep.target ∩ ep.symm ⁻¹' (L.chart i).source
    have hU_ip_open : IsOpen U_ip := ei.isOpen_inter_preimage_symm (L.chart (p : M)).open_source
    have hU_pi_open : IsOpen U_pi := ep.isOpen_inter_preimage_symm (L.chart i).open_source
    let T : ℂ → ℂ := ep ∘ ei.symm
    have hleft_off : ∀ z ∉ U_ip,
        weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
          s.val i (scalarCoord.symm z) = 0 := by
      intro z hz
      by_cases hzt : z ∈ ei.target
      · have hxp : ei.symm z ∉ (L.chart (p : M)).source := fun h => hz ⟨hzt, h⟩
        have hnd : ei.symm z ∉ singDisk L ρ p := by
          rintro ⟨w, hw, heq⟩
          apply hxp
          rw [← heq]
          exact ep.map_target (htgt (closedBall_subset_closedBall (by linarith) hw))
        rw [omegaTerm_zero_off_singDisk L m u ρ p hρ htgt i hzt hnd]
        ring
      · rw [weightInChart, Set.indicator_of_notMem hzt]
        ring
    have hright_off : ∀ w ∉ U_pi,
        weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w *
          s.val p (scalarCoord.symm w) = 0 := by
      intro w hw
      by_cases hwt : w ∈ ep.target
      · have hxi : (scalarChart L p).symm w ∉ (L.chart i).source := fun h => hw ⟨hwt, h⟩
        have hnot : (scalarChart L p).symm w ∉ tsupport (W.ρ k) := fun h => hxi (W.supp k h)
        rw [weightInChart, Set.indicator_of_mem hwt, image_eq_zero_of_notMem_tsupport hnot,
          Complex.ofReal_zero]
        ring
      · rw [weightInChart, Set.indicator_of_notMem hwt]
        ring
    have hl_ind : (∫ z : ℂ, weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
          s.val i (scalarCoord.symm z)) =
        ∫ z in U_ip, weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
          s.val i (scalarCoord.symm z) := by
      rw [← MeasureTheory.integral_indicator hU_ip_open.measurableSet]
      congr 1; funext z
      by_cases hz : z ∈ U_ip
      · exact (Set.indicator_of_mem hz (fun z =>
          weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z * s.val i (scalarCoord.symm z))).symm
      · rw [Set.indicator_of_notMem hz, hleft_off z hz]
    have hr_ind : (∫ w : ℂ, weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w *
          s.val p (scalarCoord.symm w)) =
        ∫ w in U_pi, weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w *
          s.val p (scalarCoord.symm w) := by
      rw [← MeasureTheory.integral_indicator hU_pi_open.measurableSet]
      congr 1; funext w
      by_cases hw : w ∈ U_pi
      · exact (Set.indicator_of_mem hw (fun w =>
          weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w * s.val p (scalarCoord.symm w))).symm
      · rw [Set.indicator_of_notMem hw, hright_off w hw]
    rw [hl_ind, hr_ind]
    have hT_diff : ∀ z ∈ U_ip, DifferentiableAt ℂ T z := by
      intro z hz
      let x := ei.symm z
      have hxi : x ∈ (L.chart i).source := ei.map_target hz.1
      have hxp : x ∈ (L.chart (p : M)).source := hz.2
      have h1 := analytic_chart_change L p i x hxp hxi
      have hcoord : L.chart i x = scalarCoord.symm z :=
        (L.chart i).right_inv (show scalarCoord.symm z ∈ (L.chart i).target from hz.1)
      rw [hcoord] at h1
      exact ((scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt z))).differentiableAt
    have hT_inj : Set.InjOn T U_ip := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 : ep.symm (T z₁) = ei.symm z₁ := ep.left_inv hz₁.2
      have h2 : ep.symm (T z₂) = ei.symm z₂ := ep.left_inv hz₂.2
      have hsymm : ei.symm z₁ = ei.symm z₂ := by rw [← h1, heq, h2]
      calc z₁ = ei (ei.symm z₁) := (ei.right_inv hz₁.1).symm
        _ = ei (ei.symm z₂) := by rw [hsymm]
        _ = z₂ := ei.right_inv hz₂.1
    have hT_img : T '' U_ip = U_pi := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨ep.map_source hz.2, ?_⟩
        change ep.symm (ep (ei.symm z)) ∈ (L.chart i).source
        rw [ep.left_inv hz.2]
        exact ei.map_target hz.1
      · intro hw
        refine ⟨ei (ep.symm w), ⟨ei.map_source hw.2, ?_⟩, ?_⟩
        · change ei.symm (ei (ep.symm w)) ∈ (L.chart (p : M)).source
          rw [ei.left_inv hw.2]
          exact ep.map_target hw.1
        · dsimp only [T, Function.comp_apply]
          rw [ei.left_inv hw.2, ep.right_inv hw.1]
    rw [← hT_img, integral_image_holomorphic hU_ip_open.measurableSet hT_diff hT_inj]
    refine MeasureTheory.setIntegral_congr_fun hU_ip_open.measurableSet fun z hz => ?_
    let x := ei.symm z
    have hxi : x ∈ (L.chart i).source := ei.map_target hz.1
    have hxp : x ∈ (L.chart (p : M)).source := hz.2
    have hTz_mem : T z ∈ ep.target := ep.map_source hxp
    have hsymm_Tz : ep.symm (T z) = x := ep.left_inv hxp
    have hw_eq : weightInChart L (W.ρ k) p (T z) = weightInChart L (W.ρ k) i z := by
      rw [weightInChart, weightInChart, Set.indicator_of_mem hTz_mem, Set.indicator_of_mem hz.1,
        hsymm_Tz]
    have hz_eq : z = ei x := (ei.right_inv hz.1).symm
    have hTz_eq : T z = ep x := rfl
    have hω_tr := omegaTerm_trans L m u ρ p hρ htgt hdiff p i x hxp hxi
    have hs_tr := s.property.2 p i x hxp hxi
    have hadj := adjointTransition_eq_deriv_mul L m p i x hxp hxi
    have hsc_i : scalarCoord.symm z = L.chart i x := by
      rw [hz_eq]; exact scalarCoord.symm_apply_apply _
    have hsc_p : scalarCoord.symm (T z) = L.chart p x := by
      rw [hTz_eq]; exact scalarCoord.symm_apply_apply _
    rw [hw_eq, hsc_i, hsc_p, hs_tr, hadj]
    have hω_z : omegaTerm L m u ρ p i z = (L.transition p i x ^ m)⁻¹ *
        (omegaTerm L m u ρ p p (T z) * (starRingEnd ℂ) (deriv T z)) := by
      rw [hTz_eq, hz_eq]
      exact hω_tr
    rw [hω_z]
    have htr_ne : L.transition p i x ^ m ≠ 0 := pow_ne_zero m (L.transition_ne p i x hxp hxi)
    have hconj_mul : (starRingEnd ℂ) (deriv T z) * deriv T z = (Complex.normSq (deriv T z) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [Complex.real_smul]
    calc weightInChart L (W.ρ k) i z *
          ((L.transition p i x ^ m)⁻¹ * (omegaTerm L m u ρ p p (T z) * (starRingEnd ℂ) (deriv T z))) *
          (deriv (ep ∘ ei.symm) (ei x) * L.transition p i x ^ m * s.val p (L.chart p x))
        = ((L.transition p i x ^ m)⁻¹ * L.transition p i x ^ m) *
          ((starRingEnd ℂ) (deriv T z) * deriv T z) *
          (weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p p (T z) * s.val p (L.chart p x)) := by
            have hd_eq : deriv (ep ∘ ei.symm) (ei x) = deriv T z := by rw [← hz_eq]
            rw [hd_eq]; ring
      _ = (Complex.normSq (deriv T z) : ℂ) *
          (weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p p (T z) * s.val p (L.chart p x)) := by
            rw [inv_mul_cancel₀ htr_ne, one_mul, hconj_mul]
  unfold globalPair
  simp_rw [hterm]
  let Fk : W.pts → ℂ → ℂ := fun k w =>
    weightInChart L (W.ρ k) p w * omegaTerm L m u ρ p p w * s.val p (scalarCoord.symm w)
  -- Each `Fk k` is continuous with compact support inside `closedBall zp (ρ p)`.
  have hωp_eq : ∀ w : ℂ,
      (if w ∈ closedBall zp (ρ p) then omegaTerm L m u ρ p p w * s.val p (scalarCoord.symm w) else 0) =
      DbarDisk.dbar (fun ζ => scaledCutoff zp (ρ p) ζ *
        (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w := by
    intro w
    have hs_holo : ∀ ζ ∈ ball zp (2 * ρ p), DifferentiableAt ℂ (fun ξ => s.val p (scalarCoord.symm ξ)) ζ := by
      intro ζ hζ
      have hζt : scalarCoord.symm ζ ∈ (L.chart (p : M)).target :=
        htgt (ball_subset_closedBall hζ)
      exact ((s.property.1 p _ hζt).differentiableAt).comp ζ scalarCoord.symm.differentiableAt
    have hGp_holo : ∀ ζ ∈ ball zp (2 * ρ p), ζ ≠ zp →
        DifferentiableAt ℂ (fun ξ => u p (scalarCoord.symm ξ) * s.val p (scalarCoord.symm ξ)) ζ :=
      fun ζ hζ hne => (hdiff ζ hζ hne).mul (hs_holo ζ hζ)
    by_cases hwc : w ∈ closedBall zp (ρ p)
    · rw [if_pos hwc]
      have hw_ball : w ∈ ball zp (2 * ρ p) := closedBall_subset_ball (by linarith) hwc
      have hev_p : (fun ζ => singTerm L m u ρ p p (ep.symm ζ)) =ᶠ[𝓝 w]
          fun ζ => scaledCutoff zp (ρ p) ζ * u p (scalarCoord.symm ζ) := by
        filter_upwards [isOpen_ball.mem_nhds hw_ball] with ζ hζ
        have hζt : ζ ∈ ep.target := htgt (ball_subset_closedBall hζ)
        have hxp : ep.symm ζ ∈ (L.chart (p : M)).source := ep.map_target hζt
        rw [singTerm_of_mem L m u ρ p p _ hxp, trans_self L p _ hxp, one_pow, inv_one, one_mul,
          ep.right_inv hζt]
        have hsc : L.chart p (ep.symm ζ) = scalarCoord.symm ζ :=
          (L.chart p).right_inv (show scalarCoord.symm ζ ∈ (L.chart p).target from hζt)
        rw [hsc]
      unfold omegaTerm
      rw [DbarDisk.dbar_congr hev_p]
      rw [dbar_scaledCutoff_mul_eq hρ le_rfl hdiff w,
        dbar_scaledCutoff_mul_eq hρ le_rfl hGp_holo w]
      ring
    · rw [if_neg hwc]
      have hgt : ρ p < dist w zp := not_le.mp (by simpa [Metric.mem_closedBall] using hwc)
      rw [dbar_scaledCutoff_mul_eq hρ le_rfl hGp_holo w]
      have hdist : ρ p < ‖w - zp‖ := by simpa [dist_eq_norm] using hgt
      have hdiv : 1 ≤ Complex.normSq (w - zp) / (ρ p) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hρ), Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (w - zp)]
      rw [deriv_unitRadialProfile_eq_zero_of_ge hdiv]
      simp
  have hFk_eq : ∀ k : W.pts, ∀ w : ℂ, Fk k w =
      Complex.ofReal (W.ρ k (ep.symm w)) *
        DbarDisk.dbar (fun ζ => scaledCutoff zp (ρ p) ζ *
          (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w := by
    intro k w
    by_cases hwc : w ∈ closedBall zp (ρ p)
    · have hwt : w ∈ ep.target := htgt (closedBall_subset_closedBall (by linarith) hwc)
      dsimp only [Fk]
      rw [weightInChart, Set.indicator_of_mem hwt, mul_assoc, ← hωp_eq w, if_pos hwc]
    · have h0 : DbarDisk.dbar (fun ζ => scaledCutoff zp (ρ p) ζ *
          (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w = 0 := by
        rw [← hωp_eq w, if_neg hwc]
      rw [h0, mul_zero]
      by_cases hwt : w ∈ ep.target
      · have hnd : ep.symm w ∉ singDisk L ρ p := by
          rintro ⟨ζ, hζ, heq⟩
          apply hwc
          have hζt : ζ ∈ ep.target := htgt (closedBall_subset_closedBall (by linarith) hζ)
          have hweq : ζ = w := by
            calc ζ = ep (ep.symm ζ) := (ep.right_inv hζt).symm
              _ = ep (ep.symm w) := by rw [heq]
              _ = w := ep.right_inv hwt
          rwa [← hweq]
        dsimp only [Fk]
        rw [omegaTerm_zero_off_singDisk L m u ρ p hρ htgt p hwt hnd]
        ring
      · dsimp only [Fk]
        rw [weightInChart, Set.indicator_of_notMem hwt]
        ring
  have hs_holo : ∀ ζ ∈ ball zp (2 * ρ p), DifferentiableAt ℂ (fun ξ => s.val p (scalarCoord.symm ξ)) ζ := by
    intro ζ hζ
    have hζt : scalarCoord.symm ζ ∈ (L.chart (p : M)).target := htgt (ball_subset_closedBall hζ)
    exact ((s.property.1 p _ hζt).differentiableAt).comp ζ scalarCoord.symm.differentiableAt
  have hGp_holo : ∀ ζ ∈ ball zp (2 * ρ p), ζ ≠ zp →
      DifferentiableAt ℂ (fun ξ => u p (scalarCoord.symm ξ) * s.val p (scalarCoord.symm ξ)) ζ :=
    fun ζ hζ hne => (hdiff ζ hζ hne).mul (hs_holo ζ hζ)
  let Bp := DbarDisk.dbar (fun ζ => scaledCutoff zp (ρ p) ζ *
    (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ)))
  have hBp_cont : Continuous Bp := (contDiff_dbar_scaledCutoff_mul hρ le_rfl hGp_holo).continuous
  have hBp_supp : HasCompactSupport Bp := hasCompactSupport_dbar_scaledCutoff_mul hρ le_rfl hGp_holo
  have hFk_int : ∀ k : W.pts, Integrable (Fk k) volume := by
    intro k
    have hFk_cont : Continuous (Fk k) := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hwt : w ∈ ep.target
      · have hx : ep.symm w ∈ (L.chart (p : M)).source := ep.map_target hwt
        have hsm := W.smooth k p (ep.symm w) hx
        have hcoord : L.chart p (ep.symm w) = scalarCoord.symm w :=
          (L.chart p).right_inv (show scalarCoord.symm w ∈ (L.chart p).target from hwt)
        rw [hcoord] at hsm
        have hρ_cont : ContinuousAt (fun ζ => Complex.ofReal (W.ρ k (ep.symm ζ))) w :=
          (Complex.ofRealCLM.contDiff.contDiffAt.comp w
            (hsm.comp w ((scalarCoord.symm.analyticAt w).contDiffAt.restrict_scalars ℝ))).continuousAt
        exact (hρ_cont.mul hBp_cont.continuousAt).congr (Eventually.of_forall fun ζ => (hFk_eq k ζ).symm)
      · have hw_out : w ∉ closedBall zp (ρ p) :=
          fun h => hwt (htgt (closedBall_subset_closedBall (by linarith) h))
        refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw_out] with ζ hζ
        rw [hFk_eq k ζ, ← hωp_eq ζ, if_neg hζ, mul_zero]
    have hFk_supp : HasCompactSupport (Fk k) := by
      refine HasCompactSupport.intro (isCompact_closedBall zp (ρ p)) fun ζ hζ => ?_
      rw [hFk_eq k ζ, ← hωp_eq ζ, if_neg hζ, mul_zero]
    exact hFk_cont.integrable_of_hasCompactSupport hFk_supp
  change (∑ k : W.pts, ∫ w : ℂ, Fk k w) = ∫ w : ℂ, Bp w
  rw [← MeasureTheory.integral_finset_sum Finset.univ (fun k _ => hFk_int k)]
  congr 1; funext w
  simp_rw [hFk_eq _ w]
  rw [← Finset.sum_mul]
  have hsum1 : (∑ k : W.pts, Complex.ofReal (W.ρ k (ep.symm w))) = 1 := by
    exact_mod_cast W.sum_one (ep.symm w)
  rw [hsum1, one_mul]

/-- **Step 1 Main Theorem**: Annulus cutoff desingularization `u = u_reg + u_sing` producing a
globally smooth `u_reg` in `frame` and a globally smooth `(0,1)`-form `ω : Smooth01Form L m`
whose global pairing vanishes against every `s : GlobalSection L (adjointTransition L m)`. -/
theorem desingularize_and_pair_zero {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ) (u : M → Coordinates 1 → ℂ)
    (hframe : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x))
    (hsmooth : ∀ i x, x ∈ (L.chart i).source → D x = 0 → ContDiffAt ℝ ∞ (u i) (L.chart i x))
    (hpunc : ∀ p : D.support, ∀ᶠ z in 𝓝[≠] (L.chart p p), DifferentiableAt ℂ (u p) z)
    (hann : ∀ s : GlobalSection L (adjointTransition L m), ∃ R : D.support → ℝ, (∀ p, 0 < R p) ∧
      ∀ r : D.support → ℝ, (∀ p, 0 < r p ∧ r p ≤ R p) →
        (∑ p : D.support, ∮ z in C((L.chart p p) 0, r p),
          u p (fun _ => z) * s.val p (fun _ => z)) = 0) :
    ∃ (u_reg : M → Coordinates 1 → ℂ) (om : Smooth01Form L m),
      (∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u_reg j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u_reg i (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (u_reg i) (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → D x = 0 →
        DbarDisk.dbar (fun w : ℂ => u i (fun _ => w) - u_reg i (fun _ => w)) (scalarChart L i x) =
          om.val i (scalarChart L i x)) ∧
      (∀ (W : WeightSystem L) (s : GlobalSection L (adjointTransition L m)),
        globalPair L W om.val s = 0) := by
  classical
  obtain ⟨ρ, hρ, htgt, hexcl, hdiff⟩ := exists_isolating_radii L D u hpunc
  let u_reg_pt : M → M → ℂ := fun i x =>
    if D x = 0 then u i (L.chart i x) - ∑ p : D.support, singTerm L m u ρ p i x else 0
  let u_reg : M → Coordinates 1 → ℂ := fun i z => u_reg_pt i ((L.chart i).symm z)
  let om : Smooth01Form L m := {
    val := fun i z => ∑ p : D.support, omegaTerm L m u ρ p i z
    smooth := fun i => ContDiffOn.sum fun p _ =>
      omegaTerm_smooth L m u ρ p (hρ p) (htgt p) (hdiff p) i
    trans := fun i j x hi hj => by
      simp_rw [omegaTerm_trans L m u ρ _ (hρ _) (htgt _) (hdiff _) i j x hi hj]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
  }
  refine ⟨u_reg, om, ?_, ?_, ?_, ?_⟩
  · -- `frame u_reg`
    intro i j x hi hj
    dsimp only [u_reg, u_reg_pt]
    rw [(L.chart i).left_inv hi, (L.chart j).left_inv hj]
    by_cases hDx : D x = 0
    · rw [if_pos hDx, if_pos hDx, hframe i j x hi hj, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => singTerm_glue L m u ρ p i j x hi hj
    · rw [if_neg hDx, if_neg hDx, mul_zero]
  · -- `ContDiffAt ℝ ∞ (u_reg i) (L.chart i x)` for ALL `x ∈ (L.chart i).source`
    intro i x hi
    let ei := L.chart i
    have hcont : Tendsto ei.symm (𝓝 (ei x)) (𝓝 x) := ei.tendsto_symm hi
    by_cases hDx : D x = 0
    · have hopen_free : IsOpen ((D.support : Set M)ᶜ) :=
        D.support.finite_toSet.isClosed.isOpen_compl
      have hx_free : x ∈ (D.support : Set M)ᶜ := by simpa [Finsupp.mem_support_iff] using hDx
      have hsm_sum : ContDiffAt ℝ ∞
          (fun z => u i z - ∑ p : D.support, singTerm L m u ρ p i (ei.symm z)) (ei x) :=
        (hsmooth i x hi hDx).sub (ContDiffAt.sum fun p _ =>
          singTerm_smooth_away L m u ρ p (hρ p) (htgt p) (hdiff p) i x hi
            (fun heq => (Finsupp.mem_support_iff.mp p.property) (heq ▸ hDx)))
      refine hsm_sum.congr_of_eventuallyEq ?_
      filter_upwards [ei.open_target.mem_nhds (ei.map_source hi),
        hcont.eventually (hopen_free.mem_nhds hx_free)] with z hzt hzf
      have hDy : D (ei.symm z) = 0 := by simpa [Finsupp.mem_support_iff] using hzf
      dsimp only [u_reg, u_reg_pt]
      rw [if_pos hDy, ei.right_inv hzt]
    · -- `x ∈ D.support`: `u_reg i` vanishes identically on a neighborhood of `ei x`!
      let q : D.support := ⟨x, Finsupp.mem_support_iff.mpr hDx⟩
      let eqc := scalarChart L q
      have hother : ∀ p : D.support, p ≠ q → (q : M) ∉ singDisk L ρ p := by
        rintro p hpq ⟨w, hw, heq⟩
        have hw2 : w ∈ closedBall (scalarChart L p p) (2 * ρ p) :=
          closedBall_subset_closedBall (by linarith [hρ p]) hw
        exact hpq (hexcl p w hw2 q heq).symm
      have hzp : ∀ p : D.support, ∀ᶠ z in 𝓝 (ei x), p ≠ q → singTerm L m u ρ p i (ei.symm z) = 0 := by
        intro p
        by_cases hpq : p = q
        · exact Eventually.of_forall fun _ h => (h hpq).elim
        · filter_upwards [hcont.eventually
            ((isClosed_singDisk L ρ p (hρ p) (htgt p)).isOpen_compl.mem_nhds (hother p hpq))]
            with z hz _
          exact singTerm_eq_zero_of_notMem L m u ρ p (hρ p) i _ hz
      let Wq : Set M := eqc.source ∩ eqc ⁻¹' ball (eqc q) (ρ q / 2)
      have hWq : IsOpen Wq := eqc.isOpen_inter_preimage isOpen_ball
      have hqW : (q : M) ∈ Wq := ⟨L.mem_source q, mem_ball_self (half_pos (hρ q))⟩
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr hzp, ei.open_target.mem_nhds (ei.map_source hi),
        hcont.eventually (hWq.mem_nhds hqW)] with z hp0 hzt hzW
      let y := ei.symm z
      dsimp only [u_reg, u_reg_pt]
      by_cases hDy : D y = 0
      · rw [if_pos hDy, Finset.sum_eq_single q (fun p _ hne => hp0 p hne) (by simp)]
        have hyi : y ∈ (L.chart i).source := ei.map_target hzt
        have hyq : y ∈ (L.chart (q : M)).source := hzW.1
        have hcut : scaledCutoff (eqc q) (ρ q) (eqc y) = 1 :=
          scaledCutoff_eq_one (hρ q) (ball_subset_closedBall hzW.2)
        rw [singTerm_of_mem L m u ρ q i y hyq, hcut, mul_one, ← hframe q i y hyq hyi,
          ei.right_inv hzt, sub_self]
      · rw [if_neg hDy]
  · -- `dbar (u i - u_reg i) = ω i` off `D.support`
    intro i x hi hDx
    let ei := scalarChart L i
    let w₀ := ei x
    have hw₀ : w₀ ∈ ei.target := ei.map_source hi
    have hopen_free : IsOpen ((D.support : Set M)ᶜ) :=
      D.support.finite_toSet.isClosed.isOpen_compl
    have hx_free : x ∈ (D.support : Set M)ᶜ := by simpa [Finsupp.mem_support_iff] using hDx
    have hcont : Tendsto ei.symm (𝓝 w₀) (𝓝 x) := by
      have hc := (ei.continuousOn_symm.continuousAt (ei.open_target.mem_nhds hw₀)).tendsto
      rwa [ei.left_inv hi] at hc
    have hev : (fun w : ℂ => u i (fun _ => w) - u_reg i (fun _ => w)) =ᶠ[𝓝 w₀]
        fun w : ℂ => ∑ p : D.support, singTerm L m u ρ p i (ei.symm w) := by
      filter_upwards [ei.open_target.mem_nhds hw₀,
        hcont.eventually (hopen_free.mem_nhds hx_free)] with w hwt hwf
      have hDy : D (ei.symm w) = 0 := by simpa [Finsupp.mem_support_iff] using hwf
      have hsc : (fun _ : Fin 1 => w) = scalarCoord.symm w := rfl
      have hchart : L.chart i (ei.symm w) = (fun _ : Fin 1 => w) :=
        (L.chart i).right_inv (show scalarCoord.symm w ∈ (L.chart i).target from hwt)
      dsimp only [u_reg, u_reg_pt]
      change u i (fun _ => w) -
        (if D (ei.symm w) = 0 then u i (L.chart i (ei.symm w)) -
          ∑ p : D.support, singTerm L m u ρ p i (ei.symm w) else 0) = _
      rw [if_pos hDy, hchart]
      ring
    rw [DbarDisk.dbar_congr hev]
    have hdiff_p : ∀ p ∈ (Finset.univ : Finset D.support),
        DifferentiableAt ℝ (fun w : ℂ => singTerm L m u ρ p i (ei.symm w)) w₀ := by
      intro p _
      have hxp : x ≠ p := fun heq => (Finsupp.mem_support_iff.mp p.property) (heq ▸ hDx)
      have hsm := singTerm_smooth_away L m u ρ p (hρ p) (htgt p) (hdiff p) i x hi hxp
      have hcoord : L.chart i x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at hsm
      exact (hsm.comp w₀ ((scalarCoord.symm.analyticAt w₀).contDiffAt.restrict_scalars ℝ)).differentiableAt
        (by simp)
    rw [DbarDisk.dbar_fun_sum hdiff_p]
    rfl
  · -- `globalPair L W om.val s = 0`
    intro W s
    -- Pull `∑ p : D.support` out of `globalPair`
    have hsum_pair : globalPair L W om.val s =
        ∑ p : D.support, globalPair L W (omegaTerm L m u ρ p) s := by
      unfold globalPair
      have hinner : ∀ k : W.pts,
          (∫ z : ℂ, weightInChart L (W.ρ k) (W.idx k) z * om.val (W.idx k) z *
            s.val (W.idx k) (scalarCoord.symm z)) =
          ∑ p : D.support, ∫ z : ℂ, weightInChart L (W.ρ k) (W.idx k) z *
            omegaTerm L m u ρ p (W.idx k) z * s.val (W.idx k) (scalarCoord.symm z) := by
        intro k
        let i := W.idx k
        have hw_cont : Continuous (weightInChart L (W.ρ k) i) :=
          (contDiff_weightInChart L (W.supp k) (W.smooth k i)).continuous
        have hw_supp : HasCompactSupport (weightInChart L (W.ρ k) i) :=
          hasCompactSupport_weightInChart L (W.supp k)
        have hint : ∀ p : D.support, Integrable (fun z : ℂ =>
            weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
              s.val i (scalarCoord.symm z)) volume := by
          intro p
          have hcont_p : Continuous (fun z : ℂ =>
              weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
                s.val i (scalarCoord.symm z)) := by
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hzt : z ∈ (scalarChart L i).target
            · have h1 := hw_cont.continuousAt (x := z)
              have h2 := ((omegaTerm_smooth L m u ρ p (hρ p) (htgt p) (hdiff p) i).contDiffAt
                ((scalarChart L i).open_target.mem_nhds hzt)).continuousAt
              have h3 : ContinuousAt (fun ζ => s.val i (scalarCoord.symm ζ)) z :=
                ((s.property.1 i _ hzt).continuousAt).comp (scalarCoord.symm.continuousAt (x := z))
              exact (h1.mul h2).mul h3
            · have hK : IsCompact ((scalarChart L i) '' tsupport (W.ρ k)) :=
                (isClosed_tsupport (W.ρ k)).isCompact.image_of_continuousOn
                  ((scalarChart L i).continuousOn.mono (W.supp k))
              have hzK : z ∉ (scalarChart L i) '' tsupport (W.ρ k) := by
                rintro ⟨y, hy, rfl⟩
                exact hzt ((scalarChart L i).map_source (W.supp k hy))
              refine (continuousAt_const (y := (0 : ℂ))).congr ?_
              filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with ζ hζ
              by_cases hζt : ζ ∈ (scalarChart L i).target
              · have hnot : (scalarChart L i).symm ζ ∉ tsupport (W.ρ k) :=
                  fun hm => hζ ⟨_, hm, (scalarChart L i).right_inv hζt⟩
                rw [weightInChart, Set.indicator_of_mem hζt,
                  image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
                ring
              · rw [weightInChart, Set.indicator_of_notMem hζt]
                ring
          have hsupp_p : HasCompactSupport (fun z : ℂ =>
              weightInChart L (W.ρ k) i z * omegaTerm L m u ρ p i z *
                s.val i (scalarCoord.symm z)) := by
            refine HasCompactSupport.intro hw_supp.isCompact fun z hz => ?_
            rw [image_eq_zero_of_notMem_tsupport hz]
            ring
          exact hcont_p.integrable_of_hasCompactSupport hsupp_p
        have hfun : (fun z : ℂ => weightInChart L (W.ρ k) i z * om.val i z *
            s.val i (scalarCoord.symm z)) =
            fun z : ℂ => ∑ p : D.support, (weightInChart L (W.ρ k) i z *
              omegaTerm L m u ρ p i z * s.val i (scalarCoord.symm z)) := by
          funext z
          dsimp only [om]
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfun, MeasureTheory.integral_finset_sum Finset.univ (fun p _ => hint p)]
      simp_rw [hinner]
      exact Finset.sum_comm
    rw [hsum_pair]
    simp_rw [globalPair_omegaTerm_eq L m u ρ _ (hρ _) (htgt _) (hdiff _) W s]
    obtain ⟨R, hR, hR_circ⟩ := hann s
    let r₀ : D.support → ℝ := fun p => min (ρ p) (R p)
    have hr₀_pos : ∀ p, 0 < r₀ p := fun p => lt_min (hρ p) (hR p)
    have hr₀_le_ρ : ∀ p, r₀ p ≤ ρ p := fun p => min_le_left _ _
    have hr₀_le_R : ∀ p, r₀ p ≤ R p := fun p => min_le_right _ _
    have hGp_holo : ∀ p : D.support, ∀ w ∈ ball (scalarChart L p p) (2 * ρ p),
        w ≠ scalarChart L p p →
        DifferentiableAt ℂ (fun ζ => u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ)) w := by
      intro p w hw hne
      have hwt : scalarCoord.symm w ∈ (L.chart (p : M)).target :=
        htgt p (ball_subset_closedBall hw)
      exact (hdiff p w hw hne).mul
        (((s.property.1 p _ hwt).differentiableAt).comp w scalarCoord.symm.differentiableAt)
    have hshrink : ∀ p : D.support,
        (∫ w : ℂ, DbarDisk.dbar (fun ζ => scaledCutoff (scalarChart L p p) (ρ p) ζ *
          (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w) =
        ∫ w : ℂ, DbarDisk.dbar (fun ζ => scaledCutoff (scalarChart L p p) (r₀ p) ζ *
          (u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ))) w :=
      fun p => integral_dbar_scaledCutoff_eq (hr₀_pos p) (hr₀_le_ρ p) le_rfl (hGp_holo p)
    simp_rw [hshrink]
    refine sum_integral_dbar_scaledCutoff_eq_zero (ι := D.support)
      (fun p : D.support => scalarChart L p p) ρ r₀
      hr₀_pos hr₀_le_ρ
      (fun p ζ => u p (scalarCoord.symm ζ) * s.val p (scalarCoord.symm ζ)) hGp_holo ?_
    intro t ht0 ht1
    exact hR_circ (fun p => t * r₀ p) (fun p => ⟨mul_pos ht0 (hr₀_pos p),
      (mul_le_of_le_one_left (hr₀_pos p).le ht1).trans (hr₀_le_R p)⟩)

end
end FujitaStep1

namespace FujitaStep2
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame FujitaStep1 Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-! ### Part 2A: Banach Finite-Codimension Splitting & Continuous Separating Functional -/

/-- If `δ : G →L[ℂ] Q` between `ℂ`-Banach spaces has finite-dimensional cokernel
`Q ⧸ δ.toLinearMap.range`, then for any `Z ∉ δ.toLinearMap.range` there exists a continuous
linear functional `Λ : Q →L[ℂ] ℂ` vanishing on `range δ` with `Λ Z ≠ 0`. -/
theorem exists_clm_vanishing_on_range_of_finiteCodim
    {G Q : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (δ : G →L[ℂ] Q) [FiniteDimensional ℂ (Q ⧸ δ.toLinearMap.range)]
    {Z : Q} (hZ : Z ∉ δ.toLinearMap.range) :
    ∃ Λ : Q →L[ℂ] ℂ, (∀ g : G, Λ (δ g) = 0) ∧ Λ Z ≠ 0 := by
  classical
  let K : Submodule ℂ G := LinearMap.ker δ.toLinearMap
  have hK_closed : IsClosed (K : Set G) := by
    change IsClosed (δ ⁻¹' ({0} : Set Q))
    exact isClosed_singleton.preimage δ.continuous
  letI : IsClosed (K.toAddSubgroup : Set G) := hK_closed
  letI : IsClosed (K : Set G) := hK_closed
  let δ_lin : (G ⧸ K) →ₗ[ℂ] Q := K.liftQ δ.toLinearMap le_rfl
  have hδ_bd : ∀ u : G ⧸ K, ‖δ_lin u‖ ≤ (2 * ‖δ‖) * ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      obtain ⟨y, hy_mk, hy_norm⟩ := Submodule.Quotient.norm_mk_lt u hupos
      have heq : δ_lin u = δ y := by
        rw [← hy_mk]
        rfl
      rw [heq]
      calc ‖δ y‖ ≤ ‖δ‖ * ‖y‖ := δ.le_opNorm y
        _ ≤ ‖δ‖ * (2 * ‖u‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg δ)
            linarith
        _ = (2 * ‖δ‖) * ‖u‖ := by ring
  let δ_bar : (G ⧸ K) →L[ℂ] Q := δ_lin.mkContinuous (2 * ‖δ‖) hδ_bd
  have hδ_bar_mk : ∀ g : G, δ_bar (K.mkQ g) = δ g := fun _ => rfl
  let R : Submodule ℂ Q := δ.toLinearMap.range
  let d : ℕ := Module.finrank ℂ (Q ⧸ R)
  let b : Module.Basis (Fin d) ℂ (Q ⧸ R) := Module.finBasis ℂ (Q ⧸ R)
  choose v hv using fun k : Fin d => Submodule.Quotient.mk_surjective R (b k)
  let σ₁ : (Fin d → ℂ) →L[ℂ] Q :=
    ∑ k : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).smulRight (v k)
  have hσ_mkQ : ∀ c : Fin d → ℂ, R.mkQ (σ₁ c) = b.equivFun.symm c := by
    intro c
    dsimp only [σ₁]
    rw [ContinuousLinearMap.sum_apply, map_sum, b.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_smul]
    congr 1
    exact hv k
  let Ψ : ((G ⧸ K) × (Fin d → ℂ)) →L[ℂ] Q :=
    δ_bar.comp (ContinuousLinearMap.fst ℂ (G ⧸ K) (Fin d → ℂ)) +
      σ₁.comp (ContinuousLinearMap.snd ℂ (G ⧸ K) (Fin d → ℂ))
  have hΨ_apply : ∀ (u : G ⧸ K) (c : Fin d → ℂ), Ψ (u, c) = δ_bar u + σ₁ c := fun _ _ => rfl
  have hΨ_inj : Function.Injective Ψ := by
    change Function.Injective Ψ.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨u, c⟩ hker
    rw [Submodule.mem_bot]
    change Ψ (u, c) = 0 at hker
    rw [hΨ_apply] at hker
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective K u
    have hmk0 : R.mkQ (δ_bar (Submodule.Quotient.mk g)) = 0 := by
      change R.mkQ (δ g) = 0
      exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨g, rfl⟩
    have hq := congrArg R.mkQ hker
    rw [map_add, hmk0, zero_add, hσ_mkQ, map_zero] at hq
    have hc0 : c = 0 := b.equivFun.symm.injective (hq.trans (map_zero _).symm)
    subst hc0
    rw [map_zero, add_zero] at hker
    have hgK : g ∈ K := hker
    have hu0 : (Submodule.Quotient.mk g : G ⧸ K) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hgK
    exact Prod.ext hu0 rfl
  have hΨ_surj : Function.Surjective Ψ := by
    intro q
    let c : Fin d → ℂ := b.equivFun (R.mkQ q)
    have hdiff_R : q - σ₁ c ∈ R := by
      rw [← Submodule.Quotient.mk_eq_zero R]
      change R.mkQ (q - σ₁ c) = 0
      rw [map_sub, hσ_mkQ, LinearEquiv.symm_apply_apply, sub_self]
    obtain ⟨g, hg⟩ := hdiff_R
    refine ⟨(K.mkQ g, c), ?_⟩
    rw [hΨ_apply, hδ_bar_mk]
    change δ g = q - σ₁ c at hg
    rw [hg, sub_add_cancel]
  let E : ((G ⧸ K) × (Fin d → ℂ)) ≃L[ℂ] Q :=
    ContinuousLinearEquiv.ofBijective Ψ
      (LinearMap.ker_eq_bot.mpr hΨ_inj) (LinearMap.range_eq_top.mpr hΨ_surj)
  have hE_apply : ∀ p : (G ⧸ K) × (Fin d → ℂ), E p = Ψ p := fun _ => rfl
  let π₂ : Q →L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearMap.snd ℂ (G ⧸ K) (Fin d → ℂ)).comp E.symm.toContinuousLinearMap
  have hπ₂_range : ∀ g : G, π₂ (δ g) = 0 := by
    intro g
    have hE : E (K.mkQ g, 0) = δ g := by
      rw [hE_apply, hΨ_apply, hδ_bar_mk, map_zero, add_zero]
    have hEsymm : E.symm (δ g) = (K.mkQ g, 0) := E.symm_apply_eq.mpr hE.symm
    change (E.symm (δ g)).2 = 0
    rw [hEsymm]
  have hπ₂_Z : π₂ Z ≠ 0 := by
    intro h0
    apply hZ
    have hpair : E.symm Z = ((E.symm Z).1, 0) := Prod.ext rfl h0
    have hEZ : Z = E ((E.symm Z).1, 0) := by
      rw [← hpair, E.apply_symm_apply]
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective K (E.symm Z).1
    refine ⟨g, ?_⟩
    change δ g = Z
    rw [hEZ, hE_apply, hΨ_apply, ← hg, map_zero, add_zero]
    rfl
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hπ₂_Z
  let Λ : Q →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).comp π₂
  refine ⟨Λ, fun g => ?_, hk⟩
  change (π₂ (δ g)) k = 0
  rw [hπ₂_range g]
  rfl

/-! ### Part 2B: 4-Scale Concentric Coordinate-Disk Cover of `M` -/

/-- A finite 4-scale concentric coordinate-disk cover of a compact complex curve `M`. -/
structure CurveDiskCover {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) where
  pts : Finset M
  r : pts → ℝ
  hr : ∀ a : pts, 0 < r a
  hball : ∀ a : pts, closedBall (scalarChart L a a) (4 * r a) ⊆ (scalarChart L a).target
  hcov : ∀ x : M, ∃ a : pts,
    x ∈ (L.chart (a : M)).source ∩ (scalarChart L a) ⁻¹' ball (scalarChart L a a) (1 * r a)

namespace CurveDiskCover

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] {L : HolomorphicLineBundle 1 M}

def U (C : CurveDiskCover L) (t : ℝ) (a : C.pts) : Set M :=
  (L.chart (a : M)).source ∩ (scalarChart L a) ⁻¹' ball (scalarChart L a a) (t * C.r a)

def Dclosed (C : CurveDiskCover L) (t : ℝ) (a : C.pts) : Set M :=
  (scalarChart L a).symm '' closedBall (scalarChart L a a) (t * C.r a)

lemma U_open (C : CurveDiskCover L) (t : ℝ) (a : C.pts) : IsOpen (C.U t a) :=
  (scalarChart L a).isOpen_inter_preimage isOpen_ball

lemma U_fits (C : CurveDiskCover L) (t : ℝ) (a : C.pts) :
    C.U t a ⊆ (L.chart (a : M)).source :=
  inter_subset_left

lemma U_mono (C : CurveDiskCover L) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (a : C.pts) :
    C.U t₁ a ⊆ C.U t₂ a :=
  fun _ hx => ⟨hx.1, ball_subset_ball (mul_le_mul_of_nonneg_right hle (C.hr a).le) hx.2⟩

lemma closedBall_subset_target (C : CurveDiskCover L) {t : ℝ} (ht : t ≤ 4) (a : C.pts) :
    closedBall (scalarChart L a a) (t * C.r a) ⊆ (scalarChart L a).target :=
  (closedBall_subset_closedBall (by nlinarith [C.hr a])).trans (C.hball a)

lemma isClosed_Dclosed (C : CurveDiskCover L) {t : ℝ} (ht : t ≤ 4) (a : C.pts) :
    IsClosed (C.Dclosed t a) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    ((scalarChart L a).continuousOn_symm.mono (C.closedBall_subset_target ht a))).isClosed

lemma Dclosed_subset_source (C : CurveDiskCover L) {t : ℝ} (ht : t ≤ 4) (a : C.pts) :
    C.Dclosed t a ⊆ (L.chart (a : M)).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (scalarChart L a).map_target (C.closedBall_subset_target ht a hz)

lemma U_subset_Dclosed (C : CurveDiskCover L) (t : ℝ) (a : C.pts) :
    C.U t a ⊆ C.Dclosed t a :=
  fun x hx => ⟨scalarChart L a x, ball_subset_closedBall hx.2, (scalarChart L a).left_inv hx.1⟩

lemma closure_U_subset_Dclosed (C : CurveDiskCover L) {t : ℝ} (ht : t ≤ 4) (a : C.pts) :
    closure (C.U t a) ⊆ C.Dclosed t a :=
  closure_minimal (C.U_subset_Dclosed t a) (C.isClosed_Dclosed ht a)

lemma Dclosed_subset_U (C : CurveDiskCover L) {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ 4)
    (a : C.pts) : C.Dclosed t₁ a ⊆ C.U t₂ a := by
  rintro _ ⟨z, hz, rfl⟩
  have hzt : z ∈ (scalarChart L a).target := C.closedBall_subset_target (hlt.le.trans ht₂) a hz
  refine ⟨(scalarChart L a).map_target hzt, ?_⟩
  change scalarChart L a ((scalarChart L a).symm z) ∈ ball (scalarChart L a a) (t₂ * C.r a)
  rw [(scalarChart L a).right_inv hzt]
  exact closedBall_subset_ball (mul_lt_mul_of_pos_right hlt (C.hr a)) hz

lemma closure_U_subset (C : CurveDiskCover L) {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ 4)
    (a : C.pts) : closure (C.U t₁ a) ⊆ C.U t₂ a :=
  (C.closure_U_subset_Dclosed (hlt.le.trans ht₂) a).trans (C.Dclosed_subset_U hlt ht₂ a)

lemma complete_cocycles [CompactSpace M] (C : CurveDiskCover L) (m : ℕ) (t : ℝ) :
    CompleteSpace (boundedCocycles L m Subtype.val (C.U t)) :=
  cocycle_complete L m Subtype.val (C.U t) (C.U_open t) (C.U_fits t)

lemma complete_graph [CompactSpace M] (C : CurveDiskCover L) (m : ℕ) (t : ℝ) :
    CompleteSpace (differenceGraph L m Subtype.val (C.U t)) :=
  graph_complete L m Subtype.val (C.U t) (C.U_open t) (C.U_fits t)

theorem finite_cohomology_U1 [CompactSpace M] (C : CurveDiskCover L) (m : ℕ) :
    FiniteDimensional ℂ (boundedCocycles L m Subtype.val (C.U 1) ⧸
      (differenceMap L m Subtype.val (C.U 1)).toLinearMap.range) := by
  let K : C.pts × C.pts → Set M := fun i => closure (C.U 1 i.1) ∩ closure (C.U 1 i.2)
  have hKW : ∀ i : C.pts × C.pts, K i ⊆ C.U 2 i.1 ∩ C.U 2 i.2 := fun i _ hx =>
    ⟨C.closure_U_subset (by norm_num) (by norm_num) i.1 hx.1,
     C.closure_U_subset (by norm_num) (by norm_num) i.2 hx.2⟩
  have himc : ∀ i : C.pts × C.pts, IsCompact ((scalarChart L (i.2 : M)) '' K i) := fun i =>
    ((isClosed_closure.inter isClosed_closure).isCompact).image_of_continuousOn
      ((scalarChart L (i.2 : M)).continuousOn.mono fun _ hx => (hKW i hx).2.1)
  have hsubK : ∀ i : C.pts × C.pts,
      closure (chartOverlap L Subtype.val (C.U 1) i) ⊆ (scalarChart L (i.2 : M)) '' K i :=
    fun i => closure_minimal (image_mono (inter_subset_inter subset_closure subset_closure))
      (himc i).isClosed
  exact finite_bounded_cohomology L m Subtype.val (C.U 1) (C.U 2) (C.U_open 1) (C.U_open 2)
    (C.U_mono (by norm_num)) C.hcov
    (fun a => scalarChart L a a) (fun a => 3 * C.r a) (fun a => by positivity [C.hr a])
    (fun a => ball_subset_closedBall.trans (C.closedBall_subset_target (by norm_num) a))
    (fun a => C.closure_U_subset (by norm_num) (by norm_num) a)
    (fun i => (himc i).of_isClosed_subset isClosed_closure (hsubK i))
    (fun i => (hsubK i).trans (image_mono (hKW i)))

end CurveDiskCover

theorem exists_curveDiskCover {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) : Nonempty (CurveDiskCover L) := by
  classical
  have hrad : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      closedBall (scalarChart L x x) (4 * r) ⊆ (scalarChart L x).target := by
    intro x
    have hmem : scalarChart L x x ∈ (scalarChart L x).target :=
      (scalarChart L x).map_source (L.mem_source x)
    obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp ((scalarChart L x).open_target.mem_nhds hmem)
    exact ⟨d / 5, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose r hr hball using hrad
  let U1 : M → Set M := fun x =>
    (L.chart x).source ∩ (scalarChart L x) ⁻¹' ball (scalarChart L x x) (1 * r x)
  have hopen : ∀ x : M, IsOpen (U1 x) := fun x =>
    (scalarChart L x).isOpen_inter_preimage isOpen_ball
  have hall : (univ : Set M) ⊆ ⋃ x, U1 x := fun x _ =>
    mem_iUnion.mpr ⟨x, L.mem_source x, mem_ball_self (by linarith [hr x])⟩
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover U1 hopen hall
  refine ⟨⟨pts, fun a => r a, fun a => hr a, fun a => hball a, ?_⟩⟩
  intro x
  obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hpts (mem_univ x))
  exact ⟨⟨a, ha⟩, hx⟩

/-- A finite shrunk chart atlas `I₀` covering `M` together with a 4-scale concentric disk cover `C`
fine enough that whenever `i ∈ I₀`, `x₀` lies in the `(3/2) * R₀ i`-ball of chart `i`, and
`x₀ ∈ C.Dclosed 3 b`, the entire outer closed disk `C.Dclosed 4 b` lies inside `(L.chart i).source`. -/
structure AdaptedAtlasCover {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) where
  I₀ : Finset M
  R₀ : I₀ → ℝ
  hR₀ : ∀ i : I₀, 0 < R₀ i
  hR₀_ball : ∀ i : I₀, closedBall (scalarChart L i i) (2 * R₀ i) ⊆ (scalarChart L i).target
  hI₀_cov : ∀ x : M, ∃ i : I₀,
    x ∈ (L.chart (i : M)).source ∩ (scalarChart L i) ⁻¹' ball (scalarChart L i i) (R₀ i)
  C : CurveDiskCover L
  hadapt : ∀ (i : I₀) (b : C.pts) (x₀ : M),
    x₀ ∈ (L.chart (i : M)).source ∩
      (scalarChart L i) ⁻¹' ball (scalarChart L i i) ((3 / 2 : ℝ) * R₀ i) →
    x₀ ∈ C.Dclosed 3 b →
    C.Dclosed 4 b ⊆ (L.chart (i : M)).source

theorem exists_adaptedAtlasCover {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) : Nonempty (AdaptedAtlasCover L) := by
  classical
  have hrad0 : ∀ x : M, ∃ R : ℝ, 0 < R ∧
      closedBall (scalarChart L x x) (2 * R) ⊆ (scalarChart L x).target := by
    intro x
    have hmem : scalarChart L x x ∈ (scalarChart L x).target :=
      (scalarChart L x).map_source (L.mem_source x)
    obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp ((scalarChart L x).open_target.mem_nhds hmem)
    exact ⟨d / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose R_all hR_all hR_ball_all using hrad0
  let V0 : M → Set M := fun x =>
    (L.chart x).source ∩ (scalarChart L x) ⁻¹' ball (scalarChart L x x) (R_all x)
  have hV0_open : ∀ x : M, IsOpen (V0 x) := fun x =>
    (scalarChart L x).isOpen_inter_preimage isOpen_ball
  have hV0_cov : (univ : Set M) ⊆ ⋃ x, V0 x := fun x _ =>
    mem_iUnion.mpr ⟨x, L.mem_source x, mem_ball_self (hR_all x)⟩
  obtain ⟨I₀, hI₀⟩ := isCompact_univ.elim_finite_subcover V0 hV0_open hV0_cov
  let R₀ : I₀ → ℝ := fun i => R_all i
  let K_mid : I₀ → Set M := fun i =>
    (scalarChart L i).symm '' closedBall (scalarChart L i i) ((3 / 2 : ℝ) * R₀ i)
  let V_full : I₀ → Set M := fun i =>
    (L.chart (i : M)).source ∩ (scalarChart L i) ⁻¹' ball (scalarChart L i i) (2 * R₀ i)
  have hK_closed : ∀ i : I₀, IsClosed (K_mid i) := fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((scalarChart L i).continuousOn_symm.mono
        ((closedBall_subset_closedBall (by linarith [hR_all i])).trans (hR_ball_all i)))).isClosed
  have hV_full_open : ∀ i : I₀, IsOpen (V_full i) := fun i =>
    (scalarChart L i).isOpen_inter_preimage isOpen_ball
  have hK_sub_V : ∀ i : I₀, K_mid i ⊆ V_full i := by
    rintro i _ ⟨z, hz, rfl⟩
    have hzt : z ∈ (scalarChart L i).target :=
      hR_ball_all i (closedBall_subset_closedBall (by linarith [hR_all i]) hz)
    refine ⟨(scalarChart L i).map_target hzt, ?_⟩
    change scalarChart L i ((scalarChart L i).symm z) ∈ ball (scalarChart L i i) (2 * R₀ i)
    rw [(scalarChart L i).right_inv hzt]
    exact closedBall_subset_ball (by linarith [hR_all i]) hz
  let Ω : M → Set M := fun x => ⋂ i : I₀, if x ∈ V_full i then V_full i else (K_mid i)ᶜ
  have hΩ_open : ∀ x : M, IsOpen (Ω x) := fun x =>
    isOpen_iInter_of_finite fun i => by
      by_cases h : x ∈ V_full i
      · rw [if_pos h]; exact hV_full_open i
      · rw [if_neg h]; exact (hK_closed i).isOpen_compl
  have hΩ_mem : ∀ x : M, x ∈ Ω x := fun x =>
    mem_iInter.mpr fun i => by
      by_cases h : x ∈ V_full i
      · rw [if_pos h]; exact h
      · rw [if_neg h]; exact fun hk => h (hK_sub_V i hk)
  have hrad1 : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      closedBall (scalarChart L x x) (4 * r) ⊆
        (scalarChart L x).target ∩ (scalarChart L x).symm ⁻¹' (Ω x) := by
    intro x
    have hnhds := ((scalarChart L x).isOpen_inter_preimage_symm (hΩ_open x)).mem_nhds
      ⟨(scalarChart L x).map_source (L.mem_source x),
       by simpa [(scalarChart L x).left_inv (L.mem_source x)] using hΩ_mem x⟩
    obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨d / 5, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose r hr hr_sub using hrad1
  let U1 : M → Set M := fun x =>
    (L.chart x).source ∩ (scalarChart L x) ⁻¹' ball (scalarChart L x x) (1 * r x)
  have hU1_open : ∀ x : M, IsOpen (U1 x) := fun x =>
    (scalarChart L x).isOpen_inter_preimage isOpen_ball
  have hU1_cov : (univ : Set M) ⊆ ⋃ x, U1 x := fun x _ =>
    mem_iUnion.mpr ⟨x, L.mem_source x, mem_ball_self (by linarith [hr x])⟩
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover U1 hU1_open hU1_cov
  let C : CurveDiskCover L := {
    pts := pts
    r := fun a => r a
    hr := fun a => hr a
    hball := fun a z hz => (hr_sub a hz).1
    hcov := fun x => by
      obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hpts (mem_univ x))
      exact ⟨⟨a, ha⟩, hx⟩
  }
  refine ⟨⟨I₀, R₀, fun i => hR_all i, fun i => hR_ball_all i, ?_, C, ?_⟩⟩
  · intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hI₀ (mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  · intro i b x₀ hx₀_mid hx₀_D3
    have hx₀_K : x₀ ∈ K_mid i :=
      ⟨scalarChart L i x₀, ball_subset_closedBall hx₀_mid.2, (scalarChart L i).left_inv hx₀_mid.1⟩
    have hD4_Ω : C.Dclosed 4 b ⊆ Ω (b : M) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hr_sub b hz).2
    have hD4_i : C.Dclosed 4 b ⊆ if (b : M) ∈ V_full i then V_full i else (K_mid i)ᶜ :=
      fun y hy => mem_iInter.mp (hD4_Ω hy) i
    have hx₀_D4 : x₀ ∈ C.Dclosed 4 b := by
      rcases hx₀_D3 with ⟨z, hz, rfl⟩
      exact ⟨z, closedBall_subset_closedBall (by linarith [C.hr b]) hz, rfl⟩
    by_cases hbV : (b : M) ∈ V_full i
    · rw [if_pos hbV] at hD4_i
      exact hD4_i.trans inter_subset_left
    · rw [if_neg hbV] at hD4_i
      exact (hD4_i hx₀_D4 hx₀_K).elim

/-! ### Part 2C: Dolbeault-to-Čech Map, Primitive Independence, and Global Exactness -/

/-- Local smooth primitives `η_chart a` solving `∂̄(η_chart a) = om.val a` on `ball c_a (s_scale * r_a)`. -/
def IsDiskPrimitive {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {m : ℕ} (C : CurveDiskCover L) (s_scale : ℝ)
    (om : Smooth01Form L m) (η_chart : C.pts → ℂ → ℂ) : Prop :=
  (∀ a : C.pts, ContDiffOn ℝ ∞ (η_chart a) (ball (scalarChart L a a) (s_scale * C.r a))) ∧
    ∀ a : C.pts, ∀ z ∈ ball (scalarChart L a a) (s_scale * C.r a),
      DbarDisk.dbar (η_chart a) z = om.val a z

lemma exists_diskPrimitive3 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) {m : ℕ} (C : CurveDiskCover L) (om : Smooth01Form L m) :
    ∃ η_chart : C.pts → ℂ → ℂ, (∀ a : C.pts, ContDiff ℝ ∞ (η_chart a)) ∧
      IsDiskPrimitive L C 3 om η_chart := by
  have hex : ∀ a : C.pts, ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      ∀ z ∈ ball (scalarChart L a a) (3 * C.r a), DbarDisk.dbar u z = om.val a z := by
    intro a
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (om.val a) (ball (scalarChart L a a) (4 * C.r a)) :=
      ((om.smooth a).mono (ball_subset_closedBall.trans (C.hball a))).of_le (by simp)
    obtain ⟨u, hu_sm, hu_db⟩ := DbarOpenDisk.solve_on_ball (scalarChart L a a) hg
      (a := 3 * C.r a) (b := (7 / 2 : ℝ) * C.r a)
      (by positivity [C.hr a]) (by linarith [C.hr a]) (by linarith [C.hr a])
    exact ⟨u, hu_sm, hu_db⟩
  choose η_chart hsm hdb using hex
  exact ⟨η_chart, hsm, ⟨fun a => (hsm a).contDiffOn, hdb⟩⟩

/-- Pointwise overlap difference of local disk primitives `η_chart`. -/
def primJump {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L)
    (η_chart : C.pts → ℂ → ℂ) (a b : C.pts) (x : M) : ℂ :=
  η_chart b (scalarChart L b x) - transport L m a b x * η_chart a (scalarChart L a x)

lemma primJump_analytic {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {s_scale : ℝ}
    (hs4 : s_scale ≤ 4) (om : Smooth01Form L m) (η_chart : C.pts → ℂ → ℂ)
    (hprim : IsDiskPrimitive L C s_scale om η_chart)
    (a b : C.pts) (x : M) (ha : x ∈ C.U s_scale a) (hb : x ∈ C.U s_scale b) :
    AnalyticAt ℂ (primJump L m C η_chart a b ∘ (L.chart (b : M)).symm) (L.chart (b : M) x) := by
  apply of_scalar_analytic
  let ea := scalarChart L a
  let eb := scalarChart L b
  let W : Set ℂ := eb '' (C.U s_scale a ∩ C.U s_scale b)
  have hW_open : IsOpen W :=
    eb.isOpen_image_of_subset_source ((C.U_open s_scale a).inter (C.U_open s_scale b))
      (fun _ hx => hx.2.1)
  have hzW : eb x ∈ W := ⟨x, ⟨ha, hb⟩, rfl⟩
  let T : ℂ → ℂ := ea ∘ eb.symm
  let F₁ : ℂ → ℂ := η_chart b
  let F₂ : ℂ → ℂ := fun z => (L.transition b a (eb.symm z)) ^ m * η_chart a (T z)
  have hF₁_sm : ContDiffOn ℝ ∞ F₁ W := by
    refine (hprim.1 b).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2.2
  have hF₂_sm : ContDiffOn ℝ ∞ F₂ W := by
    rintro z ⟨y, hy, rfl⟩
    have hya : y ∈ (L.chart (a : M)).source := hy.1.1
    have hyb : y ∈ (L.chart (b : M)).source := hy.2.1
    have htr : AnalyticAt ℂ (fun ζ => (L.transition b a (eb.symm ζ)) ^ m) (eb y) := by
      have h1 := (L.transition_holomorphic b a (L.chart (b : M) y)
        ⟨(L.chart (b : M)).map_source hyb, by simpa [(L.chart (b : M)).left_inv hyb] using hya⟩).pow m
      have hcoord : L.chart (b : M) y = scalarCoord.symm (eb y) :=
        (scalarCoord.symm_apply_apply (L.chart (b : M) y)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt (eb y))
    have hTan : AnalyticAt ℂ T (eb y) := by
      have h1 := analytic_chart_change L a b y hya hyb
      have hcoord : L.chart (b : M) y = scalarCoord.symm (eb y) :=
        (scalarCoord.symm_apply_apply (L.chart (b : M) y)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt (eb y)))
    have hTval : T (eb y) = ea y := by dsimp [T]; rw [eb.left_inv hyb]
    have hηa : ContDiffAt ℝ ∞ (η_chart a) (T (eb y)) := by
      rw [hTval]
      exact (hprim.1 a).contDiffAt (isOpen_ball.mem_nhds hy.1.2)
    exact ((htr.contDiffAt.restrict_scalars ℝ).mul
      (hηa.comp (eb y) (hTan.contDiffAt.restrict_scalars ℝ))).contDiffWithinAt
  have hdbar_eq : ∀ z ∈ W, DbarDisk.dbar F₁ z = DbarDisk.dbar F₂ z := by
    rintro z ⟨y, hy, rfl⟩
    have hya : y ∈ (L.chart (a : M)).source := hy.1.1
    have hyb : y ∈ (L.chart (b : M)).source := hy.2.1
    rw [hprim.2 b (eb y) hy.2.2]
    have htr : AnalyticAt ℂ (fun ζ => (L.transition b a (eb.symm ζ)) ^ m) (eb y) := by
      have h1 := (L.transition_holomorphic b a (L.chart (b : M) y)
        ⟨(L.chart (b : M)).map_source hyb, by simpa [(L.chart (b : M)).left_inv hyb] using hya⟩).pow m
      have hcoord : L.chart (b : M) y = scalarCoord.symm (eb y) :=
        (scalarCoord.symm_apply_apply (L.chart (b : M) y)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt (eb y))
    have hTan : AnalyticAt ℂ T (eb y) := by
      have h1 := analytic_chart_change L a b y hya hyb
      have hcoord : L.chart (b : M) y = scalarCoord.symm (eb y) :=
        (scalarCoord.symm_apply_apply (L.chart (b : M) y)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt (eb y)))
    have hTval : T (eb y) = ea y := by dsimp [T]; rw [eb.left_inv hyb]
    have hηa : ContDiffAt ℝ ∞ (η_chart a) (T (eb y)) := by
      rw [hTval]
      exact (hprim.1 a).contDiffAt (isOpen_ball.mem_nhds hy.1.2)
    dsimp only [F₂]
    rw [DbarDisk.dbar_fun_mul (f := fun ζ => (L.transition b a (eb.symm ζ)) ^ m)
      (g := fun ζ => η_chart a (T ζ))
      (htr.differentiableAt.restrictScalars ℝ)
      ((hηa.differentiableAt (by simp)).comp (eb y) (hTan.differentiableAt.restrictScalars ℝ)),
      DbarDisk.dbar_eq_zero_of_differentiableAt htr.differentiableAt, mul_zero, add_zero]
    have hcomp := dbar_comp_holomorphic (g := η_chart a) (T := T) (z := eb y)
      (hηa.differentiableAt (by simp)) hTan.differentiableAt
    change om.val (b : M) (eb y) =
      (L.transition b a (eb.symm (eb y))) ^ m * DbarDisk.dbar (η_chart a ∘ T) (eb y)
    rw [hcomp, hTval, eb.left_inv hyb, hprim.2 a (ea y) hy.1.2]
    have hinv : (L.transition b a y) ^ m = (L.transition a b y ^ m)⁻¹ :=
      transport_reverse L m a b y hya hyb
    rw [hinv, ← om.trans a b y hya hyb]
  have hanW := FujitaDiskLeray.holomorphic_of_equal_dbar hW_open hF₁_sm hF₂_sm hdbar_eq (eb x) hzW
  refine hanW.congr ?_
  filter_upwards [hW_open.mem_nhds hzW] with z hz
  obtain ⟨y, hy, rfl⟩ := hz
  dsimp only [F₁, F₂, T, primJump, transport, Function.comp_apply]
  rw [eb.left_inv hy.2.1]

def primOverlapCochain {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t s_scale : ℝ}
    (hts : t < s_scale) (hs4 : s_scale ≤ 4) (om : Smooth01Form L m)
    (η_chart : C.pts → ℂ → ℂ) (hprim : IsDiskPrimitive L C s_scale om η_chart) :
    OverlapCochain L Subtype.val (C.U t) := fun i =>
  chartFunction L (i.2 : M) (C.U t i.1 ∩ C.U t i.2) (fun _ hx => hx.2.1)
    (primJump L m C η_chart i.1 i.2)
    (fun x hx => primJump_analytic L m C hs4 om η_chart hprim i.1 i.2 x
      (C.U_mono hts.le i.1 hx.1) (C.U_mono hts.le i.2 hx.2))
    (analytic_bounded_on_inner L (i.2 : M) (C.U t i.1 ∩ C.U t i.2)
      (C.U s_scale i.1 ∩ C.U s_scale i.2)
      (fun _ hx => ⟨C.closure_U_subset hts hs4 i.1 (closure_mono inter_subset_left hx),
        C.closure_U_subset hts hs4 i.2 (closure_mono inter_subset_right hx)⟩)
      (fun _ hx => hx.2.1) (primJump L m C η_chart i.1 i.2)
      (fun x hx => primJump_analytic L m C hs4 om η_chart hprim i.1 i.2 x hx.1 hx.2))

/-- The bounded Čech 1-cocycle on `C.U t` induced by disk primitives `η_chart` on `C.U s_scale`
for `t < s_scale ≤ 4`. -/
def cocycleOfPrimitive {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t s_scale : ℝ}
    (hts : t < s_scale) (hs4 : s_scale ≤ 4) (om : Smooth01Form L m)
    (η_chart : C.pts → ℂ → ℂ) (hprim : IsDiskPrimitive L C s_scale om η_chart) :
    boundedCocycles L m Subtype.val (C.U t) :=
  ⟨primOverlapCochain L m C hts hs4 om η_chart hprim, by
    intro a b d x ha hb hd
    have h1 : readCochain (primOverlapCochain L m C hts hs4 om η_chart hprim) a d x =
        primJump L m C η_chart a d x := chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hd⟩
    have h2 : readCochain (primOverlapCochain L m C hts hs4 om η_chart hprim) b d x =
        primJump L m C η_chart b d x := chartFunction_read _ _ _ _ _ _ _ _ ⟨hb, hd⟩
    have h3 : readCochain (primOverlapCochain L m C hts hs4 om η_chart hprim) a b x =
        primJump L m C η_chart a b x := chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hb⟩
    rw [h1, h2, h3]
    dsimp only [primJump]
    have htr := transport_comp L m a b d x ha.1 hb.1 hd.1
    rw [← htr]
    ring⟩

lemma read_cocycleOfPrimitive {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t s_scale : ℝ}
    (hts : t < s_scale) (hs4 : s_scale ≤ 4) (om : Smooth01Form L m)
    (η_chart : C.pts → ℂ → ℂ) (hprim : IsDiskPrimitive L C s_scale om η_chart)
    (a b : C.pts) (x : M) (ha : x ∈ C.U t a) (hb : x ∈ C.U t b) :
    readCochain (cocycleOfPrimitive L m C hts hs4 om η_chart hprim).val a b x =
      primJump L m C η_chart a b x := by
  dsimp only [cocycleOfPrimitive, primOverlapCochain]
  exact chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hb⟩

lemma restrict_cocycleOfPrimitive {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t₁ t₂ s_scale : ℝ}
    (h12 : t₁ ≤ t₂) (hts : t₂ < s_scale) (hs4 : s_scale ≤ 4) (om : Smooth01Form L m)
    (η_chart : C.pts → ℂ → ℂ) (hprim : IsDiskPrimitive L C s_scale om η_chart) :
    restrictCocycle L m Subtype.val (C.U_mono h12)
        (cocycleOfPrimitive L m C hts hs4 om η_chart hprim) =
      cocycleOfPrimitive L m C (lt_of_le_of_lt h12 hts) hs4 om η_chart hprim := by
  apply Subtype.ext
  apply cochain_ext
  intro a b x ha hb
  change readCochain (restrictCochain L Subtype.val (C.U_mono h12)
      (cocycleOfPrimitive L m C hts hs4 om η_chart hprim).val) a b x = _
  rw [restrict_reads L Subtype.val (C.U_mono h12) _ a b x ha hb,
    read_cocycleOfPrimitive L m C hts hs4 om η_chart hprim a b x
      (C.U_mono h12 a ha) (C.U_mono h12 b hb),
    read_cocycleOfPrimitive L m C (lt_of_le_of_lt h12 hts) hs4 om η_chart hprim a b x ha hb]

/-- Any two families of disk primitives `η₁, η₂` of the SAME `(0,1)`-form `om` on `C.U s_scale`
induce Čech cocycles on `C.U t` (`t < s_scale ≤ 4`) differing by `range (differenceMap)`. -/
theorem cocycleOfPrimitive_sub_mem_range {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t s_scale : ℝ}
    (hts : t < s_scale) (hs4 : s_scale ≤ 4) (om : Smooth01Form L m)
    (η₁ η₂ : C.pts → ℂ → ℂ)
    (hprim₁ : IsDiskPrimitive L C s_scale om η₁)
    (hprim₂ : IsDiskPrimitive L C s_scale om η₂) :
    cocycleOfPrimitive L m C hts hs4 om η₁ hprim₁ -
      cocycleOfPrimitive L m C hts hs4 om η₂ hprim₂ ∈
      (differenceMap L m Subtype.val (C.U t)).toLinearMap.range := by
  have hdiff_an : ∀ (a : C.pts) (x : M), x ∈ C.U s_scale a →
      AnalyticAt ℂ ((fun y => η₁ a (scalarChart L a y) - η₂ a (scalarChart L a y)) ∘
        (L.chart (a : M)).symm) (L.chart (a : M) x) := by
    intro a x hx
    apply of_scalar_analytic
    let ea := scalarChart L a
    have han := FujitaDiskLeray.holomorphic_of_equal_dbar isOpen_ball (hprim₁.1 a) (hprim₂.1 a)
      (fun z hz => (hprim₁.2 a z hz).trans (hprim₂.2 a z hz).symm) (ea x) hx.2
    refine han.congr ?_
    filter_upwards [ea.open_target.mem_nhds (ea.map_source hx.1)] with z hzt
    dsimp only [Function.comp_apply]
    rw [ea.right_inv hzt]
  let ξ : SectionCochain L Subtype.val (C.U t) := fun a =>
    chartFunction L (a : M) (C.U t a) (C.U_fits t a)
      (fun y => η₁ a (scalarChart L a y) - η₂ a (scalarChart L a y))
      (fun x hx => hdiff_an a x (C.U_mono hts.le a hx))
      (analytic_bounded_on_inner L (a : M) (C.U t a) (C.U s_scale a)
        (C.closure_U_subset hts hs4 a) (C.U_fits s_scale a)
        (fun y => η₁ a (scalarChart L a y) - η₂ a (scalarChart L a y))
        (hdiff_an a))
  let Z := cocycleOfPrimitive L m C hts hs4 om η₁ hprim₁ -
    cocycleOfPrimitive L m C hts hs4 om η₂ hprim₂
  have hgraph : (ξ, Z) ∈ differenceGraph L m Subtype.val (C.U t) := by
    intro a b x ha hb
    change readCochain (cocycleOfPrimitive L m C hts hs4 om η₁ hprim₁).val a b x -
        readCochain (cocycleOfPrimitive L m C hts hs4 om η₂ hprim₂).val a b x =
      readSection ξ b x - transport L m a b x * readSection ξ a x
    rw [read_cocycleOfPrimitive L m C hts hs4 om η₁ hprim₁ a b x ha hb,
      read_cocycleOfPrimitive L m C hts hs4 om η₂ hprim₂ a b x ha hb]
    have hξa : readSection ξ a x = η₁ a (scalarChart L a x) - η₂ a (scalarChart L a x) :=
      chartFunction_read _ _ _ _ _ _ _ _ ha
    have hξb : readSection ξ b x = η₁ b (scalarChart L b x) - η₂ b (scalarChart L b x) :=
      chartFunction_read _ _ _ _ _ _ _ _ hb
    rw [hξa, hξb]
    dsimp only [primJump]
    ring
  exact ⟨⟨(ξ, Z), hgraph⟩, rfl⟩

/-- `∂̄` of a globally smooth section `φ` in `frame` (expressed in scalar chart coordinates)
is a `Smooth01Form L m`, and its Dolbeault-to-Čech cocycle for ANY primitive lies in `range (differenceMap)`. -/
def dbarOfSmoothScalarSection {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (φ : M → ℂ → ℂ)
    (hsm : ∀ i : M, ContDiffOn ℝ ∞ (φ i) (scalarChart L i).target)
    (hfr : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      φ j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ * φ i (scalarChart L i x)) :
    Smooth01Form L m where
  val i z := DbarDisk.dbar (φ i) z
  smooth i z hz :=
    (FujitaDiskLeray.smooth_dbar
      ((hsm i).contDiffAt ((scalarChart L i).open_target.mem_nhds hz))).contDiffWithinAt
  trans i j x hi hj := by
    let ei := scalarChart L i
    let ej := scalarChart L j
    let T : ℂ → ℂ := ei ∘ ej.symm
    let w₀ := ej x
    have hw₀ : w₀ ∈ ej.target := ej.map_source hj
    have hTw₀ : T w₀ = ei x := by dsimp [T, w₀]; rw [ej.left_inv hj]
    have hTan : AnalyticAt ℂ T w₀ := by
      have h1 := analytic_chart_change L i j x hi hj
      have hcoord : L.chart j x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w₀))
    have htr_an : AnalyticAt ℂ (fun ζ => (L.transition j i (ej.symm ζ)) ^ m) w₀ := by
      have h1 := (L.transition_holomorphic j i (L.chart j x)
        ⟨(L.chart j).map_source hj, by simpa [(L.chart j).left_inv hj] using hi⟩).pow m
      have hcoord : L.chart j x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt w₀)
    have hφi_sm : ContDiffAt ℝ ∞ (φ i) (T w₀) := by
      rw [hTw₀]
      exact (hsm i).contDiffAt (ei.open_target.mem_nhds (ei.map_source hi))
    have hev : φ j =ᶠ[𝓝 w₀] fun ζ => (L.transition j i (ej.symm ζ)) ^ m * φ i (T ζ) := by
      have hopen := ej.isOpen_inter_preimage_symm (L.chart i).open_source
      have hmem : w₀ ∈ ej.target ∩ ej.symm ⁻¹' (L.chart i).source :=
        ⟨hw₀, by simpa [w₀, ej.left_inv hj] using hi⟩
      filter_upwards [hopen.mem_nhds hmem] with ζ hζ
      let y := ej.symm ζ
      have hyj : y ∈ (L.chart j).source := ej.map_target hζ.1
      have hyi : y ∈ (L.chart i).source := hζ.2
      have h1 := hfr i j y hyi hyj
      have hinv : (L.transition i j y ^ m)⁻¹ = L.transition j i y ^ m :=
        (transport_reverse L m i j y hyi hyj).symm
      have hejy : ej y = ζ := ej.right_inv hζ.1
      rw [hejy] at h1
      rw [h1, hinv]
      rfl
    rw [DbarDisk.dbar_congr hev,
      DbarDisk.dbar_fun_mul (f := fun ζ => (L.transition j i (ej.symm ζ)) ^ m)
        (g := fun ζ => φ i (T ζ))
        (htr_an.differentiableAt.restrictScalars ℝ)
        ((hφi_sm.differentiableAt (by simp)).comp w₀ (hTan.differentiableAt.restrictScalars ℝ)),
      DbarDisk.dbar_eq_zero_of_differentiableAt htr_an.differentiableAt, mul_zero, add_zero]
    have hcomp := dbar_comp_holomorphic (g := φ i) (T := T) (z := w₀)
      (hφi_sm.differentiableAt (by simp)) hTan.differentiableAt
    change (L.transition j i (ej.symm w₀)) ^ m * DbarDisk.dbar (φ i ∘ T) w₀ = _
    rw [hcomp, hTw₀, ej.left_inv hj]
    change transport L m i j x * _ = _
    rw [transport_reverse L m i j x hi hj]

theorem cocycleOfPrimitive_dbarOfSmooth_mem_range {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) {t s_scale : ℝ}
    (hts : t < s_scale) (hs4 : s_scale ≤ 4) (φ : M → ℂ → ℂ)
    (hsm : ∀ i : M, ContDiffOn ℝ ∞ (φ i) (scalarChart L i).target)
    (hfr : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      φ j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ * φ i (scalarChart L i x))
    (η_chart : C.pts → ℂ → ℂ)
    (hprim : IsDiskPrimitive L C s_scale (dbarOfSmoothScalarSection L m φ hsm hfr) η_chart) :
    cocycleOfPrimitive L m C hts hs4 (dbarOfSmoothScalarSection L m φ hsm hfr) η_chart hprim ∈
      (differenceMap L m Subtype.val (C.U t)).toLinearMap.range := by
  let η₂ : C.pts → ℂ → ℂ := fun a => φ a
  have hprim₂ : IsDiskPrimitive L C s_scale (dbarOfSmoothScalarSection L m φ hsm hfr) η₂ :=
    ⟨fun a => (hsm a).mono (ball_subset_closedBall.trans (C.closedBall_subset_target hs4 a)),
     fun _ _ _ => rfl⟩
  have hZ₂ : cocycleOfPrimitive L m C hts hs4
      (dbarOfSmoothScalarSection L m φ hsm hfr) η₂ hprim₂ = 0 := by
    apply Subtype.ext
    apply cochain_ext
    intro a b x ha hb
    rw [read_cocycleOfPrimitive L m C hts hs4 _ η₂ hprim₂ a b x ha hb]
    change φ b (scalarChart L b x) - transport L m a b x * φ a (scalarChart L a x) = 0
    rw [hfr a b x ha.1 hb.1, transport_reverse L m a b x ha.1 hb.1, sub_self]
  have hsub := cocycleOfPrimitive_sub_mem_range L m C hts hs4
    (dbarOfSmoothScalarSection L m φ hsm hfr) η_chart η₂ hprim hprim₂
  rwa [hZ₂, sub_zero] at hsub

/-- **Step 2 Exactness Theorem**: If the Dolbeault-to-Čech cocycle of `om` on `C.U 1` lies in
`range (differenceMap)`, then `om` admits a global smooth primitive `w_corr` in `frame`. -/
theorem smooth_primitive_of_cocycle_mem_range {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (C : CurveDiskCover L) (om : Smooth01Form L m)
    (η_chart : C.pts → ℂ → ℂ) (hprim : IsDiskPrimitive L C 3 om η_chart)
    (hmem : cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
        om η_chart hprim ∈
      (differenceMap L m Subtype.val (C.U 1)).toLinearMap.range) :
    ∃ w_corr : M → Coordinates 1 → ℂ,
      (∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        w_corr j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * w_corr i (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (w_corr i) (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source →
        DbarDisk.dbar (fun w : ℂ => w_corr i (fun _ => w)) (scalarChart L i x) =
          om.val i (scalarChart L i x)) := by
  classical
  obtain ⟨⟨⟨ξ, Z'⟩, hgraph⟩, hZeq⟩ := hmem
  let Z := cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
    om η_chart hprim
  have hZ'_eq : Z' = Z := hZeq
  subst hZ'_eq
  -- Corrected local primitives on `C.U 1 a`: `loc a x = η_chart a (scalarChart L a x) - readSection ξ a x`.
  let loc : C.pts → M → ℂ := fun a x => η_chart a (scalarChart L a x) - readSection ξ a x
  have hξ_holo : ∀ (a : C.pts) (x : M), x ∈ C.U 1 a →
      AnalyticAt ℂ (readSection ξ a ∘ (scalarChart L a).symm) (scalarChart L a x) := by
    intro a x hx
    let ea := scalarChart L a
    have hopen := ea.isOpen_image_of_subset_source (C.U_open 1 a) (C.U_fits 1 a)
    have hz : ea x ∈ ea '' C.U 1 a := mem_image_of_mem _ hx
    have hh := (ξ a).analyticOn.differentiableOn.analyticOnNhd hopen (ea x) hz
    refine hh.congr ?_
    filter_upwards [ea.open_target.mem_nhds (ea.map_source hx.1)] with z hzt
    exact congrArg (ξ a).toFun (ea.right_inv hzt).symm
  have hloc_glue : ∀ (a b : C.pts) (x : M), x ∈ C.U 1 a → x ∈ C.U 1 b →
      loc b x = transport L m a b x * loc a x := by
    intro a b x ha hb
    have hg := hgraph a b x ha hb
    rw [read_cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
      om η_chart hprim a b x ha hb] at hg
    dsimp only [primJump, loc] at hg ⊢
    linear_combination hg
  choose a_of ha_of using C.hcov
  have ha_U1 : ∀ x : M, x ∈ C.U 1 (a_of x) := ha_of
  let val_pt : C.pts → M → M → ℂ := fun a i x => transport L m a i x * loc a x
  have hval_indep : ∀ (a b : C.pts) (i x : M),
      x ∈ C.U 1 a → x ∈ C.U 1 b → x ∈ (L.chart i).source →
      val_pt a i x = val_pt b i x := by
    intro a b i x ha hb hi
    dsimp only [val_pt]
    rw [hloc_glue a b x ha hb, ← mul_assoc, transport_comp L m a b i x ha.1 hb.1 hi]
  let w_pt : M → M → ℂ := fun i x => val_pt (a_of x) i x
  let w_corr : M → Coordinates 1 → ℂ := fun i z => w_pt i ((L.chart i).symm z)
  -- Local expression on `C.U 1 a ∩ (L.chart i).source` in scalar coordinates of `i`.
  have hloc_chart_sm : ∀ (a : C.pts) (i x : M), x ∈ C.U 1 a → x ∈ (L.chart i).source →
      ContDiffAt ℝ ∞ (fun ζ : ℂ => val_pt a i ((scalarChart L i).symm ζ)) (scalarChart L i x) := by
    intro a i x ha hi
    let ei := scalarChart L i
    let ea := scalarChart L a
    let T : ℂ → ℂ := ea ∘ ei.symm
    let w₀ := ei x
    have hTw₀ : T w₀ = ea x := by dsimp [T, w₀]; rw [ei.left_inv hi]
    have hTan : AnalyticAt ℂ T w₀ := by
      have h1 := analytic_chart_change L a i x ha.1 hi
      have hcoord : L.chart i x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w₀))
    have htr_an : AnalyticAt ℂ (fun ζ => transport L m a i (ei.symm ζ)) w₀ := by
      have h1 := (L.transition_holomorphic i a (L.chart i x)
        ⟨(L.chart i).map_source hi, by simpa [(L.chart i).left_inv hi] using ha.1⟩).pow m
      have hcoord : L.chart i x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt w₀)
    have hη_sm : ContDiffAt ℝ ∞ (η_chart a) (T w₀) := by
      rw [hTw₀]
      exact (hprim.1 a).contDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith [C.hr a]) ha.2))
    have hξ_an : AnalyticAt ℂ (readSection ξ a ∘ ea.symm) (T w₀) := by
      rw [hTw₀]
      exact hξ_holo a x ha
    have hloc_T_sm : ContDiffAt ℝ ∞ (fun ζ => η_chart a (T ζ) - (readSection ξ a ∘ ea.symm) (T ζ)) w₀ :=
      (hη_sm.comp w₀ (hTan.contDiffAt.restrict_scalars ℝ)).sub
        ((hξ_an.comp hTan).contDiffAt.restrict_scalars ℝ)
    refine ((htr_an.contDiffAt.restrict_scalars ℝ).mul hloc_T_sm).congr_of_eventuallyEq ?_
    have hopen := ei.isOpen_inter_preimage_symm (C.U_open 1 a)
    have hmem : w₀ ∈ ei.target ∩ ei.symm ⁻¹' C.U 1 a :=
      ⟨ei.map_source hi, by simpa [w₀, ei.left_inv hi] using ha⟩
    filter_upwards [hopen.mem_nhds hmem] with ζ hζ
    dsimp only [val_pt, loc, T, Function.comp_apply]
    rw [ea.left_inv hζ.2.1]
  refine ⟨w_corr, ?_, ?_, ?_⟩
  · -- `frame w_corr`
    intro i j x hi hj
    dsimp only [w_corr, w_pt, val_pt]
    rw [(L.chart i).left_inv hi, (L.chart j).left_inv hj]
    have ha := ha_U1 x
    have hcomp := transport_comp L m (a_of x) i j x ha.1 hi hj
    rw [← hcomp, transport_reverse L m i j x hi hj]
    ring
  · -- `ContDiffAt ℝ ∞ (w_corr i) (L.chart i x)`
    intro i x hi
    let a := a_of x
    have ha : x ∈ C.U 1 a := ha_U1 x
    have hsm_sc := hloc_chart_sm a i x ha hi
    have hsm_coord : ContDiffAt ℝ ∞ (fun z : Coordinates 1 => val_pt a i ((L.chart i).symm z))
        (L.chart i x) := by
      have h1 := hsm_sc.comp (L.chart i x)
        ((scalarCoord.analyticAt _).contDiffAt.restrict_scalars ℝ)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      dsimp only [Function.comp_apply, scalarChart, OpenPartialHomeomorph.transHomeomorph_symm_apply]
      change val_pt a i ((L.chart i).symm z) =
        val_pt a i ((L.chart i).symm (scalarCoord.symm (scalarCoord z)))
      rw [scalarCoord.symm_apply_apply]
    refine hsm_coord.congr_of_eventuallyEq ?_
    have hopen := (L.chart i).isOpen_inter_preimage_symm (C.U_open 1 a)
    have hmem : L.chart i x ∈ (L.chart i).target ∩ (L.chart i).symm ⁻¹' C.U 1 a :=
      ⟨(L.chart i).map_source hi, by simpa [(L.chart i).left_inv hi] using ha⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    let y := (L.chart i).symm z
    exact hval_indep (a_of y) a i y (ha_U1 y) hz.2 ((L.chart i).map_target hz.1)
  · -- `DbarDisk.dbar (w_corr i) = om.val i`
    intro i x hi
    let a := a_of x
    have ha : x ∈ C.U 1 a := ha_U1 x
    let ei := scalarChart L i
    let ea := scalarChart L a
    let T : ℂ → ℂ := ea ∘ ei.symm
    let w₀ := ei x
    have hTw₀ : T w₀ = ea x := by dsimp [T, w₀]; rw [ei.left_inv hi]
    have hev : (fun w : ℂ => w_corr i (fun _ => w)) =ᶠ[𝓝 w₀]
        fun w : ℂ => transport L m a i (ei.symm w) *
          (η_chart a (T w) - (readSection ξ a ∘ ea.symm) (T w)) := by
      have hopen := ei.isOpen_inter_preimage_symm (C.U_open 1 a)
      have hmem : w₀ ∈ ei.target ∩ ei.symm ⁻¹' C.U 1 a :=
        ⟨ei.map_source hi, by simpa [w₀, ei.left_inv hi] using ha⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      let y := ei.symm w
      have hyi : y ∈ (L.chart i).source := ei.map_target hw.1
      have hya : y ∈ C.U 1 a := hw.2
      have h1 : w_corr i (fun _ => w) = w_pt i y := rfl
      rw [h1, show w_pt i y = val_pt a i y from hval_indep (a_of y) a i y (ha_U1 y) hya hyi]
      dsimp only [val_pt, loc, T, Function.comp_apply]
      rw [ea.left_inv hya.1]
    rw [DbarDisk.dbar_congr hev]
    have hTan : AnalyticAt ℂ T w₀ := by
      have h1 := analytic_chart_change L a i x ha.1 hi
      have hcoord : L.chart i x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w₀))
    have htr_an : AnalyticAt ℂ (fun ζ => transport L m a i (ei.symm ζ)) w₀ := by
      have h1 := (L.transition_holomorphic i a (L.chart i x)
        ⟨(L.chart i).map_source hi, by simpa [(L.chart i).left_inv hi] using ha.1⟩).pow m
      have hcoord : L.chart i x = scalarCoord.symm w₀ :=
        (scalarCoord.symm_apply_apply (L.chart i x)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt w₀)
    have hη_sm : ContDiffAt ℝ ∞ (η_chart a) (T w₀) := by
      rw [hTw₀]
      exact (hprim.1 a).contDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith [C.hr a]) ha.2))
    have hξ_an : AnalyticAt ℂ ((readSection ξ a ∘ ea.symm) ∘ T) w₀ := by
      have hξ0 : AnalyticAt ℂ (readSection ξ a ∘ ea.symm) (T w₀) := by
        rw [hTw₀]; exact hξ_holo a x ha
      exact hξ0.comp hTan
    have hηT_diff : DifferentiableAt ℝ (η_chart a ∘ T) w₀ :=
      (hη_sm.differentiableAt (by simp)).comp w₀ (hTan.differentiableAt.restrictScalars ℝ)
    rw [DbarDisk.dbar_fun_mul (f := fun w => transport L m a i (ei.symm w))
      (g := fun w => η_chart a (T w) - (readSection ξ a ∘ ea.symm) (T w))
      (htr_an.differentiableAt.restrictScalars ℝ)
      (hηT_diff.sub (hξ_an.differentiableAt.restrictScalars ℝ)),
      DbarDisk.dbar_eq_zero_of_differentiableAt htr_an.differentiableAt, mul_zero, add_zero,
      DbarDisk.dbar_fun_sub (f := fun w => η_chart a (T w))
        (g := fun w => (readSection ξ a ∘ ea.symm) (T w))
        hηT_diff (hξ_an.differentiableAt.restrictScalars ℝ)]
    have hξ0_db : DbarDisk.dbar (fun w => (readSection ξ a ∘ ea.symm) (T w)) w₀ = 0 :=
      DbarDisk.dbar_eq_zero_of_differentiableAt hξ_an.differentiableAt
    rw [hξ0_db, sub_zero]
    have hcomp_end := dbar_comp_holomorphic (g := η_chart a) (T := T) (z := w₀)
      (hη_sm.differentiableAt (by simp)) hTan.differentiableAt
    change transport L m a i (ei.symm w₀) * DbarDisk.dbar (η_chart a ∘ T) w₀ = _
    rw [hcomp_end, hTw₀, ei.left_inv hi,
      hprim.2 a (ea x) (ball_subset_ball (by linarith [C.hr a]) ha.2),
      transport_reverse L m a i x ha.1 hi, ← om.trans a i x ha.1 hi]

end
end FujitaStep2

namespace FujitaStep3
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame FujitaStep1 FujitaStep2 Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-! ### Part 3A: Algebra of `Smooth01Form` and Well-Definedness of `dolbeaultEval` -/

section FormAlgebra
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] {L : HolomorphicLineBundle 1 M} {m : ℕ}

def formZero : Smooth01Form L m where
  val _ _ := 0
  smooth _ := contDiffOn_const
  trans _ _ _ _ _ := by simp

def formAdd (om₁ om₂ : Smooth01Form L m) : Smooth01Form L m where
  val i z := om₁.val i z + om₂.val i z
  smooth i := (om₁.smooth i).add (om₂.smooth i)
  trans i j x hi hj := by
    rw [om₁.trans i j x hi hj, om₂.trans i j x hi hj]
    ring

def formSub (om₁ om₂ : Smooth01Form L m) : Smooth01Form L m where
  val i z := om₁.val i z - om₂.val i z
  smooth i := (om₁.smooth i).sub (om₂.smooth i)
  trans i j x hi hj := by
    rw [om₁.trans i j x hi hj, om₂.trans i j x hi hj]
    ring

def formSmul (c : ℂ) (om : Smooth01Form L m) : Smooth01Form L m where
  val i z := c * om.val i z
  smooth i := contDiffOn_const.mul (om.smooth i)
  trans i j x hi hj := by
    rw [om.trans i j x hi hj]
    ring

def formFinsetSum {ι : Type*} (s : Finset ι) (F : ι → Smooth01Form L m) : Smooth01Form L m where
  val i z := ∑ k ∈ s, (F k).val i z
  smooth i := ContDiffOn.sum fun k hk => (F k).smooth i
  trans i j x hi hj := by
    have hpt : ∀ k ∈ s, (F k).val j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ *
        ((F k).val i (scalarChart L i x) *
          (starRingEnd ℂ) (deriv (scalarChart L i ∘ (scalarChart L j).symm) (scalarChart L j x))) :=
      fun k _ => (F k).trans i j x hi hj
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← Finset.sum_mul]

def formMulWeight (φ : M → ℝ)
    (hφ : ∀ i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (φ ∘ (L.chart i).symm) (L.chart i x))
    (om : Smooth01Form L m) : Smooth01Form L m where
  val i z := Complex.ofReal (φ ((scalarChart L i).symm z)) * om.val i z
  smooth i z hz := by
    let ei := scalarChart L i
    have hx : ei.symm z ∈ (L.chart i).source := ei.map_target hz
    have h1 := hφ i (ei.symm z) hx
    have hcoord : L.chart i (ei.symm z) = scalarCoord.symm z :=
      (L.chart i).right_inv (show scalarCoord.symm z ∈ (L.chart i).target from hz)
    rw [hcoord] at h1
    have hφ_sm : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.ofReal (φ (ei.symm w))) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (h1.comp z ((scalarCoord.symm.analyticAt z).contDiffAt.restrict_scalars ℝ))
    exact hφ_sm.contDiffWithinAt.mul (om.smooth i z hz)
  trans i j x hi hj := by
    rw [(scalarChart L j).left_inv hj, (scalarChart L i).left_inv hi, om.trans i j x hi hj]
    ring

end FormAlgebra

section DolbeaultEval
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
  {L : HolomorphicLineBundle 1 M} {m : ℕ}

def lambdaAt (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (t : ℝ) (ht : 1 ≤ t) :
    boundedCocycles L m Subtype.val (C.U t) →L[ℂ] ℂ :=
  Λ.comp (restrictCocycle L m Subtype.val (C.U_mono ht))

lemma lambdaAt_vanish_range (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (t : ℝ) (ht : 1 ≤ t) {Z : boundedCocycles L m Subtype.val (C.U t)}
    (hZ : Z ∈ (differenceMap L m Subtype.val (C.U t)).toLinearMap.range) :
    lambdaAt C Λ t ht Z = 0 := by
  obtain ⟨⟨⟨ξ, Z'⟩, hgraph⟩, hZeq⟩ := hZ
  have hZ'_eq : Z' = Z := hZeq
  subst hZ'_eq
  let ξ₁ : SectionCochain L Subtype.val (C.U 1) := fun a =>
    BddHol.restrictOpenCLM (image_mono (C.U_mono ht a)) (ξ a)
  let Z₁ := restrictCocycle L m Subtype.val (C.U_mono ht) Z'
  have hgraph₁ : (ξ₁, Z₁) ∈ differenceGraph L m Subtype.val (C.U 1) := by
    intro a b x ha hb
    change readCochain (restrictCochain L Subtype.val (C.U_mono ht) Z'.val) a b x =
      readSection ξ₁ b x - transport L m a b x * readSection ξ₁ a x
    rw [restrict_reads L Subtype.val (C.U_mono ht) Z'.val a b x ha hb]
    have hξa : readSection ξ₁ a x = readSection ξ a x :=
      BddHol.restrictOpenCLM_toFun_of_mem (image_mono (C.U_mono ht a)) (ξ a) ⟨x, ha, rfl⟩
    have hξb : readSection ξ₁ b x = readSection ξ b x :=
      BddHol.restrictOpenCLM_toFun_of_mem (image_mono (C.U_mono ht b)) (ξ b) ⟨x, hb, rfl⟩
    rw [hξa, hξb]
    exact hgraph a b x (C.U_mono ht a ha) (C.U_mono ht b hb)
  exact hΛ ⟨(ξ₁, Z₁), hgraph₁⟩

def dolbeaultEval (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (om : Smooth01Form L m) : ℂ :=
  Λ (cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
    om (exists_diskPrimitive3 L C om).choose (exists_diskPrimitive3 L C om).choose_spec.2)

theorem dolbeaultEval_eq_of_primitive (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    {t s_scale : ℝ} (ht : 1 ≤ t) (hts : t < s_scale) (hs3 : s_scale ≤ 3)
    (om : Smooth01Form L m) (η_chart : C.pts → ℂ → ℂ)
    (hprim : IsDiskPrimitive L C s_scale om η_chart) :
    dolbeaultEval C Λ om =
      lambdaAt C Λ t ht (cocycleOfPrimitive L m C hts (hs3.trans (by norm_num)) om η_chart hprim) := by
  let η₀ := (exists_diskPrimitive3 L C om).choose
  have hprim₀3 : IsDiskPrimitive L C 3 om η₀ := (exists_diskPrimitive3 L C om).choose_spec.2
  have hprim₀s : IsDiskPrimitive L C s_scale om η₀ :=
    ⟨fun a => (hprim₀3.1 a).mono (ball_subset_ball (by nlinarith [C.hr a])),
     fun a z hz => hprim₀3.2 a z (ball_subset_ball (by nlinarith [C.hr a]) hz)⟩
  have hs4 : s_scale ≤ 4 := hs3.trans (by norm_num)
  have hdiff_range := cocycleOfPrimitive_sub_mem_range L m C hts hs4 om η_chart η₀ hprim hprim₀s
  have hvan := lambdaAt_vanish_range C Λ hΛ t ht hdiff_range
  rw [map_sub] at hvan
  have heq_t : lambdaAt C Λ t ht (cocycleOfPrimitive L m C hts hs4 om η_chart hprim) =
      lambdaAt C Λ t ht (cocycleOfPrimitive L m C hts hs4 om η₀ hprim₀s) :=
    sub_eq_zero.mp hvan
  rw [heq_t]
  dsimp only [lambdaAt, ContinuousLinearMap.comp_apply]
  rw [restrict_cocycleOfPrimitive L m C ht hts hs4 om η₀ hprim₀s]
  unfold dolbeaultEval
  rfl

lemma dolbeaultEval_congr (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    {om₁ om₂ : Smooth01Form L m}
    (heq : ∀ (i : M), ∀ z ∈ (scalarChart L i).target, om₁.val i z = om₂.val i z) :
    dolbeaultEval C Λ om₁ = dolbeaultEval C Λ om₂ := by
  let η₁ := (exists_diskPrimitive3 L C om₁).choose
  have hp₁ : IsDiskPrimitive L C 3 om₁ η₁ := (exists_diskPrimitive3 L C om₁).choose_spec.2
  have hp₂ : IsDiskPrimitive L C 3 om₂ η₁ :=
    ⟨hp₁.1, fun a z hz => (hp₁.2 a z hz).trans
      (heq a z (C.closedBall_subset_target (by norm_num) a (ball_subset_closedBall hz)))⟩
  rw [dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl om₁ η₁ hp₁,
    dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl om₂ η₁ hp₂]
  rfl

lemma dolbeaultEval_zero (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0) :
    dolbeaultEval C Λ (formZero : Smooth01Form L m) = 0 := by
  let η₀ : C.pts → ℂ → ℂ := fun _ _ => 0
  have hp₀ : IsDiskPrimitive L C 3 (formZero : Smooth01Form L m) η₀ :=
    ⟨fun _ => contDiffOn_const, fun _ z _ => DbarDisk.dbar_const 0 z⟩
  rw [dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl formZero η₀ hp₀]
  have hZ0 : cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
      (formZero : Smooth01Form L m) η₀ hp₀ = 0 := by
    apply Subtype.ext; apply cochain_ext
    intro a b x ha hb
    rw [read_cocycleOfPrimitive L m C _ _ formZero η₀ hp₀ a b x ha hb]
    change (0 : ℂ) - _ * 0 = 0
    ring
  rw [hZ0, map_zero]

lemma dolbeaultEval_add (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (om₁ om₂ : Smooth01Form L m) :
    dolbeaultEval C Λ (formAdd om₁ om₂) = dolbeaultEval C Λ om₁ + dolbeaultEval C Λ om₂ := by
  obtain ⟨η₁, hsm₁, hp₁⟩ := exists_diskPrimitive3 L C om₁
  obtain ⟨η₂, hsm₂, hp₂⟩ := exists_diskPrimitive3 L C om₂
  let η : C.pts → ℂ → ℂ := fun a z => η₁ a z + η₂ a z
  have hp : IsDiskPrimitive L C 3 (formAdd om₁ om₂) η :=
    ⟨fun a => (hp₁.1 a).add (hp₂.1 a), fun a z hz => by
      dsimp only [η, formAdd]
      rw [DbarDisk.dbar_fun_add ((hsm₁ a).differentiable (by simp) z)
        ((hsm₂ a).differentiable (by simp) z), hp₁.2 a z hz, hp₂.2 a z hz]⟩
  rw [dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl _ η hp,
    dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl om₁ η₁ hp₁,
    dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl om₂ η₂ hp₂,
    ← map_add]
  congr 1
  apply Subtype.ext; apply cochain_ext
  intro a b x ha hb
  change readCochain (cocycleOfPrimitive L m C _ _ (formAdd om₁ om₂) η hp).val a b x =
    readCochain (cocycleOfPrimitive L m C _ _ om₁ η₁ hp₁).val a b x +
      readCochain (cocycleOfPrimitive L m C _ _ om₂ η₂ hp₂).val a b x
  rw [read_cocycleOfPrimitive L m C _ _ _ η hp a b x ha hb,
    read_cocycleOfPrimitive L m C _ _ om₁ η₁ hp₁ a b x ha hb,
    read_cocycleOfPrimitive L m C _ _ om₂ η₂ hp₂ a b x ha hb]
  dsimp only [primJump, η]
  ring

lemma dolbeaultEval_smul (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (c : ℂ) (om : Smooth01Form L m) :
    dolbeaultEval C Λ (formSmul c om) = c * dolbeaultEval C Λ om := by
  obtain ⟨η₁, hsm₁, hp₁⟩ := exists_diskPrimitive3 L C om
  let η : C.pts → ℂ → ℂ := fun a z => c * η₁ a z
  have hp : IsDiskPrimitive L C 3 (formSmul c om) η :=
    ⟨fun a => contDiffOn_const.mul (hp₁.1 a), fun a z hz => by
      dsimp only [η, formSmul]
      rw [DbarDisk.dbar_fun_const_mul c ((hsm₁ a).differentiable (by simp) z), hp₁.2 a z hz]⟩
  rw [dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl _ η hp,
    dolbeaultEval_eq_of_primitive C Λ hΛ le_rfl (by norm_num : (1 : ℝ) < 3) le_rfl om η₁ hp₁]
  have hZ : cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
      (formSmul c om) η hp =
      c • cocycleOfPrimitive L m C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
        om η₁ hp₁ := by
    apply Subtype.ext; apply cochain_ext
    intro a b x ha hb
    change readCochain (cocycleOfPrimitive L m C _ _ (formSmul c om) η hp).val a b x =
      c * readCochain (cocycleOfPrimitive L m C _ _ om η₁ hp₁).val a b x
    rw [read_cocycleOfPrimitive L m C _ _ _ η hp a b x ha hb,
      read_cocycleOfPrimitive L m C _ _ om η₁ hp₁ a b x ha hb]
    dsimp only [primJump, η]
    ring
  rw [hZ, map_smul, smul_eq_mul]

lemma dolbeaultEval_sub (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (om₁ om₂ : Smooth01Form L m) :
    dolbeaultEval C Λ (formSub om₁ om₂) = dolbeaultEval C Λ om₁ - dolbeaultEval C Λ om₂ := by
  have heq : dolbeaultEval C Λ (formSub om₁ om₂) =
      dolbeaultEval C Λ (formAdd om₁ (formSmul (-1 : ℂ) om₂)) :=
    dolbeaultEval_congr C Λ hΛ fun i z _ => by dsimp [formSub, formAdd, formSmul]; ring
  rw [heq, dolbeaultEval_add C Λ hΛ, dolbeaultEval_smul C Λ hΛ]
  ring

lemma dolbeaultEval_finsetSum {ι : Type*} (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (s : Finset ι) (F : ι → Smooth01Form L m) :
    dolbeaultEval C Λ (formFinsetSum s F) = ∑ k ∈ s, dolbeaultEval C Λ (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine (dolbeaultEval_congr C Λ hΛ fun i z _ => ?_).trans (dolbeaultEval_zero C Λ hΛ)
    simp [formFinsetSum, formZero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih, ← dolbeaultEval_add C Λ hΛ]
    refine dolbeaultEval_congr C Λ hΛ fun i z _ => ?_
    simp [formFinsetSum, formAdd, Finset.sum_insert hk]

lemma dolbeaultEval_dbarOfSmooth (C : CurveDiskCover L)
    (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (φ : M → ℂ → ℂ)
    (hsm : ∀ i : M, ContDiffOn ℝ ∞ (φ i) (scalarChart L i).target)
    (hfr : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      φ j (scalarChart L j x) = (L.transition i j x ^ m)⁻¹ * φ i (scalarChart L i x)) :
    dolbeaultEval C Λ (dbarOfSmoothScalarSection L m φ hsm hfr) = 0 := by
  unfold dolbeaultEval
  have hmem := cocycleOfPrimitive_dbarOfSmooth_mem_range L m C (t := 1) (s_scale := 3)
    (by norm_num) (by norm_num) φ hsm hfr
    (exists_diskPrimitive3 L C (dbarOfSmoothScalarSection L m φ hsm hfr)).choose
    (exists_diskPrimitive3 L C (dbarOfSmoothScalarSection L m φ hsm hfr)).choose_spec.2
  obtain ⟨g, hg⟩ := hmem
  rw [← hg]
  exact hΛ g

end DolbeaultEval

/-! ### Part 3B: Cauchy-Pole `(0,1)`-Form, Cutoff Independence, and Transition Law via `dslope` -/

lemma dividedDifference {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨U, hf, hU, hUa⟩ := _root_.eventually_nhds_iff.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ f U := fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hU.mem_nhds hUa)).mpr hd).analyticOnNhd hU a hUa

section PoleForm
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

def poleSingPt (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) (r : ℝ)
    (j y : M) : ℂ :=
  @dite _ (y ∈ (L.chart i).source) (Classical.propDecidable _)
    (fun _ => (L.transition i j y ^ m)⁻¹ * scaledCutoff w r (scalarChart L i y) *
      (1 / ((π : ℂ) * (scalarChart L i y - w))))
    (fun _ => 0)

lemma poleSingPt_of_mem (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) (r : ℝ)
    (j y : M) (hy : y ∈ (L.chart i).source) :
    poleSingPt L m i w r j y = (L.transition i j y ^ m)⁻¹ * scaledCutoff w r (scalarChart L i y) *
      (1 / ((π : ℂ) * (scalarChart L i y - w))) := by
  classical
  unfold poleSingPt
  exact dif_pos hy

lemma poleSingPt_of_notMem (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) (r : ℝ)
    (j y : M) (hy : y ∉ (L.chart i).source) :
    poleSingPt L m i w r j y = 0 := by
  classical
  unfold poleSingPt
  exact dif_neg hy

def poleDisk (L : HolomorphicLineBundle 1 M) (i : M) (w : ℂ) (r : ℝ) : Set M :=
  (scalarChart L i).symm '' closedBall w r

lemma isClosed_poleDisk (L : HolomorphicLineBundle 1 M) (i : M) (w : ℂ) (r : ℝ)
    (hball : closedBall w r ⊆ (scalarChart L i).target) :
    IsClosed (poleDisk L i w r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    ((scalarChart L i).continuousOn_symm.mono hball)).isClosed

lemma poleSingPt_zero_off_disk (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) {r : ℝ}
    (hr : 0 < r) (j y : M) (hy : y ∉ poleDisk L i w r) :
    poleSingPt L m i w r j y = 0 := by
  by_cases hs : y ∈ (L.chart i).source
  · rw [poleSingPt_of_mem L m i w r j y hs]
    have hdist : r ≤ dist (scalarChart L i y) w := by
      by_contra! hlt
      exact hy ⟨scalarChart L i y, Metric.mem_closedBall.mpr hlt.le,
        (scalarChart L i).left_inv hs⟩
    rw [scaledCutoff_eq_zero hr hdist]
    ring
  · exact poleSingPt_of_notMem L m i w r j y hs

lemma poleSingPt_glue (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) (r : ℝ)
    (j₁ j₂ y : M) (h₁ : y ∈ (L.chart j₁).source) (h₂ : y ∈ (L.chart j₂).source) :
    poleSingPt L m i w r j₂ y = (L.transition j₁ j₂ y ^ m)⁻¹ * poleSingPt L m i w r j₁ y := by
  by_cases hi : y ∈ (L.chart i).source
  · rw [poleSingPt_of_mem L m i w r j₂ y hi, poleSingPt_of_mem L m i w r j₁ y hi,
      ← L.transition_comp i j₁ j₂ y hi h₁ h₂, mul_pow, mul_inv_rev]
    ring
  · rw [poleSingPt_of_notMem L m i w r j₂ y hi, poleSingPt_of_notMem L m i w r j₁ y hi, mul_zero]

lemma poleSingPt_smooth_away (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) {r : ℝ}
    (hr : 0 < r) (hball : closedBall w r ⊆ (scalarChart L i).target)
    (j y : M) (hj : y ∈ (L.chart j).source) (hyw : y ≠ (scalarChart L i).symm w) :
    ContDiffAt ℝ ∞ (fun ζ : ℂ => poleSingPt L m i w r j ((scalarChart L j).symm ζ))
      (scalarChart L j y) := by
  let ei := scalarChart L i
  let ej := scalarChart L j
  have hw_tgt : w ∈ ei.target := hball (mem_closedBall_self hr.le)
  have hcont : Tendsto ej.symm (𝓝 (ej y)) (𝓝 y) := by
    have hc := (ej.continuousOn_symm.continuousAt (ej.open_target.mem_nhds (ej.map_source hj))).tendsto
    rwa [ej.left_inv hj] at hc
  by_cases hyin : y ∈ poleDisk L i w r
  · obtain ⟨ξ, hξ, hξ_eq⟩ := hyin
    have hξt : ξ ∈ ei.target := hball hξ
    have hyi : y ∈ (L.chart i).source := hξ_eq ▸ ei.map_target hξt
    have hξ_val : ei y = ξ := by rw [← hξ_eq]; exact ei.right_inv hξt
    have hξ_ne : ei y - w ≠ 0 := by
      intro h0
      apply hyw
      have heq : ei y = w := sub_eq_zero.mp h0
      rw [← ei.left_inv hyi, heq]
    let T : ℂ → ℂ := ei ∘ ej.symm
    have hTan : AnalyticAt ℂ T (ej y) := by
      have h1 := analytic_chart_change L i j y hyi hj
      have hcoord : L.chart j y = scalarCoord.symm (ej y) :=
        (scalarCoord.symm_apply_apply (L.chart j y)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt (ej y)))
    have htr_an : AnalyticAt ℂ (fun ζ => (L.transition j i (ej.symm ζ)) ^ m) (ej y) := by
      have h1 := (L.transition_holomorphic j i (L.chart j y)
        ⟨(L.chart j).map_source hj, by simpa [(L.chart j).left_inv hj] using hyi⟩).pow m
      have hcoord : L.chart j y = scalarCoord.symm (ej y) :=
        (scalarCoord.symm_apply_apply (L.chart j y)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt (ej y))
    have hTval : T (ej y) = ei y := by dsimp [T]; rw [ej.left_inv hj]
    have hpole_an : AnalyticAt ℂ (fun ζ => 1 / ((π : ℂ) * (T ζ - w))) (ej y) := by
      apply analyticAt_const.div
      · exact analyticAt_const.mul (hTan.sub analyticAt_const)
      · rw [hTval]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hξ_ne
    have hprod : ContDiffAt ℝ ∞ (fun ζ : ℂ =>
        (L.transition j i (ej.symm ζ)) ^ m * scaledCutoff w r (T ζ) *
          (1 / ((π : ℂ) * (T ζ - w)))) (ej y) :=
      (((htr_an.contDiffAt.restrict_scalars ℝ).mul
        (((contDiff_scaledCutoff w hr).contDiffAt).comp (ej y)
          (hTan.contDiffAt.restrict_scalars ℝ))).mul
        (hpole_an.contDiffAt.restrict_scalars ℝ))
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually ((L.chart i).open_source.mem_nhds hyi),
      hcont.eventually ((L.chart j).open_source.mem_nhds hj)] with ζ hζi hζj
    let q := ej.symm ζ
    change poleSingPt L m i w r j q = _
    rw [poleSingPt_of_mem L m i w r j q hζi, ← transport_reverse L m i j q hζi hζj]
    rfl
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually ((isClosed_poleDisk L i w r hball).isOpen_compl.mem_nhds hyin)]
      with ζ hζ
    exact poleSingPt_zero_off_disk L m i w hr j _ hζ

lemma poleForm_zero_near_center (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) {r : ℝ}
    (hr : 0 < r) (hball : closedBall w r ⊆ (scalarChart L i).target)
    (j : M) (hjx : (scalarChart L i).symm w ∈ (L.chart j).source) :
    ∀ᶠ ζ in 𝓝 (scalarChart L j ((scalarChart L i).symm w)),
      DbarDisk.dbar (fun ξ => poleSingPt L m i w r j ((scalarChart L j).symm ξ)) ζ = 0 := by
  let ei := scalarChart L i
  let ej := scalarChart L j
  let x_w := ei.symm w
  have hw_tgt : w ∈ ei.target := hball (mem_closedBall_self hr.le)
  have hxi : x_w ∈ (L.chart i).source := ei.map_target hw_tgt
  have heiw : ei x_w = w := ei.right_inv hw_tgt
  let W : Set M := ei.source ∩ ei ⁻¹' ball w (r / 2)
  have hW : IsOpen W := ei.isOpen_inter_preimage isOpen_ball
  have hxW : x_w ∈ W := ⟨hxi, by rw [mem_preimage, heiw]; exact mem_ball_self (half_pos hr)⟩
  let z₀ := ej x_w
  have hz₀ : z₀ ∈ ej.target ∩ ej.symm ⁻¹' W :=
    ⟨ej.map_source hjx, by change ej.symm (ej x_w) ∈ W; rwa [ej.left_inv hjx]⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ((ej.isOpen_inter_preimage_symm hW).mem_nhds hz₀)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with ζ hζ
  refine DbarDisk.dbar_eq_zero_of_punctured_holo hδ (fun ξ hξ hξ_ne => ?_) ζ hζ
  have hξW := hsub hξ
  let y := ej.symm ξ
  have hyj : y ∈ (L.chart j).source := ej.map_target hξW.1
  have hyi : y ∈ (L.chart i).source := hξW.2.1
  have hy_ne : ei y - w ≠ 0 := by
    intro h0
    apply hξ_ne
    have heq : y = x_w := by
      rw [← ei.left_inv hyi, sub_eq_zero.mp h0]
    change ξ = ej x_w
    rw [← heq, ej.right_inv hξW.1]
  let T : ℂ → ℂ := ei ∘ ej.symm
  have hTan : AnalyticAt ℂ T ξ := by
    have h1 := analytic_chart_change L i j y hyi hyj
    have hcoord : L.chart j y = scalarCoord.symm ξ :=
      (L.chart j).right_inv (show scalarCoord.symm ξ ∈ (L.chart j).target from hξW.1)
    rw [hcoord] at h1
    exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt ξ))
  have htr_an : AnalyticAt ℂ (fun u => (L.transition j i (ej.symm u)) ^ m) ξ := by
    have h1 := (L.transition_holomorphic j i (L.chart j y)
      ⟨(L.chart j).map_source hyj, by simpa [(L.chart j).left_inv hyj] using hyi⟩).pow m
    have hcoord : L.chart j y = scalarCoord.symm ξ :=
      (L.chart j).right_inv (show scalarCoord.symm ξ ∈ (L.chart j).target from hξW.1)
    rw [hcoord] at h1
    exact h1.comp (scalarCoord.symm.analyticAt ξ)
  have hpole_an : AnalyticAt ℂ (fun u => 1 / ((π : ℂ) * (T u - w))) ξ := by
    apply analyticAt_const.div
    · exact analyticAt_const.mul (hTan.sub analyticAt_const)
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hy_ne
  refine (htr_an.differentiableAt.mul hpole_an.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hξ] with u hu
  have huW := hsub hu
  let q := ej.symm u
  have hqj : q ∈ (L.chart j).source := ej.map_target huW.1
  have hqi : q ∈ (L.chart i).source := huW.2.1
  change poleSingPt L m i w r j q = _
  rw [poleSingPt_of_mem L m i w r j q hqi,
    scaledCutoff_eq_one hr (ball_subset_closedBall huW.2.2), mul_one,
    ← transport_reverse L m i j q hqi hqj]
  rfl

/-- Globally smooth Cauchy-pole `(0,1)`-form `∂̄(transport * scaledCutoff w r * (1 / (π * (z_i - w))))`. -/
def poleForm (L : HolomorphicLineBundle 1 M) (m : ℕ) (i : M) (w : ℂ) (r : ℝ)
    (hr : 0 < r) (hball : closedBall w r ⊆ (scalarChart L i).target) :
    Smooth01Form L m where
  val j z := DbarDisk.dbar (fun ζ => poleSingPt L m i w r j ((scalarChart L j).symm ζ)) z
  smooth j z hz := by
    let ej := scalarChart L j
    let y := ej.symm z
    have hyj : y ∈ (L.chart j).source := ej.map_target hz
    by_cases hyw : y = (scalarChart L i).symm w
    · have hz_eq : z = ej ((scalarChart L i).symm w) := by
        rw [← hyw]; exact (ej.right_inv hz).symm
      rw [hz_eq]
      have hev0 := poleForm_zero_near_center L m i w hr hball j (hyw ▸ hyj)
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev0).contDiffWithinAt
    · have hsm := poleSingPt_smooth_away L m i w hr hball j y hyj hyw
      rw [ej.right_inv hz] at hsm
      exact (FujitaDiskLeray.smooth_dbar hsm).contDiffWithinAt
  trans j₁ j₂ y h₁ h₂ := by
    by_cases hyw : y = (scalarChart L i).symm w
    · rw [hyw]
      have h0₂ := Filter.Eventually.self_of_nhds
        (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w r j₂ ((scalarChart L j₂).symm ξ)) ζ = 0)
        (poleForm_zero_near_center L m i w hr hball j₂ (hyw ▸ h₂))
      have h0₁ := Filter.Eventually.self_of_nhds
        (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w r j₁ ((scalarChart L j₁).symm ξ)) ζ = 0)
        (poleForm_zero_near_center L m i w hr hball j₁ (hyw ▸ h₁))
      rw [h0₂, h0₁]
      ring
    · let e₁ := scalarChart L j₁
      let e₂ := scalarChart L j₂
      let T : ℂ → ℂ := e₁ ∘ e₂.symm
      let z₂ := e₂ y
      have hTz₂ : T z₂ = e₁ y := by dsimp [T, z₂]; rw [e₂.left_inv h₂]
      have hTan : AnalyticAt ℂ T z₂ := by
        have hch := analytic_chart_change L j₁ j₂ y h₁ h₂
        have hcoord : L.chart j₂ y = scalarCoord.symm z₂ :=
          (scalarCoord.symm_apply_apply (L.chart j₂ y)).symm
        rw [hcoord] at hch
        exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt z₂))
      have htr_an : AnalyticAt ℂ (fun ζ => (L.transition j₂ j₁ (e₂.symm ζ)) ^ m) z₂ := by
        have htr := (L.transition_holomorphic j₂ j₁ (L.chart j₂ y)
          ⟨(L.chart j₂).map_source h₂, by simpa [(L.chart j₂).left_inv h₂] using h₁⟩).pow m
        have hcoord : L.chart j₂ y = scalarCoord.symm z₂ :=
          (scalarCoord.symm_apply_apply (L.chart j₂ y)).symm
        rw [hcoord] at htr
        exact htr.comp (scalarCoord.symm.analyticAt z₂)
      have hg₁_sm : ContDiffAt ℝ ∞ (fun ζ => poleSingPt L m i w r j₁ (e₁.symm ζ)) (T z₂) := by
        rw [hTz₂]
        exact poleSingPt_smooth_away L m i w hr hball j₁ y h₁ hyw
      have hev : (fun ζ => poleSingPt L m i w r j₂ (e₂.symm ζ)) =ᶠ[𝓝 z₂]
          fun ζ => (L.transition j₂ j₁ (e₂.symm ζ)) ^ m * poleSingPt L m i w r j₁ (e₁.symm (T ζ)) := by
        have hopen := e₂.isOpen_inter_preimage_symm (L.chart j₁).open_source
        have hmem : z₂ ∈ e₂.target ∩ e₂.symm ⁻¹' (L.chart j₁).source :=
          ⟨e₂.map_source h₂, by simpa [z₂, e₂.left_inv h₂] using h₁⟩
        filter_upwards [hopen.mem_nhds hmem] with ζ hζ
        let q := e₂.symm ζ
        have hq₂ : q ∈ (L.chart j₂).source := e₂.map_target hζ.1
        have hq₁ : q ∈ (L.chart j₁).source := hζ.2
        have hTq : e₁.symm (T ζ) = q := e₁.left_inv hq₁
        rw [hTq, poleSingPt_glue L m i w r j₁ j₂ q hq₁ hq₂,
          ← transport_reverse L m j₁ j₂ q hq₁ hq₂]
        rfl
      rw [DbarDisk.dbar_congr hev,
        DbarDisk.dbar_fun_mul (f := fun ζ => (L.transition j₂ j₁ (e₂.symm ζ)) ^ m)
          (g := fun ζ => poleSingPt L m i w r j₁ (e₁.symm (T ζ)))
          (htr_an.differentiableAt.restrictScalars ℝ)
          ((hg₁_sm.differentiableAt (by simp)).comp z₂ (hTan.differentiableAt.restrictScalars ℝ)),
        DbarDisk.dbar_eq_zero_of_differentiableAt htr_an.differentiableAt, mul_zero, add_zero]
      have hcomp := dbar_comp_holomorphic
        (g := fun ζ => poleSingPt L m i w r j₁ (e₁.symm ζ)) (T := T) (z := z₂)
        (hg₁_sm.differentiableAt (by simp)) hTan.differentiableAt
      change (L.transition j₂ j₁ (e₂.symm z₂)) ^ m *
        DbarDisk.dbar ((fun ζ => poleSingPt L m i w r j₁ (e₁.symm ζ)) ∘ T) z₂ = _
      rw [hcomp, hTz₂, e₂.left_inv h₂]
      change transport L m j₁ j₂ y * _ = _
      rw [transport_reverse L m j₁ j₂ y h₁ h₂]

/-- Independence of `dolbeaultEval (poleForm L m i w r)` from the cutoff radius `r`. -/
lemma dolbeaultEval_poleForm_indep {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (i : M) (w : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁ : closedBall w r₁ ⊆ (scalarChart L i).target)
    (hb₂ : closedBall w r₂ ⊆ (scalarChart L i).target) :
    dolbeaultEval C Λ (poleForm L m i w r₁ hr₁ hb₁) =
      dolbeaultEval C Λ (poleForm L m i w r₂ hr₂ hb₂) := by
  let φ : M → ℂ → ℂ := fun j z =>
    poleSingPt L m i w r₁ j ((scalarChart L j).symm z) -
      poleSingPt L m i w r₂ j ((scalarChart L j).symm z)
  have hφ_fr : ∀ j₁ j₂ y, y ∈ (L.chart j₁).source → y ∈ (L.chart j₂).source →
      φ j₂ (scalarChart L j₂ y) = (L.transition j₁ j₂ y ^ m)⁻¹ * φ j₁ (scalarChart L j₁ y) := by
    intro j₁ j₂ y h₁ h₂
    dsimp only [φ]
    rw [(scalarChart L j₂).left_inv h₂, (scalarChart L j₁).left_inv h₁,
      poleSingPt_glue L m i w r₁ j₁ j₂ y h₁ h₂, poleSingPt_glue L m i w r₂ j₁ j₂ y h₁ h₂]
    ring
  let r_min := min r₁ r₂
  have hr_min : 0 < r_min := lt_min hr₁ hr₂
  have hφ_zero_near : ∀ j : M, (scalarChart L i).symm w ∈ (L.chart j).source →
      ∀ᶠ ζ in 𝓝 (scalarChart L j ((scalarChart L i).symm w)), φ j ζ = 0 := by
    intro j hjx
    let ei := scalarChart L i
    let ej := scalarChart L j
    let x_w := ei.symm w
    have hw_tgt : w ∈ ei.target := hb₁ (mem_closedBall_self hr₁.le)
    have hxi : x_w ∈ (L.chart i).source := ei.map_target hw_tgt
    have heiw : ei x_w = w := ei.right_inv hw_tgt
    let W : Set M := ei.source ∩ ei ⁻¹' ball w (r_min / 2)
    have hW : IsOpen W := ei.isOpen_inter_preimage isOpen_ball
    have hxW : x_w ∈ W := ⟨hxi, by rw [mem_preimage, heiw]; exact mem_ball_self (half_pos hr_min)⟩
    have hcont : Tendsto ej.symm (𝓝 (ej x_w)) (𝓝 x_w) := by
      have hc := (ej.continuousOn_symm.continuousAt
        (ej.open_target.mem_nhds (ej.map_source hjx))).tendsto
      rwa [ej.left_inv hjx] at hc
    filter_upwards [hcont.eventually (hW.mem_nhds hxW)] with ζ hζ
    let y := ej.symm ζ
    have hyi : y ∈ (L.chart i).source := hζ.1
    have hb_r1 : ei y ∈ closedBall w (r₁ / 2) :=
      closedBall_subset_closedBall (by linarith [show r_min ≤ r₁ from min_le_left r₁ r₂])
        (ball_subset_closedBall hζ.2)
    have hb_r2 : ei y ∈ closedBall w (r₂ / 2) :=
      closedBall_subset_closedBall (by linarith [show r_min ≤ r₂ from min_le_right r₁ r₂])
        (ball_subset_closedBall hζ.2)
    dsimp only [φ]
    change poleSingPt L m i w r₁ j y - poleSingPt L m i w r₂ j y = 0
    rw [poleSingPt_of_mem L m i w r₁ j y hyi, poleSingPt_of_mem L m i w r₂ j y hyi,
      scaledCutoff_eq_one hr₁ hb_r1, scaledCutoff_eq_one hr₂ hb_r2, sub_self]
  have hφ_sm : ∀ j : M, ContDiffOn ℝ ∞ (φ j) (scalarChart L j).target := by
    intro j z hz
    let ej := scalarChart L j
    let y := ej.symm z
    have hyj : y ∈ (L.chart j).source := ej.map_target hz
    by_cases hyw : y = (scalarChart L i).symm w
    · have hz_eq : z = ej ((scalarChart L i).symm w) := by
        rw [← hyw]; exact (ej.right_inv hz).symm
      rw [hz_eq]
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hφ_zero_near j (hyw ▸ hyj))).contDiffWithinAt
    · have h1 := poleSingPt_smooth_away L m i w hr₁ hb₁ j y hyj hyw
      have h2 := poleSingPt_smooth_away L m i w hr₂ hb₂ j y hyj hyw
      rw [ej.right_inv hz] at h1 h2
      exact (h1.sub h2).contDiffWithinAt
  have hdbar_eq : ∀ (j : M), ∀ z ∈ (scalarChart L j).target,
      (formSub (poleForm L m i w r₁ hr₁ hb₁) (poleForm L m i w r₂ hr₂ hb₂)).val j z =
        (dbarOfSmoothScalarSection L m φ hφ_sm hφ_fr).val j z := by
    intro j z hz
    let ej := scalarChart L j
    let y := ej.symm z
    have hyj : y ∈ (L.chart j).source := ej.map_target hz
    by_cases hyw : y = (scalarChart L i).symm w
    · have hz_eq : z = ej ((scalarChart L i).symm w) := by
        rw [← hyw]; exact (ej.right_inv hz).symm
      rw [hz_eq]
      have h0_1 := Filter.Eventually.self_of_nhds
        (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w r₁ j (ej.symm ξ)) ζ = 0)
        (poleForm_zero_near_center L m i w hr₁ hb₁ j (hyw ▸ hyj))
      have h0_2 := Filter.Eventually.self_of_nhds
        (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w r₂ j (ej.symm ξ)) ζ = 0)
        (poleForm_zero_near_center L m i w hr₂ hb₂ j (hyw ▸ hyj))
      have h0_φ : DbarDisk.dbar (φ j) (ej ((scalarChart L i).symm w)) = 0 := by
        rw [DbarDisk.dbar_congr (hφ_zero_near j (hyw ▸ hyj)), DbarDisk.dbar_const]
      dsimp only [formSub, poleForm, dbarOfSmoothScalarSection]
      rw [h0_1, h0_2, h0_φ, sub_zero]
    · have h1 := (poleSingPt_smooth_away L m i w hr₁ hb₁ j y hyj hyw).differentiableAt (by simp)
      have h2 := (poleSingPt_smooth_away L m i w hr₂ hb₂ j y hyj hyw).differentiableAt (by simp)
      rw [ej.right_inv hz] at h1 h2
      dsimp only [formSub, poleForm, dbarOfSmoothScalarSection, φ]
      exact (DbarDisk.dbar_fun_sub h1 h2).symm
  have hsub0 : dolbeaultEval C Λ (formSub (poleForm L m i w r₁ hr₁ hb₁)
      (poleForm L m i w r₂ hr₂ hb₂)) = 0 :=
    (dolbeaultEval_congr C Λ hΛ hdbar_eq).trans (dolbeaultEval_dbarOfSmooth C Λ hΛ φ hφ_sm hφ_fr)
  rw [dolbeaultEval_sub C Λ hΛ] at hsub0
  exact sub_eq_zero.mp hsub0

lemma exists_closedBall_in_scalarTarget (L : HolomorphicLineBundle 1 M) (i : M) {w : ℂ}
    (hw : w ∈ (scalarChart L i).target) :
    ∃ r : ℝ, 0 < r ∧ closedBall w r ⊆ (scalarChart L i).target := by
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp ((scalarChart L i).open_target.mem_nhds hw)
  exact ⟨d / 2, half_pos hd, (closedBall_subset_ball (half_lt_self hd)).trans hb⟩

/-- Value of the dual section `s` in chart `i` at `z : Coordinates 1`. -/
def dualSectionVal {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (i : M) (z : Coordinates 1) : ℂ :=
  @dite _ (scalarCoord z ∈ (scalarChart L i).target) (Classical.propDecidable _)
    (fun hw =>
      let ch := exists_closedBall_in_scalarTarget L i hw
      dolbeaultEval C Λ (poleForm L m i (scalarCoord z) ch.choose ch.choose_spec.1 ch.choose_spec.2))
    (fun _ => 0)

lemma dualSectionVal_eq_poleForm {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (i : M) {z : Coordinates 1} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (scalarCoord z) r ⊆ (scalarChart L i).target) :
    dualSectionVal C Λ i z =
      dolbeaultEval C Λ (poleForm L m i (scalarCoord z) r hr hball) := by
  classical
  have hw : scalarCoord z ∈ (scalarChart L i).target := hball (mem_closedBall_self hr.le)
  unfold dualSectionVal
  rw [dif_pos hw]
  exact dolbeaultEval_poleForm_indep C Λ hΛ i (scalarCoord z) _ hr _ hball

/-- **Step 3 Transition Theorem**: `dualSectionVal` transforms by `adjointTransition L m i k x`
across every pair of overlapping charts `i, k`! -/
theorem dualSectionVal_trans {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (Λ : boundedCocycles L m Subtype.val (C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (C.U 1),
      Λ (differenceMap L m Subtype.val (C.U 1) g) = 0)
    (i k x : M) (hi : x ∈ (L.chart i).source) (hk : x ∈ (L.chart k).source) :
    dualSectionVal C Λ k (L.chart k x) =
      adjointTransition L m i k x * dualSectionVal C Λ i (L.chart i x) := by
  let ei := scalarChart L i
  let ek := scalarChart L k
  let w_i : ℂ := ei x
  let w_k : ℂ := ek x
  let T : ℂ → ℂ := ek ∘ ei.symm
  let S : ℂ → ℂ := ei ∘ ek.symm
  have hT_wi : T w_i = w_k := by dsimp [T, w_i, w_k]; rw [ei.left_inv hi]
  have hS_wk : S w_k = w_i := by dsimp [S, w_i, w_k]; rw [ek.left_inv hk]
  have hTan : AnalyticAt ℂ T w_i := by
    have h1 := analytic_chart_change L k i x hk hi
    have hcoord : L.chart i x = scalarCoord.symm w_i :=
      (scalarCoord.symm_apply_apply (L.chart i x)).symm
    rw [hcoord] at h1
    exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w_i))
  have hSan : AnalyticAt ℂ S w_k := by
    have h1 := analytic_chart_change L i k x hi hk
    have hcoord : L.chart k x = scalarCoord.symm w_k :=
      (scalarCoord.symm_apply_apply (L.chart k x)).symm
    rw [hcoord] at h1
    exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt w_k))
  have hST_id : S ∘ T =ᶠ[𝓝 w_i] id := by
    have hopen := ei.isOpen_inter_preimage_symm (L.chart k).open_source
    have hmem : w_i ∈ ei.target ∩ ei.symm ⁻¹' (L.chart k).source :=
      ⟨ei.map_source hi, by simpa [w_i, ei.left_inv hi] using hk⟩
    filter_upwards [hopen.mem_nhds hmem] with ζ hζ
    dsimp only [S, T, Function.comp_apply, id]
    rw [ek.left_inv hζ.2, ei.right_inv hζ.1]
  have hderiv_mul : deriv S w_k * deriv T w_i = 1 := by
    have hc := deriv_comp w_i (hT_wi.symm ▸ hSan.differentiableAt) hTan.differentiableAt
    rw [hT_wi] at hc
    rw [← hc, hST_id.deriv_eq, deriv_id]
  have hderivT_ne : deriv T w_i ≠ 0 := right_ne_zero_of_mul_eq_one hderiv_mul
  let H : ℂ → ℂ := dslope T w_i
  have hHan : AnalyticAt ℂ H w_i := dividedDifference hTan
  have hH_wi : H w_i = deriv T w_i := dslope_same T w_i
  let A : ℂ → ℂ := fun ζ => (L.transition i k (ei.symm ζ)) ^ m
  have hAan : AnalyticAt ℂ A w_i := by
    have h1 := (L.transition_holomorphic i k (L.chart i x)
      ⟨(L.chart i).map_source hi, by simpa [(L.chart i).left_inv hi] using hk⟩).pow m
    have hcoord : L.chart i x = scalarCoord.symm w_i :=
      (scalarCoord.symm_apply_apply (L.chart i x)).symm
    rw [hcoord] at h1
    exact h1.comp (scalarCoord.symm.analyticAt w_i)
  have hA_wi : A w_i = L.transition i k x ^ m := by dsimp [A, w_i]; rw [ei.left_inv hi]
  let F : ℂ → ℂ := fun ζ => A ζ / H ζ
  have hFan : AnalyticAt ℂ F w_i := hAan.div hHan (hH_wi ▸ hderivT_ne)
  have hF_wi : F w_i = adjointTransition L m i k x := by
    dsimp only [F]
    rw [hA_wi, hH_wi, adjointTransition_eq_deriv_mul L m i k x hi hk]
    have hS_inv : deriv S w_k = (deriv T w_i)⁻¹ := eq_inv_of_mul_eq_one_left hderiv_mul
    rw [hS_inv]
    field_simp [hderivT_ne]
  let Q : ℂ → ℂ := fun ζ => (1 / (π : ℂ)) * dslope F w_i ζ
  have hQan : AnalyticAt ℂ Q w_i := analyticAt_const.mul (dividedDifference hFan)
  -- Pick `δ > 0` where `Q` is analytic, `H ≠ 0`, and `ei.symm '' closedBall w_i (2 * δ) ⊆ (L.chart i).source ∩ (L.chart k).source`.
  have hev_Q : ∀ᶠ ζ in 𝓝 w_i, AnalyticAt ℂ Q ζ ∧ H ζ ≠ 0 ∧
      ζ ∈ ei.target ∩ ei.symm ⁻¹' (L.chart k).source := by
    have h1 := hQan.eventually_analyticAt
    have h2 := hHan.continuousAt.eventually_ne (hH_wi ▸ hderivT_ne)
    have h3 := (ei.isOpen_inter_preimage_symm (L.chart k).open_source).mem_nhds
      ⟨ei.map_source hi, by simpa [w_i, ei.left_inv hi] using hk⟩
    filter_upwards [h1, h2, h3] with ζ a b c using ⟨a, b, c⟩
  obtain ⟨d₀, hd₀, hball_Q⟩ := Metric.mem_nhds_iff.mp hev_Q
  let δ := d₀ / 3
  have hδ : 0 < δ := by positivity
  have hcb_i : closedBall w_i δ ⊆ ei.target := fun ζ hζ =>
    (hball_Q (closedBall_subset_ball (by dsimp [δ]; linarith) hζ)).2.2.1
  -- Pick `r_k > 0` so small that `ek.symm '' closedBall w_k r_k ⊆ ei.symm '' ball w_i (δ / 2)`.
  have hW_i_open : IsOpen (ei.source ∩ ei ⁻¹' ball w_i (δ / 2)) :=
    ei.isOpen_inter_preimage isOpen_ball
  have hx_Wi : x ∈ ei.source ∩ ei ⁻¹' ball w_i (δ / 2) :=
    ⟨hi, mem_ball_self (half_pos hδ)⟩
  obtain ⟨dk, hdk, hball_k⟩ := Metric.mem_nhds_iff.mp
    ((ek.isOpen_inter_preimage_symm hW_i_open).mem_nhds
      ⟨ek.map_source hk, by simpa [w_k, ek.left_inv hk] using hx_Wi⟩)
  let r_k := dk / 2
  have hr_k : 0 < r_k := half_pos hdk
  have hcb_k_sub : closedBall w_k r_k ⊆ ek.target ∩ ek.symm ⁻¹' (ei.source ∩ ei ⁻¹' ball w_i (δ / 2)) :=
    (closedBall_subset_ball (half_lt_self hdk)).trans hball_k
  have hcb_k : closedBall w_k r_k ⊆ ek.target := fun ζ hζ => (hcb_k_sub hζ).1
  rw [dualSectionVal_eq_poleForm C Λ hΛ k (z := L.chart k x) hr_k hcb_k,
    dualSectionVal_eq_poleForm C Λ hΛ i (z := L.chart i x) hδ hcb_i,
    ← dolbeaultEval_smul C Λ hΛ]
  -- Build the global smooth section `ψ` in `frame` whose `dbar` equals `poleForm k - adj • poleForm i`!
  -- Specifically, `ψ` is the sum of:
  -- `ψ₁`: cutoff switch `(L.transition k j y ^ m)⁻¹ * (scaledCutoff w_k r_k (ek y) - scaledCutoff w_i δ (ei y)) / (π * (ek y - w_k))`
  -- `ψ₂`: divided difference `(L.transition i j y ^ m)⁻¹ * scaledCutoff w_i δ (ei y) * Q (ei y)`!
  let ψ_pt : M → M → ℂ := fun j y =>
    (@dite _ (y ∈ (L.chart i).source ∧ y ∈ (L.chart k).source) (Classical.propDecidable _)
      (fun _ => (L.transition k j y ^ m)⁻¹ *
        (scaledCutoff w_k r_k (ek y) - scaledCutoff w_i δ (ei y)) *
        (1 / ((π : ℂ) * (ek y - w_k))))
      (fun _ => 0)) +
    (@dite _ (y ∈ (L.chart i).source) (Classical.propDecidable _)
      (fun _ => (L.transition i j y ^ m)⁻¹ * scaledCutoff w_i δ (ei y) * Q (ei y))
      (fun _ => 0))
  let ψ : M → ℂ → ℂ := fun j z => ψ_pt j ((scalarChart L j).symm z)
  -- Pointwise equality away from `x` (when `y ∈ (L.chart j).source`):
  have hψ_away : ∀ (j y : M), y ∈ (L.chart j).source → y ≠ x →
      ψ_pt j y = poleSingPt L m k w_k r_k j y -
        adjointTransition L m i k x * poleSingPt L m i w_i δ j y := by
    intro j y hyj hyx
    classical
    dsimp only [ψ_pt]
    by_cases hyi : y ∈ (L.chart i).source
    · rw [dif_pos hyi]
      by_cases hyk : y ∈ (L.chart k).source
      · rw [dif_pos ⟨hyi, hyk⟩, poleSingPt_of_mem L m k w_k r_k j y hyk,
          poleSingPt_of_mem L m i w_i δ j y hyi]
        by_cases hdist_i : δ ≤ dist (ei y) w_i
        · rw [scaledCutoff_eq_zero hδ hdist_i]
          ring
        · have hy_ball : ei y ∈ ball w_i (2 * δ) :=
            Metric.mem_ball.mpr (by linarith [not_le.mp hdist_i])
          have hy_Q := hball_Q (ball_subset_ball (by dsimp [δ]; linarith) hy_ball)
          have hH_ne : H (ei y) ≠ 0 := hy_Q.2.1
          have hei_ne : ei y - w_i ≠ 0 :=
            sub_ne_zero.mpr fun heq => hyx (ei.injOn hyi hi heq)
          have hT_ey : T (ei y) = ek y := by dsimp [T]; rw [ei.left_inv hyi]
          have hT_sub : ek y - w_k = (ei y - w_i) * H (ei y) := by
            rw [← hT_ey, ← hT_wi]
            have hds := sub_smul_dslope T w_i (ei y)
            dsimp only [H]
            rw [smul_eq_mul] at hds
            exact hds.symm
          have hA_ey : A (ei y) = L.transition i k y ^ m := by
            dsimp [A]; rw [ei.left_inv hyi]
          have hQ_ey : Q (ei y) =
              (1 / ((π : ℂ) * (ei y - w_i))) * (F (ei y) - adjointTransition L m i k x) := by
            dsimp only [Q]
            rw [dslope_of_ne F (sub_ne_zero.mp hei_ne), slope_def_field, hF_wi]
            have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi, hei_ne]
          have hF_ey : F (ei y) = L.transition i k y ^ m / H (ei y) := by
            dsimp only [F]; rw [hA_ey]
          have htr_ki : (L.transition k j y ^ m)⁻¹ =
              (L.transition i j y ^ m)⁻¹ * L.transition i k y ^ m := by
            have hc := congrArg (· ^ m) (L.transition_comp i k j y hyi hyk hyj)
            rw [mul_pow] at hc
            have hkj_ne : L.transition k j y ^ m ≠ 0 :=
              pow_ne_zero m (L.transition_ne k j y hyk hyj)
            have hij_ne : L.transition i j y ^ m ≠ 0 :=
              pow_ne_zero m (L.transition_ne i j y hyi hyj)
            field_simp [hkj_ne, hij_ne]
            rw [← hc]
          have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          rw [hQ_ey, hF_ey, htr_ki, hT_sub]
          dsimp only [ei, ek, w_i, w_k] at hei_ne hH_ne ⊢
          field_simp [hpi, hei_ne, hH_ne]
          ring
      · rw [dif_neg (fun h => hyk h.2), poleSingPt_of_notMem L m k w_k r_k j y hyk,
          poleSingPt_of_mem L m i w_i δ j y hyi]
        have hdist_i : δ ≤ dist (ei y) w_i := by
          by_contra! hlt
          have hmem_cb : ei y ∈ closedBall w_i δ := Metric.mem_closedBall.mpr hlt.le
          have hky : ei.symm (ei y) ∈ (L.chart k).source :=
            (hball_Q (closedBall_subset_ball (by dsimp [δ]; linarith) hmem_cb)).2.2.2
          rw [ei.left_inv hyi] at hky
          exact hyk hky
        rw [scaledCutoff_eq_zero hδ hdist_i]
        ring
    · rw [dif_neg (fun h => hyi h.1), dif_neg hyi, poleSingPt_of_notMem L m i w_i δ j y hyi]
      have hnot_k : y ∉ poleDisk L k w_k r_k := by
        rintro ⟨ζ, hζ, rfl⟩
        exact hyi (hcb_k_sub hζ).2.1
      rw [poleSingPt_zero_off_disk L m k w_k hr_k j y hnot_k]
      ring
  -- Frame transformation law of `ψ`
  have hψ_fr : ∀ j₁ j₂ y, y ∈ (L.chart j₁).source → y ∈ (L.chart j₂).source →
      ψ j₂ (scalarChart L j₂ y) = (L.transition j₁ j₂ y ^ m)⁻¹ * ψ j₁ (scalarChart L j₁ y) := by
    intro j₁ j₂ y h₁ h₂
    classical
    dsimp only [ψ, ψ_pt]
    rw [(scalarChart L j₂).left_inv h₂, (scalarChart L j₁).left_inv h₁]
    by_cases hyi : y ∈ (L.chart i).source
    · rw [dif_pos hyi, dif_pos hyi, ← L.transition_comp i j₁ j₂ y hyi h₁ h₂, mul_pow, mul_inv_rev]
      by_cases hyk : y ∈ (L.chart k).source
      · rw [dif_pos ⟨hyi, hyk⟩, dif_pos ⟨hyi, hyk⟩,
          ← L.transition_comp k j₁ j₂ y hyk h₁ h₂, mul_pow, mul_inv_rev]
        ring
      · rw [dif_neg (fun h => hyk h.2), dif_neg (fun h => hyk h.2)]
        ring
    · have hnot_ik : ¬(y ∈ (L.chart i).source ∧ y ∈ (L.chart k).source) := fun h => hyi h.1
      simp [dif_neg hnot_ik, dif_neg hyi]
  -- Analytic germ of `ψ j` at `ej x` when `x ∈ (L.chart j).source`
  have hψ_near_x : ∀ (j : M) (hjx : x ∈ (L.chart j).source),
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (scalarChart L j x) ∧ ψ j =ᶠ[𝓝 (scalarChart L j x)] g := by
    intro j hjx
    classical
    let ej := scalarChart L j
    let T_ij : ℂ → ℂ := ei ∘ ej.symm
    have hTij_an : AnalyticAt ℂ T_ij (ej x) := by
      have h1 := analytic_chart_change L i j x hi hjx
      have hcoord : L.chart j x = scalarCoord.symm (ej x) :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact (scalarCoord.analyticAt _).comp (h1.comp (scalarCoord.symm.analyticAt (ej x)))
    have hTij_val : T_ij (ej x) = w_i := by dsimp [T_ij, w_i]; rw [ej.left_inv hjx]
    have htr_ji : AnalyticAt ℂ (fun ζ => (L.transition j i (ej.symm ζ)) ^ m) (ej x) := by
      have h1 := (L.transition_holomorphic j i (L.chart j x)
        ⟨(L.chart j).map_source hjx, by simpa [(L.chart j).left_inv hjx] using hi⟩).pow m
      have hcoord : L.chart j x = scalarCoord.symm (ej x) :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at h1
      exact h1.comp (scalarCoord.symm.analyticAt (ej x))
    let g : ℂ → ℂ := fun ζ => (L.transition j i (ej.symm ζ)) ^ m * Q (T_ij ζ)
    have hgan : AnalyticAt ℂ g (ej x) :=
      htr_ji.mul ((hTij_val.symm ▸ hQan).comp hTij_an)
    refine ⟨g, hgan, ?_⟩
    let Wk : Set M := ek.source ∩ ek ⁻¹' ball w_k (r_k / 2)
    have hWk : IsOpen Wk := ek.isOpen_inter_preimage isOpen_ball
    have hxWk : x ∈ Wk := ⟨hk, mem_ball_self (half_pos hr_k)⟩
    have hopen := ej.isOpen_inter_preimage_symm hWk
    have hmem : ej x ∈ ej.target ∩ ej.symm ⁻¹' Wk :=
      ⟨ej.map_source hjx, by simpa [ej.left_inv hjx] using hxWk⟩
    filter_upwards [hopen.mem_nhds hmem] with ζ hζ
    let y := ej.symm ζ
    have hyj : y ∈ (L.chart j).source := ej.map_target hζ.1
    have hyk : y ∈ (L.chart k).source := hζ.2.1
    have hek_cb : ek y ∈ closedBall w_k (r_k / 2) := ball_subset_closedBall hζ.2.2
    have hek_rk : ek y ∈ closedBall w_k r_k :=
      closedBall_subset_closedBall (by linarith) hek_cb
    have hy_Wi : y ∈ ei.source ∩ ei ⁻¹' ball w_i (δ / 2) := by
      have h := (hcb_k_sub hek_rk).2
      rwa [mem_preimage, ek.left_inv hyk] at h
    have hyi : y ∈ (L.chart i).source := hy_Wi.1
    have hei_cb : ei y ∈ closedBall w_i (δ / 2) := ball_subset_closedBall hy_Wi.2
    dsimp only [ψ, ψ_pt, g, T_ij, Function.comp_apply]
    change (@dite _ (y ∈ (L.chart i).source ∧ y ∈ (L.chart k).source) (Classical.propDecidable _) _ _) +
      (@dite _ (y ∈ (L.chart i).source) (Classical.propDecidable _) _ _) = _
    rw [dif_pos ⟨hyi, hyk⟩, dif_pos hyi,
      scaledCutoff_eq_one hr_k hek_cb, scaledCutoff_eq_one hδ hei_cb,
      sub_self, mul_zero, zero_mul, zero_add, mul_one,
      ← transport_reverse L m i j y hyi hyj]
    rfl
  have hψ_sm : ∀ j : M, ContDiffOn ℝ ∞ (ψ j) (scalarChart L j).target := by
    intro j z hz
    let ej := scalarChart L j
    let y := ej.symm z
    have hyj : y ∈ (L.chart j).source := ej.map_target hz
    by_cases hyx : y = x
    · have hz_eq : z = ej x := by rw [← hyx]; exact (ej.right_inv hz).symm
      rw [hz_eq]
      obtain ⟨g, hgan, hev⟩ := hψ_near_x j (hyx ▸ hyj)
      exact ((hgan.contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hx_compl : y ∈ ({x} : Set M)ᶜ := hyx
      have hopen_ne : IsOpen (ej.target ∩ ej.symm ⁻¹' ({x} : Set M)ᶜ) :=
        ej.isOpen_inter_preimage_symm isOpen_compl_singleton
      have hz_mem : z ∈ ej.target ∩ ej.symm ⁻¹' ({x} : Set M)ᶜ := ⟨hz, hx_compl⟩
      have hyw_k : y ≠ ek.symm w_k := by rwa [ek.left_inv hk]
      have hyw_i : y ≠ ei.symm w_i := by rwa [ei.left_inv hi]
      have h1 := poleSingPt_smooth_away L m k w_k hr_k hcb_k j y hyj hyw_k
      have h2 := poleSingPt_smooth_away L m i w_i hδ hcb_i j y hyj hyw_i
      rw [ej.right_inv hz] at h1 h2
      have hsub_sm : ContDiffAt ℝ ∞ (fun ζ =>
          poleSingPt L m k w_k r_k j (ej.symm ζ) -
            adjointTransition L m i k x * poleSingPt L m i w_i δ j (ej.symm ζ)) z :=
        h1.sub (contDiffAt_const.mul h2)
      refine (hsub_sm.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen_ne.mem_nhds hz_mem] with ζ hζ
      exact hψ_away j (ej.symm ζ) (ej.map_target hζ.1) hζ.2
  have hdbar_eq : ∀ (j : M), ∀ z ∈ (scalarChart L j).target,
      (formSub (poleForm L m k w_k r_k hr_k hcb_k)
        (formSmul (adjointTransition L m i k x) (poleForm L m i w_i δ hδ hcb_i))).val j z =
      (dbarOfSmoothScalarSection L m ψ hψ_sm hψ_fr).val j z := by
    intro j z hz
    let ej := scalarChart L j
    let y := ej.symm z
    have hyj : y ∈ (L.chart j).source := ej.map_target hz
    by_cases hyx : y = x
    · have hz_eq : z = ej x := by rw [← hyx]; exact (ej.right_inv hz).symm
      rw [hz_eq]
      have hxk : ek.symm w_k = x := ek.left_inv hk
      have hxi : ei.symm w_i = x := ei.left_inv hi
      have h0_k : DbarDisk.dbar (fun ξ => poleSingPt L m k w_k r_k j (ej.symm ξ)) (ej x) = 0 := by
        rw [← hxk]
        exact Filter.Eventually.self_of_nhds
          (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m k w_k r_k j (ej.symm ξ)) ζ = 0)
          (poleForm_zero_near_center L m k w_k hr_k hcb_k j (hxk.symm ▸ (hyx ▸ hyj)))
      have h0_i : DbarDisk.dbar (fun ξ => poleSingPt L m i w_i δ j (ej.symm ξ)) (ej x) = 0 := by
        rw [← hxi]
        exact Filter.Eventually.self_of_nhds
          (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w_i δ j (ej.symm ξ)) ζ = 0)
          (poleForm_zero_near_center L m i w_i hδ hcb_i j (hxi.symm ▸ (hyx ▸ hyj)))
      obtain ⟨g, hgan, hev⟩ := hψ_near_x j (hyx ▸ hyj)
      have h0_ψ : DbarDisk.dbar (ψ j) (ej x) = 0 := by
        rw [DbarDisk.dbar_congr hev]
        exact DbarDisk.dbar_eq_zero_of_differentiableAt hgan.differentiableAt
      dsimp only [formSub, formSmul, poleForm, dbarOfSmoothScalarSection]
      rw [h0_k, h0_i, h0_ψ, mul_zero, sub_zero]
    · have hopen_ne : IsOpen (ej.target ∩ ej.symm ⁻¹' ({x} : Set M)ᶜ) :=
        ej.isOpen_inter_preimage_symm isOpen_compl_singleton
      have hz_mem : z ∈ ej.target ∩ ej.symm ⁻¹' ({x} : Set M)ᶜ := ⟨hz, hyx⟩
      have hev : ψ j =ᶠ[𝓝 z] fun ζ =>
          poleSingPt L m k w_k r_k j (ej.symm ζ) -
            adjointTransition L m i k x * poleSingPt L m i w_i δ j (ej.symm ζ) := by
        filter_upwards [hopen_ne.mem_nhds hz_mem] with ζ hζ
        exact hψ_away j (ej.symm ζ) (ej.map_target hζ.1) hζ.2
      have hyw_k : y ≠ ek.symm w_k := by rwa [ek.left_inv hk]
      have hyw_i : y ≠ ei.symm w_i := by rwa [ei.left_inv hi]
      have h1 := (poleSingPt_smooth_away L m k w_k hr_k hcb_k j y hyj hyw_k).differentiableAt (by simp)
      have h2 := (poleSingPt_smooth_away L m i w_i hδ hcb_i j y hyj hyw_i).differentiableAt (by simp)
      rw [ej.right_inv hz] at h1 h2
      dsimp only [formSub, formSmul, poleForm, dbarOfSmoothScalarSection]
      rw [DbarDisk.dbar_congr hev,
        DbarDisk.dbar_fun_sub (f := fun ζ => poleSingPt L m k w_k r_k j (ej.symm ζ))
          (g := fun ζ => adjointTransition L m i k x * poleSingPt L m i w_i δ j (ej.symm ζ))
          h1 (h2.const_mul _),
        DbarDisk.dbar_fun_const_mul (adjointTransition L m i k x) h2]
  have hsub0 : dolbeaultEval C Λ (formSub (poleForm L m k w_k r_k hr_k hcb_k)
      (formSmul (adjointTransition L m i k x) (poleForm L m i w_i δ hδ hcb_i))) = 0 :=
    (dolbeaultEval_congr C Λ hΛ hdbar_eq).trans (dolbeaultEval_dbarOfSmooth C Λ hΛ ψ hψ_sm hψ_fr)
  rw [dolbeaultEval_sub C Λ hΛ] at hsub0
  exact sub_eq_zero.mp hsub0

end PoleForm

end
end FujitaStep3

namespace FujitaStep3
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame FujitaStep1 FujitaStep2 Jacobians.Dolbeault
open Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-! ### Part 3C: Separated Ball Configuration, `cauchyCocycle` Differentiability, and `GlobalSection` -/

lemma exists_avoiding_finset_in_Ioo12 (bad : Finset ℝ) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ t ∉ bad := by
  classical
  let seq : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
  have hseq_bounds : ∀ n : ℕ, 1 < seq n ∧ seq n < 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨by dsimp [seq]; linarith [one_div_pos.mpr hpos], ?_⟩
    dsimp [seq]
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos]; exact hgt1
    linarith
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have h1 : (1 : ℝ) / ((a : ℝ) + 2) = 1 / ((b : ℝ) + 2) := add_left_cancel hab
    have h1' : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ := by simpa only [one_div] using h1
    have h2 : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_inj.mp h1'
    exact Nat.cast_injective (add_right_cancel h2)
  by_contra! hall
  have hsub : (Finset.range (bad.card + 1)).image seq ⊆ bad := by
    intro t ht
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    exact hall (seq n) (hseq_bounds n).1 (hseq_bounds n).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range] at hcard
  omega

lemma finset_exists_between_lt {ι : Type*} (s : Finset ι) {t : ℝ} (ht : t < 3)
    (f : ι → ℝ) (hf : ∀ a ∈ s, t < f a) :
    ∃ u : ℝ, t < u ∧ u ≤ 3 ∧ ∀ a ∈ s, u ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨3, ht, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, htu, hu3, hus⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine ⟨min u (f a), lt_min htu (hf a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans hu3, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hus b hbs)

/-- Separating scale and small coordinate neighborhood around `x₀` in chart `i ∈ A.I₀`. -/
structure SeparatedBall {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (A : AdaptedAtlasCover L) (i : A.I₀) (x₀ : M) where
  t : ℝ
  s_scale : ℝ
  δ₀ : ℝ
  ht1 : 1 < t
  ht2 : t < 2
  hts : t < s_scale
  hs3 : s_scale ≤ 3
  hδ₀ : 0 < δ₀
  hx₀_src : x₀ ∈ (L.chart (i : M)).source
  hball_mid : closedBall (scalarChart L i x₀) (2 * δ₀) ⊆
    ball (scalarChart L i i) ((3 / 2 : ℝ) * A.R₀ i)
  hsub_in : ∀ a : A.C.pts, x₀ ∈ A.C.U t a →
    (scalarChart L i).symm '' closedBall (scalarChart L i x₀) (2 * δ₀) ⊆ A.C.U t a
  hdisj_out : ∀ a : A.C.pts, x₀ ∉ A.C.U t a →
    Disjoint ((scalarChart L i).symm '' closedBall (scalarChart L i x₀) (2 * δ₀))
      (A.C.Dclosed s_scale a)

theorem exists_separatedBall {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (A : AdaptedAtlasCover L) (i : A.I₀) (x₀ : M)
    (hx₀_src : x₀ ∈ (L.chart (i : M)).source)
    (hx₀_ball : scalarChart L i x₀ ∈ ball (scalarChart L i i) ((5 / 4 : ℝ) * A.R₀ i)) :
    Nonempty (SeparatedBall L A i x₀) := by
  classical
  let bad : Finset ℝ := A.C.pts.attach.image
    (fun a : A.C.pts => dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a)
  obtain ⟨t, ht1, ht2, ht_not_bad⟩ := exists_avoiding_finset_in_Ioo12 bad
  let f : A.C.pts → ℝ := fun a =>
    if x₀ ∉ A.C.U t a ∧ x₀ ∈ (L.chart (a : M)).source then
      (t + dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a) / 2
    else 3
  have hf_gt : ∀ a ∈ (Finset.univ : Finset A.C.pts), t < f a := by
    intro a _
    dsimp only [f]
    by_cases hcond : x₀ ∉ A.C.U t a ∧ x₀ ∈ (L.chart (a : M)).source
    · rw [if_pos hcond]
      have hnot_ball : scalarChart L a x₀ ∉ ball (scalarChart L a a) (t * A.C.r a) :=
        fun hb => hcond.1 ⟨hcond.2, hb⟩
      have hge : t * A.C.r a ≤ dist (scalarChart L a x₀) (scalarChart L a a) :=
        not_lt.mp (by simpa [Metric.mem_ball] using hnot_ball)
      have hdiv_ge : t ≤ dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a :=
        (le_div_iff₀ (A.C.hr a)).mpr hge
      have hdiv_ne : t ≠ dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a := by
        intro heq
        apply ht_not_bad
        rw [heq]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
      have hdiv_gt : t < dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a :=
        lt_of_le_of_ne hdiv_ge hdiv_ne
      linarith
    · rw [if_neg hcond]
      linarith
  obtain ⟨s_scale, hts, hs3, hs_le⟩ :=
    finset_exists_between_lt Finset.univ (by linarith : t < 3) f hf_gt
  have hx₀_not_D : ∀ a : A.C.pts, x₀ ∉ A.C.U t a → x₀ ∉ A.C.Dclosed s_scale a := by
    intro a hnotU hmemD
    have hx_a_src : x₀ ∈ (L.chart (a : M)).source :=
      A.C.Dclosed_subset_source (hs3.trans (by norm_num)) a hmemD
    rcases hmemD with ⟨z, hz, hzeq⟩
    have hzt : z ∈ (scalarChart L a).target :=
      A.C.closedBall_subset_target (hs3.trans (by norm_num)) a hz
    have hzx : scalarChart L a x₀ = z := by rw [← hzeq]; exact (scalarChart L a).right_inv hzt
    have hdist_le : dist (scalarChart L a x₀) (scalarChart L a a) ≤ s_scale * A.C.r a := by
      rw [hzx]; exact Metric.mem_closedBall.mp hz
    have hdiv_le : dist (scalarChart L a x₀) (scalarChart L a a) / A.C.r a ≤ s_scale :=
      (div_le_iff₀ (A.C.hr a)).mpr hdist_le
    have hfa : s_scale ≤ f a := hs_le a (Finset.mem_univ a)
    dsimp only [f] at hfa
    rw [if_pos ⟨hnotU, hx_a_src⟩] at hfa
    have hfg := hf_gt a (Finset.mem_univ a)
    dsimp only [f] at hfg
    rw [if_pos ⟨hnotU, hx_a_src⟩] at hfg
    linarith
  let V_sep : A.C.pts → Set M := fun a =>
    if x₀ ∈ A.C.U t a then A.C.U t a else (A.C.Dclosed s_scale a)ᶜ
  have hV_open : ∀ a : A.C.pts, IsOpen (V_sep a) := fun a => by
    dsimp only [V_sep]
    by_cases h : x₀ ∈ A.C.U t a
    · rw [if_pos h]; exact A.C.U_open t a
    · rw [if_neg h]; exact (A.C.isClosed_Dclosed (hs3.trans (by norm_num)) a).isOpen_compl
  have hV_mem : ∀ a : A.C.pts, x₀ ∈ V_sep a := fun a => by
    dsimp only [V_sep]
    by_cases h : x₀ ∈ A.C.U t a
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact hx₀_not_D a h
  let Ω₀ : Set M := ⋂ a : A.C.pts, V_sep a
  have hΩ₀_open : IsOpen Ω₀ := isOpen_iInter_of_finite hV_open
  have hΩ₀_mem : x₀ ∈ Ω₀ := mem_iInter.mpr hV_mem
  let ei := scalarChart L i
  let w₀ := ei x₀
  have hw₀_mid : w₀ ∈ ball (ei i) ((3 / 2 : ℝ) * A.R₀ i) :=
    ball_subset_ball (by linarith [A.hR₀ i]) hx₀_ball
  have hopen_w : IsOpen (ball (ei i) ((3 / 2 : ℝ) * A.R₀ i) ∩ (ei.target ∩ ei.symm ⁻¹' Ω₀)) :=
    isOpen_ball.inter (ei.isOpen_inter_preimage_symm hΩ₀_open)
  have hw₀_in : w₀ ∈ ball (ei i) ((3 / 2 : ℝ) * A.R₀ i) ∩ (ei.target ∩ ei.symm ⁻¹' Ω₀) :=
    ⟨hw₀_mid, ei.map_source hx₀_src, by simpa [w₀, ei.left_inv hx₀_src] using hΩ₀_mem⟩
  obtain ⟨d, hd, hball_d⟩ := Metric.mem_nhds_iff.mp (hopen_w.mem_nhds hw₀_in)
  let δ₀ := d / 3
  have hδ₀ : 0 < δ₀ := by positivity
  have hcb_d : closedBall w₀ (2 * δ₀) ⊆ ball w₀ d :=
    closedBall_subset_ball (by dsimp [δ₀]; linarith)
  refine ⟨⟨t, s_scale, δ₀, ht1, ht2, hts, hs3, hδ₀, hx₀_src,
    fun z hz => (hball_d (hcb_d hz)).1, ?_, ?_⟩⟩
  · rintro a ha _ ⟨z, hz, rfl⟩
    have hΩ := mem_iInter.mp (hball_d (hcb_d hz)).2.2 a
    dsimp only [V_sep] at hΩ
    rwa [if_pos ha] at hΩ
  · intro a hna
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hD
    have hΩ := mem_iInter.mp (hball_d (hcb_d hz)).2.2 a
    dsimp only [V_sep] at hΩ
    rw [if_neg hna] at hΩ
    exact hΩ hD

namespace SeparatedBall

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
  {L : HolomorphicLineBundle 1 M} {A : AdaptedAtlasCover L} {i : A.I₀} {x₀ : M}

lemma closedBall_subset_target (SB : SeparatedBall L A i x₀) :
    closedBall (scalarChart L i x₀) (2 * SB.δ₀) ⊆ (scalarChart L i).target :=
  SB.hball_mid.trans ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [A.hR₀ i]))).trans (A.hR₀_ball i))

lemma adapt_source (SB : SeparatedBall L A i x₀) (b : A.C.pts) (hb : x₀ ∈ A.C.U SB.t b) :
    A.C.Dclosed 4 b ⊆ (L.chart (i : M)).source := by
  have hx₀_mid : x₀ ∈ (L.chart (i : M)).source ∩
      (scalarChart L i) ⁻¹' ball (scalarChart L i i) ((3 / 2 : ℝ) * A.R₀ i) :=
    ⟨SB.hx₀_src, SB.hball_mid (mem_closedBall_self (by linarith [SB.hδ₀]))⟩
  have hx₀_D3 : x₀ ∈ A.C.Dclosed 3 b :=
    A.C.U_subset_Dclosed 3 b (A.C.U_mono (SB.ht2.le.trans (by norm_num)) b hb)
  exact A.hadapt i b x₀ hx₀_mid hx₀_D3

def indPt (SB : SeparatedBall L A i x₀) (a : A.C.pts) : ℂ :=
  @ite _ (x₀ ∈ A.C.U SB.t a) (Classical.propDecidable _) 1 0

lemma indPt_sub_ne_zero_iff (SB : SeparatedBall L A i x₀) (a b : A.C.pts) :
    SB.indPt a - SB.indPt b ≠ 0 ↔ ¬ (x₀ ∈ A.C.U SB.t a ↔ x₀ ∈ A.C.U SB.t b) := by
  classical
  dsimp only [indPt]
  by_cases ha : x₀ ∈ A.C.U SB.t a <;> by_cases hb : x₀ ∈ A.C.U SB.t b <;> simp [ha, hb]

lemma separated_overlap_bounds (SB : SeparatedBall L A i x₀) {a b : A.C.pts}
    (hsep : SB.indPt a - SB.indPt b ≠ 0) {y : M}
    (hy : y ∈ A.C.U SB.s_scale a ∩ A.C.U SB.s_scale b) :
    y ∈ (L.chart (i : M)).source ∧
      2 * SB.δ₀ < ‖scalarChart L i y - scalarChart L i x₀‖ := by
  have hiff := (SB.indPt_sub_ne_zero_iff a b).mp hsep
  have hyi : y ∈ (L.chart (i : M)).source := by
    by_cases ha : x₀ ∈ A.C.U SB.t a
    · exact SB.adapt_source a ha
        (A.C.U_subset_Dclosed 4 a (A.C.U_mono (SB.hs3.trans (by norm_num)) a hy.1))
    · have hb : x₀ ∈ A.C.U SB.t b := by tauto
      exact SB.adapt_source b hb
        (A.C.U_subset_Dclosed 4 b (A.C.U_mono (SB.hs3.trans (by norm_num)) b hy.2))
  have hy_not_K : y ∉ (scalarChart L i).symm '' closedBall (scalarChart L i x₀) (2 * SB.δ₀) := by
    by_cases ha : x₀ ∈ A.C.U SB.t a
    · have hnb : x₀ ∉ A.C.U SB.t b := by tauto
      have hyD : y ∈ A.C.Dclosed SB.s_scale b := A.C.U_subset_Dclosed SB.s_scale b hy.2
      exact fun hK => Set.disjoint_left.mp (SB.hdisj_out b hnb) hK hyD
    · have hyD : y ∈ A.C.Dclosed SB.s_scale a := A.C.U_subset_Dclosed SB.s_scale a hy.1
      exact fun hK => Set.disjoint_left.mp (SB.hdisj_out a ha) hK hyD
  refine ⟨hyi, ?_⟩
  by_contra! hle
  apply hy_not_K
  refine ⟨scalarChart L i y, ?_, (scalarChart L i).left_inv hyi⟩
  rwa [Metric.mem_closedBall, dist_eq_norm]

lemma separated_dist_gt (SB : SeparatedBall L A i x₀) {a b : A.C.pts}
    (hsep : SB.indPt a - SB.indPt b ≠ 0) {y : M}
    (hy : y ∈ A.C.U SB.s_scale a ∩ A.C.U SB.s_scale b)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) SB.δ₀) :
    SB.δ₀ < ‖scalarChart L i y - w‖ := by
  have ⟨_, h2δ⟩ := SB.separated_overlap_bounds hsep hy
  have hw_lt : ‖w - scalarChart L i x₀‖ < SB.δ₀ := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hw
  have htri : ‖scalarChart L i y - scalarChart L i x₀‖ ≤
      ‖scalarChart L i y - w‖ + ‖w - scalarChart L i x₀‖ := by
    have heq : scalarChart L i y - scalarChart L i x₀ =
        (scalarChart L i y - w) + (w - scalarChart L i x₀) := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith

/-- Pointwise kernel `(ind_x₀ a - ind_x₀ b) * (L.transition i b y ^ m)⁻¹ / (π * (z_i y - w))` (power `k = 1` or `2`). -/
def cauchyJumpPow (SB : SeparatedBall L A i x₀) (m k : ℕ) (w : ℂ)
    (a b : A.C.pts) (y : M) : ℂ :=
  (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹ *
    (1 / ((π : ℂ) * (scalarChart L i y - w) ^ k))

lemma cauchyJumpPow_analytic (SB : SeparatedBall L A i x₀) (m k : ℕ)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) SB.δ₀)
    (a b : A.C.pts) (y : M) (ha : y ∈ A.C.U SB.s_scale a) (hb : y ∈ A.C.U SB.s_scale b) :
    AnalyticAt ℂ (SB.cauchyJumpPow m k w a b ∘ (L.chart (b : M)).symm) (L.chart (b : M) y) := by
  by_cases hsep : SB.indPt a - SB.indPt b = 0
  · have hzero : SB.cauchyJumpPow m k w a b ∘ (L.chart (b : M)).symm = fun _ => 0 := by
      funext z; simp [cauchyJumpPow, hsep]
    rw [hzero]
    exact analyticAt_const
  · have hyi := (SB.separated_overlap_bounds hsep ⟨ha, hb⟩).1
    have hyb : y ∈ (L.chart (b : M)).source := hb.1
    have hgt := SB.separated_dist_gt hsep ⟨ha, hb⟩ hw
    have hne : scalarChart L i y - w ≠ 0 :=
      sub_ne_zero.mpr fun heq => by rw [heq, sub_self, norm_zero] at hgt; linarith [SB.hδ₀]
    have htr : AnalyticAt ℂ (fun z => (L.transition b i ((L.chart (b : M)).symm z)) ^ m)
        (L.chart (b : M) y) :=
      (L.transition_holomorphic b i (L.chart (b : M) y)
        ⟨(L.chart (b : M)).map_source hyb, by simpa [(L.chart (b : M)).left_inv hyb] using hyi⟩).pow m
    have hch : AnalyticAt ℂ (scalarChart L i ∘ (L.chart (b : M)).symm) (L.chart (b : M) y) :=
      (scalarCoord.analyticAt _).comp (analytic_chart_change L i b y hyi hyb)
    have hch_val : (scalarChart L i ∘ (L.chart (b : M)).symm) (L.chart (b : M) y) =
        scalarChart L i y := by
      dsimp only [Function.comp_apply]
      rw [(L.chart (b : M)).left_inv hyb]
    have hpole : AnalyticAt ℂ
        (fun z => 1 / ((π : ℂ) * (scalarChart L i ((L.chart (b : M)).symm z) - w) ^ k))
        (L.chart (b : M) y) := by
      apply analyticAt_const.div
      · exact analyticAt_const.mul ((hch.sub analyticAt_const).pow k)
      · rw [Function.comp_apply] at hch_val
        rw [hch_val]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero k hne)
    have hconst : AnalyticAt ℂ (fun _ : Coordinates 1 => SB.indPt a - SB.indPt b)
        (L.chart (b : M) y) := analyticAt_const
    refine ((hconst.mul htr).mul hpole).congr ?_
    have hopen := (L.chart (b : M)).isOpen_inter_preimage_symm (L.chart (i : M)).open_source
    have hmem : L.chart (b : M) y ∈ (L.chart (b : M)).target ∩
        (L.chart (b : M)).symm ⁻¹' (L.chart (i : M)).source :=
      ⟨(L.chart (b : M)).map_source hyb, by simpa [(L.chart (b : M)).left_inv hyb] using hyi⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    let q := (L.chart (b : M)).symm z
    have hqb : q ∈ (L.chart (b : M)).source := (L.chart (b : M)).map_target hz.1
    have hqi : q ∈ (L.chart (i : M)).source := hz.2
    dsimp only [cauchyJumpPow, Function.comp_apply]
    rw [← transport_reverse L m i b q hqi hqb]
    rfl

def cauchyOverlapPow [CompactSpace M] (SB : SeparatedBall L A i x₀) (m k : ℕ)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) SB.δ₀) :
    OverlapCochain L Subtype.val (A.C.U SB.t) := fun p =>
  chartFunction L (p.2 : M) (A.C.U SB.t p.1 ∩ A.C.U SB.t p.2) (fun _ hx => hx.2.1)
    (SB.cauchyJumpPow m k w p.1 p.2)
    (fun y hy => SB.cauchyJumpPow_analytic m k hw p.1 p.2 y
      (A.C.U_mono SB.hts.le p.1 hy.1) (A.C.U_mono SB.hts.le p.2 hy.2))
    (analytic_bounded_on_inner L (p.2 : M) (A.C.U SB.t p.1 ∩ A.C.U SB.t p.2)
      (A.C.U SB.s_scale p.1 ∩ A.C.U SB.s_scale p.2)
      (fun _ hy =>
        ⟨A.C.closure_U_subset SB.hts (SB.hs3.trans (by norm_num)) p.1 (closure_mono inter_subset_left hy),
         A.C.closure_U_subset SB.hts (SB.hs3.trans (by norm_num)) p.2 (closure_mono inter_subset_right hy)⟩)
      (fun _ hy => hy.2.1) (SB.cauchyJumpPow m k w p.1 p.2)
      (fun y hy => SB.cauchyJumpPow_analytic m k hw p.1 p.2 y hy.1 hy.2))

def cauchyCocyclePowOfMem [CompactSpace M] (SB : SeparatedBall L A i x₀) (m k : ℕ)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) SB.δ₀) :
    boundedCocycles L m Subtype.val (A.C.U SB.t) :=
  ⟨SB.cauchyOverlapPow m k hw, by
    intro a b d y ha hb hd
    have h1 : readCochain (SB.cauchyOverlapPow m k hw) a d y = SB.cauchyJumpPow m k w a d y :=
      chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hd⟩
    have h2 : readCochain (SB.cauchyOverlapPow m k hw) b d y = SB.cauchyJumpPow m k w b d y :=
      chartFunction_read _ _ _ _ _ _ _ _ ⟨hb, hd⟩
    have h3 : readCochain (SB.cauchyOverlapPow m k hw) a b y = SB.cauchyJumpPow m k w a b y :=
      chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hb⟩
    rw [h1, h2, h3]
    dsimp only [cauchyJumpPow]
    have hyb : y ∈ (L.chart (b : M)).source := hb.1
    have hyd : y ∈ (L.chart (d : M)).source := hd.1
    by_cases hyi : y ∈ (L.chart (i : M)).source
    · have htr : transport L m b d y * (L.transition i b y ^ m)⁻¹ = (L.transition i d y ^ m)⁻¹ := by
        rw [← transport_reverse L m i b y hyi hyb, ← transport_reverse L m i d y hyi hyd]
        exact transport_comp L m i b d y hyi hyb hyd
      calc (SB.indPt a - SB.indPt d) * (L.transition i d y ^ m)⁻¹ *
            (1 / ((π : ℂ) * (scalarChart L i y - w) ^ k))
          = (SB.indPt b - SB.indPt d) * (L.transition i d y ^ m)⁻¹ *
              (1 / ((π : ℂ) * (scalarChart L i y - w) ^ k)) +
            (SB.indPt a - SB.indPt b) * (transport L m b d y * (L.transition i b y ^ m)⁻¹) *
              (1 / ((π : ℂ) * (scalarChart L i y - w) ^ k)) := by
              rw [htr]; ring
        _ = _ := by ring
    · -- If `y ∉ (L.chart i).source`, then `x₀` is in NONE of `U t a, U t b, U t d`!
      have hna : x₀ ∉ A.C.U SB.t a := fun h =>
        hyi (SB.adapt_source a h (A.C.U_subset_Dclosed 4 a (A.C.U_mono (SB.ht2.le.trans (by norm_num)) a ha)))
      have hnb : x₀ ∉ A.C.U SB.t b := fun h =>
        hyi (SB.adapt_source b h (A.C.U_subset_Dclosed 4 b (A.C.U_mono (SB.ht2.le.trans (by norm_num)) b hb)))
      have hnd : x₀ ∉ A.C.U SB.t d := fun h =>
        hyi (SB.adapt_source d h (A.C.U_subset_Dclosed 4 d (A.C.U_mono (SB.ht2.le.trans (by norm_num)) d hd)))
      have hia : SB.indPt a = 0 := by classical dsimp [indPt]; exact if_neg hna
      have hib : SB.indPt b = 0 := by classical dsimp [indPt]; exact if_neg hnb
      have hid : SB.indPt d = 0 := by classical dsimp [indPt]; exact if_neg hnd
      rw [hia, hib, hid]
      ring⟩

/-- Total function `ℂ → boundedCocycles L m Subtype.val (A.C.U SB.t)` equal to the Cauchy-pole
Čech cocycle for `w ∈ ball (scalarChart L i x₀) SB.δ₀` and `0` outside. -/
def cauchyCocycle [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ) (w : ℂ) :
    boundedCocycles L m Subtype.val (A.C.U SB.t) :=
  @dite _ (w ∈ ball (scalarChart L i x₀) SB.δ₀) (Classical.propDecidable _)
    (fun hw => SB.cauchyCocyclePowOfMem m 1 hw)
    (fun _ => 0)

lemma read_cauchyCocycle_of_mem [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) SB.δ₀)
    (a b : A.C.pts) (y : M) (ha : y ∈ A.C.U SB.t a) (hb : y ∈ A.C.U SB.t b) :
    readCochain (SB.cauchyCocycle m w).val a b y =
      (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹ *
        (1 / ((π : ℂ) * (scalarChart L i y - w))) := by
  classical
  have h1 : SB.cauchyCocycle m w = SB.cauchyCocyclePowOfMem m 1 hw := by
    unfold cauchyCocycle; exact dif_pos hw
  rw [h1]
  have hread : readCochain (SB.cauchyOverlapPow m 1 hw) a b y =
      SB.cauchyJumpPow m 1 w a b y :=
    chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hb⟩
  change readCochain (SB.cauchyOverlapPow m 1 hw) a b y = _
  rw [hread]
  simp [cauchyJumpPow]

/-- Key identification: for `w ∈ ball (scalarChart L i x₀) (SB.δ₀ / 2)`, `dualSectionVal`
equals `lambdaAt A.C Λ SB.t SB.ht1.le (SB.cauchyCocycle m w)`. -/
theorem dualSectionVal_eq_lambdaAt_cauchyCocycle [CompactSpace M]
    (SB : SeparatedBall L A i x₀) (m : ℕ)
    (Λ : boundedCocycles L m Subtype.val (A.C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (A.C.U 1),
      Λ (differenceMap L m Subtype.val (A.C.U 1) g) = 0)
    {w : ℂ} (hw : w ∈ ball (scalarChart L i x₀) (SB.δ₀ / 2)) :
    dualSectionVal A.C Λ i (scalarCoord.symm w) =
      lambdaAt A.C Λ SB.t SB.ht1.le (SB.cauchyCocycle m w) := by
  let ei := scalarChart L i
  let w₀ := ei x₀
  have hw_ball : w ∈ ball w₀ SB.δ₀ := ball_subset_ball (by linarith [SB.hδ₀]) hw
  have hcb_w : closedBall w SB.δ₀ ⊆ closedBall w₀ (2 * SB.δ₀) := by
    intro ζ hζ
    rw [Metric.mem_closedBall] at hζ ⊢
    have hw_dist : dist w w₀ < SB.δ₀ / 2 := Metric.mem_ball.mp hw
    dsimp only [w₀, ei] at hζ hw_dist ⊢
    linarith [SB.hδ₀, dist_triangle ζ w (scalarChart L i x₀)]
  have hcb_tgt : closedBall w SB.δ₀ ⊆ ei.target := hcb_w.trans SB.closedBall_subset_target
  have hsc_w : scalarCoord (scalarCoord.symm w) = w := scalarCoord.apply_symm_apply w
  rw [dualSectionVal_eq_poleForm A.C Λ hΛ i (z := scalarCoord.symm w) SB.hδ₀ (hsc_w ▸ hcb_tgt)]
  have hpf_eq : poleForm L m i (scalarCoord (scalarCoord.symm w)) SB.δ₀ SB.hδ₀ (hsc_w ▸ hcb_tgt) =
      poleForm L m i w SB.δ₀ SB.hδ₀ hcb_tgt := by
    congr 1
  -- Explicit disk primitives `η_pole` of `poleForm L m i w SB.δ₀` on `A.C.U SB.s_scale`:
  let η_pole : A.C.pts → ℂ → ℂ := fun a ζ =>
    SB.indPt a * (L.transition i a ((scalarChart L a).symm ζ) ^ m)⁻¹ *
      (scaledCutoff w SB.δ₀ (ei ((scalarChart L a).symm ζ)) - 1) *
      (1 / ((π : ℂ) * (ei ((scalarChart L a).symm ζ) - w)))
  have hprim : IsDiskPrimitive L A.C SB.s_scale
      (poleForm L m i w SB.δ₀ SB.hδ₀ hcb_tgt) η_pole := by
    refine ⟨?_, ?_⟩
    · intro a z hz
      classical
      dsimp only [η_pole, indPt]
      by_cases ha : x₀ ∈ A.C.U SB.t a
      · rw [if_pos ha]
        let ea := scalarChart L a
        have hzt : z ∈ ea.target :=
          A.C.closedBall_subset_target (SB.hs3.trans (by norm_num)) a (ball_subset_closedBall hz)
        let y := ea.symm z
        have hya_s : y ∈ A.C.U SB.s_scale a :=
          ⟨ea.map_target hzt, by
            dsimp only [y, ea]
            rw [mem_preimage, (scalarChart L a).right_inv hzt]
            exact hz⟩
        have hyi : y ∈ (L.chart (i : M)).source :=
          SB.adapt_source a ha (A.C.U_subset_Dclosed 4 a
            (A.C.U_mono (SB.hs3.trans (by norm_num)) a hya_s))
        by_cases hyw : y = ei.symm w
        · -- Near `ea (ei.symm w)`, `scaledCutoff w SB.δ₀ (ei (ea.symm ζ)) = 1`, so `η_pole a` vanishes!
          let Ww : Set M := ei.source ∩ ei ⁻¹' ball w (SB.δ₀ / 2)
          have hWw : IsOpen Ww := ei.isOpen_inter_preimage isOpen_ball
          have hwt : w ∈ ei.target := hcb_tgt (mem_closedBall_self SB.hδ₀.le)
          have hyWw : y ∈ Ww := ⟨hyi, by rw [hyw, mem_preimage, ei.right_inv hwt]; exact mem_ball_self (half_pos SB.hδ₀)⟩
          have hcont : Tendsto ea.symm (𝓝 z) (𝓝 y) :=
            (ea.continuousOn_symm.continuousAt (ea.open_target.mem_nhds hzt)).tendsto
          refine ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).contDiffWithinAt
          filter_upwards [hcont.eventually (hWw.mem_nhds hyWw)] with ζ hζ
          dsimp only [ei, ea] at hζ ⊢
          rw [scaledCutoff_eq_one SB.hδ₀ (ball_subset_closedBall hζ.2), sub_self]
          ring
        · -- Away from `ei.symm w`, `η_pole a` is `poleSingPt - (L.transition a i y ^ m) / (π * (ei y - w))`, both smooth!
          have h1 := poleSingPt_smooth_away L m i w SB.hδ₀ hcb_tgt a y hya_s.1 hyw
          rw [ea.right_inv hzt] at h1
          let T_ia : ℂ → ℂ := ei ∘ ea.symm
          have hT_an : AnalyticAt ℂ T_ia z := by
            have hch := analytic_chart_change L i a y hyi hya_s.1
            have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
              (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
            rw [hcoord] at hch
            exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt z))
          have htr_an : AnalyticAt ℂ (fun ζ => (L.transition a i (ea.symm ζ)) ^ m) z := by
            have htr := (L.transition_holomorphic a i (L.chart (a : M) y)
              ⟨(L.chart (a : M)).map_source hya_s.1,
               by simpa [(L.chart (a : M)).left_inv hya_s.1] using hyi⟩).pow m
            have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
              (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
            rw [hcoord] at htr
            exact htr.comp (scalarCoord.symm.analyticAt z)
          have hne_w : T_ia z - w ≠ 0 := by
            intro h0
            apply hyw
            have heq : ei y = w := sub_eq_zero.mp h0
            rw [← ei.left_inv hyi, heq]
          have hpole_an : AnalyticAt ℂ (fun ζ => (L.transition a i (ea.symm ζ)) ^ m *
              (1 / ((π : ℂ) * (T_ia ζ - w)))) z :=
            htr_an.mul (analyticAt_const.div (analyticAt_const.mul (hT_an.sub analyticAt_const))
              (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne_w))
          refine ((h1.sub (hpole_an.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_).contDiffWithinAt
          have hopen := ea.isOpen_inter_preimage_symm (L.chart (i : M)).open_source
          have hmem : z ∈ ea.target ∩ ea.symm ⁻¹' (L.chart (i : M)).source := ⟨hzt, hyi⟩
          filter_upwards [hopen.mem_nhds hmem] with ζ hζ
          let q := ea.symm ζ
          have hqa : q ∈ (L.chart (a : M)).source := ea.map_target hζ.1
          have hqi : q ∈ (L.chart (i : M)).source := hζ.2
          dsimp only [q, ea] at hqa hqi ⊢
          rw [poleSingPt_of_mem L m i w SB.δ₀ a ((scalarChart L a).symm ζ) hqi,
            ← transport_reverse L m i a ((scalarChart L a).symm ζ) hqi hqa]
          dsimp only [transport, T_ia, ea, Function.comp_apply]
          ring
      · have hzero : (fun ζ => (if x₀ ∈ A.C.U SB.t a then (1 : ℂ) else 0) *
            (L.transition i a ((scalarChart L a).symm ζ) ^ m)⁻¹ *
            (scaledCutoff w SB.δ₀ (ei ((scalarChart L a).symm ζ)) - 1) *
            (1 / ((π : ℂ) * (ei ((scalarChart L a).symm ζ) - w)))) = fun _ => 0 := by
          funext ζ; rw [if_neg ha]; ring
        rw [hzero]
        exact contDiffOn_const z hz
    · intro a z hz
      classical
      let ea := scalarChart L a
      have hzt : z ∈ ea.target :=
        A.C.closedBall_subset_target (SB.hs3.trans (by norm_num)) a (ball_subset_closedBall hz)
      let y := ea.symm z
      have hya_s : y ∈ A.C.U SB.s_scale a :=
        ⟨ea.map_target hzt, by
          dsimp only [y, ea]
          rw [mem_preimage, (scalarChart L a).right_inv hzt]
          exact hz⟩
      by_cases ha : x₀ ∈ A.C.U SB.t a
      · have hyi : y ∈ (L.chart (i : M)).source :=
          SB.adapt_source a ha (A.C.U_subset_Dclosed 4 a
            (A.C.U_mono (SB.hs3.trans (by norm_num)) a hya_s))
        by_cases hyw : y = ei.symm w
        · -- Both `dbar (η_pole a) z` and `(poleForm ...).val a z` vanish!
          let Ww : Set M := ei.source ∩ ei ⁻¹' ball w (SB.δ₀ / 2)
          have hWw : IsOpen Ww := ei.isOpen_inter_preimage isOpen_ball
          have hwt : w ∈ ei.target := hcb_tgt (mem_closedBall_self SB.hδ₀.le)
          have hyWw : y ∈ Ww := ⟨hyi, by rw [hyw, mem_preimage, ei.right_inv hwt]; exact mem_ball_self (half_pos SB.hδ₀)⟩
          have hcont : Tendsto ea.symm (𝓝 z) (𝓝 y) :=
            (ea.continuousOn_symm.continuousAt (ea.open_target.mem_nhds hzt)).tendsto
          have hev_η : η_pole a =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hcont.eventually (hWw.mem_nhds hyWw)] with ζ hζ
            dsimp only [η_pole, indPt]
            rw [if_pos ha, scaledCutoff_eq_one SB.hδ₀ (ball_subset_closedBall hζ.2), sub_self]
            ring
          rw [DbarDisk.dbar_congr hev_η, DbarDisk.dbar_const]
          have hz_eq : z = ea (ei.symm w) := by rw [← hyw]; exact (ea.right_inv hzt).symm
          rw [hz_eq]
          exact (Filter.Eventually.self_of_nhds
            (p := fun ζ => DbarDisk.dbar (fun ξ => poleSingPt L m i w SB.δ₀ a (ea.symm ξ)) ζ = 0)
            (poleForm_zero_near_center L m i w SB.hδ₀ hcb_tgt a (hyw ▸ hya_s.1))).symm
        · let T_ia : ℂ → ℂ := ei ∘ ea.symm
          have hT_an : AnalyticAt ℂ T_ia z := by
            have hch := analytic_chart_change L i a y hyi hya_s.1
            have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
              (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
            rw [hcoord] at hch
            exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt z))
          have htr_an : AnalyticAt ℂ (fun ζ => (L.transition a i (ea.symm ζ)) ^ m) z := by
            have htr := (L.transition_holomorphic a i (L.chart (a : M) y)
              ⟨(L.chart (a : M)).map_source hya_s.1,
               by simpa [(L.chart (a : M)).left_inv hya_s.1] using hyi⟩).pow m
            have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
              (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
            rw [hcoord] at htr
            exact htr.comp (scalarCoord.symm.analyticAt z)
          have hne_w : T_ia z - w ≠ 0 := by
            intro h0
            apply hyw
            have heq : ei y = w := sub_eq_zero.mp h0
            rw [← ei.left_inv hyi, heq]
          have hpole_an : AnalyticAt ℂ (fun ζ => (L.transition a i (ea.symm ζ)) ^ m *
              (1 / ((π : ℂ) * (T_ia ζ - w)))) z :=
            htr_an.mul (analyticAt_const.div (analyticAt_const.mul (hT_an.sub analyticAt_const))
              (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne_w))
          have h1 := poleSingPt_smooth_away L m i w SB.hδ₀ hcb_tgt a y hya_s.1 hyw
          rw [ea.right_inv hzt] at h1
          have hev_eq : η_pole a =ᶠ[𝓝 z] fun ζ =>
              poleSingPt L m i w SB.δ₀ a (ea.symm ζ) -
                (L.transition a i (ea.symm ζ)) ^ m * (1 / ((π : ℂ) * (T_ia ζ - w))) := by
            have hopen := ea.isOpen_inter_preimage_symm (L.chart (i : M)).open_source
            have hmem : z ∈ ea.target ∩ ea.symm ⁻¹' (L.chart (i : M)).source := ⟨hzt, hyi⟩
            filter_upwards [hopen.mem_nhds hmem] with ζ hζ
            let q := ea.symm ζ
            have hqa : q ∈ (L.chart (a : M)).source := ea.map_target hζ.1
            have hqi : q ∈ (L.chart (i : M)).source := hζ.2
            dsimp only [η_pole, indPt, T_ia, Function.comp_apply]
            rw [if_pos ha, poleSingPt_of_mem L m i w SB.δ₀ a q hqi,
              ← transport_reverse L m i a q hqi hqa]
            dsimp only [transport]
            ring
          rw [DbarDisk.dbar_congr hev_eq,
            DbarDisk.dbar_fun_sub (f := fun ζ => poleSingPt L m i w SB.δ₀ a (ea.symm ζ))
              (g := fun ζ => (L.transition a i (ea.symm ζ)) ^ m * (1 / ((π : ℂ) * (T_ia ζ - w))))
              (h1.differentiableAt (by simp)) (hpole_an.differentiableAt.restrictScalars ℝ),
            DbarDisk.dbar_eq_zero_of_differentiableAt hpole_an.differentiableAt, sub_zero]
          rfl
      · -- `x₀ ∉ A.C.U SB.t a`: both `η_pole a` and `poleSingPt` vanish on `ball c_a (s_scale * r_a)`!
        have hη0 : η_pole a = fun _ => 0 := by
          funext ζ; dsimp only [η_pole, indPt]; rw [if_neg ha]; ring
        rw [hη0, DbarDisk.dbar_const]
        have hev_p0 : (fun ζ => poleSingPt L m i w SB.δ₀ a (ea.symm ζ)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
          have hζt : ζ ∈ ea.target :=
            A.C.closedBall_subset_target (SB.hs3.trans (by norm_num)) a (ball_subset_closedBall hζ)
          have hqD : ea.symm ζ ∈ A.C.Dclosed SB.s_scale a :=
            ⟨ζ, ball_subset_closedBall hζ, rfl⟩
          have hnotK : ea.symm ζ ∉ ei.symm '' closedBall w₀ (2 * SB.δ₀) :=
            fun hK => Set.disjoint_left.mp (SB.hdisj_out a ha) hK hqD
          have hnot_w : ea.symm ζ ∉ poleDisk L i w SB.δ₀ :=
            fun hpw => hnotK (image_mono hcb_w hpw)
          exact poleSingPt_zero_off_disk L m i w SB.hδ₀ a _ hnot_w
        dsimp only [poleForm]
        rw [DbarDisk.dbar_congr hev_p0, DbarDisk.dbar_const]
  have hpf_congr : dolbeaultEval A.C Λ
      (poleForm L m i (scalarCoord (scalarCoord.symm w)) SB.δ₀ SB.hδ₀ (hsc_w ▸ hcb_tgt)) =
      dolbeaultEval A.C Λ (poleForm L m i w SB.δ₀ SB.hδ₀ hcb_tgt) := by
    refine dolbeaultEval_congr A.C Λ hΛ fun j z _ => ?_
    dsimp only [poleForm]
    rw [hsc_w]
  rw [hpf_congr,
    dolbeaultEval_eq_of_primitive A.C Λ hΛ SB.ht1.le SB.hts SB.hs3 _ η_pole hprim]
  congr 1
  apply Subtype.ext; apply cochain_ext
  intro a b y ha hb
  rw [read_cocycleOfPrimitive L m A.C SB.hts (SB.hs3.trans (by norm_num)) _ η_pole hprim a b y ha hb,
    SB.read_cauchyCocycle_of_mem m hw_ball a b y ha hb]
  dsimp only [primJump, η_pole]
  rw [(scalarChart L b).left_inv hb.1, (scalarChart L a).left_inv ha.1]
  by_cases hsep : SB.indPt a - SB.indPt b = 0
  · have hia_eq : SB.indPt a = SB.indPt b := sub_eq_zero.mp hsep
    rw [hsep, zero_mul, zero_mul]
    classical
    by_cases hxa : x₀ ∈ A.C.U SB.t a
    · have hxb : x₀ ∈ A.C.U SB.t b := by
        dsimp only [indPt] at hia_eq
        rw [if_pos hxa] at hia_eq
        by_contra hnb
        rw [if_neg hnb] at hia_eq
        exact one_ne_zero hia_eq
      have hyi : y ∈ (L.chart (i : M)).source :=
        SB.adapt_source a hxa (A.C.U_subset_Dclosed 4 a
          (A.C.U_mono (SB.ht2.le.trans (by norm_num)) a ha))
      have htr : transport L m a b y * (L.transition i a y ^ m)⁻¹ = (L.transition i b y ^ m)⁻¹ := by
        rw [← transport_reverse L m i a y hyi ha.1, ← transport_reverse L m i b y hyi hb.1]
        exact transport_comp L m i a b y hyi ha.1 hb.1
      rw [← hia_eq]
      calc SB.indPt a * (L.transition i b y ^ m)⁻¹ * (scaledCutoff w SB.δ₀ (ei y) - 1) *
            (1 / ((π : ℂ) * (ei y - w))) -
          transport L m a b y * (SB.indPt a * (L.transition i a y ^ m)⁻¹ *
            (scaledCutoff w SB.δ₀ (ei y) - 1) * (1 / ((π : ℂ) * (ei y - w))))
          = SB.indPt a * ((L.transition i b y ^ m)⁻¹ - transport L m a b y * (L.transition i a y ^ m)⁻¹) *
            (scaledCutoff w SB.δ₀ (ei y) - 1) * (1 / ((π : ℂ) * (ei y - w))) := by ring
        _ = 0 := by rw [htr, sub_self]; ring
    · have hia0 : SB.indPt a = 0 := by dsimp [indPt]; exact if_neg hxa
      rw [← hia_eq, hia0]
      ring
  · have ⟨hyi, h2δ⟩ := SB.separated_overlap_bounds hsep
      ⟨A.C.U_mono SB.hts.le a ha, A.C.U_mono SB.hts.le b hb⟩
    have hw_lt : ‖w - w₀‖ < SB.δ₀ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hdist_w : SB.δ₀ ≤ dist (ei y) w := by
      rw [dist_eq_norm]
      have htri : ‖ei y - w₀‖ ≤ ‖ei y - w‖ + ‖w - w₀‖ := by
        have heq : ei y - w₀ = (ei y - w) + (w - w₀) := by ring
        rw [heq]; exact norm_add_le _ _
      dsimp only [ei, w₀] at htri hw_lt ⊢
      linarith [SB.hδ₀]
    rw [scaledCutoff_eq_zero SB.hδ₀ hdist_w]
    have htr : transport L m a b y * (L.transition i a y ^ m)⁻¹ = (L.transition i b y ^ m)⁻¹ := by
      rw [← transport_reverse L m i a y hyi ha.1, ← transport_reverse L m i b y hyi hb.1]
      exact transport_comp L m i a b y hyi ha.1 hb.1
    calc SB.indPt b * (L.transition i b y ^ m)⁻¹ * (0 - 1) * (1 / ((π : ℂ) * (ei y - w))) -
          transport L m a b y *
            (SB.indPt a * (L.transition i a y ^ m)⁻¹ * (0 - 1) * (1 / ((π : ℂ) * (ei y - w))))
        = (SB.indPt a * (transport L m a b y * (L.transition i a y ^ m)⁻¹) -
            SB.indPt b * (L.transition i b y ^ m)⁻¹) * (1 / ((π : ℂ) * (ei y - w))) := by ring
      _ = (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹ *
            (1 / ((π : ℂ) * (ei y - w))) := by rw [htr]; ring

/-- Pointwise bound on `readCochain` gives a norm bound in `boundedCocycles`. -/
lemma boundedCocycles_norm_le [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ)
    {Z : boundedCocycles L m Subtype.val (A.C.U SB.t)} {B : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ (a b : A.C.pts) (y : M), y ∈ A.C.U SB.t a → y ∈ A.C.U SB.t b →
      ‖readCochain Z.val a b y‖ ≤ B) :
    ‖Z‖ ≤ B := by
  change ‖Z.val‖ ≤ B
  rw [pi_norm_le_iff_of_nonneg hB]
  rintro ⟨a, b⟩
  rw [BddHol.norm_def]
  refine (BoundedContinuousFunction.norm_le hB).mpr ?_
  rintro ⟨z, y, ⟨hya, hyb⟩, rfl⟩
  exact hpt a b y hya hyb

/-- Uniform bound on `‖(SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹‖` over all overlaps. -/
lemma exists_uniform_transition_bound [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ) :
    ∃ M_tr : ℝ, 0 ≤ M_tr ∧ ∀ (a b : A.C.pts) (y : M),
      y ∈ A.C.U SB.t a → y ∈ A.C.U SB.t b →
      ‖(SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹‖ ≤ M_tr := by
  classical
  have hpair : ∀ p : A.C.pts × A.C.pts, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : M,
      y ∈ A.C.U SB.t p.1 → y ∈ A.C.U SB.t p.2 →
      ‖(SB.indPt p.1 - SB.indPt p.2) * (L.transition i p.2 y ^ m)⁻¹‖ ≤ B := by
    rintro ⟨a, b⟩
    by_cases hsep : SB.indPt a - SB.indPt b = 0
    · refine ⟨0, le_rfl, fun y _ _ => ?_⟩
      simp [hsep]
    · let K_ab : Set M := closure (A.C.U SB.t a ∩ A.C.U SB.t b)
      have hK_cpt : IsCompact K_ab := isClosed_closure.isCompact
      have hK_sub : K_ab ⊆ A.C.U SB.s_scale a ∩ A.C.U SB.s_scale b := fun y hy =>
        ⟨A.C.closure_U_subset SB.hts (SB.hs3.trans (by norm_num)) a (closure_mono inter_subset_left hy),
         A.C.closure_U_subset SB.hts (SB.hs3.trans (by norm_num)) b (closure_mono inter_subset_right hy)⟩
      have hcont_on : ContinuousOn
          (fun y : M => (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹) K_ab := by
        intro y hy
        have hy_s := hK_sub hy
        have hyi := (SB.separated_overlap_bounds hsep hy_s).1
        have hyb : y ∈ (L.chart (b : M)).source := hy_s.2.1
        have htr_an := (L.transition_holomorphic b i (L.chart (b : M) y)
          ⟨(L.chart (b : M)).map_source hyb,
           by simpa [(L.chart (b : M)).left_inv hyb] using hyi⟩).pow m
        have hc := (((continuousAt_const (y := SB.indPt a - SB.indPt b)).mul
          htr_an.continuousAt).comp_continuousWithinAt
          ((L.chart (b : M)).continuousOn.mono (fun q hq => (hK_sub hq).2.1) y hy))
        refine hc.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with q hq
          have hq_s := hK_sub hq
          have hqi := (SB.separated_overlap_bounds hsep hq_s).1
          have hqb : q ∈ (L.chart (b : M)).source := hq_s.2.1
          change (SB.indPt a - SB.indPt b) * (L.transition i b q ^ m)⁻¹ =
            (SB.indPt a - SB.indPt b) *
              (L.transition b i ((L.chart (b : M)).symm (L.chart (b : M) q))) ^ m
          rw [(L.chart (b : M)).left_inv hqb, ← transport_reverse L m i b q hqi hqb]
          rfl
        · change (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹ =
            (SB.indPt a - SB.indPt b) *
              (L.transition b i ((L.chart (b : M)).symm (L.chart (b : M) y))) ^ m
          rw [(L.chart (b : M)).left_inv hyb, ← transport_reverse L m i b y hyi hyb]
          rfl
      obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hcont_on
      exact ⟨max B 0, le_max_right B 0, fun y hya hyb =>
        (hB y (subset_closure ⟨hya, hyb⟩)).trans (le_max_left B 0)⟩
  choose B hB_nn hB_bd using hpair
  refine ⟨∑ p : A.C.pts × A.C.pts, B p, Finset.sum_nonneg fun p _ => hB_nn p, ?_⟩
  intro a b y hya hyb
  exact (hB_bd (a, b) y hya hyb).trans
    (Finset.single_le_sum (fun p _ => hB_nn p) (Finset.mem_univ (a, b)))

/-- Complex Fréchet/scalar differentiability of `SB.cauchyCocycle m` in sup-norm on
`ball (scalarChart L i x₀) SB.δ₀`. -/
theorem hasDerivAt_cauchyCocycle [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ)
    {w₁ : ℂ} (hw₁ : w₁ ∈ ball (scalarChart L i x₀) SB.δ₀) :
    HasDerivAt (SB.cauchyCocycle m) (SB.cauchyCocyclePowOfMem m 2 hw₁) w₁ := by
  obtain ⟨M_tr, hM_nn, hM_bd⟩ := SB.exists_uniform_transition_bound m
  let C_lip : ℝ := M_tr / (π * SB.δ₀ ^ 3)
  have hC_nn : 0 ≤ C_lip := div_nonneg hM_nn (by positivity [Real.pi_pos, SB.hδ₀])
  rw [hasDerivAt_iff_tendsto]
  have hlip : ∀ᶠ w in 𝓝 w₁,
      ‖w - w₁‖⁻¹ * ‖SB.cauchyCocycle m w - SB.cauchyCocycle m w₁ -
        (w - w₁) • SB.cauchyCocyclePowOfMem m 2 hw₁‖ ≤ C_lip * ‖w - w₁‖ := by
    filter_upwards [isOpen_ball.mem_nhds hw₁] with w hw
    by_cases hww : w = w₁
    · subst hww
      simp
    · have hwnz : 0 < ‖w - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww)
      have hcoc_bd : ‖SB.cauchyCocycle m w - SB.cauchyCocycle m w₁ -
          (w - w₁) • SB.cauchyCocyclePowOfMem m 2 hw₁‖ ≤ C_lip * ‖w - w₁‖ ^ 2 := by
        refine SB.boundedCocycles_norm_le m (by positivity) fun a b y ha hb => ?_
        change ‖readCochain (SB.cauchyCocycle m w).val a b y -
            readCochain (SB.cauchyCocycle m w₁).val a b y -
            (w - w₁) * readCochain (SB.cauchyCocyclePowOfMem m 2 hw₁).val a b y‖ ≤ _
        rw [SB.read_cauchyCocycle_of_mem m hw a b y ha hb,
          SB.read_cauchyCocycle_of_mem m hw₁ a b y ha hb]
        have hread2 : readCochain (SB.cauchyCocyclePowOfMem m 2 hw₁).val a b y =
            (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹ *
              (1 / ((π : ℂ) * (scalarChart L i y - w₁) ^ 2)) := by
          have hr2 : readCochain (SB.cauchyOverlapPow m 2 hw₁) a b y =
              SB.cauchyJumpPow m 2 w₁ a b y :=
            chartFunction_read _ _ _ _ _ _ _ _ ⟨ha, hb⟩
          exact hr2
        rw [hread2]
        by_cases hsep : SB.indPt a - SB.indPt b = 0
        · simp only [hsep, zero_mul, mul_zero, sub_self, norm_zero]
          positivity
        · have hy_s : y ∈ A.C.U SB.s_scale a ∩ A.C.U SB.s_scale b :=
            ⟨A.C.U_mono SB.hts.le a ha, A.C.U_mono SB.hts.le b hb⟩
          have hgt_w := SB.separated_dist_gt hsep hy_s hw
          have hgt_w1 := SB.separated_dist_gt hsep hy_s hw₁
          let zy := scalarChart L i y
          have hzw_ne : zy - w ≠ 0 :=
            sub_ne_zero.mpr fun h => by
              dsimp only [zy] at h
              rw [h, sub_self, norm_zero] at hgt_w
              linarith [SB.hδ₀]
          have hzw1_ne : zy - w₁ ≠ 0 :=
            sub_ne_zero.mpr fun h => by
              dsimp only [zy] at h
              rw [h, sub_self, norm_zero] at hgt_w1
              linarith [SB.hδ₀]
          have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          let tr_c := (SB.indPt a - SB.indPt b) * (L.transition i b y ^ m)⁻¹
          have halg : tr_c * (1 / ((π : ℂ) * (zy - w))) -
              tr_c * (1 / ((π : ℂ) * (zy - w₁))) -
              (w - w₁) * (tr_c * (1 / ((π : ℂ) * (zy - w₁) ^ 2))) =
              tr_c * ((w - w₁) ^ 2 / ((π : ℂ) * (zy - w) * (zy - w₁) ^ 2)) := by
            field_simp [hpi_ne, hzw_ne, hzw1_ne]
            ring
          change ‖tr_c * (1 / ((π : ℂ) * (zy - w))) -
              tr_c * (1 / ((π : ℂ) * (zy - w₁))) -
              (w - w₁) * (tr_c * (1 / ((π : ℂ) * (zy - w₁) ^ 2)))‖ ≤ _
          have hnorm_eq : ‖tr_c * ((w - w₁) ^ 2 / ((π : ℂ) * (zy - w) * (zy - w₁) ^ 2))‖ =
              ‖tr_c‖ * (‖w - w₁‖ ^ 2 / (π * ‖zy - w‖ * ‖zy - w₁‖ ^ 2)) := by
            rw [norm_mul, norm_div, norm_pow, norm_mul ((π : ℂ) * (zy - w)),
              norm_mul (π : ℂ), norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos Real.pi_pos]
          rw [halg, hnorm_eq]
          have hden_ge : π * SB.δ₀ ^ 3 ≤ π * ‖zy - w‖ * ‖zy - w₁‖ ^ 2 := by
            have h1 : SB.δ₀ ^ 2 ≤ ‖zy - w₁‖ ^ 2 := by nlinarith [SB.hδ₀]
            have h2 : SB.δ₀ ^ 3 ≤ ‖zy - w‖ * ‖zy - w₁‖ ^ 2 := by
              calc SB.δ₀ ^ 3 = SB.δ₀ * SB.δ₀ ^ 2 := by ring
                _ ≤ ‖zy - w‖ * ‖zy - w₁‖ ^ 2 :=
                    mul_le_mul hgt_w.le h1 (by positivity [SB.hδ₀]) (norm_nonneg _)
            calc π * SB.δ₀ ^ 3 ≤ π * (‖zy - w‖ * ‖zy - w₁‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
              _ = π * ‖zy - w‖ * ‖zy - w₁‖ ^ 2 := by ring
          have hfrac_le : ‖w - w₁‖ ^ 2 / (π * ‖zy - w‖ * ‖zy - w₁‖ ^ 2) ≤
              ‖w - w₁‖ ^ 2 / (π * SB.δ₀ ^ 3) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [Real.pi_pos, SB.hδ₀]) hden_ge
          calc ‖tr_c‖ * (‖w - w₁‖ ^ 2 / (π * ‖zy - w‖ * ‖zy - w₁‖ ^ 2))
              ≤ M_tr * (‖w - w₁‖ ^ 2 / (π * SB.δ₀ ^ 3)) :=
                mul_le_mul (hM_bd a b y ha hb) hfrac_le (by positivity) hM_nn
            _ = C_lip * ‖w - w₁‖ ^ 2 := by dsimp [C_lip]; ring
      calc ‖w - w₁‖⁻¹ * ‖SB.cauchyCocycle m w - SB.cauchyCocycle m w₁ -
            (w - w₁) • SB.cauchyCocyclePowOfMem m 2 hw₁‖
          ≤ ‖w - w₁‖⁻¹ * (C_lip * ‖w - w₁‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcoc_bd (inv_nonneg.mpr hwnz.le)
        _ = C_lip * ‖w - w₁‖ := by field_simp [hwnz.ne']
  have htend0 : Tendsto (fun w : ℂ => C_lip * ‖w - w₁‖) (𝓝 w₁) (𝓝 0) := by
    have h1 : Continuous (fun w : ℂ => C_lip * ‖w - w₁‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using h1.tendsto w₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (Eventually.of_forall fun _ => by positivity) hlip

lemma continuousOn_cauchyCocycle [CompactSpace M] (SB : SeparatedBall L A i x₀) (m : ℕ) :
    ContinuousOn (SB.cauchyCocycle m) (ball (scalarChart L i x₀) SB.δ₀) :=
  fun _ hw => (SB.hasDerivAt_cauchyCocycle m hw).differentiableAt.continuousAt.continuousWithinAt

end SeparatedBall

/-- **Step 3 Main Theorem**: `dualSectionVal A.C Λ` is holomorphic (`AnalyticOnNhd ℂ`) on every
chart target and transforms by `adjointTransition L m`, defining a global holomorphic section! -/
theorem dualSectionVal_analyticOnNhd {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ} (A : AdaptedAtlasCover L)
    (Λ : boundedCocycles L m Subtype.val (A.C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (A.C.U 1),
      Λ (differenceMap L m Subtype.val (A.C.U 1) g) = 0)
    (j : M) :
    AnalyticOnNhd ℂ (dualSectionVal A.C Λ j) (L.chart j).target := by
  -- Step 1: `dualSectionVal A.C Λ (i : M) ∘ scalarCoord.symm` is `AnalyticAt ℂ` on
  -- `ball (scalarChart L i i) ((5 / 4) * A.R₀ i)` for every `i : A.I₀`.
  have han_I₀ : ∀ (i : A.I₀) (w₀ : ℂ),
      w₀ ∈ ball (scalarChart L i i) ((5 / 4 : ℝ) * A.R₀ i) →
      AnalyticAt ℂ (fun w => dualSectionVal A.C Λ i (scalarCoord.symm w)) w₀ := by
    intro i w₀ hw₀
    let ei := scalarChart L i
    have hw₀_tgt : w₀ ∈ ei.target :=
      A.hR₀_ball i (ball_subset_closedBall (ball_subset_ball (by linarith [A.hR₀ i]) hw₀))
    let x₀ := ei.symm w₀
    have hx₀_src : x₀ ∈ (L.chart (i : M)).source := ei.map_target hw₀_tgt
    have heix₀ : ei x₀ = w₀ := ei.right_inv hw₀_tgt
    have hx₀_ball : ei x₀ ∈ ball (ei i) ((5 / 4 : ℝ) * A.R₀ i) := heix₀.symm ▸ hw₀
    obtain ⟨SB⟩ := exists_separatedBall L A i x₀ hx₀_src hx₀_ball
    have hdiff_on : DifferentiableOn ℂ
        (fun w => dualSectionVal A.C Λ i (scalarCoord.symm w))
        (ball (ei x₀) (SB.δ₀ / 2)) := by
      intro w hw
      have hw_δ : w ∈ ball (ei x₀) SB.δ₀ := ball_subset_ball (by linarith [SB.hδ₀]) hw
      have hd_clm : HasDerivAt
          (fun ζ => lambdaAt A.C Λ SB.t SB.ht1.le (SB.cauchyCocycle m ζ))
          (lambdaAt A.C Λ SB.t SB.ht1.le (SB.cauchyCocyclePowOfMem m 2 hw_δ)) w :=
        (lambdaAt A.C Λ SB.t SB.ht1.le).hasFDerivAt.comp_hasDerivAt w
          (SB.hasDerivAt_cauchyCocycle m hw_δ)
      refine (hd_clm.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds hw] with ζ hζ
      exact SB.dualSectionVal_eq_lambdaAt_cauchyCocycle m Λ hΛ hζ
    have hw₀_in : w₀ ∈ ball (ei x₀) (SB.δ₀ / 2) := by
      rw [heix₀]; exact mem_ball_self (half_pos SB.hδ₀)
    exact hdiff_on.analyticOnNhd isOpen_ball w₀ hw₀_in
  -- Step 2: Transfer to any chart `j : M` and `z ∈ (L.chart j).target` via `dualSectionVal_trans`!
  intro z hz
  let x := (L.chart j).symm z
  have hxj : x ∈ (L.chart j).source := (L.chart j).map_target hz
  obtain ⟨i, hxi_src, hxi_ball⟩ := A.hI₀_cov x
  let ei := scalarChart L i
  let Vi : Set M := (L.chart (i : M)).source ∩ ei ⁻¹' ball (ei i) ((5 / 4 : ℝ) * A.R₀ i)
  have hVi_open : IsOpen Vi := ei.isOpen_inter_preimage isOpen_ball
  have hx_Vi : x ∈ Vi := ⟨hxi_src, ball_subset_ball (by linarith [A.hR₀ i]) hxi_ball⟩
  have hT_an : AnalyticAt ℂ (ei ∘ (L.chart j).symm) z := by
    have hch := analytic_chart_change L i j x hxi_src hxj
    have hcoord : L.chart j x = z := (L.chart j).right_inv hz
    rw [hcoord] at hch
    exact (scalarCoord.analyticAt _).comp hch
  have hT_val : (ei ∘ (L.chart j).symm) z = ei x := rfl
  have hadj_an : AnalyticAt ℂ (fun z' => adjointTransition L m i j ((L.chart j).symm z')) z := by
    -- `adjointTransition L m i j y = deriv (ei ∘ ej.symm) (ej y) * L.transition i j y ^ m`
    let ej := scalarChart L j
    have h1 : AnalyticAt ℂ (ei ∘ ej.symm) (ej x) := by
      have hch := analytic_chart_change L i j x hxi_src hxj
      have hcoord : L.chart j x = scalarCoord.symm (ej x) :=
        (scalarCoord.symm_apply_apply (L.chart j x)).symm
      rw [hcoord] at hch
      exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt (ej x)))
    have hderiv_an : AnalyticAt ℂ (fun z' : Coordinates 1 => deriv (ei ∘ ej.symm) (scalarCoord z')) z := by
      have hejx : ej x = scalarCoord z := by
        change scalarCoord (L.chart j x) = scalarCoord z
        dsimp only [x]
        rw [(L.chart j).right_inv hz]
      rw [hejx] at h1
      exact h1.deriv.comp (scalarCoord.analyticAt z)
    have htr_an : AnalyticAt ℂ (fun z' => (L.transition i j ((L.chart j).symm z')) ^ m) z := by
      have htr := (L.transition_holomorphic j i (L.chart j x)
        ⟨(L.chart j).map_source hxj, by simpa [(L.chart j).left_inv hxj] using hxi_src⟩).pow m
      -- Note `L.transition i j y = (L.transition j i y)⁻¹` on `(L.chart i).source ∩ (L.chart j).source`
      have hcoord : L.chart j x = z := (L.chart j).right_inv hz
      rw [hcoord] at htr
      have hne : (L.transition j i ((L.chart j).symm z)) ^ m ≠ 0 :=
        pow_ne_zero m (L.transition_ne j i x hxj hxi_src)
      refine (htr.inv hne).congr ?_
      have hopen := (L.chart j).isOpen_inter_preimage_symm (L.chart (i : M)).open_source
      have hmem : z ∈ (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart (i : M)).source :=
        ⟨hz, hxi_src⟩
      filter_upwards [hopen.mem_nhds hmem] with z' hz'
      let y := (L.chart j).symm z'
      have hyj : y ∈ (L.chart j).source := (L.chart j).map_target hz'.1
      have hyi : y ∈ (L.chart (i : M)).source := hz'.2
      exact (transport_reverse L m j i y hyj hyi).symm
    refine (hderiv_an.mul htr_an).congr ?_
    have hopen := (L.chart j).isOpen_inter_preimage_symm (L.chart (i : M)).open_source
    have hmem : z ∈ (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart (i : M)).source :=
      ⟨hz, hxi_src⟩
    filter_upwards [hopen.mem_nhds hmem] with z' hz'
    let y := (L.chart j).symm z'
    have hyj : y ∈ (L.chart j).source := (L.chart j).map_target hz'.1
    have hyi : y ∈ (L.chart (i : M)).source := hz'.2
    have hejy : ej y = scalarCoord z' := by
      change scalarCoord (L.chart j y) = scalarCoord z'
      dsimp only [y]
      rw [(L.chart j).right_inv hz'.1]
    change deriv (ei ∘ ej.symm) (scalarCoord z') * (L.transition i j y) ^ m =
      adjointTransition L m i j y
    rw [← hejy]
    exact (adjointTransition_eq_deriv_mul L m i j y hyi hyj).symm
  have hsi_an : AnalyticAt ℂ (fun z' => dualSectionVal A.C Λ i (scalarCoord.symm (ei ((L.chart j).symm z')))) z :=
    (hT_val.symm ▸ han_I₀ i (ei x) hx_Vi.2).comp hT_an
  refine (hadj_an.mul hsi_an).congr ?_
  have hopen := (L.chart j).isOpen_inter_preimage_symm hVi_open
  have hmem : z ∈ (L.chart j).target ∩ (L.chart j).symm ⁻¹' Vi := ⟨hz, hx_Vi⟩
  filter_upwards [hopen.mem_nhds hmem] with z' hz'
  let y := (L.chart j).symm z'
  have hyj : y ∈ (L.chart j).source := (L.chart j).map_target hz'.1
  have hyi : y ∈ (L.chart (i : M)).source := hz'.2.1
  have hsc_i : scalarCoord.symm (ei y) = L.chart (i : M) y :=
    scalarCoord.symm_apply_apply (L.chart (i : M) y)
  have hsc_j : L.chart j y = z' := (L.chart j).right_inv hz'.1
  change adjointTransition L m i j y * dualSectionVal A.C Λ i (scalarCoord.symm (ei y)) =
    dualSectionVal A.C Λ j z'
  rw [hsc_i, ← dualSectionVal_trans A.C Λ hΛ i j y hyi hyj, hsc_j]

def dualGlobalSection {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ} (A : AdaptedAtlasCover L)
    (Λ : boundedCocycles L m Subtype.val (A.C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (A.C.U 1),
      Λ (differenceMap L m Subtype.val (A.C.U 1) g) = 0) :
    GlobalSection L (adjointTransition L m) :=
  ⟨dualSectionVal A.C Λ, dualSectionVal_analyticOnNhd A Λ hΛ,
   fun i k x hi hk => dualSectionVal_trans A.C Λ hΛ i k x hi hk⟩

end
end FujitaStep3

namespace FujitaStep4
open OMA.S_wp_fujita_conjecture FujitaMeromorphicFrame FujitaStep1 FujitaStep2 FujitaStep3
open Jacobians.Dolbeault Complex MeasureTheory Metric Filter Set Topology
open scoped Real ContDiff Manifold BigOperators

noncomputable section

/-! ### Step 4: Cauchy-Kernel Reproducing Identity, Global Dolbeault Exactness, and `H2` -/

/-- Continuous `ℂ`-linear pointwise evaluation `Z ↦ readCochain Z.val a b y` on `boundedCocycles`. -/
def readCocycleCLM {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (t : ℝ) (a b : C.pts) (y : M)
    (ha : y ∈ C.U t a) (hb : y ∈ C.U t b) :
    boundedCocycles L m Subtype.val (C.U t) →L[ℂ] ℂ :=
  let z : chartOverlap L Subtype.val (C.U t) (a, b) :=
    ⟨scalarChart L (b : M) y, y, ⟨ha, hb⟩, rfl⟩
  let ev : BddHol (chartOverlap L Subtype.val (C.U t) (a, b)) →ₗ[ℂ] ℂ := {
    toFun := fun f => f.toFun z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  ((ev.mkContinuous 1 (fun f => by rw [one_mul]; exact f.norm_toFun_le z.2)).comp
    (ContinuousLinearMap.proj (R := ℂ) (a, b))).comp
    (boundedCocycles L m Subtype.val (C.U t)).subtypeL

lemma readCocycleCLM_apply {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (C : CurveDiskCover L) (t : ℝ) (a b : C.pts) (y : M)
    (ha : y ∈ C.U t a) (hb : y ∈ C.U t b)
    (Z : boundedCocycles L m Subtype.val (C.U t)) :
    readCocycleCLM C t a b y ha hb Z = readCochain Z.val a b y := rfl

open scoped Convolution in
/-- **Per-weight Cauchy-kernel reproducing identity**: for any smooth real weight `φ` supported
inside the tiny separated coordinate ball `ball (scalarChart L i x₀) (SB.δ₀ / 2)` of an adapted
atlas chart `i : A.I₀`, evaluating `dolbeaultEval A.C Λ` on `φ · om` reproduces the negative planar
pairing integral against `dualGlobalSection A Λ hΛ` in chart `i`. -/
theorem dolbeaultEval_mulWeight_eq_neg_integral {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (A : AdaptedAtlasCover L)
    (Λ : boundedCocycles L m Subtype.val (A.C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (A.C.U 1),
      Λ (differenceMap L m Subtype.val (A.C.U 1) g) = 0)
    (om : Smooth01Form L m) (i : A.I₀) (x₀ : M) (SB : SeparatedBall L A i x₀)
    (φ : M → ℝ)
    (hsupp_V : tsupport φ ⊆ (L.chart (i : M)).source ∩
      (scalarChart L i) ⁻¹' ball (scalarChart L i x₀) (SB.δ₀ / 2))
    (hsm_φ : ∀ j y, y ∈ (L.chart j).source → ContDiffAt ℝ ∞ (φ ∘ (L.chart j).symm) (L.chart j y)) :
    dolbeaultEval A.C Λ (formMulWeight φ hsm_φ om) =
      - ∫ w : ℂ, weightInChart L φ (i : M) w * om.val (i : M) w *
        (dualGlobalSection A Λ hΛ).val (i : M) (scalarCoord.symm w) := by
  let ei := scalarChart L i
  let w₀ := ei x₀
  have hsupp_src : tsupport φ ⊆ (L.chart (i : M)).source := hsupp_V.trans inter_subset_left
  let K_φ : Set ℂ := ei '' tsupport φ
  have hK_cpt : IsCompact K_φ :=
    (isClosed_tsupport φ).isCompact.image_of_continuousOn (ei.continuousOn.mono hsupp_src)
  have hK_sub_half : K_φ ⊆ ball w₀ (SB.δ₀ / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsupp_V hy).2
  have hK_sub_δ : K_φ ⊆ ball w₀ SB.δ₀ :=
    hK_sub_half.trans (ball_subset_ball (by linarith [SB.hδ₀]))
  have hK_sub_tgt : K_φ ⊆ ei.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ei.map_source (hsupp_src hy)
  let ψ : ℂ → ℂ := weightInChart L φ (i : M)
  have hψ_zero_off : ∀ w, w ∉ K_φ → ψ w = 0 := by
    intro w hw
    by_cases hwt : w ∈ ei.target
    · dsimp only [ψ]
      rw [weightInChart, Set.indicator_of_mem hwt]
      have hnot : ei.symm w ∉ tsupport φ := fun hm => hw ⟨ei.symm w, hm, ei.right_inv hwt⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
    · exact Set.indicator_of_notMem hwt _
  have hψ_tsupp : tsupport ψ ⊆ ei.target :=
    (closure_minimal (fun w hw => by by_contra hn; exact hw (hψ_zero_off w hn))
      hK_cpt.isClosed).trans hK_sub_tgt
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_weightInChart L hsupp_src (hsm_φ (i : M))).of_le (by simp)
  let f_φ : ℂ → ℂ := fun w => ψ w * om.val (i : M) w
  have hf_zero_off : ∀ w, w ∉ K_φ → f_φ w = 0 := fun w hw => by
    dsimp only [f_φ]
    rw [hψ_zero_off w hw, zero_mul]
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f_φ :=
    DbarOpenDisk.contDiff_cutoff_mul ei.open_target ((om.smooth (i : M)).of_le (by simp))
      hψ_sm hψ_tsupp
  have hf_supp : HasCompactSupport f_φ := HasCompactSupport.intro hK_cpt hf_zero_off
  let Φ_φ : ℂ → ℂ := DbarDisk.cauchyTransform f_φ
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_φ := DbarDisk.contDiff_cauchyTransform hf_sm hf_supp
  have hΦ_dbar : ∀ w : ℂ, DbarDisk.dbar Φ_φ w = f_φ w := fun w =>
    (DbarDisk.dbar_cauchyTransform hf_sm hf_supp w).trans (DbarDisk.cauchyPompeiu hf_sm hf_supp w)
  let om_φ : Smooth01Form L m := formMulWeight φ hsm_φ om
  let η_φ : A.C.pts → ℂ → ℂ := fun a ζ =>
    SB.indPt a * (L.transition (i : M) (a : M) ((scalarChart L a).symm ζ) ^ m)⁻¹ *
      Φ_φ (ei ((scalarChart L a).symm ζ))
  have hprim : IsDiskPrimitive L A.C SB.s_scale om_φ η_φ := by
    refine ⟨?_, ?_⟩
    · intro a z hz
      classical
      let ea := scalarChart L a
      have hzt : z ∈ ea.target :=
        A.C.closedBall_subset_target (SB.hs3.trans (by norm_num)) a (ball_subset_closedBall hz)
      let y := ea.symm z
      have hya_s : y ∈ A.C.U SB.s_scale a :=
        ⟨ea.map_target hzt, by
          dsimp only [y, ea]
          rw [mem_preimage, (scalarChart L a).right_inv hzt]
          exact hz⟩
      by_cases ha : x₀ ∈ A.C.U SB.t a
      · have hyi : y ∈ (L.chart (i : M)).source :=
          SB.adapt_source a ha (A.C.U_subset_Dclosed 4 a
            (A.C.U_mono (SB.hs3.trans (by norm_num)) a hya_s))
        let T_ia : ℂ → ℂ := ei ∘ ea.symm
        have hT_an : AnalyticAt ℂ T_ia z := by
          have hch := analytic_chart_change L i a y hyi hya_s.1
          have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
            (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
          rw [hcoord] at hch
          exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt z))
        have htr_an : AnalyticAt ℂ (fun ζ => (L.transition (a : M) (i : M) (ea.symm ζ)) ^ m) z := by
          have htr := (L.transition_holomorphic a i (L.chart (a : M) y)
            ⟨(L.chart (a : M)).map_source hya_s.1,
             by simpa [(L.chart (a : M)).left_inv hya_s.1] using hyi⟩).pow m
          have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
            (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
          rw [hcoord] at htr
          exact htr.comp (scalarCoord.symm.analyticAt z)
        have hprod_sm : ContDiffAt ℝ ∞
            (fun ζ => (L.transition (a : M) (i : M) (ea.symm ζ)) ^ m * Φ_φ (T_ia ζ)) z :=
          (htr_an.contDiffAt.restrict_scalars ℝ).mul
            (hΦ_sm.contDiffAt.comp z (hT_an.contDiffAt.restrict_scalars ℝ))
        refine (hprod_sm.congr_of_eventuallyEq ?_).contDiffWithinAt
        have hopen := ea.isOpen_inter_preimage_symm (L.chart (i : M)).open_source
        have hmem : z ∈ ea.target ∩ ea.symm ⁻¹' (L.chart (i : M)).source := ⟨hzt, hyi⟩
        filter_upwards [hopen.mem_nhds hmem] with ζ hζ
        let q := ea.symm ζ
        have hqa : q ∈ (L.chart (a : M)).source := ea.map_target hζ.1
        have hqi : q ∈ (L.chart (i : M)).source := hζ.2
        dsimp only [η_φ, SeparatedBall.indPt, T_ia, Function.comp_apply, q, ea] at hqa hqi ⊢
        rw [if_pos ha, ← transport_reverse L m i a ((scalarChart L a).symm ζ) hqi hqa]
        dsimp only [transport]
        ring
      · have hzero : η_φ a = fun _ => 0 := by
          funext ζ
          dsimp only [η_φ, SeparatedBall.indPt]
          rw [if_neg ha]
          ring
        rw [hzero]
        exact contDiffOn_const z hz
    · intro a z hz
      classical
      let ea := scalarChart L a
      have hzt : z ∈ ea.target :=
        A.C.closedBall_subset_target (SB.hs3.trans (by norm_num)) a (ball_subset_closedBall hz)
      let y := ea.symm z
      have hya_s : y ∈ A.C.U SB.s_scale a :=
        ⟨ea.map_target hzt, by
          dsimp only [y, ea]
          rw [mem_preimage, (scalarChart L a).right_inv hzt]
          exact hz⟩
      by_cases ha : x₀ ∈ A.C.U SB.t a
      · have hyi : y ∈ (L.chart (i : M)).source :=
          SB.adapt_source a ha (A.C.U_subset_Dclosed 4 a
            (A.C.U_mono (SB.hs3.trans (by norm_num)) a hya_s))
        let T_ia : ℂ → ℂ := ei ∘ ea.symm
        have hT_an : AnalyticAt ℂ T_ia z := by
          have hch := analytic_chart_change L i a y hyi hya_s.1
          have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
            (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
          rw [hcoord] at hch
          exact (scalarCoord.analyticAt _).comp (hch.comp (scalarCoord.symm.analyticAt z))
        have htr_an : AnalyticAt ℂ (fun ζ => (L.transition (a : M) (i : M) (ea.symm ζ)) ^ m) z := by
          have htr := (L.transition_holomorphic a i (L.chart (a : M) y)
            ⟨(L.chart (a : M)).map_source hya_s.1,
             by simpa [(L.chart (a : M)).left_inv hya_s.1] using hyi⟩).pow m
          have hcoord : L.chart (a : M) y = scalarCoord.symm z :=
            (L.chart (a : M)).right_inv (show scalarCoord.symm z ∈ (L.chart (a : M)).target from hzt)
          rw [hcoord] at htr
          exact htr.comp (scalarCoord.symm.analyticAt z)
        have hev_eq : η_φ a =ᶠ[𝓝 z] fun ζ =>
            (L.transition (a : M) (i : M) (ea.symm ζ)) ^ m * (Φ_φ ∘ T_ia) ζ := by
          have hopen := ea.isOpen_inter_preimage_symm (L.chart (i : M)).open_source
          have hmem : z ∈ ea.target ∩ ea.symm ⁻¹' (L.chart (i : M)).source := ⟨hzt, hyi⟩
          filter_upwards [hopen.mem_nhds hmem] with ζ hζ
          let q := ea.symm ζ
          have hqa : q ∈ (L.chart (a : M)).source := ea.map_target hζ.1
          have hqi : q ∈ (L.chart (i : M)).source := hζ.2
          dsimp only [η_φ, SeparatedBall.indPt, T_ia, Function.comp_apply, q, ea] at hqa hqi ⊢
          rw [if_pos ha, ← transport_reverse L m i a ((scalarChart L a).symm ζ) hqi hqa]
          dsimp only [transport]
          ring
        rw [DbarDisk.dbar_congr hev_eq,
          DbarDisk.dbar_fun_mul (f := fun ζ => (L.transition (a : M) (i : M) (ea.symm ζ)) ^ m)
            (g := Φ_φ ∘ T_ia)
            (htr_an.differentiableAt.restrictScalars ℝ)
            ((hΦ_sm.differentiable (by simp) (T_ia z)).comp z
              (hT_an.differentiableAt.restrictScalars ℝ)),
          DbarDisk.dbar_eq_zero_of_differentiableAt htr_an.differentiableAt, mul_zero, add_zero,
          dbar_comp_holomorphic (g := Φ_φ) (T := T_ia) (z := z)
            (hΦ_sm.differentiable (by simp) (T_ia z)) hT_an.differentiableAt,
          hΦ_dbar (T_ia z)]
        have hT_z : T_ia z = ei y := rfl
        have hz_eay : z = ea y := (ea.right_inv hzt).symm
        have hψ_val : ψ (ei y) = Complex.ofReal (φ y) := by
          dsimp only [ψ, weightInChart]
          rw [Set.indicator_of_mem (ei.map_source hyi), ei.left_inv hyi]
        have htr_inv : (L.transition (a : M) (i : M) y) ^ m =
            (L.transition (i : M) (a : M) y ^ m)⁻¹ :=
          transport_reverse L m i a y hyi hya_s.1
        change (L.transition (a : M) (i : M) y) ^ m *
            (f_φ (T_ia z) * (starRingEnd ℂ) (deriv T_ia z)) =
          Complex.ofReal (φ y) * om.val (a : M) z
        rw [hT_z, htr_inv]
        dsimp only [f_φ]
        rw [hψ_val]
        have hom_tr := om.trans (i : M) (a : M) y hyi hya_s.1
        dsimp only [ea, ei, T_ia] at hz_eay ⊢
        rw [hz_eay, hom_tr]
        ring
      · have hzero : η_φ a = fun _ => 0 := by
          funext ζ
          dsimp only [η_φ, SeparatedBall.indPt]
          rw [if_neg ha]
          ring
        rw [hzero, DbarDisk.dbar_const]
        have hy_D : y ∈ A.C.Dclosed SB.s_scale a := ⟨z, ball_subset_closedBall hz, rfl⟩
        have hy_not_supp : y ∉ tsupport φ := by
          intro hmem
          have hyV := hsupp_V hmem
          have hyK : y ∈ ei.symm '' closedBall w₀ (2 * SB.δ₀) :=
            ⟨ei y, closedBall_subset_closedBall (by linarith [SB.hδ₀])
              (ball_subset_closedBall hyV.2), ei.left_inv hyV.1⟩
          exact Set.disjoint_left.mp (SB.hdisj_out a ha) hyK hy_D
        dsimp only [om_φ, formMulWeight]
        change (0 : ℂ) = Complex.ofReal (φ y) * om.val (a : M) z
        rw [image_eq_zero_of_notMem_tsupport hy_not_supp, Complex.ofReal_zero, zero_mul]
  -- Express `cocycleOfPrimitive` as a Bochner integral `- ∫ w : ℂ, f_φ w • SB.cauchyCocycle m w`:
  letI : CompleteSpace (boundedCocycles L m Subtype.val (A.C.U SB.t)) :=
    A.C.complete_cocycles m SB.t
  let G_coc : ℂ → boundedCocycles L m Subtype.val (A.C.U SB.t) :=
    fun w => f_φ w • SB.cauchyCocycle m w
  have hG_cont : Continuous G_coc := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ ball w₀ SB.δ₀
    · exact hf_sm.continuous.continuousAt.smul
        (SB.hasDerivAt_cauchyCocycle m hw).differentiableAt.continuousAt
    · have hw_not_K : w ∉ K_φ := fun h => hw (hK_sub_δ h)
      refine (continuousAt_const (y := (0 : boundedCocycles L m Subtype.val (A.C.U SB.t)))).congr ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hw_not_K] with ζ hζ
      dsimp only [G_coc]
      rw [hf_zero_off ζ hζ, zero_smul]
  have hG_supp : HasCompactSupport G_coc := by
    refine HasCompactSupport.intro hK_cpt fun w hw => ?_
    dsimp only [G_coc]
    rw [hf_zero_off w hw, zero_smul]
  have hG_int : Integrable G_coc volume := hG_cont.integrable_of_hasCompactSupport hG_supp
  have hZ_int : cocycleOfPrimitive L m A.C SB.hts (SB.hs3.trans (by norm_num)) om_φ η_φ hprim =
      - ∫ w : ℂ, G_coc w := by
    apply Subtype.ext
    apply cochain_ext
    intro a b y ha hb
    let ev_y := readCocycleCLM (m := m) A.C SB.t a b y ha hb
    change ev_y (cocycleOfPrimitive L m A.C SB.hts (SB.hs3.trans (by norm_num)) om_φ η_φ hprim) =
      ev_y (- ∫ w : ℂ, G_coc w)
    rw [map_neg, ← ev_y.integral_comp_comm hG_int, readCocycleCLM_apply,
      read_cocycleOfPrimitive L m A.C SB.hts (SB.hs3.trans (by norm_num)) om_φ η_φ hprim a b y ha hb]
    dsimp only [primJump, η_φ]
    rw [(scalarChart L b).left_inv hb.1, (scalarChart L a).left_inv ha.1]
    by_cases hsep : SB.indPt a - SB.indPt b = 0
    · have hia_eq : SB.indPt a = SB.indPt b := sub_eq_zero.mp hsep
      have hint0 : (∫ w : ℂ, ev_y (G_coc w)) = 0 := by
        have hpt0 : (fun w : ℂ => ev_y (G_coc w)) = fun _ => 0 := by
          funext w
          dsimp only [G_coc]
          rw [map_smul, smul_eq_mul, readCocycleCLM_apply]
          by_cases hw : w ∈ ball w₀ SB.δ₀
          · rw [SB.read_cauchyCocycle_of_mem m hw a b y ha hb, hsep, zero_mul, zero_mul, mul_zero]
          · rw [hf_zero_off w (fun h => hw (hK_sub_δ h)), zero_mul]
        rw [hpt0, integral_zero]
      rw [hint0, neg_zero]
      classical
      by_cases hxa : x₀ ∈ A.C.U SB.t a
      · have hyi : y ∈ (L.chart (i : M)).source :=
          SB.adapt_source a hxa (A.C.U_subset_Dclosed 4 a
            (A.C.U_mono (SB.ht2.le.trans (by norm_num)) a ha))
        have htr : transport L m a b y * (L.transition (i : M) (a : M) y ^ m)⁻¹ =
            (L.transition (i : M) (b : M) y ^ m)⁻¹ := by
          rw [← transport_reverse L m i a y hyi ha.1, ← transport_reverse L m i b y hyi hb.1]
          exact transport_comp L m i a b y hyi ha.1 hb.1
        rw [← hia_eq]
        calc SB.indPt a * (L.transition (i : M) (b : M) y ^ m)⁻¹ * Φ_φ (ei y) -
              transport L m a b y *
                (SB.indPt a * (L.transition (i : M) (a : M) y ^ m)⁻¹ * Φ_φ (ei y))
            = SB.indPt a * ((L.transition (i : M) (b : M) y ^ m)⁻¹ -
                transport L m a b y * (L.transition (i : M) (a : M) y ^ m)⁻¹) * Φ_φ (ei y) := by
              ring
          _ = 0 := by rw [htr, sub_self]; ring
      · have hia0 : SB.indPt a = 0 := by dsimp [SeparatedBall.indPt]; exact if_neg hxa
        rw [← hia_eq, hia0]
        ring
    · have hyi : y ∈ (L.chart (i : M)).source :=
        (SB.separated_overlap_bounds hsep ⟨A.C.U_mono SB.hts.le a ha, A.C.U_mono SB.hts.le b hb⟩).1
      have htr : transport L m a b y * (L.transition (i : M) (a : M) y ^ m)⁻¹ =
          (L.transition (i : M) (b : M) y ^ m)⁻¹ := by
        rw [← transport_reverse L m i a y hyi ha.1, ← transport_reverse L m i b y hyi hb.1]
        exact transport_comp L m i a b y hyi ha.1 hb.1
      have hjump_eq : SB.indPt b * (L.transition (i : M) (b : M) y ^ m)⁻¹ * Φ_φ (ei y) -
          transport L m a b y *
            (SB.indPt a * (L.transition (i : M) (a : M) y ^ m)⁻¹ * Φ_φ (ei y)) =
          -((SB.indPt a - SB.indPt b) * (L.transition (i : M) (b : M) y ^ m)⁻¹ * Φ_φ (ei y)) := by
        calc SB.indPt b * (L.transition (i : M) (b : M) y ^ m)⁻¹ * Φ_φ (ei y) -
              transport L m a b y *
                (SB.indPt a * (L.transition (i : M) (a : M) y ^ m)⁻¹ * Φ_φ (ei y))
            = (SB.indPt b * (L.transition (i : M) (b : M) y ^ m)⁻¹ -
                SB.indPt a * (transport L m a b y * (L.transition (i : M) (a : M) y ^ m)⁻¹)) *
                Φ_φ (ei y) := by ring
          _ = -((SB.indPt a - SB.indPt b) * (L.transition (i : M) (b : M) y ^ m)⁻¹ *
                Φ_φ (ei y)) := by rw [htr]; ring
      rw [hjump_eq]
      congr 1
      have hΦ_int : Φ_φ (ei y) = ∫ w : ℂ, f_φ w * (1 / ((π : ℂ) * (ei y - w))) := by
        dsimp only [Φ_φ, DbarDisk.cauchyTransform]
        rw [MeasureTheory.convolution_def]
        simp only [ContinuousLinearMap.mul_apply', DbarDisk.cauchyKernel]
      rw [hΦ_int, ← MeasureTheory.integral_const_mul]
      congr 1
      funext w
      dsimp only [G_coc]
      rw [map_smul, smul_eq_mul, readCocycleCLM_apply]
      by_cases hw : w ∈ ball w₀ SB.δ₀
      · rw [SB.read_cauchyCocycle_of_mem m hw a b y ha hb]
        dsimp only [ei]
        ring
      · rw [hf_zero_off w (fun h => hw (hK_sub_δ h))]
        ring
  -- Now apply `lambdaAt A.C Λ SB.t SB.ht1.le` and commute with the Bochner integral:
  rw [dolbeaultEval_eq_of_primitive A.C Λ hΛ SB.ht1.le SB.hts SB.hs3 om_φ η_φ hprim,
    hZ_int, map_neg, ← (lambdaAt A.C Λ SB.t SB.ht1.le).integral_comp_comm hG_int]
  congr 1
  congr 1
  funext w
  dsimp only [G_coc, f_φ, ψ]
  rw [map_smul, smul_eq_mul]
  by_cases hw : w ∈ ball w₀ (SB.δ₀ / 2)
  · have hsec : (dualGlobalSection A Λ hΛ).val (i : M) (scalarCoord.symm w) =
        lambdaAt A.C Λ SB.t SB.ht1.le (SB.cauchyCocycle m w) :=
      SB.dualSectionVal_eq_lambdaAt_cauchyCocycle m Λ hΛ hw
    rw [hsec]
  · have hw_not_K : w ∉ K_φ := fun h => hw (hK_sub_half h)
    have h0 : weightInChart L φ (i : M) w = 0 := hψ_zero_off w hw_not_K
    rw [h0]
    ring

/-- If `globalPair L W om.val s = 0` for every partition of unity `W` and every dual holomorphic
section `s`, then `dolbeaultEval A.C Λ om = 0` for every continuous linear functional `Λ`
vanishing on `range (differenceMap)`. -/
theorem dolbeaultEval_eq_zero_of_pair_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    {L : HolomorphicLineBundle 1 M} {m : ℕ}
    (A : AdaptedAtlasCover L) (om : Smooth01Form L m)
    (hpair : ∀ (W : WeightSystem L) (s : GlobalSection L (adjointTransition L m)),
      globalPair L W om.val s = 0)
    (Λ : boundedCocycles L m Subtype.val (A.C.U 1) →L[ℂ] ℂ)
    (hΛ : ∀ g : differenceGraph L m Subtype.val (A.C.U 1),
      Λ (differenceMap L m Subtype.val (A.C.U 1) g) = 0) :
    dolbeaultEval A.C Λ om = 0 := by
  choose i_x hix using A.hI₀_cov
  have hix_54 : ∀ x : M,
      scalarChart L (i_x x) x ∈ ball (scalarChart L (i_x x) (i_x x)) ((5 / 4 : ℝ) * A.R₀ (i_x x)) :=
    fun x => ball_subset_ball (by linarith [A.hR₀ (i_x x)]) (hix x).2
  let SB_x : ∀ x : M, SeparatedBall L A (i_x x) x :=
    fun x => (exists_separatedBall L A (i_x x) x (hix x).1 (hix_54 x)).some
  let V_tiny : M → Set M := fun x =>
    (L.chart ((i_x x) : M)).source ∩
      (scalarChart L (i_x x)) ⁻¹' ball (scalarChart L (i_x x) x) ((SB_x x).δ₀ / 2)
  have hV_open : ∀ x : M, IsOpen (V_tiny x) :=
    fun x => (scalarChart L (i_x x)).isOpen_inter_preimage isOpen_ball
  have hV_cov : ∀ x : M, ∃ a : M, x ∈ V_tiny a :=
    fun x => ⟨x, (hix x).1, mem_ball_self (half_pos (SB_x x).hδ₀)⟩
  obtain ⟨pts, x_of, ρ, hsupp, hsum, _, hsm⟩ := finite_weights L V_tiny hV_open hV_cov
  let W_tiny : WeightSystem L := {
    pts := pts
    idx := fun k => ((i_x (x_of k)) : M)
    ρ := ρ
    supp := fun k => (hsupp k).trans inter_subset_left
    sum_one := hsum
    smooth := hsm
  }
  have hsum_form : dolbeaultEval A.C Λ om =
      dolbeaultEval A.C Λ (formFinsetSum Finset.univ
        (fun k : pts => formMulWeight (ρ k) (hsm k) om)) := by
    refine dolbeaultEval_congr A.C Λ hΛ fun j z _ => ?_
    dsimp only [formFinsetSum, formMulWeight]
    rw [← Finset.sum_mul]
    have h1 : (∑ k : pts, Complex.ofReal (ρ k ((scalarChart L j).symm z))) = 1 := by
      exact_mod_cast hsum ((scalarChart L j).symm z)
    rw [h1, one_mul]
  rw [hsum_form, dolbeaultEval_finsetSum A.C Λ hΛ]
  have hterm : ∀ k : pts,
      dolbeaultEval A.C Λ (formMulWeight (ρ k) (hsm k) om) =
        - ∫ w : ℂ, weightInChart L (W_tiny.ρ k) (W_tiny.idx k) w * om.val (W_tiny.idx k) w *
          (dualGlobalSection A Λ hΛ).val (W_tiny.idx k) (scalarCoord.symm w) :=
    fun k => dolbeaultEval_mulWeight_eq_neg_integral A Λ hΛ om
      (i_x (x_of k)) (x_of k) (SB_x (x_of k)) (ρ k) (hsupp k) (hsm k)
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  change - globalPair L W_tiny om.val (dualGlobalSection A Λ hΛ) = 0
  rw [hpair W_tiny (dualGlobalSection A Λ hΛ), neg_zero]

set_option maxHeartbeats 400000 in
/-- **Global Dolbeault Exactness on a Compact Complex Curve**: any `om : Smooth01Form L m` whose
global Serre-duality pairing vanishes against all `GlobalSection L (adjointTransition L m)`
admits a globally smooth primitive `w_corr` in `frame`. -/
theorem exists_smooth_primitive_of_pair_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (om : Smooth01Form L m)
    (hpair : ∀ (W : WeightSystem L) (s : GlobalSection L (adjointTransition L m)),
      globalPair L W om.val s = 0) :
    ∃ w_corr : M → Coordinates 1 → ℂ,
      (∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        w_corr j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * w_corr i (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source → ContDiffAt ℝ ∞ (w_corr i) (L.chart i x)) ∧
      (∀ i x, x ∈ (L.chart i).source →
        DbarDisk.dbar (fun w : ℂ => w_corr i (fun _ => w)) (scalarChart L i x) =
          om.val i (scalarChart L i x)) := by
  obtain ⟨A⟩ := exists_adaptedAtlasCover L
  let η₀ := (exists_diskPrimitive3 L A.C om).choose
  have hprim₀ : IsDiskPrimitive L A.C 3 om η₀ := (exists_diskPrimitive3 L A.C om).choose_spec.2
  let Z_om := cocycleOfPrimitive L m A.C (t := 1) (s_scale := 3) (by norm_num) (by norm_num)
    om η₀ hprim₀
  have hmem : Z_om ∈ (differenceMap L m Subtype.val (A.C.U 1)).toLinearMap.range := by
    by_contra hnot
    obtain ⟨Λ, hΛ, hΛZ⟩ := @exists_clm_vanishing_on_range_of_finiteCodim
      (↥(differenceGraph L m Subtype.val (A.C.U 1)))
      (↥(boundedCocycles L m Subtype.val (A.C.U 1)))
      (inferInstanceAs (NormedAddCommGroup ↥(differenceGraph L m Subtype.val (A.C.U 1))))
      (inferInstanceAs (NormedSpace ℂ ↥(differenceGraph L m Subtype.val (A.C.U 1))))
      (A.C.complete_graph m 1)
      (inferInstanceAs (NormedAddCommGroup ↥(boundedCocycles L m Subtype.val (A.C.U 1))))
      (inferInstanceAs (NormedSpace ℂ ↥(boundedCocycles L m Subtype.val (A.C.U 1))))
      (A.C.complete_cocycles m 1)
      (differenceMap L m Subtype.val (A.C.U 1))
      (A.C.finite_cohomology_U1 m)
      Z_om hnot
    exact hΛZ (dolbeaultEval_eq_zero_of_pair_zero A om hpair Λ hΛ)
  exact smooth_primitive_of_cocycle_mem_range L m A.C om η₀ hprim₀ hmem

end
end FujitaStep4

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ _ _ _ L m D frame u hframe hsmooth hpunc hann
  obtain ⟨u_reg, om, hreg_fr, hreg_sm, hreg_db, hpair⟩ :=
    FujitaStep1.desingularize_and_pair_zero L m D u hframe hsmooth hpunc hann
  obtain ⟨w_corr, hw_fr, hw_sm, hw_db⟩ :=
    FujitaStep4.exists_smooth_primitive_of_pair_zero L m om hpair
  let v : M → OMA.S_wp_fujita_conjecture.Coordinates 1 → ℂ :=
    fun i z => u_reg i z + w_corr i z
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j x hi hj
    dsimp only [v]
    rw [hreg_fr i j x hi hj, hw_fr i j x hi hj, mul_add]
  · intro i x hi
    exact (hreg_sm i x hi).add (hw_sm i x hi)
  · intro i x hi hDx
    dsimp only
    let F : ℂ → ℂ := fun w => u i (fun _ => w) - v i (fun _ => w)
    let z₀ : ℂ := (L.chart i x) 0
    have hz₀_sc : FujitaMeromorphicFrame.scalarChart L i x = z₀ := rfl
    let F₁ : ℂ → ℂ := fun w => u i (fun _ => w) - u_reg i (fun _ => w)
    let F₂ : ℂ → ℂ := fun w => w_corr i (fun _ => w)
    have hF_eq : F = fun w => F₁ w - F₂ w := by
      funext w
      dsimp only [F, F₁, F₂, v]
      ring
    have hsc_z : L.chart i x = FujitaMeromorphicFrame.scalarCoord.symm z₀ :=
      (FujitaMeromorphicFrame.scalarCoord.symm_apply_apply (L.chart i x)).symm
    have hF₁_diff : DifferentiableAt ℝ F₁ z₀ := by
      have hu_d : DifferentiableAt ℝ (fun w : ℂ => u i (fun _ => w)) z₀ := by
        have h1 := (hsmooth i x hi hDx).differentiableAt (by simp)
        rw [hsc_z] at h1
        exact h1.comp z₀ (FujitaMeromorphicFrame.scalarCoord.symm.differentiableAt.restrictScalars ℝ)
      have hreg_d : DifferentiableAt ℝ (fun w : ℂ => u_reg i (fun _ => w)) z₀ := by
        have h1 := (hreg_sm i x hi).differentiableAt (by simp)
        rw [hsc_z] at h1
        exact h1.comp z₀ (FujitaMeromorphicFrame.scalarCoord.symm.differentiableAt.restrictScalars ℝ)
      exact hu_d.sub hreg_d
    have hF₂_diff : DifferentiableAt ℝ F₂ z₀ := by
      have h1 := (hw_sm i x hi).differentiableAt (by simp)
      rw [hsc_z] at h1
      exact h1.comp z₀ (FujitaMeromorphicFrame.scalarCoord.symm.differentiableAt.restrictScalars ℝ)
    have hdbar_F : DbarDisk.dbar F z₀ = 0 := by
      rw [hF_eq, DbarDisk.dbar_fun_sub hF₁_diff hF₂_diff]
      have h1 := hreg_db i x hi hDx
      have h2 := hw_db i x hi
      rw [hz₀_sc] at h1 h2
      rw [h1, h2, sub_self]
    unfold DbarDisk.dbar at hdbar_F
    have h0 : fderiv ℝ F z₀ 1 + Complex.I * fderiv ℝ F z₀ Complex.I = 0 :=
      (mul_eq_zero.mp hdbar_F).resolve_left (by norm_num)
    change fderiv ℝ F z₀ Complex.I = Complex.I * fderiv ℝ F z₀ 1
    linear_combination -Complex.I * h0 + (fderiv ℝ F z₀ Complex.I) * Complex.I_sq
