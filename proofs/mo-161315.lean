import OMAStatements.S_mo_161315
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Disproof of mo-161315:
Is it true that a nondegenerate minimizing periodic orbit of a mechanical Hamiltonian
system `H(p, q) = ‖p‖² / 2 + V(q)` on `T^* 𝕋^n` is hyperbolic?

Answer: **No** (for `n = 3`).

Construction (rotating-saddle parametric stabilization):
On `𝕋^3 = ℝ^3 / (2πℤ)^3`, take the smooth `(2πℤ)^3`-periodic potential
  `V(q₀, q₁, q₂) = -(7/10) u₁(q)² + (2/5) u₂(q)²`,
where `(u₁(q), u₂(q)) = R(-q₀) (sin q₁, sin q₂)` is the rotating-frame projection of
`(sin q₁, sin q₂)`. Along the periodic orbit `γ(t) = (t, 0, 0)` of period `T = 2π` and
winding vector `k = (1, 0, 0)`:
1. `∇V(γ(t)) = 0`, so `γ'' = 0 = -∇V(γ)` is a non-constant `2π`-periodic orbit.
2. In the co-moving rotating frame `η(t) = R(-t) ξ_⊥(t)`, the transverse Hessian of `V` is
   constant `diag(-7/5, 4/5)`, and the transverse second variation is
     `Q(ξ_⊥) = ∫_0^{2π} ((η₁')² + (η₂')² + 2(η₁ η₂' - η₁' η₂) + (12/5) η₁² + (1/5) η₂²) dt`.
   By 1D Wirtinger's inequality on mean-zero `2π`-periodic functions and completing squares,
   `Q(ξ_⊥) ≥ (1/250) ∫_0^{2π} (η₁² + η₂²) dt = (1/250) ∫_0^{2π} (ξ₁² + ξ₂²) dt`,
   which yields BOTH:
   - strict positivity (nondegeneracy) of the second variation on all nonzero `C¹` `2π`-periodic
     variations orthogonal to `γ'`, AND
   - strong `C⁰`-local action minimization (`action V (2π) γ ≤ action V (2π) q` for all `C¹`
     loops `q` in the same homotopy class with `‖q - γ‖_∞ < 1/20000`).
3. Meanwhile, the linearized transverse system `η'' + 2 J η' + diag(-12/5, -1/5) η = 0`
   has characteristic roots `λ = ± i √(3/5), ± i √(4/5)`, giving explicit unit-modulus
   transverse Floquet modes with `θ = 2π √(3/5)`:
     `η⁽¹⁾(t) = (2ω cos(ωt), -3 sin(ωt))`, `η⁽²⁾(t) = (2ω sin(ωt), 3 cos(ωt))`, `ω = √(3/5)`.
   Hence `γ` is totally elliptic and NOT hyperbolic.
-/

namespace OMA.P_mo_161315

open scoped ContDiff RealInnerProductSpace
open MeasureTheory

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mkE3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

noncomputable def e0 : E3 := mkE3 1 0 0
noncomputable def e1 : E3 := mkE3 0 1 0
noncomputable def e2 : E3 := mkE3 0 0 1

private lemma mkE3_apply_0 (x y z : ℝ) : mkE3 x y z 0 = x := rfl
private lemma mkE3_apply_1 (x y z : ℝ) : mkE3 x y z 1 = y := rfl
private lemma mkE3_apply_2 (x y z : ℝ) : mkE3 x y z 2 = z := rfl

private lemma mkE3_ext {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma mkE3_eq_lincomb (x y z : ℝ) :
    mkE3 x y z = x • e0 + y • e1 + z • e2 := by
  ext i
  fin_cases i <;> simp [mkE3, e0, e1, e2]

private lemma inner_E3 (u v : E3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_E3 (u : E3) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  ring

private lemma coord_le_norm (u : E3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma contDiff_coord {m : WithTop ℕ∞} (i : Fin 3) :
    ContDiff ℝ m (fun q : E3 => q i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord (i : Fin 3) (q : E3) :
    HasFDerivAt (fun x : E3 => x i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) q :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt

private lemma contDiff_mkE3 {m : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ m f₀) (h₁ : ContDiff ℝ m f₁) (h₂ : ContDiff ℝ m f₂) :
    ContDiff ℝ m (fun t => mkE3 (f₀ t) (f₁ t) (f₂ t)) := by
  have heq : (fun t => mkE3 (f₀ t) (f₁ t) (f₂ t)) =
      fun t => f₀ t • e0 + f₁ t • e1 + f₂ t • e2 := by
    funext t; exact mkE3_eq_lincomb _ _ _
  rw [heq]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma hasDerivAt_mkE3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s => mkE3 (f₀ s) (f₁ s) (f₂ s)) (mkE3 d₀ d₁ d₂) t := by
  have heq : (fun s => mkE3 (f₀ s) (f₁ s) (f₂ s)) =
      fun s => f₀ s • e0 + f₁ s • e1 + f₂ s • e2 := by
    funext s; exact mkE3_eq_lincomb _ _ _
  rw [heq, mkE3_eq_lincomb]
  exact ((h₀.smul_const e0).add (h₁.smul_const e1)).add (h₂.smul_const e2)

private lemma hasDerivAt_coord_comp {ξ : ℝ → E3} {t : ℝ} (hξ : DifferentiableAt ℝ ξ t) (i : Fin 3) :
    HasDerivAt (fun s => ξ s i) (deriv ξ t i) t :=
  (hasFDerivAt_coord i (ξ t)).comp_hasDerivAt t hξ.hasDerivAt

-- ============================================================================
-- Section 1: Rotating-saddle potential V on 𝕋^3, its gradient, and its Hessian
-- ============================================================================

noncomputable def u1 (q : E3) : ℝ :=
  Real.cos (q 0) * Real.sin (q 1) + Real.sin (q 0) * Real.sin (q 2)

noncomputable def u2 (q : E3) : ℝ :=
  -Real.sin (q 0) * Real.sin (q 1) + Real.cos (q 0) * Real.sin (q 2)

noncomputable def V (q : E3) : ℝ :=
  (-(7 : ℝ) / 10) * (u1 q) ^ 2 + (2 / 5 : ℝ) * (u2 q) ^ 2

noncomputable def g0 (q : E3) : ℝ :=
  (-(11 : ℝ) / 5) * u1 q * u2 q

noncomputable def g1 (q : E3) : ℝ :=
  ((-(7 : ℝ) / 5) * u1 q * Real.cos (q 0) - (4 / 5 : ℝ) * u2 q * Real.sin (q 0)) * Real.cos (q 1)

noncomputable def g2 (q : E3) : ℝ :=
  ((-(7 : ℝ) / 5) * u1 q * Real.sin (q 0) + (4 / 5 : ℝ) * u2 q * Real.cos (q 0)) * Real.cos (q 2)

noncomputable def gradV (q : E3) : E3 := mkE3 (g0 q) (g1 q) (g2 q)

noncomputable def γ (t : ℝ) : E3 := mkE3 t 0 0

def k0 : Fin 3 → ℤ := ![1, 0, 0]

private lemma contDiff_u1 : ContDiff ℝ (⊤ : ℕ∞) u1 :=
  ((Real.contDiff_cos.comp (contDiff_coord 0)).mul (Real.contDiff_sin.comp (contDiff_coord 1))).add
    ((Real.contDiff_sin.comp (contDiff_coord 0)).mul (Real.contDiff_sin.comp (contDiff_coord 2)))

private lemma contDiff_u2 : ContDiff ℝ (⊤ : ℕ∞) u2 :=
  (((Real.contDiff_sin.comp (contDiff_coord 0)).neg).mul (Real.contDiff_sin.comp (contDiff_coord 1))).add
    ((Real.contDiff_cos.comp (contDiff_coord 0)).mul (Real.contDiff_sin.comp (contDiff_coord 2)))

private lemma contDiff_V : ContDiff ℝ (⊤ : ℕ∞) V :=
  (contDiff_const.mul (contDiff_u1.pow 2)).add (contDiff_const.mul (contDiff_u2.pow 2))

private lemma torusPeriodic_V : OMA.S_mo_161315.IsTorusPeriodic V := by
  intro q k
  have h0 : (q + OMA.S_mo_161315.latticeVec k) 0 = q 0 + (k 0 : ℝ) * (2 * Real.pi) := by
    simp [OMA.S_mo_161315.latticeVec]; ring
  have h1 : (q + OMA.S_mo_161315.latticeVec k) 1 = q 1 + (k 1 : ℝ) * (2 * Real.pi) := by
    simp [OMA.S_mo_161315.latticeVec]; ring
  have h2 : (q + OMA.S_mo_161315.latticeVec k) 2 = q 2 + (k 2 : ℝ) * (2 * Real.pi) := by
    simp [OMA.S_mo_161315.latticeVec]; ring
  simp only [V, u1, u2, h0, h1, h2,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma hasFDerivAt_cos_coord (i : Fin 3) (q : E3) :
    HasFDerivAt (fun x : E3 => Real.cos (x i))
      ((-Real.sin (q i)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) q := by
  have h := (Real.hasDerivAt_cos (q i)).comp_hasFDerivAt q (hasFDerivAt_coord i q)
  exact h

private lemma hasFDerivAt_sin_coord (i : Fin 3) (q : E3) :
    HasFDerivAt (fun x : E3 => Real.sin (x i))
      ((Real.cos (q i)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) q := by
  have h := (Real.hasDerivAt_sin (q i)).comp_hasFDerivAt q (hasFDerivAt_coord i q)
  exact h

private lemma hasFDerivAt_u1 (q : E3) :
    HasFDerivAt u1
      (u2 q • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
        (Real.cos (q 0) * Real.cos (q 1)) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
        (Real.sin (q 0) * Real.cos (q 2)) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) q := by
  have h := ((hasFDerivAt_cos_coord 0 q).mul (hasFDerivAt_sin_coord 1 q)).add
    ((hasFDerivAt_sin_coord 0 q).mul (hasFDerivAt_sin_coord 2 q))
  refine h.congr_fderiv ?_
  ext v
  simp [u2]
  ring

private lemma hasFDerivAt_u2 (q : E3) :
    HasFDerivAt u2
      ((-u1 q) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
        (-Real.sin (q 0) * Real.cos (q 1)) • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
        (Real.cos (q 0) * Real.cos (q 2)) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) q := by
  have h := ((hasFDerivAt_sin_coord 0 q).neg.mul (hasFDerivAt_sin_coord 1 q)).add
    ((hasFDerivAt_cos_coord 0 q).mul (hasFDerivAt_sin_coord 2 q))
  refine h.congr_fderiv ?_
  ext v
  simp [u1]
  ring

private lemma hasGradientAt_V (q : E3) : HasGradientAt V (gradV q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_u1 q).pow 2).const_mul (-(7 : ℝ) / 10)
  have h2 := ((hasFDerivAt_u2 q).pow 2).const_mul (2 / 5 : ℝ)
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_E3, gradV, mkE3_apply_0, mkE3_apply_1,
    mkE3_apply_2, g0, g1, g2]
  ring

private lemma gradient_V_eq : gradient V = gradV := by
  funext q
  exact (hasGradientAt_V q).gradient

private lemma u1_γ (t : ℝ) : u1 (γ t) = 0 := by
  simp [u1, γ, mkE3]

private lemma u2_γ (t : ℝ) : u2 (γ t) = 0 := by
  simp [u2, γ, mkE3]

private lemma gradient_V_γ (t : ℝ) : gradient V (γ t) = 0 := by
  rw [gradient_V_eq]
  ext i
  fin_cases i <;> simp [gradV, g0, g1, g2, u1_γ, u2_γ, mkE3]

private lemma deriv_γ (t : ℝ) : deriv γ t = e0 := by
  have h := hasDerivAt_mkE3 (hasDerivAt_id t) (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
  exact h.deriv

private lemma isMechanicalPeriodicOrbit_γ :
    OMA.S_mo_161315.IsMechanicalPeriodicOrbit V (2 * Real.pi) k0 γ := by
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · exact contDiff_mkE3 contDiff_id contDiff_const contDiff_const
  · intro t
    ext i
    fin_cases i <;> simp [γ, mkE3, OMA.S_mo_161315.latticeVec, k0]
  · intro t
    rw [deriv_γ]
    intro h
    have h0 : e0 0 = (0 : E3) 0 := congr_arg (fun v : E3 => v 0) h
    norm_num [e0, mkE3] at h0
  · intro t
    have hdd : deriv (deriv γ) t = 0 := by
      have heq : deriv γ = fun _ => e0 := funext deriv_γ
      rw [heq, deriv_const]
    rw [hdd, gradient_V_γ, neg_zero]

-- Explicit Hessian of V along γ(t) = (t, 0, 0)
noncomputable def hessVCLM (t : ℝ) : E3 →L[ℝ] E3 :=
  let c := Real.cos t
  let s := Real.sin t
  let p11 := (-(7 : ℝ) / 5) * c ^ 2 + (4 / 5 : ℝ) * s ^ 2
  let p12 := (-(11 : ℝ) / 5) * c * s
  let p22 := (-(7 : ℝ) / 5) * s ^ 2 + (4 / 5 : ℝ) * c ^ 2
  ((p11 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) + p12 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)).smulRight e1) +
  ((p12 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) + p22 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)).smulRight e2)

private lemma hessVCLM_apply (t : ℝ) (v : E3) :
    hessVCLM t v =
      mkE3 0
        (((-(7 : ℝ) / 5) * Real.cos t ^ 2 + (4 / 5 : ℝ) * Real.sin t ^ 2) * v 1 +
          ((-(11 : ℝ) / 5) * Real.cos t * Real.sin t) * v 2)
        (((-(11 : ℝ) / 5) * Real.cos t * Real.sin t) * v 1 +
          ((-(7 : ℝ) / 5) * Real.sin t ^ 2 + (4 / 5 : ℝ) * Real.cos t ^ 2) * v 2) := by
  apply mkE3_ext
  · simp [hessVCLM, e1, e2, mkE3_apply_0]
  · simp [hessVCLM, e1, e2, mkE3_apply_1]
  · simp [hessVCLM, e1, e2, mkE3_apply_2]

private lemma hasFDerivAt_g0_γ (t : ℝ) : HasFDerivAt g0 (0 : E3 →L[ℝ] ℝ) (γ t) := by
  have h := ((hasFDerivAt_u1 (γ t)).const_mul (-(11 : ℝ) / 5)).mul (hasFDerivAt_u2 (γ t))
  refine h.congr_fderiv ?_
  ext v
  simp [u1_γ, u2_γ]

private lemma hasFDerivAt_g1_γ (t : ℝ) :
    HasFDerivAt g1
      (((-(7 : ℝ) / 5) * Real.cos t ^ 2 + (4 / 5 : ℝ) * Real.sin t ^ 2) •
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
        ((-(11 : ℝ) / 5) * Real.cos t * Real.sin t) •
          (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) (γ t) := by
  have h1 := ((hasFDerivAt_u1 (γ t)).const_mul (-(7 : ℝ) / 5)).mul (hasFDerivAt_cos_coord 0 (γ t))
  have h2 := ((hasFDerivAt_u2 (γ t)).const_mul (4 / 5 : ℝ)).mul (hasFDerivAt_sin_coord 0 (γ t))
  have h := (h1.sub h2).mul (hasFDerivAt_cos_coord 1 (γ t))
  refine h.congr_fderiv ?_
  ext v
  simp [u1_γ, u2_γ]
  simp [γ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

private lemma hasFDerivAt_g2_γ (t : ℝ) :
    HasFDerivAt g2
      (((-(11 : ℝ) / 5) * Real.cos t * Real.sin t) •
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
        ((-(7 : ℝ) / 5) * Real.sin t ^ 2 + (4 / 5 : ℝ) * Real.cos t ^ 2) •
          (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) (γ t) := by
  have h1 := ((hasFDerivAt_u1 (γ t)).const_mul (-(7 : ℝ) / 5)).mul (hasFDerivAt_sin_coord 0 (γ t))
  have h2 := ((hasFDerivAt_u2 (γ t)).const_mul (4 / 5 : ℝ)).mul (hasFDerivAt_cos_coord 0 (γ t))
  have h := (h1.add h2).mul (hasFDerivAt_cos_coord 2 (γ t))
  refine h.congr_fderiv ?_
  ext v
  simp [u1_γ, u2_γ]
  simp [γ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

private lemma fderiv_gradient_V_γ (t : ℝ) :
    fderiv ℝ (gradient V) (γ t) = hessVCLM t := by
  rw [gradient_V_eq]
  have heq : gradV = fun q => g0 q • e0 + g1 q • e1 + g2 q • e2 := by
    funext q; exact mkE3_eq_lincomb _ _ _
  rw [heq]
  have h0 := (hasFDerivAt_g0_γ t).smul_const e0
  have h1 := (hasFDerivAt_g1_γ t).smul_const e1
  have h2 := (hasFDerivAt_g2_γ t).smul_const e2
  have h := (h0.add h1).add h2
  refine (h.congr_fderiv ?_).fderiv
  ext v
  simp [hessVCLM]

private lemma inner_hessV_γ (t : ℝ) (v : E3) :
    inner ℝ (fderiv ℝ (gradient V) (γ t) v) v =
      (-(7 : ℝ) / 5) * (Real.cos t * v 1 + Real.sin t * v 2) ^ 2 +
      (4 / 5 : ℝ) * (-Real.sin t * v 1 + Real.cos t * v 2) ^ 2 := by
  rw [fderiv_gradient_V_γ, hessVCLM_apply, inner_E3]
  simp only [mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
  ring

-- ============================================================================
-- Section 2: 1D Wirtinger inequality on [0, 2π] and coercivity of Q(ξ)
-- ============================================================================

private lemma fourier_0_2pi (n : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi - 0) (-n) (x : AddCircle (2 * Real.pi - 0)) =
      Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have h2pi : ((2 * Real.pi - 0 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [h2pi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma wirtinger_0_2pi {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hper : g (2 * Real.pi) = g 0)
    (hmean : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (g t) ^ 2 ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), (g' t) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let gc : ℝ → ℂ := fun t => (g t : ℂ)
  let g'c : ℝ → ℂ := fun t => (g' t : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg
  have hg'c_cont : Continuous g'c := Complex.continuous_ofReal.comp hg'
  have hL2_g : MemLp gc 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hgc_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hgc_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hL2_g' : MemLp g'c 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg'c_cont.continuousOn with ⟨M, hM⟩
    refine MemLp.of_bound hg'c_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x ⟨hx.1.le, hx.2⟩
  have hpg := tsum_sq_fourierCoeffOn h2pi hL2_g
  have hpg' := tsum_sq_fourierCoeffOn h2pi hL2_g'
  have hc0 : fourierCoeffOn h2pi gc 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp_rw [fourier_0_2pi, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
    have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), gc t =
        ((∫ t in (0 : ℝ)..(2 * Real.pi), g t : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hint, hmean, Complex.ofReal_zero, smul_zero]
  have hcn : ∀ n : ℤ, fourierCoeffOn h2pi g'c n = Complex.I * (n : ℂ) * fourierCoeffOn h2pi gc n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp_rw [fourier_0_2pi, smul_eq_mul]
    have hderiv_prod : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * gc x)
          (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * g'c t -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * gc t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)))
          (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * (-Complex.I * (n : ℂ))) t := by
        have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (n : ℂ) * (x : ℂ))
            (-Complex.I * (n : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (n : ℂ))
        exact hlin.cexp
      have h2 : HasDerivAt gc (g'c t) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)
      have hp := h1.mul h2
      have hv : Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * (-Complex.I * (n : ℂ)) * gc t +
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * g'c t =
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * g'c t -
            Complex.I * (n : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * gc t) := by ring
      rwa [hv] at hp
    have hc1 : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * g'c t) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg'c_cont
    have hc2 : Continuous (fun t : ℝ => Complex.I * (n : ℂ) *
        (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * gc t)) :=
      continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hgc_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_prod t)
      ((hc1.sub hc2).intervalIntegrable 0 (2 * Real.pi))
    have hbd_zero : Complex.exp (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * gc (2 * Real.pi) -
        Complex.exp (-Complex.I * (n : ℂ) * ((0 : ℝ) : ℂ)) * gc 0 = 0 := by
      have hexp_eq : Complex.exp (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have harg : -Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, one_mul,
        show gc (2 * Real.pi) = gc 0 from congr_arg Complex.ofReal hper, sub_self]
    rw [hbd_zero, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * g'c t =
        Complex.I * (n : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * gc t := by
      linear_combination hftc
    rw [hint_eq, Complex.real_smul, Complex.real_smul]
    ring
  have hterm_le : ∀ n : ℤ, ‖fourierCoeffOn h2pi gc n‖ ^ 2 ≤ ‖fourierCoeffOn h2pi g'c n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [hcn n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
      have h1 : (1 : ℝ) ≤ (|(n : ℝ)|) ^ 2 := by
        have hge : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have hge' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hge
        nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn h2pi gc n‖]
  have hsum_le : ∑' n : ℤ, ‖fourierCoeffOn h2pi gc n‖ ^ 2 ≤ ∑' n : ℤ, ‖fourierCoeffOn h2pi g'c n‖ ^ 2 :=
    Summable.tsum_le_tsum hterm_le
      (hasSum_sq_fourierCoeffOn h2pi hL2_g).summable
      (hasSum_sq_fourierCoeffOn h2pi hL2_g').summable
  rw [hpg, hpg', smul_eq_mul, smul_eq_mul] at hsum_le
  have hnorm_g : ∀ t : ℝ, ‖gc t‖ ^ 2 = (g t) ^ 2 := fun t => by
    dsimp [gc]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g' : ∀ t : ℝ, ‖g'c t‖ ^ 2 = (g' t) ^ 2 := fun t => by
    dsimp [g'c]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_g, hnorm_g'] at hsum_le
  have hpos : 0 < (2 * Real.pi - 0)⁻¹ := inv_pos.mpr (by linarith [Real.pi_pos])
  exact le_of_mul_le_mul_left hsum_le hpos

/-- Core coercivity lemma in the rotating frame: for any `C¹` `2π`-periodic `η₁, η₂`,
`∫_0^{2π} ((η₁')² + (η₂')² + 2(η₁ η₂' - η₁' η₂) + (12/5) η₁² + (1/5) η₂²) dt ≥ (1/250) ∫_0^{2π} (η₁² + η₂²) dt`. -/
private lemma rotating_quad_coercive {η₁ η₂ η₁' η₂' : ℝ → ℝ}
    (h1c : Continuous η₁) (h2c : Continuous η₂)
    (h1'c : Continuous η₁') (h2'c : Continuous η₂')
    (h1d : ∀ t, HasDerivAt η₁ (η₁' t) t) (h2d : ∀ t, HasDerivAt η₂ (η₂' t) t)
    (h1per : η₁ (2 * Real.pi) = η₁ 0) (h2per : η₂ (2 * Real.pi) = η₂ 0) :
    (1 / 250 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi), (η₁ t ^ 2 + η₂ t ^ 2) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t) +
          (12 / 5 : ℝ) * η₁ t ^ 2 + (1 / 5 : ℝ) * η₂ t ^ 2) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let m1 : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), η₁ t
  let m2 : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), η₂ t
  let f1 : ℝ → ℝ := fun t => η₁ t - m1
  let f2 : ℝ → ℝ := fun t => η₂ t - m2
  have hf1c : Continuous f1 := h1c.sub continuous_const
  have hf2c : Continuous f2 := h2c.sub continuous_const
  have hf1d : ∀ t, HasDerivAt f1 (η₁' t) t := fun t => (h1d t).sub_const m1
  have hf2d : ∀ t, HasDerivAt f2 (η₂' t) t := fun t => (h2d t).sub_const m2
  have hf1per : f1 (2 * Real.pi) = f1 0 := by simp [f1, h1per]
  have hf2per : f2 (2 * Real.pi) = f2 0 := by simp [f2, h2per]
  have hf1mean : ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t = 0 := by
    rw [intervalIntegral.integral_sub (h1c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [sub_zero, m1]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    field_simp [hne]
    ring
  have hf2mean : ∫ t in (0 : ℝ)..(2 * Real.pi), f2 t = 0 := by
    rw [intervalIntegral.integral_sub (h2c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [sub_zero, m2]
    have hne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    field_simp [hne]
    ring
  -- Wirtinger inequalities on f1 and f2
  have hw1 : ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), η₁' t ^ 2 :=
    wirtinger_0_2pi hf1c h1'c hf1d hf1per hf1mean
  have hw2 : ∫ t in (0 : ℝ)..(2 * Real.pi), f2 t ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), η₂' t ^ 2 :=
    wirtinger_0_2pi hf2c h2'c hf2d hf2per hf2mean
  -- Periodicity gives ∫ η₁' = 0, ∫ η₂' = 0, and ∫ (f1 * η₂' + η₁' * f2) = 0
  have hint_d1 : ∫ t in (0 : ℝ)..(2 * Real.pi), η₁' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1d t) (h1'c.intervalIntegrable _ _),
      h1per, sub_self]
  have hint_d2 : ∫ t in (0 : ℝ)..(2 * Real.pi), η₂' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2d t) (h2'c.intervalIntegrable _ _),
      h2per, sub_self]
  have hint_ibp : ∫ t in (0 : ℝ)..(2 * Real.pi), (f1 t * η₂' t + η₁' t * f2 t) = 0 := by
    have hd : ∀ t, HasDerivAt (fun s => f1 s * f2 s) (f1 t * η₂' t + η₁' t * f2 t) t := fun t => by
      have hp := (hf1d t).mul (hf2d t)
      refine hp.congr_deriv ?_; ring
    have hc : Continuous (fun t => f1 t * η₂' t + η₁' t * f2 t) :=
      (hf1c.mul h2'c).add (h1'c.mul hf2c)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
      hf1per, hf2per, sub_self]
  -- Named integrals for clean linear arithmetic
  set I1 := ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t ^ 2
  set I2 := ∫ t in (0 : ℝ)..(2 * Real.pi), f2 t ^ 2
  set J1 := ∫ t in (0 : ℝ)..(2 * Real.pi), η₁' t ^ 2
  set J2 := ∫ t in (0 : ℝ)..(2 * Real.pi), η₂' t ^ 2
  set K12 := ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t * η₂' t
  set K21 := ∫ t in (0 : ℝ)..(2 * Real.pi), η₁' t * f2 t
  have hKsum : K12 + K21 = 0 := by
    have hc1 : Continuous (fun t => f1 t * η₂' t) := hf1c.mul h2'c
    have hc2 : Continuous (fun t => η₁' t * f2 t) := h1'c.mul hf2c
    rw [show K12 + K21 = ∫ t in (0 : ℝ)..(2 * Real.pi), (f1 t * η₂' t + η₁' t * f2 t) from
      (intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)).symm]
    exact hint_ibp
  -- Pointwise Young bounds integrated over [0, 2π]:
  -- (1) -(78/25) f1 η₂' ≤ (15/16) η₂'² + (8112/3125) f1²
  have hY1 : -(78 / 25 : ℝ) * K12 ≤ (15 / 16 : ℝ) * J2 + (8112 / 3125 : ℝ) * I1 := by
    have hpt : ∀ t, (0 : ℝ) ≤ (15 / 16 : ℝ) * η₂' t ^ 2 + (8112 / 3125 : ℝ) * f1 t ^ 2 +
        (78 / 25 : ℝ) * (f1 t * η₂' t) := fun t => by
      have hsq : 0 ≤ ((15 : ℝ) * η₂' t + (624 / 25 : ℝ) * f1 t) ^ 2 := sq_nonneg _
      nlinarith
    have hint : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((15 / 16 : ℝ) * η₂' t ^ 2 + (8112 / 3125 : ℝ) * f1 t ^ 2 +
          (78 / 25 : ℝ) * (f1 t * η₂' t)) :=
      intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => hpt t)
    have hcA : Continuous (fun t => (15 / 16 : ℝ) * η₂' t ^ 2) := (h2'c.pow 2).const_mul (15 / 16 : ℝ)
    have hcB : Continuous (fun t => (8112 / 3125 : ℝ) * f1 t ^ 2) := (hf1c.pow 2).const_mul (8112 / 3125 : ℝ)
    have hcAB : Continuous (fun t => (15 / 16 : ℝ) * η₂' t ^ 2 + (8112 / 3125 : ℝ) * f1 t ^ 2) := hcA.add hcB
    have hcC : Continuous (fun t => (78 / 25 : ℝ) * (f1 t * η₂' t)) := (hf1c.mul h2'c).const_mul (78 / 25 : ℝ)
    rw [intervalIntegral.integral_add (hcAB.intervalIntegrable _ _) (hcC.intervalIntegrable _ _),
      intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    linarith
  -- (2) (22/25) η₁' f2 ≤ (3/4) η₁'² + (484/1875) f2²
  have hY2 : (22 / 25 : ℝ) * K21 ≤ (3 / 4 : ℝ) * J1 + (484 / 1875 : ℝ) * I2 := by
    have hpt : ∀ t, (0 : ℝ) ≤ (3 / 4 : ℝ) * η₁' t ^ 2 + (484 / 1875 : ℝ) * f2 t ^ 2 -
        (22 / 25 : ℝ) * (η₁' t * f2 t) := fun t => by
      have hsq : 0 ≤ ((3 : ℝ) * η₁' t - (44 / 25 : ℝ) * f2 t) ^ 2 := sq_nonneg _
      nlinarith
    have hint : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((3 / 4 : ℝ) * η₁' t ^ 2 + (484 / 1875 : ℝ) * f2 t ^ 2 -
          (22 / 25 : ℝ) * (η₁' t * f2 t)) :=
      intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => hpt t)
    have hcA : Continuous (fun t => (3 / 4 : ℝ) * η₁' t ^ 2) := (h1'c.pow 2).const_mul (3 / 4 : ℝ)
    have hcB : Continuous (fun t => (484 / 1875 : ℝ) * f2 t ^ 2) := (hf2c.pow 2).const_mul (484 / 1875 : ℝ)
    have hcAB : Continuous (fun t => (3 / 4 : ℝ) * η₁' t ^ 2 + (484 / 1875 : ℝ) * f2 t ^ 2) := hcA.add hcB
    have hcC : Continuous (fun t => (22 / 25 : ℝ) * (η₁' t * f2 t)) := (h1'c.mul hf2c).const_mul (22 / 25 : ℝ)
    rw [intervalIntegral.integral_sub (hcAB.intervalIntegrable _ _) (hcC.intervalIntegrable _ _),
      intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    linarith
  -- Relate ∫ η₁² = 2π m1² + I1, ∫ η₂² = 2π m2² + I2, and ∫ (η₁ η₂' - η₁' η₂) = K12 - K21
  have hη1sq : ∫ t in (0 : ℝ)..(2 * Real.pi), η₁ t ^ 2 = (2 * Real.pi) * m1 ^ 2 + I1 := by
    have heq : (fun t => η₁ t ^ 2) = fun t => m1 ^ 2 + 2 * m1 * f1 t + f1 t ^ 2 := by
      funext t; simp only [f1]; ring
    rw [heq]
    have hc1 : Continuous (fun _ : ℝ => m1 ^ 2) := continuous_const
    have hc2 : Continuous (fun t => 2 * m1 * f1 t) := hf1c.const_mul (2 * m1)
    have hc12 : Continuous (fun t => m1 ^ 2 + 2 * m1 * f1 t) := hc1.add hc2
    have hc3 : Continuous (fun t => f1 t ^ 2) := hf1c.pow 2
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hf1mean]
    simp [I1]
  have hη2sq : ∫ t in (0 : ℝ)..(2 * Real.pi), η₂ t ^ 2 = (2 * Real.pi) * m2 ^ 2 + I2 := by
    have heq : (fun t => η₂ t ^ 2) = fun t => m2 ^ 2 + 2 * m2 * f2 t + f2 t ^ 2 := by
      funext t; simp only [f2]; ring
    rw [heq]
    have hc1 : Continuous (fun _ : ℝ => m2 ^ 2) := continuous_const
    have hc2 : Continuous (fun t => 2 * m2 * f2 t) := hf2c.const_mul (2 * m2)
    have hc12 : Continuous (fun t => m2 ^ 2 + 2 * m2 * f2 t) := hc1.add hc2
    have hc3 : Continuous (fun t => f2 t ^ 2) := hf2c.pow 2
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hf2mean]
    simp [I2]
  have hcross : ∫ t in (0 : ℝ)..(2 * Real.pi), (η₁ t * η₂' t - η₁' t * η₂ t) = K12 - K21 := by
    have heq : (fun t => η₁ t * η₂' t - η₁' t * η₂ t) =
        fun t => (f1 t * η₂' t - η₁' t * f2 t) + (m1 * η₂' t - m2 * η₁' t) := by
      funext t; simp only [f1, f2]; ring
    rw [heq]
    have hc1 : Continuous (fun t => f1 t * η₂' t) := hf1c.mul h2'c
    have hc2 : Continuous (fun t => η₁' t * f2 t) := h1'c.mul hf2c
    have hc3 : Continuous (fun t => m1 * η₂' t) := h2'c.const_mul m1
    have hc4 : Continuous (fun t => m2 * η₁' t) := h1'c.const_mul m2
    have hcA : Continuous (fun t => f1 t * η₂' t - η₁' t * f2 t) := hc1.sub hc2
    have hcB : Continuous (fun t => m1 * η₂' t - m2 * η₁' t) := hc3.sub hc4
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_d1, hint_d2]
    simp [K12, K21]
  -- Expand LHS and RHS integrals
  have hLHS : ∫ t in (0 : ℝ)..(2 * Real.pi), (η₁ t ^ 2 + η₂ t ^ 2) =
      (2 * Real.pi) * m1 ^ 2 + I1 + ((2 * Real.pi) * m2 ^ 2 + I2) := by
    have ha : Continuous (fun t => η₁ t ^ 2) := h1c.pow 2
    have hb : Continuous (fun t => η₂ t ^ 2) := h2c.pow 2
    rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      hη1sq, hη2sq]
  have hRHS : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t) +
          (12 / 5 : ℝ) * η₁ t ^ 2 + (1 / 5 : ℝ) * η₂ t ^ 2) =
      J1 + J2 + 2 * (K12 - K21) +
        (12 / 5 : ℝ) * ((2 * Real.pi) * m1 ^ 2 + I1) +
        (1 / 5 : ℝ) * ((2 * Real.pi) * m2 ^ 2 + I2) := by
    have hc1 : Continuous (fun t => η₁' t ^ 2) := h1'c.pow 2
    have hc2 : Continuous (fun t => η₂' t ^ 2) := h2'c.pow 2
    have hc3 : Continuous (fun t => 2 * (η₁ t * η₂' t - η₁' t * η₂ t)) :=
      ((h1c.mul h2'c).sub (h1'c.mul h2c)).const_mul 2
    have hc4 : Continuous (fun t => (12 / 5 : ℝ) * η₁ t ^ 2) := (h1c.pow 2).const_mul (12 / 5 : ℝ)
    have hc5 : Continuous (fun t => (1 / 5 : ℝ) * η₂ t ^ 2) := (h2c.pow 2).const_mul (1 / 5 : ℝ)
    have c1 := hc1.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have c2 := hc2.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have c3 := hc3.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have c4 := hc4.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have c5 := hc5.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have c12 : IntervalIntegrable (fun t => η₁' t ^ 2 + η₂' t ^ 2) volume 0 (2 * Real.pi) := c1.add c2
    have c123 : IntervalIntegrable (fun t => η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t)) volume 0 (2 * Real.pi) := c12.add c3
    have c1234 : IntervalIntegrable (fun t => η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t) + (12 / 5 : ℝ) * η₁ t ^ 2) volume 0 (2 * Real.pi) := c123.add c4
    rw [intervalIntegral.integral_add c1234 c5,
      intervalIntegral.integral_add c123 c4,
      intervalIntegral.integral_add c12 c3,
      intervalIntegral.integral_add c1 c2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcross, hη1sq, hη2sq]
  rw [hLHS, hRHS]
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => sq_nonneg _)
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => sq_nonneg _)
  have hm1_nn : 0 ≤ (2 * Real.pi) * m1 ^ 2 := by positivity
  have hm2_nn : 0 ≤ (2 * Real.pi) * m2 ^ 2 := by positivity
  -- Note 2*(K12 - K21) = (78/25)*K12 - (22/25)*K21 since K12 + K21 = 0!
  nlinarith

/-- Coercivity in Euclidean coordinates for any `C¹` `2π`-periodic `ξ : ℝ → E3`. -/
private lemma transverse_coercive {ξ : ℝ → E3}
    (hξ : ContDiff ℝ 1 ξ) (hper : ∀ t, ξ (t + 2 * Real.pi) = ξ t) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (deriv ξ t 0) ^ 2) +
      (1 / 250 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi), ((ξ t 1) ^ 2 + (ξ t 2) ^ 2) ≤
      OMA.S_mo_161315.secondVariation V (2 * Real.pi) γ ξ := by
  have hdiff : Differentiable ℝ ξ := hξ.differentiable one_ne_zero
  have hξc : Continuous ξ := hξ.continuous
  have hdξc : Continuous (deriv ξ) := hξ.continuous_deriv le_rfl
  let x1 : ℝ → ℝ := fun t => ξ t 1
  let x2 : ℝ → ℝ := fun t => ξ t 2
  let x1' : ℝ → ℝ := fun t => deriv ξ t 1
  let x2' : ℝ → ℝ := fun t => deriv ξ t 2
  have hx1c : Continuous x1 := (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous.comp hξc
  have hx2c : Continuous x2 := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous.comp hξc
  have hx1'c : Continuous x1' := (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous.comp hdξc
  have hx2'c : Continuous x2' := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous.comp hdξc
  have hx1d : ∀ t, HasDerivAt x1 (x1' t) t := fun t => hasDerivAt_coord_comp (hdiff t) 1
  have hx2d : ∀ t, HasDerivAt x2 (x2' t) t := fun t => hasDerivAt_coord_comp (hdiff t) 2
  let η₁ : ℝ → ℝ := fun t => Real.cos t * x1 t + Real.sin t * x2 t
  let η₂ : ℝ → ℝ := fun t => -Real.sin t * x1 t + Real.cos t * x2 t
  let η₁' : ℝ → ℝ := fun t =>
    -Real.sin t * x1 t + Real.cos t * x1' t + Real.cos t * x2 t + Real.sin t * x2' t
  let η₂' : ℝ → ℝ := fun t =>
    -Real.cos t * x1 t - Real.sin t * x1' t - Real.sin t * x2 t + Real.cos t * x2' t
  have hη1c : Continuous η₁ := (Real.continuous_cos.mul hx1c).add (Real.continuous_sin.mul hx2c)
  have hη2c : Continuous η₂ := ((Real.continuous_sin.neg).mul hx1c).add (Real.continuous_cos.mul hx2c)
  have hη1'c : Continuous η₁' :=
    ((((Real.continuous_sin.neg).mul hx1c).add (Real.continuous_cos.mul hx1'c)).add
      (Real.continuous_cos.mul hx2c)).add (Real.continuous_sin.mul hx2'c)
  have hη2'c : Continuous η₂' :=
    ((((Real.continuous_cos.neg).mul hx1c).sub (Real.continuous_sin.mul hx1'c)).sub
      (Real.continuous_sin.mul hx2c)).add (Real.continuous_cos.mul hx2'c)
  have hη1d : ∀ t, HasDerivAt η₁ (η₁' t) t := fun t => by
    have h := ((Real.hasDerivAt_cos t).mul (hx1d t)).add ((Real.hasDerivAt_sin t).mul (hx2d t))
    refine h.congr_deriv ?_; dsimp [η₁']; ring
  have hη2d : ∀ t, HasDerivAt η₂ (η₂' t) t := fun t => by
    have h := (((Real.hasDerivAt_sin t).neg).mul (hx1d t)).add ((Real.hasDerivAt_cos t).mul (hx2d t))
    refine h.congr_deriv ?_; dsimp [η₂']; ring
  have hη1per : η₁ (2 * Real.pi) = η₁ 0 := by
    have hp := hper 0
    simp only [zero_add] at hp
    simp [η₁, x1, x2, hp, Real.cos_two_pi, Real.sin_two_pi]
  have hη2per : η₂ (2 * Real.pi) = η₂ 0 := by
    have hp := hper 0
    simp only [zero_add] at hp
    simp [η₂, x1, x2, hp, Real.cos_two_pi, Real.sin_two_pi]
  have hcoerc := rotating_quad_coercive hη1c hη2c hη1'c hη2'c hη1d hη2d hη1per hη2per
  -- Algebraic identity: η₁² + η₂² = x1² + x2²
  have hnorm_eq : ∀ t, η₁ t ^ 2 + η₂ t ^ 2 = (ξ t 1) ^ 2 + (ξ t 2) ^ 2 := fun t => by
    dsimp [η₁, η₂, x1, x2]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  -- Algebraic identity for integrand of secondVariation
  have hSV_eq : ∀ t,
      ‖deriv ξ t‖ ^ 2 - inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t) =
        (deriv ξ t 0) ^ 2 +
        (η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t) +
          (12 / 5 : ℝ) * η₁ t ^ 2 + (1 / 5 : ℝ) * η₂ t ^ 2) := fun t => by
    rw [norm_sq_E3, inner_hessV_γ]
    dsimp [η₁, η₂, η₁', η₂', x1, x2, x1', x2']
    have hsc := Real.sin_sq_add_cos_sq t
    -- First show (η₁' - η₂)² + (η₂' + η₁)² = x1'² + x2'²
    have h1 : η₁' t - η₂ t = Real.cos t * deriv ξ t 1 + Real.sin t * deriv ξ t 2 := by
      dsimp [η₁', η₂, x1, x2, x1', x2']; ring
    have h2 : η₂' t + η₁ t = -Real.sin t * deriv ξ t 1 + Real.cos t * deriv ξ t 2 := by
      dsimp [η₂', η₁, x1, x2, x1', x2']; ring
    have hrot : (η₁' t - η₂ t) ^ 2 + (η₂' t + η₁ t) ^ 2 =
        (deriv ξ t 1) ^ 2 + (deriv ξ t 2) ^ 2 := by
      rw [h1, h2]
      nlinarith [hsc]
    dsimp [η₁, η₂, η₁', η₂', x1, x2, x1', x2'] at hrot ⊢
    linarith
  simp_rw [hnorm_eq] at hcoerc
  unfold OMA.S_mo_161315.secondVariation
  simp_rw [hSV_eq]
  have hc0 : Continuous (fun t => (deriv ξ t 0) ^ 2) :=
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.comp hdξc).pow 2
  have hcQ : Continuous (fun t =>
      η₁' t ^ 2 + η₂' t ^ 2 + 2 * (η₁ t * η₂' t - η₁' t * η₂ t) +
        (12 / 5 : ℝ) * η₁ t ^ 2 + (1 / 5 : ℝ) * η₂ t ^ 2) :=
    ((((hη1'c.pow 2).add (hη2'c.pow 2)).add
      (continuous_const.mul ((hη1c.mul hη2'c).sub (hη1'c.mul hη2c)))).add
      (continuous_const.mul (hη1c.pow 2))).add (continuous_const.mul (hη2c.pow 2))
  rw [intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hcQ.intervalIntegrable _ _)]
  linarith

-- ============================================================================
-- Section 3: Nondegeneracy of the second variation at γ
-- ============================================================================

private lemma integral_pos_of_nonneg_of_pos {f : ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a < b) (hf : Continuous f) (hnn : ∀ t, 0 ≤ f t)
    (ht₀ : t₀ ∈ Set.Icc a b) (hpos : 0 < f t₀) :
    0 < ∫ t in a..b, f t := by
  have h1 : ∀ t ∈ Set.Icc a b, 0 ≤ f t := fun t _ => hnn t
  have hne : (∫ t in a..b, f t) ≠ 0 := by
    intro hzero
    have heq := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun t => hnn t)) (hf.intervalIntegrable a b)).mp hzero
    -- Since f is continuous and = 0 a.e. on Ioc a b ∪ Ioc b a, f t₀ = 0
    have hzero_on : ∀ t ∈ Set.Icc a b, f t = 0 := by
      intro t ht
      by_contra hne_t
      have hpos_t : 0 < f t := lt_of_le_of_ne (hnn t) (Ne.symm hne_t)
      rcases Metric.continuousAt_iff.mp hf.continuousAt (f t / 2) (by linarith) with ⟨δ, hδ, hball⟩
      -- Pick a small non-empty open interval inside (a, b) ∩ (t - δ, t + δ)
      let l := max a (t - δ / 2)
      let r := min b (t + δ / 2)
      have hlr : l < r := by
        simp only [l, r, lt_min_iff, max_lt_iff]
        refine ⟨⟨hab, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [ht.1, ht.2, hδ]
      have hsub : Set.Ioo l r ⊆ Set.Ioc a b ∪ Set.Ioc b a := fun x hx =>
        Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, le_trans hx.2.le (min_le_left _ _)⟩
      have hpos_on : ∀ x ∈ Set.Ioo l r, 0 < f x := by
        intro x hx
        have hdist : |x - t| < δ := by
          rw [abs_lt]
          have hx1 : t - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
          have hx2 : x < t + δ / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
          constructor <;> linarith
        have hfx := hball (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq, abs_lt] at hfx
        linarith
      -- Wait: heq says f =ᵐ[volume.restrict (Ioc a b)] 0, which gives contradiction on Ioo l r
      have hmeas : volume (Set.Ioo l r) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr) |>.ne'
      have hae_sub : ∀ᵐ x ∂(volume.restrict (Set.Ioo l r)), f x = 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub heq
      have hae_pos : ∀ᵐ x ∂(volume.restrict (Set.Ioo l r)), 0 < f x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hpos_on x hx
      have hae_false : ∀ᵐ x ∂(volume.restrict (Set.Ioo l r)), False := by
        filter_upwards [hae_sub, hae_pos] with x h1 h2
        linarith
      have hvol0 : volume.restrict (Set.Ioo l r) Set.univ = 0 := by
        rw [ae_iff] at hae_false
        simpa using hae_false
      rw [Measure.restrict_apply_univ] at hvol0
      exact hmeas hvol0
    linarith [hzero_on t₀ ht₀]
  exact lt_of_le_of_ne (intervalIntegral.integral_nonneg hab.le h1) (Ne.symm hne)

private lemma isNondegenerateSecondVariation_γ :
    OMA.S_mo_161315.IsNondegenerateSecondVariation V (2 * Real.pi) γ := by
  intro ξ hξ hper horth ⟨t_raw, hne⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoerc := transverse_coercive hξ hper
  -- Shift t_raw into [0, 2π] by periodicity
  have hper_int : ∀ (k : ℤ) (t : ℝ), ξ (t + (k : ℝ) * (2 * Real.pi)) = ξ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have harg : t + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [harg, hper, ih]
    | pred n ih =>
      intro t
      have harg : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have := hper (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [harg, ih] at this
      exact this.symm
  let k : ℤ := ⌊t_raw / (2 * Real.pi)⌋
  let t₀ : ℝ := t_raw - (k : ℝ) * (2 * Real.pi)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl := Int.floor_le (t_raw / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (t_raw / (2 * Real.pi))
    constructor
    · have := (le_div_iff₀ h2pi_pos).mp hfl
      dsimp [t₀, k]; linarith
    · have := (div_lt_iff₀ h2pi_pos).mp hlt
      dsimp [t₀, k]; linarith
  have ht₀_ne : ξ t₀ ≠ 0 := by
    have heq : ξ t₀ = ξ t_raw := by
      have harg : t₀ = t_raw + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; dsimp [t₀]; ring
      rw [harg, hper_int]
    rwa [heq]
  have hdiff : Differentiable ℝ ξ := hξ.differentiable one_ne_zero
  have hξc : Continuous ξ := hξ.continuous
  have hdξc : Continuous (deriv ξ) := hξ.continuous_deriv le_rfl
  have hc_d0 : Continuous (fun t => (deriv ξ t 0) ^ 2) :=
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.comp hdξc).pow 2
  have hc_perp : Continuous (fun t => (ξ t 1) ^ 2 + (ξ t 2) ^ 2) :=
    (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous.comp hξc).pow 2).add
      (((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous.comp hξc).pow 2)
  have hI_d0_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv ξ t 0) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => sq_nonneg _)
  have hI_perp_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ((ξ t 1) ^ 2 + (ξ t 2) ^ 2) :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => by positivity)
  by_cases hperp0 : (ξ t₀ 1) ^ 2 + (ξ t₀ 2) ^ 2 > 0
  · have hpos := integral_pos_of_nonneg_of_pos h2pi_pos hc_perp
      (fun t => by positivity) ht₀_mem hperp0
    linarith
  · -- Then ξ t₀ 1 = 0 and ξ t₀ 2 = 0, so ξ t₀ 0 ≠ 0
    have h1z : ξ t₀ 1 = 0 := by nlinarith [sq_nonneg (ξ t₀ 1), sq_nonneg (ξ t₀ 2)]
    have h2z : ξ t₀ 2 = 0 := by nlinarith [sq_nonneg (ξ t₀ 1), sq_nonneg (ξ t₀ 2)]
    have h0ne : ξ t₀ 0 ≠ 0 := by
      intro h0z
      apply ht₀_ne
      ext i
      fin_cases i <;> simp [h0z, h1z, h2z]
    -- Meanwhile ∫_0^{2π} ξ t 0 dt = 0
    have hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), ξ t 0 = 0 := by
      have heq : (fun t => inner ℝ (ξ t) (deriv γ t)) = fun t => ξ t 0 := by
        funext t
        rw [deriv_γ, inner_E3]
        simp [e0, mkE3]
      rwa [heq] at horth
    -- If deriv ξ t 0 = 0 for all t ∈ [0, 2π], then ξ t 0 is constant = ξ t₀ 0 ≠ 0, contradicting hint0
    have hex_d0 : ∃ t₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), deriv ξ t₁ 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hconst : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ξ t 0 = ξ t₀ 0 := by
        intro t ht
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => ξ s 0) (f' := fun s => deriv ξ s 0) (a := t₀) (b := t)
          (fun s _ => hasDerivAt_coord_comp (hdiff s) 0)
          (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.comp hdξc).intervalIntegrable t₀ t)
        have hzero : ∫ s in t₀..t, deriv ξ s 0 = 0 := by
          have hsub : Set.uIcc t₀ t ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
            Set.uIcc_subset_Icc ht₀_mem ht
          rw [intervalIntegral.integral_congr (fun s hs => hall s (hsub hs)),
            intervalIntegral.integral_zero]
        linarith
      have hint_c : ∫ t in (0 : ℝ)..(2 * Real.pi), ξ t 0 = (2 * Real.pi) * ξ t₀ 0 := by
        rw [intervalIntegral.integral_congr (fun t ht => hconst t (by rwa [Set.uIcc_of_le h2pi_pos.le] at ht)),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hint_c] at hint0
      rcases mul_eq_zero.mp hint0 with h | h
      · linarith
      · exact h0ne h
    rcases hex_d0 with ⟨t₁, ht₁_mem, ht₁_ne⟩
    have hpos := integral_pos_of_nonneg_of_pos h2pi_pos hc_d0
      (fun t => sq_nonneg _) ht₁_mem (sq_pos_of_ne_zero ht₁_ne)
    linarith

-- ============================================================================
-- Section 4: Strong C⁰-local action minimization of γ
-- ============================================================================

private lemma my_abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.sin) (f' := Real.cos) (a := y) (b := x)
    (fun s _ => Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable y x)
  rw [← hftc]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := Real.cos) (C := 1) (fun s _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one s)
  simpa [Real.norm_eq_abs] using hb

private lemma my_abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.cos) (f' := fun s => -Real.sin s) (a := y) (b := x)
    (fun s _ => Real.hasDerivAt_cos s) (Real.continuous_sin.neg.intervalIntegrable y x)
  rw [← hftc]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun s => -Real.sin s) (C := 1)
    (fun s _ => by simpa [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one s)
  simpa [Real.norm_eq_abs] using hb

private lemma my_abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  simpa [Real.sin_zero, sub_zero] using my_abs_sin_sub_sin_le x 0

private lemma abs_sin_sub_self_le_sq (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y ∧ y - y ^ 2 ≤ Real.sin y := by
    intro y hy
    constructor
    · have := my_abs_sin_le_abs y
      rw [abs_of_nonneg hy] at this
      exact (abs_le.mp this).2
    · have hcos : ∀ s ∈ Set.Icc (0 : ℝ) y, 1 - s ≤ Real.cos s := fun s hs => by
        have hlip := my_abs_cos_sub_cos_le s 0
        rw [Real.cos_zero, sub_zero, abs_of_nonneg hs.1, abs_le] at hlip
        linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.sin) (f' := Real.cos) (a := 0) (b := y)
        (fun s _ => Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 y)
      rw [Real.sin_zero, sub_zero] at hftc
      have hclin : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
      have hlin : ∫ s in (0 : ℝ)..y, (1 - s) = y - y ^ 2 / 2 := by
        have hd : ∀ s, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - s) s := fun s => by
          have := (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
          refine this.congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          (hclin.intervalIntegrable (0 : ℝ) y)]
        ring
      have hle := intervalIntegral.integral_mono_on hy
        (hclin.intervalIntegrable (μ := volume) (0 : ℝ) y)
        (Real.continuous_cos.intervalIntegrable (μ := volume) (0 : ℝ) y) hcos
      rw [hlin, hftc] at hle
      nlinarith [sq_nonneg y]
  rcases le_total 0 x with hx | hx
  · rw [abs_le]
    rcases h1 x hx with ⟨ha, hb⟩
    constructor <;> linarith
  · have hnx : 0 ≤ -x := by linarith
    rcases h1 (-x) hnx with ⟨ha, hb⟩
    rw [Real.sin_neg] at ha hb
    rw [abs_le]
    constructor <;> nlinarith

private lemma sq_diff_bound {U η x₁ x₂ δ : ℝ} (hδ : 0 < δ)
    (hdiff : |U - η| ≤ 2 * δ * (|x₁| + |x₂|))
    (hsum : |U + η| ≤ 2 * (|x₁| + |x₂|)) :
    |U ^ 2 - η ^ 2| ≤ 8 * δ * (x₁ ^ 2 + x₂ ^ 2) := by
  have hfac : U ^ 2 - η ^ 2 = (U - η) * (U + η) := by ring
  rw [hfac, abs_mul]
  have hmul := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
  have hcs : (|x₁| + |x₂|) ^ 2 ≤ 2 * (x₁ ^ 2 + x₂ ^ 2) := by
    nlinarith [sq_nonneg (|x₁| - |x₂|), sq_abs x₁, sq_abs x₂]
  nlinarith

private lemma potential_quad_error {δ t x₀ x₁ x₂ : ℝ} (hδ : 0 < δ)
    (h0 : |x₀| < δ) (h1 : |x₁| < δ) (h2 : |x₂| < δ) :
    |2 * V (mkE3 (t + x₀) x₁ x₂) -
      ((-(7 : ℝ) / 5) * (Real.cos t * x₁ + Real.sin t * x₂) ^ 2 +
        (4 / 5 : ℝ) * (-Real.sin t * x₁ + Real.cos t * x₂) ^ 2)| ≤
      40 * δ * (x₁ ^ 2 + x₂ ^ 2) := by
  let U1 := Real.cos (t + x₀) * Real.sin x₁ + Real.sin (t + x₀) * Real.sin x₂
  let U2 := -Real.sin (t + x₀) * Real.sin x₁ + Real.cos (t + x₀) * Real.sin x₂
  let η₁ := Real.cos t * x₁ + Real.sin t * x₂
  let η₂ := -Real.sin t * x₁ + Real.cos t * x₂
  have hVeq : 2 * V (mkE3 (t + x₀) x₁ x₂) = (-(7 : ℝ) / 5) * U1 ^ 2 + (4 / 5 : ℝ) * U2 ^ 2 := by
    simp only [V, u1, u2, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2, U1, U2]
    ring
  rw [hVeq]
  have hcos_d : |Real.cos (t + x₀) - Real.cos t| ≤ δ := by
    have h := my_abs_cos_sub_cos_le (t + x₀) t
    have : t + x₀ - t = x₀ := by ring
    rw [this] at h; exact h.trans h0.le
  have hsin_d : |Real.sin (t + x₀) - Real.sin t| ≤ δ := by
    have h := my_abs_sin_sub_sin_le (t + x₀) t
    have : t + x₀ - t = x₀ := by ring
    rw [this] at h; exact h.trans h0.le
  have hs1 : |Real.sin x₁| ≤ |x₁| := my_abs_sin_le_abs x₁
  have hs2 : |Real.sin x₂| ≤ |x₂| := my_abs_sin_le_abs x₂
  have hs1d : |Real.sin x₁ - x₁| ≤ δ * |x₁| := by
    calc |Real.sin x₁ - x₁| ≤ x₁ ^ 2 := abs_sin_sub_self_le_sq x₁
    _ = |x₁| * |x₁| := by rw [← sq_abs, sq]
    _ ≤ δ * |x₁| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have hs2d : |Real.sin x₂ - x₂| ≤ δ * |x₂| := by
    calc |Real.sin x₂ - x₂| ≤ x₂ ^ 2 := abs_sin_sub_self_le_sq x₂
    _ = |x₂| * |x₂| := by rw [← sq_abs, sq]
    _ ≤ δ * |x₂| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  have hU1_diff : |U1 - η₁| ≤ 2 * δ * (|x₁| + |x₂|) := by
    have hsplit : U1 - η₁ =
        ((Real.cos (t + x₀) - Real.cos t) * Real.sin x₁ + Real.cos t * (Real.sin x₁ - x₁)) +
        ((Real.sin (t + x₀) - Real.sin t) * Real.sin x₂ + Real.sin t * (Real.sin x₂ - x₂)) := by
      dsimp [U1, η₁]; ring
    rw [hsplit]
    have h1a := abs_add_le ((Real.cos (t + x₀) - Real.cos t) * Real.sin x₁) (Real.cos t * (Real.sin x₁ - x₁))
    have h1b := abs_add_le ((Real.sin (t + x₀) - Real.sin t) * Real.sin x₂) (Real.sin t * (Real.sin x₂ - x₂))
    have htri := (abs_add_le _ _).trans (add_le_add h1a h1b)
    simp only [abs_mul] at htri
    have ha : |Real.cos (t + x₀) - Real.cos t| * |Real.sin x₁| ≤ δ * |x₁| :=
      mul_le_mul hcos_d hs1 (abs_nonneg _) hδ.le
    have hb : |Real.cos t| * |Real.sin x₁ - x₁| ≤ 1 * (δ * |x₁|) :=
      mul_le_mul (Real.abs_cos_le_one t) hs1d (abs_nonneg _) zero_le_one
    have hc : |Real.sin (t + x₀) - Real.sin t| * |Real.sin x₂| ≤ δ * |x₂| :=
      mul_le_mul hsin_d hs2 (abs_nonneg _) hδ.le
    have hd : |Real.sin t| * |Real.sin x₂ - x₂| ≤ 1 * (δ * |x₂|) :=
      mul_le_mul (Real.abs_sin_le_one t) hs2d (abs_nonneg _) zero_le_one
    linarith
  have hU2_diff : |U2 - η₂| ≤ 2 * δ * (|x₁| + |x₂|) := by
    have hsplit : U2 - η₂ =
        ((-(Real.sin (t + x₀) - Real.sin t)) * Real.sin x₁ + (-Real.sin t) * (Real.sin x₁ - x₁)) +
        ((Real.cos (t + x₀) - Real.cos t) * Real.sin x₂ + Real.cos t * (Real.sin x₂ - x₂)) := by
      dsimp [U2, η₂]; ring
    rw [hsplit]
    have h1a := abs_add_le ((-(Real.sin (t + x₀) - Real.sin t)) * Real.sin x₁) ((-Real.sin t) * (Real.sin x₁ - x₁))
    have h1b := abs_add_le ((Real.cos (t + x₀) - Real.cos t) * Real.sin x₂) (Real.cos t * (Real.sin x₂ - x₂))
    have htri := (abs_add_le _ _).trans (add_le_add h1a h1b)
    simp only [abs_mul, abs_neg] at htri
    have ha : |Real.sin (t + x₀) - Real.sin t| * |Real.sin x₁| ≤ δ * |x₁| :=
      mul_le_mul hsin_d hs1 (abs_nonneg _) hδ.le
    have hb : |Real.sin t| * |Real.sin x₁ - x₁| ≤ 1 * (δ * |x₁|) :=
      mul_le_mul (Real.abs_sin_le_one t) hs1d (abs_nonneg _) zero_le_one
    have hc : |Real.cos (t + x₀) - Real.cos t| * |Real.sin x₂| ≤ δ * |x₂| :=
      mul_le_mul hcos_d hs2 (abs_nonneg _) hδ.le
    have hd : |Real.cos t| * |Real.sin x₂ - x₂| ≤ 1 * (δ * |x₂|) :=
      mul_le_mul (Real.abs_cos_le_one t) hs2d (abs_nonneg _) zero_le_one
    linarith
  have hU1_sum : |U1 + η₁| ≤ 2 * (|x₁| + |x₂|) := by
    have hU1_le : |U1| ≤ |x₁| + |x₂| := by
      have h := abs_add_le (Real.cos (t + x₀) * Real.sin x₁) (Real.sin (t + x₀) * Real.sin x₂)
      simp only [abs_mul] at h
      have ha : |Real.cos (t + x₀)| * |Real.sin x₁| ≤ 1 * |x₁| :=
        mul_le_mul (Real.abs_cos_le_one _) hs1 (abs_nonneg _) zero_le_one
      have hb : |Real.sin (t + x₀)| * |Real.sin x₂| ≤ 1 * |x₂| :=
        mul_le_mul (Real.abs_sin_le_one _) hs2 (abs_nonneg _) zero_le_one
      linarith
    have hη1_le : |η₁| ≤ |x₁| + |x₂| := by
      have h := abs_add_le (Real.cos t * x₁) (Real.sin t * x₂)
      simp only [abs_mul] at h
      have ha : |Real.cos t| * |x₁| ≤ 1 * |x₁| :=
        mul_le_mul (Real.abs_cos_le_one _) le_rfl (abs_nonneg _) zero_le_one
      have hb : |Real.sin t| * |x₂| ≤ 1 * |x₂| :=
        mul_le_mul (Real.abs_sin_le_one _) le_rfl (abs_nonneg _) zero_le_one
      linarith
    linarith [abs_add_le U1 η₁]
  have hU2_sum : |U2 + η₂| ≤ 2 * (|x₁| + |x₂|) := by
    have hU2_le : |U2| ≤ |x₁| + |x₂| := by
      have h := abs_add_le (-Real.sin (t + x₀) * Real.sin x₁) (Real.cos (t + x₀) * Real.sin x₂)
      simp only [abs_mul, abs_neg] at h
      have ha : |Real.sin (t + x₀)| * |Real.sin x₁| ≤ 1 * |x₁| :=
        mul_le_mul (Real.abs_sin_le_one _) hs1 (abs_nonneg _) zero_le_one
      have hb : |Real.cos (t + x₀)| * |Real.sin x₂| ≤ 1 * |x₂| :=
        mul_le_mul (Real.abs_cos_le_one _) hs2 (abs_nonneg _) zero_le_one
      linarith
    have hη2_le : |η₂| ≤ |x₁| + |x₂| := by
      have h := abs_add_le (-Real.sin t * x₁) (Real.cos t * x₂)
      simp only [abs_mul, abs_neg] at h
      have ha : |Real.sin t| * |x₁| ≤ 1 * |x₁| :=
        mul_le_mul (Real.abs_sin_le_one _) le_rfl (abs_nonneg _) zero_le_one
      have hb : |Real.cos t| * |x₂| ≤ 1 * |x₂| :=
        mul_le_mul (Real.abs_cos_le_one _) le_rfl (abs_nonneg _) zero_le_one
      linarith
    linarith [abs_add_le U2 η₂]
  have hsq1 := sq_diff_bound hδ hU1_diff hU1_sum
  have hsq2 := sq_diff_bound hδ hU2_diff hU2_sum
  have hcomb :
      (-(7 : ℝ) / 5) * U1 ^ 2 + (4 / 5 : ℝ) * U2 ^ 2 -
        ((-(7 : ℝ) / 5) * η₁ ^ 2 + (4 / 5 : ℝ) * η₂ ^ 2) =
      (-(7 : ℝ) / 5) * (U1 ^ 2 - η₁ ^ 2) + (4 / 5 : ℝ) * (U2 ^ 2 - η₂ ^ 2) := by ring
  rw [hcomb]
  have htri := abs_add_le ((-(7 : ℝ) / 5) * (U1 ^ 2 - η₁ ^ 2)) ((4 / 5 : ℝ) * (U2 ^ 2 - η₂ ^ 2))
  simp only [abs_mul] at htri
  have ha1 : |(-(7 : ℝ) / 5)| = 7 / 5 := by norm_num
  have ha2 : |(4 / 5 : ℝ)| = 4 / 5 := by norm_num
  rw [ha1, ha2] at htri
  nlinarith [sq_nonneg x₁, sq_nonneg x₂]

private lemma isLocalActionMinimizer_γ :
    OMA.S_mo_161315.IsLocalActionMinimizer V (2 * Real.pi) k0 γ := by
  refine ⟨1 / 20000, by norm_num, ?_⟩
  intro q hq hqper hqclose
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let ξ : ℝ → E3 := fun t => q t - γ t
  have hγ_cd : ContDiff ℝ 1 γ :=
    contDiff_mkE3 contDiff_id contDiff_const contDiff_const
  have hξ : ContDiff ℝ 1 ξ := hq.sub hγ_cd
  have hξper : ∀ t, ξ (t + 2 * Real.pi) = ξ t := by
    intro t
    have hγp : γ (t + 2 * Real.pi) = γ t + OMA.S_mo_161315.latticeVec k0 := by
      ext i; fin_cases i <;> simp [γ, mkE3, OMA.S_mo_161315.latticeVec, k0]
    dsimp [ξ]
    rw [hqper t, hγp]
    abel
  have hcoerc := transverse_coercive hξ hξper
  have hdiff_q : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hdiff_ξ : Differentiable ℝ ξ := hξ.differentiable one_ne_zero
  have hd_q : ∀ t, deriv q t = deriv ξ t + e0 := fun t => by
    have h1 : HasDerivAt q (deriv ξ t + e0) t := by
      have hqeq : q = fun s => ξ s + γ s := by funext s; simp [ξ]
      rw [hqeq]
      have hγd : HasDerivAt γ e0 t :=
        hasDerivAt_mkE3 (hasDerivAt_id t) (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
      exact (hdiff_ξ t).hasDerivAt.add hγd
    exact h1.deriv
  have hγ_action : OMA.S_mo_161315.action V (2 * Real.pi) γ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) := by
    unfold OMA.S_mo_161315.action
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hV0 : V (γ t) = 0 := by simp [V, u1_γ, u2_γ]
    have hne0 : ‖deriv γ t‖ ^ 2 = 1 := by
      rw [deriv_γ, norm_sq_E3]; simp [e0, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
    rw [hne0, hV0]; ring
  -- ∫ deriv ξ t 0 dt = 0 by periodicity of ξ
  have hint_d0 : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv ξ t 0 = 0 := by
    have hc : Continuous (fun t => deriv ξ t 0) :=
      (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.comp (hξ.continuous_deriv le_rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_coord_comp (hdiff_ξ t) 0) (hc.intervalIntegrable _ _)]
    have hp := hξper 0
    simp only [zero_add] at hp
    rw [hp, sub_self]
  -- Pointwise lower bound on the action difference integrand
  have hpt_err : ∀ t,
      2 * V (q t) - inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t) ≤
        (1 / 500 : ℝ) * ((ξ t 1) ^ 2 + (ξ t 2) ^ 2) := by
    intro t
    have hq_eq : q t = mkE3 (t + ξ t 0) (ξ t 1) (ξ t 2) := by
      ext i
      fin_cases i <;> simp [ξ, γ, mkE3]
    have h0 : |ξ t 0| < 1 / 20000 := lt_of_le_of_lt (coord_le_norm (ξ t) 0) (hqclose t)
    have h1 : |ξ t 1| < 1 / 20000 := lt_of_le_of_lt (coord_le_norm (ξ t) 1) (hqclose t)
    have h2 : |ξ t 2| < 1 / 20000 := lt_of_le_of_lt (coord_le_norm (ξ t) 2) (hqclose t)
    have herr := potential_quad_error (t := t) (by norm_num : (0 : ℝ) < 1 / 20000) h0 h1 h2
    rw [← hq_eq, ← inner_hessV_γ t (ξ t)] at herr
    have hle := (abs_le.mp herr).2
    linarith
  have hnorm_q : ∀ t, (1 / 2 : ℝ) * ‖deriv q t‖ ^ 2 - (1 / 2 : ℝ) =
      deriv ξ t 0 + (1 / 2 : ℝ) * ‖deriv ξ t‖ ^ 2 := fun t => by
    rw [hd_q t, norm_sq_E3, norm_sq_E3]
    simp [e0, mkE3]; ring
  have hc_d0 : Continuous (fun t => deriv ξ t 0) :=
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.comp (hξ.continuous_deriv le_rfl)
  have hc_nξ : Continuous (fun t => ‖deriv ξ t‖ ^ 2) :=
    ((hξ.continuous_deriv le_rfl).norm).pow 2
  have hc_Vq : Continuous (fun t => V (q t)) := contDiff_V.continuous.comp hq.continuous
  have hc_hess : Continuous (fun t => inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t)) := by
    have heq : (fun t => inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t)) =
        fun t => (-(7 : ℝ) / 5) * (Real.cos t * ξ t 1 + Real.sin t * ξ t 2) ^ 2 +
          (4 / 5 : ℝ) * (-Real.sin t * ξ t 1 + Real.cos t * ξ t 2) ^ 2 := by
      funext t; exact inner_hessV_γ t (ξ t)
    rw [heq]
    have hx1c : Continuous (fun t => ξ t 1) := (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous.comp hξ.continuous
    have hx2c : Continuous (fun t => ξ t 2) := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous.comp hξ.continuous
    exact (continuous_const.mul (((Real.continuous_cos.mul hx1c).add (Real.continuous_sin.mul hx2c)).pow 2)).add
      (continuous_const.mul ((((Real.continuous_sin.neg).mul hx1c).add (Real.continuous_cos.mul hx2c)).pow 2))
  have hc_perp : Continuous (fun t => (ξ t 1) ^ 2 + (ξ t 2) ^ 2) :=
    (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous.comp hξ.continuous).pow 2).add
      (((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous.comp hξ.continuous).pow 2)
  have herr_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi), (2 * V (q t) - inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t)) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 500 : ℝ) * ((ξ t 1) ^ 2 + (ξ t 2) ^ 2) :=
    intervalIntegral.integral_mono_on h2pi_pos.le
      (((hc_Vq.const_mul 2).sub hc_hess).intervalIntegrable _ _)
      ((hc_perp.const_mul (1 / 500 : ℝ)).intervalIntegrable _ _)
      (fun t _ => hpt_err t)
  rw [intervalIntegral.integral_sub ((hc_Vq.const_mul 2).intervalIntegrable _ _)
        (hc_hess.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at herr_int
  -- Express action q - action γ
  have hdiff_act : OMA.S_mo_161315.action V (2 * Real.pi) q - OMA.S_mo_161315.action V (2 * Real.pi) γ =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv ξ t‖ ^ 2) -
        ∫ t in (0 : ℝ)..(2 * Real.pi), V (q t) := by
    rw [hγ_action]
    unfold OMA.S_mo_161315.action
    have hc_qact : Continuous (fun t => (1 / 2 : ℝ) * ‖deriv q t‖ ^ 2 - V (q t)) :=
      (continuous_const.mul (((hq.continuous_deriv le_rfl).norm).pow 2)).sub hc_Vq
    rw [← intervalIntegral.integral_sub (hc_qact.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    have heq : (fun t => ((1 / 2 : ℝ) * ‖deriv q t‖ ^ 2 - V (q t)) - (1 / 2 : ℝ)) =
        fun t => (deriv ξ t 0 + (1 / 2 : ℝ) * ‖deriv ξ t‖ ^ 2) - V (q t) := by
      funext t; linarith [hnorm_q t]
    have hc_half : Continuous (fun t => (1 / 2 : ℝ) * ‖deriv ξ t‖ ^ 2) := hc_nξ.const_mul (1 / 2 : ℝ)
    have hc_sum : Continuous (fun t => deriv ξ t 0 + (1 / 2 : ℝ) * ‖deriv ξ t‖ ^ 2) := hc_d0.add hc_half
    rw [heq,
      intervalIntegral.integral_sub (hc_sum.intervalIntegrable _ _) (hc_Vq.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc_d0.intervalIntegrable _ _) (hc_half.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hint_d0, zero_add]
  have hSV_split : OMA.S_mo_161315.secondVariation V (2 * Real.pi) γ ξ =
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv ξ t‖ ^ 2) -
        ∫ t in (0 : ℝ)..(2 * Real.pi), inner ℝ (fderiv ℝ (gradient V) (γ t) (ξ t)) (ξ t) := by
    unfold OMA.S_mo_161315.secondVariation
    exact intervalIntegral.integral_sub (hc_nξ.intervalIntegrable _ _) (hc_hess.intervalIntegrable _ _)
  have hI_d0_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv ξ t 0) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => sq_nonneg _)
  have hI_perp_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ((ξ t 1) ^ 2 + (ξ t 2) ^ 2) :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun t _ => by positivity)
  linarith

-- ============================================================================
-- Section 5: Explicit unit-modulus transverse Floquet mode (non-hyperbolicity)
-- ============================================================================

noncomputable def omega0 : ℝ := Real.sqrt (3 / 5)

private lemma omega0_pos : 0 < omega0 := Real.sqrt_pos.mpr (by norm_num)
private lemma omega0_sq : omega0 ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)

noncomputable def ηA1 (t : ℝ) : ℝ := 2 * omega0 * Real.cos (omega0 * t)
noncomputable def ηA2 (t : ℝ) : ℝ := -3 * Real.sin (omega0 * t)
noncomputable def ηB1 (t : ℝ) : ℝ := 2 * omega0 * Real.sin (omega0 * t)
noncomputable def ηB2 (t : ℝ) : ℝ := 3 * Real.cos (omega0 * t)

noncomputable def ξ₁ (t : ℝ) : E3 :=
  mkE3 0 (Real.cos t * ηA1 t - Real.sin t * ηA2 t) (Real.sin t * ηA1 t + Real.cos t * ηA2 t)

noncomputable def ξ₂ (t : ℝ) : E3 :=
  mkE3 0 (Real.cos t * ηB1 t - Real.sin t * ηB2 t) (Real.sin t * ηB1 t + Real.cos t * ηB2 t)

private lemma contDiff_ξ₁ : ContDiff ℝ 2 ξ₁ := by
  have hA1 : ContDiff ℝ 2 ηA1 :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hA2 : ContDiff ℝ 2 ηA2 :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact contDiff_mkE3 contDiff_const
    ((Real.contDiff_cos.mul hA1).sub (Real.contDiff_sin.mul hA2))
    ((Real.contDiff_sin.mul hA1).add (Real.contDiff_cos.mul hA2))

private lemma contDiff_ξ₂ : ContDiff ℝ 2 ξ₂ := by
  have hB1 : ContDiff ℝ 2 ηB1 :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hB2 : ContDiff ℝ 2 ηB2 :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact contDiff_mkE3 contDiff_const
    ((Real.contDiff_cos.mul hB1).sub (Real.contDiff_sin.mul hB2))
    ((Real.contDiff_sin.mul hB1).add (Real.contDiff_cos.mul hB2))

/-- Generic helper: if `η₁, η₂` satisfy `η₁'' - 2 η₂' - (12/5) η₁ = 0` and
`η₂'' + 2 η₁' - (1/5) η₂ = 0`, then `ξ(t) = (0, R(t) η(t))` solves `ξ'' = -∇²V(γ(t)) ξ`. -/
private lemma rotating_solves_linearized {f1 f2 f1' f2' f1'' f2'' : ℝ → ℝ}
    (h1d : ∀ t, HasDerivAt f1 (f1' t) t) (h2d : ∀ t, HasDerivAt f2 (f2' t) t)
    (h1dd : ∀ t, HasDerivAt f1' (f1'' t) t) (h2dd : ∀ t, HasDerivAt f2' (f2'' t) t)
    (hode1 : ∀ t, f1'' t - 2 * f2' t - (12 / 5 : ℝ) * f1 t = 0)
    (hode2 : ∀ t, f2'' t + 2 * f1' t - (1 / 5 : ℝ) * f2 t = 0) :
    let ξ : ℝ → E3 := fun t =>
      mkE3 0 (Real.cos t * f1 t - Real.sin t * f2 t) (Real.sin t * f1 t + Real.cos t * f2 t)
    ∀ t, deriv (deriv ξ) t = -fderiv ℝ (gradient V) (γ t) (ξ t) := by
  intro ξ t
  let g1' : ℝ → ℝ := fun s =>
    Real.cos s * (f1' s - f2 s) - Real.sin s * (f2' s + f1 s)
  let g2' : ℝ → ℝ := fun s =>
    Real.sin s * (f1' s - f2 s) + Real.cos s * (f2' s + f1 s)
  have hd1 : ∀ s, HasDerivAt ξ (mkE3 0 (g1' s) (g2' s)) s := fun s => by
    refine hasDerivAt_mkE3 (hasDerivAt_const s (0 : ℝ)) ?_ ?_
    · have h := ((Real.hasDerivAt_cos s).mul (h1d s)).sub ((Real.hasDerivAt_sin s).mul (h2d s))
      refine h.congr_deriv ?_; dsimp [g1']; ring
    · have h := ((Real.hasDerivAt_sin s).mul (h1d s)).add ((Real.hasDerivAt_cos s).mul (h2d s))
      refine h.congr_deriv ?_; dsimp [g2']; ring
  have hderiv_eq : deriv ξ = fun s => mkE3 0 (g1' s) (g2' s) :=
    funext (fun s => (hd1 s).deriv)
  let a1 : ℝ := f1'' t - 2 * f2' t - f1 t
  let a2 : ℝ := f2'' t + 2 * f1' t - f2 t
  have hd2 : HasDerivAt (deriv ξ)
      (mkE3 0 (Real.cos t * a1 - Real.sin t * a2) (Real.sin t * a1 + Real.cos t * a2)) t := by
    rw [hderiv_eq]
    refine hasDerivAt_mkE3 (hasDerivAt_const t (0 : ℝ)) ?_ ?_
    · have h := ((Real.hasDerivAt_cos t).mul ((h1dd t).sub (h2d t))).sub
        ((Real.hasDerivAt_sin t).mul ((h2dd t).add (h1d t)))
      refine h.congr_deriv ?_; dsimp [a1, a2]; ring
    · have h := ((Real.hasDerivAt_sin t).mul ((h1dd t).sub (h2d t))).add
        ((Real.hasDerivAt_cos t).mul ((h2dd t).add (h1d t)))
      refine h.congr_deriv ?_; dsimp [a1, a2]; ring
  rw [hd2.deriv, fderiv_gradient_V_γ, hessVCLM_apply]
  have ha1 : a1 = (7 / 5 : ℝ) * f1 t := by dsimp [a1]; linarith [hode1 t]
  have ha2 : a2 = -(4 / 5 : ℝ) * f2 t := by dsimp [a2]; linarith [hode2 t]
  rw [ha1, ha2]
  have hsc := Real.sin_sq_add_cos_sq t
  apply mkE3_ext
  · simp [mkE3]
  · simp only [PiLp.neg_apply, mkE3_apply_1, mkE3_apply_2, ξ]
    linear_combination -((7 / 5 : ℝ) * Real.cos t * f1 t + (4 / 5 : ℝ) * Real.sin t * f2 t) * hsc
  · simp only [PiLp.neg_apply, mkE3_apply_1, mkE3_apply_2, ξ]
    linear_combination -((7 / 5 : ℝ) * Real.sin t * f1 t - (4 / 5 : ℝ) * Real.cos t * f2 t) * hsc

private lemma hasDerivAt_mul_omega0 (s : ℝ) : HasDerivAt (fun x : ℝ => omega0 * x) omega0 s := by
  simpa using (hasDerivAt_id s).const_mul omega0

private lemma ξ₁_solves_linearized (t : ℝ) :
    deriv (deriv ξ₁) t = -fderiv ℝ (gradient V) (γ t) (ξ₁ t) := by
  refine rotating_solves_linearized
    (f1 := ηA1) (f2 := ηA2)
    (f1' := fun s => -(2 * omega0 ^ 2) * Real.sin (omega0 * s))
    (f2' := fun s => -(3 * omega0) * Real.cos (omega0 * s))
    (f1'' := fun s => -(2 * omega0 ^ 3) * Real.cos (omega0 * s))
    (f2'' := fun s => (3 * omega0 ^ 2) * Real.sin (omega0 * s))
    ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro s
    have h := ((Real.hasDerivAt_cos (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (2 * omega0)
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_sin (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (-3 : ℝ)
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_sin (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (-(2 * omega0 ^ 2))
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_cos (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (-(3 * omega0))
    refine h.congr_deriv ?_; ring
  · intro s
    dsimp [ηA1]
    have h3 : omega0 ^ 3 = (3 / 5 : ℝ) * omega0 := by rw [show omega0 ^ 3 = omega0 ^ 2 * omega0 by ring, omega0_sq]
    rw [h3]; ring
  · intro s
    dsimp [ηA2]
    rw [omega0_sq]; ring

private lemma ξ₂_solves_linearized (t : ℝ) :
    deriv (deriv ξ₂) t = -fderiv ℝ (gradient V) (γ t) (ξ₂ t) := by
  refine rotating_solves_linearized
    (f1 := ηB1) (f2 := ηB2)
    (f1' := fun s => (2 * omega0 ^ 2) * Real.cos (omega0 * s))
    (f2' := fun s => -(3 * omega0) * Real.sin (omega0 * s))
    (f1'' := fun s => -(2 * omega0 ^ 3) * Real.sin (omega0 * s))
    (f2'' := fun s => -(3 * omega0 ^ 2) * Real.cos (omega0 * s))
    ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro s
    have h := ((Real.hasDerivAt_sin (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (2 * omega0)
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_cos (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (3 : ℝ)
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_cos (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (2 * omega0 ^ 2)
    refine h.congr_deriv ?_; ring
  · intro s
    have h := ((Real.hasDerivAt_sin (omega0 * s)).comp s (hasDerivAt_mul_omega0 s)).const_mul (-(3 * omega0))
    refine h.congr_deriv ?_; ring
  · intro s
    dsimp [ηB1]
    have h3 : omega0 ^ 3 = (3 / 5 : ℝ) * omega0 := by rw [show omega0 ^ 3 = omega0 ^ 2 * omega0 by ring, omega0_sq]
    rw [h3]; ring
  · intro s
    dsimp [ηB2]
    rw [omega0_sq]; ring

private lemma ξ₁_floquet (t : ℝ) :
    ξ₁ (t + 2 * Real.pi) =
      Real.cos (2 * Real.pi * omega0) • ξ₁ t - Real.sin (2 * Real.pi * omega0) • ξ₂ t := by
  have harg : omega0 * (t + 2 * Real.pi) = omega0 * t + 2 * Real.pi * omega0 := by ring
  have hA1 : ηA1 (t + 2 * Real.pi) =
      Real.cos (2 * Real.pi * omega0) * ηA1 t - Real.sin (2 * Real.pi * omega0) * ηB1 t := by
    dsimp [ηA1, ηB1]; rw [harg, Real.cos_add]; ring
  have hA2 : ηA2 (t + 2 * Real.pi) =
      Real.cos (2 * Real.pi * omega0) * ηA2 t - Real.sin (2 * Real.pi * omega0) * ηB2 t := by
    dsimp [ηA2, ηB2]; rw [harg, Real.sin_add]; ring
  apply mkE3_ext
  · simp [ξ₁, ξ₂, mkE3]
  · simp only [ξ₁, ξ₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkE3_apply_1,
      Real.cos_add_two_pi, Real.sin_add_two_pi, hA1, hA2]
    ring
  · simp only [ξ₁, ξ₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkE3_apply_2,
      Real.cos_add_two_pi, Real.sin_add_two_pi, hA1, hA2]
    ring

private lemma ξ₂_floquet (t : ℝ) :
    ξ₂ (t + 2 * Real.pi) =
      Real.sin (2 * Real.pi * omega0) • ξ₁ t + Real.cos (2 * Real.pi * omega0) • ξ₂ t := by
  have harg : omega0 * (t + 2 * Real.pi) = omega0 * t + 2 * Real.pi * omega0 := by ring
  have hB1 : ηB1 (t + 2 * Real.pi) =
      Real.sin (2 * Real.pi * omega0) * ηA1 t + Real.cos (2 * Real.pi * omega0) * ηB1 t := by
    dsimp [ηA1, ηB1]; rw [harg, Real.sin_add]; ring
  have hB2 : ηB2 (t + 2 * Real.pi) =
      Real.sin (2 * Real.pi * omega0) * ηA2 t + Real.cos (2 * Real.pi * omega0) * ηB2 t := by
    dsimp [ηA2, ηB2]; rw [harg, Real.cos_add]; ring
  apply mkE3_ext
  · simp [ξ₁, ξ₂, mkE3]
  · simp only [ξ₁, ξ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3_apply_1,
      Real.cos_add_two_pi, Real.sin_add_two_pi, hB1, hB2]
    ring
  · simp only [ξ₁, ξ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3_apply_2,
      Real.cos_add_two_pi, Real.sin_add_two_pi, hB1, hB2]
    ring

private lemma not_hyperbolic_γ :
    ¬ OMA.S_mo_161315.IsHyperbolicPeriodicOrbit V (2 * Real.pi) γ := by
  intro hhyp
  rcases hhyp (2 * Real.pi * omega0) ξ₁ ξ₂ contDiff_ξ₁ contDiff_ξ₂
    ξ₁_solves_linearized ξ₂_solves_linearized ξ₁_floquet ξ₂_floquet with ⟨c₁, c₂, hc⟩
  have h0 := (hc 0).1
  have h1 : ξ₁ 0 1 = (c₁ • deriv γ 0) 1 := congr_arg (fun v : E3 => v 1) h0
  rw [deriv_γ] at h1
  simp only [ξ₁, ηA1, ηA2, e0, mkE3_apply_1, PiLp.smul_apply, smul_eq_mul,
    mul_zero, Real.cos_zero, Real.sin_zero, mul_one, zero_mul, sub_zero] at h1
  linarith [omega0_pos]

end OMA.P_mo_161315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161315.main) := by
  intro hmain
  have hhyp := hmain 3 (by decide)
    OMA.P_mo_161315.V OMA.P_mo_161315.contDiff_V OMA.P_mo_161315.torusPeriodic_V
    (2 * Real.pi) OMA.P_mo_161315.k0 OMA.P_mo_161315.γ
    OMA.P_mo_161315.isMechanicalPeriodicOrbit_γ
    OMA.P_mo_161315.isLocalActionMinimizer_γ
    OMA.P_mo_161315.isNondegenerateSecondVariation_γ
  exact OMA.P_mo_161315.not_hyperbolic_γ hhyp
