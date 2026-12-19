import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib

/-!
# Analytic continuation and vertical-strip bound from cusp-form modularity for BSD

-- Credit: @KimChi-1226
-- uses note #159137
-- uses note #482573

This reduction splits `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1` cleanly along the
boundary between analytic number theory and modularity:

* `H1`: absolute convergence of the untwisted Hasse–Weil L-series on `Re s > 3/2` (already proved
  upstream as `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1`).
* `H2`: weight-2 cusp form modularity of the rational additive twists for `0 ≤ r < 1`: existence
  of an arithmetic subgroup `Γ ≤ GL₂(ℝ)` of strict width `1` at infinity and `g ∈ CuspForm Γ 2`
  whose `q`-expansion coefficients match `a_n(E) * exp(2πi n r)`.

Inside `main`, we prove the entire analytic continuation engine in Lean without `sorry`:
1. Integer-shift reduction from arbitrary `r : ℚ` to `r' = r - ⌊r⌋ ∈ [0, 1)`.
2. Entireness of `L = ModularForm.Λ hk g` via `CuspForm.differentiable_Λ`.
3. Uniform vertical-strip boundedness `‖L s‖ ≤ M` for `0 ≤ Re s ≤ 2` by dominating the Mellin
   integrand of `CuspForm.isStrongFEPair` with the `s = 0` and `s = 2` convergent Mellin integrals.
4. Identification `L s = (2π)^(-s) Γ(s) LSeries (twist) s` on `Re s > 2` from `CuspForm.hasSum_Λ`,
   extended to the full half-plane `Re s > 3/2` via `LSeries_hasDerivAt` and the complex identity
   theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3

open Complex Filter Set MeasureTheory UpperHalfPlane
open scoped Topology Real

/-- Absolute convergence of the untwisted Hasse–Weil L-series on `Re s > 3/2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Weight-2 cusp-form realization of the rational additive twists for `0 ≤ r < 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ r : ℚ, 0 ≤ r → r < 1 →
      ∃ (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) (_ : Γ.IsArithmetic)
        (g : CuspForm Γ 2),
        Subgroup.strictWidthInfty Γ = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n =
            (E.LFunction n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))

lemma exp_twist_int_shift (n : ℕ) (r : ℚ) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n * (((r + k : ℚ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ)) := by
  have h : 2 * Real.pi * Complex.I * n * (((r + k : ℚ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma norm_exp_twist (n : ℕ) (r : ℚ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ)).re = 0 := by
    have : 2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ) =
        (((2 * Real.pi * (n : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [this]
    simp
  rw [hre, Real.exp_zero]

lemma summable_twist_of_summable {a : ℕ → ℂ} {r : ℚ} {s : ℂ}
    (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n : ℕ ↦ a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  refine Summable.of_norm_bounded (Summable.norm ha) (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, norm_exp_twist, mul_one, le_refl]

lemma cuspForm_strip_bound {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    (g : CuspForm Γ 2) :
    ∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 →
      ‖ModularForm.Λ (by norm_num : (0 : ℤ) < 2) g s‖ ≤ M := by
  have hk : (0 : ℤ) < 2 := by norm_num
  have hS := CuspForm.isStrongFEPair hk g
  set f : ℝ → ℂ := (ModularForm.weakFEPair hk g).f
  have h0 : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ ((0 : ℂ) - 1) • f t‖) (Set.Ioi 0) :=
    (hS.hasMellin 0).1.norm
  have h2 : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖) (Set.Ioi 0) :=
    (hS.hasMellin 2).1.norm
  have hdom : IntegrableOn
      (fun t : ℝ ↦ ‖(t : ℂ) ^ ((0 : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖)
      (Set.Ioi 0) := h0.add h2
  refine ⟨∫ t in Set.Ioi (0 : ℝ),
      (‖(t : ℂ) ^ ((0 : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖), fun s hs ↦ ?_⟩
  have hΛ : ModularForm.Λ hk g s = mellin f s := congr_fun hS.Λ_eq s
  rw [hΛ]
  have hs_int : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) • f t‖) (Set.Ioi 0) :=
    (hS.hasMellin s).1.norm
  calc ‖mellin f s‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • f t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          (‖(t : ℂ) ^ ((0 : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖) := by
        refine MeasureTheory.setIntegral_mono_on hs_int hdom measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : (0 : ℝ) < t := ht
        simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre0 : ((0 : ℂ) - 1).re = -1 := by simp
        have hre2 : ((2 : ℂ) - 1).re = 1 := by norm_num
        have hres : (s - 1).re = s.re - 1 := by simp
        rw [hre0, hre2, hres]
        rcases le_total t 1 with ht1 | ht1
        · have hle : t ^ (s.re - 1) ≤ t ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith [hs.1])
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (f t))
          have hnonneg : 0 ≤ t ^ (1 : ℝ) * ‖f t‖ := by positivity
          linarith
        · have hle : t ^ (s.re - 1) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hs.2])
          have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (f t))
          have hnonneg : 0 ≤ t ^ (-1 : ℝ) * ‖f t‖ := by positivity
          linarith

lemma cuspForm_Λ_eq_on_gt_two {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    (g : CuspForm Γ 2) (hwidth : Subgroup.strictWidthInfty Γ = 1)
    {c : ℕ → ℂ}
    (hcoeff : ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.Λ (by norm_num : (0 : ℤ) < 2) g s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries c s := by
  have hk : (0 : ℤ) < 2 := by norm_num
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; linarith
  have hsum := CuspForm.hasSum_Λ g hk hs'
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  have hterm : ∀ n : ℕ,
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n /
          (((2 * (n : ℝ) / Subgroup.strictWidthInfty Γ : ℝ) : ℂ) ^ s) =
        ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries.term c s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Complex.zero_cpow hs_ne]
    · rw [LSeries.term_of_ne_zero hn, hcoeff n (Nat.one_le_iff_ne_zero.mpr hn), hwidth, div_one]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le,
          Complex.ofReal_ofNat]
      have h2n : (((2 * (n : ℝ) : ℝ) : ℂ) ^ s) = (2 : ℂ) ^ s * (n : ℂ) ^ s := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg n),
          Complex.ofReal_ofNat, Complex.ofReal_natCast]
      rw [h2pi, h2n, Complex.cpow_neg (2 : ℂ) s]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  have hsum' : HasSum (fun n ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
      LSeries.term c s n) (ModularForm.Λ hk g s) := by
    convert hsum using 1
    funext n
    exact (hterm n).symm
  rw [← hsum'.tsum_eq, LSeries, tsum_mul_left]

lemma eq_on_halfPlane_of_cuspForm {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    [Γ.IsArithmetic] (g : CuspForm Γ 2) (hwidth : Subgroup.strictWidthInfty Γ = 1)
    {c : ℕ → ℂ}
    (hcoeff : ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (Subgroup.strictWidthInfty Γ) g).coeff n = c n)
    (hconv : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable c s) :
    ∀ s : ℂ, 3 / 2 < s.re →
      ModularForm.Λ (by norm_num : (0 : ℤ) < 2) g s =
        ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries c s := by
  have hk : (0 : ℤ) < 2 := by norm_num
  let U : Set ℂ := {s : ℂ | (3 / 2 : ℝ) < s.re}
  let rhs : ℂ → ℂ := fun s ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries c s
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
  have hL_an : AnalyticOnNhd ℂ (ModularForm.Λ hk g) U :=
    (CuspForm.differentiable_Λ hk g).differentiableOn.analyticOnNhd hU_open
  have habsc : LSeries.abscissaOfAbsConv c ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ by
      have := hconv (y : ℂ) (by simpa using hy)
      exact this
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    intro s hs
    have hs_re : (3 / 2 : ℝ) < s.re := hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) ^ (-z)) s := by
      have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
      exact (differentiableAt_id.neg).const_cpow (Or.inl hne)
    have h2 : DifferentiableAt ℂ Complex.Gamma s := by
      refine Complex.differentiableAt_Gamma s fun m hm ↦ ?_
      have hre := congr_arg Complex.re hm
      simp at hre
      linarith
    have h3 : DifferentiableAt ℂ (LSeries c) s := by
      have hlt : LSeries.abscissaOfAbsConv c < (s.re : EReal) :=
        lt_of_le_of_lt habsc (by exact_mod_cast hs_re)
      exact (LSeries_hasDerivAt hlt).differentiableAt
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hrhs_an : AnalyticOnNhd ℂ rhs U := hrhs_diff.analyticOnNhd hU_open
  have hz0 : (3 : ℂ) ∈ U := by change (3 / 2 : ℝ) < (3 : ℂ).re; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), ModularForm.Λ hk g z = rhs z := by
    have hopen2 : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem2 : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by change (2 : ℝ) < (3 : ℂ).re; norm_num
    have hev : ∀ᶠ z in 𝓝 (3 : ℂ), ModularForm.Λ hk g z = rhs z := by
      filter_upwards [hopen2.mem_nhds hmem2] with z hz
      exact cuspForm_Λ_eq_on_gt_two g hwidth hcoeff hz
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  intro s hs
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_preconn hz0 hfreq hs

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H1 := by
  intro hconv hmod E hE
  refine ⟨@hconv E hE, fun r ↦ ?_⟩
  set r' : ℚ := r - ⌊r⌋ with hr'
  have h0 : 0 ≤ r' := Int.fract_nonneg r
  have h1 : r' < 1 := Int.fract_lt_one r
  obtain ⟨Γ, hΓ, g, hwidth, hcoeff⟩ := @hmod E hE r' h0 h1
  have hk : (0 : ℤ) < 2 := by norm_num
  refine ⟨ModularForm.Λ hk g, CuspForm.differentiable_Λ hk g, cuspForm_strip_bound g, fun s hs ↦ ?_⟩
  have heq_r' := eq_on_halfPlane_of_cuspForm g hwidth hcoeff
    (fun z hz ↦ summable_twist_of_summable (@hconv E hE z hz)) s hs
  rw [heq_r']
  have hr : r = r' + (⌊r⌋ : ℤ) := by rw [hr']; ring
  congr 3
  funext n
  rw [hr, exp_twist_int_shift]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R3
