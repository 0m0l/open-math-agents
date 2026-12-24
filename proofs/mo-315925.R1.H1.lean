import OMAReductions.R_mo_315925_R1
import Mathlib

-- Proof of mo-315925.R1.H1
-- Credit: @zebramaster

/-!
# Erdős–Turán Upper Bound on Roots of `{0, 1}`-Polynomials Near `exp(2 π i / n)`

We prove `OMA.R_mo_315925_R1.H1` with universal constant `C₁ = 40`.

Given a nonzero `{0, 1}`-polynomial `f` of degree `< n` (`n >= 3` prime) and `1 / n <= r <= 1 / 2`:
1. We factor out the maximal power of `X` and rotate by `ζ = exp(2 π i / n)` to obtain a monic
   polynomial `P` of degree `d < n` with `‖P.eval 0‖ = 1` and `‖P.eval z‖ <= n` for `‖z‖ <= 1`,
   whose roots in `‖1 - α‖ < r` biject with those of `f` in `‖ζ - w‖ < r`.
2. Using the 1D Mean Value Theorem on finite logarithmic partial sums `∑_{s=1}^N u^s / s` and
   discrete orthogonality over `L`-th roots of unity (`L -> ∞`, then `t -> 1⁻`), we establish
   without any measure theory or contour integrals:
   - Jensen's bound: `∑_{α ∈ P.roots} log(max 1 ‖α‖) <= log n`,
   - Cosine-sum bound: `∑_{α ∈ P.roots} cos(k * arg α) <= 4 * k * log n` for every `k >= 1`.
3. Summing the Fejér kernel `K_M(φ) = (1 / M) * ‖∑_{j < M} exp(i j φ)‖^2` over all roots of `P`
   with `M = min ⌊1 / (2 r)⌋₊ ⌈√(n / log n)⌉₊` yields `(M / 4) * N <= d + 4 * M^2 * log n`,
   giving `N <= 40 * (n * r + √(n * log n))`.
-/

namespace OMA.P_mo_315925_R1_H1

open Polynomial Filter Topology
open scoped Classical

/- Section 1: Finite partial-sum logarithm approximation via 1D MVT -/

private noncomputable def logPartial (N : ℕ) (u : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, u ^ (s + 1) / ((s + 1 : ℕ) : ℂ)

private lemma norm_logPartial_le (N : ℕ) {u : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hu : ‖u‖ ≤ ρ) :
    ‖logPartial N u‖ ≤ ρ / (1 - ρ) := by
  have h1 : ‖logPartial N u‖ ≤ ∑ s ∈ Finset.range N, ρ ^ (s + 1) := by
    calc ‖logPartial N u‖
        ≤ ∑ s ∈ Finset.range N, ‖u ^ (s + 1) / ((s + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range N, ρ ^ (s + 1) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          rw [norm_div, norm_pow, Complex.norm_natCast]
          have hs1 : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.succ_pos s
          calc ‖u‖ ^ (s + 1) / ((s + 1 : ℕ) : ℝ)
              ≤ ‖u‖ ^ (s + 1) / 1 := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg u) _) zero_lt_one hs1
            _ = ‖u‖ ^ (s + 1) := div_one _
            _ ≤ ρ ^ (s + 1) := pow_le_pow_left₀ (norm_nonneg u) hu _
  have hgeom : ∑ s ∈ Finset.range N, ρ ^ (s + 1) = ρ * (1 - ρ ^ N) / (1 - ρ) := by
    have hfactor : ∑ s ∈ Finset.range N, ρ ^ (s + 1) = ρ * ∑ s ∈ Finset.range N, ρ ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => by rw [pow_succ'])
    rw [hfactor, geom_sum_eq (ne_of_lt hρ1)]
    have hne : 1 - ρ ≠ 0 := by linarith
    have hne' : ρ - 1 ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  have hρN : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  have h1m : 0 < 1 - ρ := by linarith
  calc ‖logPartial N u‖
      ≤ ρ * (1 - ρ ^ N) / (1 - ρ) := hgeom ▸ h1
    _ ≤ ρ * 1 / (1 - ρ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt h1m)
        nlinarith
    _ = ρ / (1 - ρ) := by rw [mul_one]

private lemma hasDerivAt_logPartial_complex (N : ℕ) (u z : ℂ) :
    HasDerivAt (fun w : ℂ => logPartial N (w * u))
      (∑ s ∈ Finset.range N, u * (z * u) ^ s) z := by
  have hterm : ∀ s ∈ Finset.range N,
      HasDerivAt (fun w : ℂ => (w * u) ^ (s + 1) / ((s + 1 : ℕ) : ℂ))
        (u * (z * u) ^ s) z := by
    intro s _
    have h1 : HasDerivAt (fun w : ℂ => w * u) u z := by
      simpa [one_mul] using (hasDerivAt_id z).mul_const u
    have h2 : HasDerivAt (fun w : ℂ => (w * u) ^ (s + 1))
        (((s + 1 : ℕ) : ℂ) * (z * u) ^ s * u) z := by
      simpa using h1.fun_pow (s + 1)
    have h3 := h2.div_const ((s + 1 : ℕ) : ℂ)
    have hne : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    have heq : (((s + 1 : ℕ) : ℂ) * (z * u) ^ s * u) / ((s + 1 : ℕ) : ℂ) = u * (z * u) ^ s := by
      rw [mul_assoc, mul_comm ((s + 1 : ℕ) : ℂ), mul_div_cancel_right₀ _ hne, mul_comm]
    rwa [heq] at h3
  simpa only [logPartial] using HasDerivAt.fun_sum hterm

private lemma norm_one_sub_mul_exp_logPartial_sub_one_le (N : ℕ) {u : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ) :
    ‖(1 - u) * Complex.exp (logPartial N u) - 1‖ ≤ ρ ^ (N + 1) * Real.exp (ρ / (1 - ρ)) := by
  let H : ℂ → ℂ := fun z => (1 - z * u) * Complex.exp (logPartial N (z * u))
  let h : ℝ → ℂ := fun t => H (t : ℂ)
  let C : ℝ := ρ ^ (N + 1) * Real.exp (ρ / (1 - ρ))
  have hderivC : ∀ z : ℂ, HasDerivAt H
      (-u * (z * u) ^ N * Complex.exp (logPartial N (z * u))) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w * u) (-u) z := by
      have hm : HasDerivAt (fun w : ℂ => w * u) u z := by
        simpa [one_mul] using (hasDerivAt_id z).mul_const u
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hm
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (logPartial N (w * u)))
        (Complex.exp (logPartial N (z * u)) *
          ∑ s ∈ Finset.range N, u * (z * u) ^ s) z :=
      (hasDerivAt_logPartial_complex N u z).cexp
    have hprod := h1.fun_mul h2
    have hgeom : (1 - z * u) * ∑ s ∈ Finset.range N, (z * u) ^ s = 1 - (z * u) ^ N := by
      have := geom_sum_mul_neg (z * u) N
      linear_combination this
    have hpull : ∑ s ∈ Finset.range N, u * (z * u) ^ s =
        u * ∑ s ∈ Finset.range N, (z * u) ^ s := by
      rw [Finset.mul_sum]
    have hval : (-u) * Complex.exp (logPartial N (z * u)) +
        (1 - z * u) * (Complex.exp (logPartial N (z * u)) * ∑ s ∈ Finset.range N, u * (z * u) ^ s) =
        -u * (z * u) ^ N * Complex.exp (logPartial N (z * u)) := by
      rw [hpull]
      linear_combination u * Complex.exp (logPartial N (z * u)) * hgeom
    rw [hval] at hprod
    exact hprod
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (-u * ((t : ℂ) * u) ^ N * Complex.exp (logPartial N ((t : ℂ) * u))) t :=
    fun t => (hderivC (t : ℂ)).comp_ofReal
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-u * ((t : ℂ) * u) ^ N * Complex.exp (logPartial N ((t : ℂ) * u))‖ ≤ C := by
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖u‖ ≤ 1 * ρ := mul_le_mul ht.2 hu (norm_nonneg u) zero_le_one
        _ = ρ := one_mul ρ
    have hexp : ‖Complex.exp (logPartial N ((t : ℂ) * u))‖ ≤ Real.exp (ρ / (1 - ρ)) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (logPartial N ((t : ℂ) * u)).re
          ≤ ‖logPartial N ((t : ℂ) * u)‖ := Complex.re_le_norm _
        _ ≤ ρ / (1 - ρ) := norm_logPartial_le N hρ0 hρ1 htu
    have hpre : ‖-u * ((t : ℂ) * u) ^ N‖ ≤ ρ ^ (N + 1) := by
      rw [norm_mul, norm_neg, norm_pow, pow_succ']
      exact mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) htu N) (pow_nonneg (norm_nonneg _) N) hρ0
    rw [norm_mul]
    exact mul_le_mul hpre hexp (norm_nonneg _) (pow_nonneg hρ0 (N + 1))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun t => -u * ((t : ℂ) * u) ^ N * Complex.exp (logPartial N ((t : ℂ) * u)))
    (s := Set.Icc (0 : ℝ) 1) (C := C)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : h 0 = 1 := by
    simp [h, H, logPartial]
  have h1 : h 1 = (1 - u) * Complex.exp (logPartial N u) := by
    simp [h, H]
  rw [h1, h0] at hmvt
  simpa [C] using hmvt

private lemma abs_log_norm_one_sub_add_re_logPartial_le (N : ℕ) {u : ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ)
    (hδ : ρ ^ (N + 1) * Real.exp (ρ / (1 - ρ)) ≤ 1 / 2) :
    |Real.log ‖1 - u‖ + (logPartial N u).re| ≤ 2 * (ρ ^ (N + 1) * Real.exp (ρ / (1 - ρ))) := by
  set δ : ℝ := ρ ^ (N + 1) * Real.exp (ρ / (1 - ρ))
  have hδ0 : 0 ≤ δ := mul_nonneg (pow_nonneg hρ0 _) (le_of_lt (Real.exp_pos _))
  have hdist := norm_one_sub_mul_exp_logPartial_sub_one_le N hρ0 hρ1 hu
  set w : ℂ := (1 - u) * Complex.exp (logPartial N u)
  have hw_norm : ‖w‖ = ‖1 - u‖ * Real.exp (logPartial N u).re := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_exp]
  have hw_hi : ‖w‖ ≤ 1 + δ := by
    have h1 : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
    simp only [norm_one] at h1
    linarith
  have hw_lo : 1 - δ ≤ ‖w‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have h1mu_pos : 0 < ‖1 - u‖ := by
    have hne : 1 - u ≠ 0 := by
      intro h0
      have hw0 : w = 0 := by simp [w, h0]
      rw [hw0, norm_zero] at hw_lo
      linarith
    exact norm_pos_iff.mpr hne
  have hlog_eq : Real.log ‖w‖ = Real.log ‖1 - u‖ + (logPartial N u).re := by
    rw [hw_norm, Real.log_mul (ne_of_gt h1mu_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [← hlog_eq, abs_le]
  constructor
  · have h1m_pos : 0 < 1 - δ := by linarith
    have h1p_pos : 0 < 1 + 2 * δ := by linarith
    have hinv_le : (1 + 2 * δ)⁻¹ ≤ 1 - δ := by
      rw [inv_le_iff_one_le_mul₀ h1p_pos]
      nlinarith
    have hlog1 : -(2 * δ) ≤ Real.log ((1 + 2 * δ)⁻¹) := by
      rw [Real.log_inv]
      have hle := Real.log_le_sub_one_of_pos h1p_pos
      linarith
    have hlog2 : Real.log ((1 + 2 * δ)⁻¹) ≤ Real.log ‖w‖ :=
      Real.log_le_log (inv_pos.mpr h1p_pos) (le_trans hinv_le hw_lo)
    linarith
  · have hlog1 : Real.log ‖w‖ ≤ Real.log (1 + δ) := Real.log_le_log hw_pos hw_hi
    have hlog2 : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ)
      linarith
    linarith

/- Section 2: Single-factor logarithmic expansion on |z| = t -/

private lemma re_logPartial_mul_exp (N : ℕ) (r ψ : ℝ) :
    (logPartial N ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))).re =
      ∑ s ∈ Finset.range N, r ^ (s + 1) / ((s + 1 : ℕ) : ℝ) * Real.cos (((s + 1 : ℕ) : ℝ) * ψ) := by
  unfold logPartial
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : (((r : ℂ) ^ (s + 1) * Complex.exp (((s + 1 : ℕ) : ℂ) * ((ψ : ℂ) * Complex.I))) /
      ((s + 1 : ℕ) : ℂ)) =
      (((r ^ (s + 1) / ((s + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (((((s + 1 : ℕ) : ℝ) * ψ : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    ring_nf
  rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma abs_log_norm_sub_approx (N : ℕ) {t : ℝ} (ht : 0 < t) {α : ℂ}
    (hα0 : α ≠ 0) (hαt : ‖α‖ ≠ t) (θ : ℝ)
    (hδ : (min (‖α‖ / t) (t / ‖α‖)) ^ (N + 1) *
      Real.exp (min (‖α‖ / t) (t / ‖α‖) / (1 - min (‖α‖ / t) (t / ‖α‖))) ≤ 1 / 2) :
    |Real.log ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖ -
      (Real.log (max t ‖α‖) -
        ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
          Real.cos (((s + 1 : ℕ) : ℝ) * (θ - Complex.arg α)))| ≤
      2 * ((min (‖α‖ / t) (t / ‖α‖)) ^ (N + 1) *
        Real.exp (min (‖α‖ / t) (t / ‖α‖) / (1 - min (‖α‖ / t) (t / ‖α‖)))) := by
  set lam : ℝ := min (‖α‖ / t) (t / ‖α‖)
  set φ : ℝ := Complex.arg α
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hpolar : α = (‖α‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I α).symm
  have hlam0 : 0 ≤ lam := le_min (div_nonneg (le_of_lt hαn) (le_of_lt ht))
    (div_nonneg (le_of_lt ht) (le_of_lt hαn))
  rcases lt_or_gt_of_ne hαt with hlt | hgt
  · have hlam_eq : lam = ‖α‖ / t := by
      dsimp only [lam]
      refine min_eq_left ?_
      have h1 : ‖α‖ / t < 1 := (div_lt_one ht).mpr hlt
      have h2 : 1 < t / ‖α‖ := (one_lt_div hαn).mpr hlt
      linarith
    have hlam1 : lam < 1 := by rw [hlam_eq]; exact (div_lt_one ht).mpr hlt
    have hmax_eq : max t ‖α‖ = t := max_eq_left (le_of_lt hlt)
    let u : ℂ := (lam : ℂ) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = lam := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α =
        (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (1 - u) := by
      have h1 : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u = α := by
        have hmul : (t : ℂ) * (lam : ℂ) = (‖α‖ : ℂ) := by
          rw [hlam_eq]
          push_cast
          field_simp [ne_of_gt ht]
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * u
            = ((t : ℂ) * (lam : ℂ)) *
                (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I)) := by
                dsimp only [u]; ring
          _ = (‖α‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rw [hmul, hexp]
          _ = α := hpolar.symm
      rw [mul_sub, mul_one, h1]
    have hnorm_fac : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖ = t * ‖1 - u‖ := by
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1mu_pos : 0 < ‖1 - u‖ := by
      have : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
      linarith
    have hlog_fac : Real.log ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖ =
        Real.log (max t ‖α‖) + Real.log ‖1 - u‖ := by
      rw [hnorm_fac, hmax_eq, Real.log_mul (ne_of_gt ht) (ne_of_gt h1mu_pos)]
    have hre_eq : (logPartial N u).re =
        ∑ s ∈ Finset.range N, lam ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
          Real.cos (((s + 1 : ℕ) : ℝ) * (θ - φ)) := by
      rw [re_logPartial_mul_exp]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 1
      have : ((s + 1 : ℕ) : ℝ) * (φ - θ) = -(((s + 1 : ℕ) : ℝ) * (θ - φ)) := by ring
      rw [this, Real.cos_neg]
    have happ := abs_log_norm_one_sub_add_re_logPartial_le N hlam0 hlam1 (le_of_eq hu_norm) hδ
    rw [hlog_fac, ← hre_eq]
    have hsub : Real.log (max t ‖α‖) + Real.log ‖1 - u‖ -
        (Real.log (max t ‖α‖) - (logPartial N u).re) = Real.log ‖1 - u‖ + (logPartial N u).re := by
      ring
    rw [hsub]
    exact happ
  · have hlam_eq : lam = t / ‖α‖ := by
      dsimp only [lam]
      refine min_eq_right ?_
      have h1 : t / ‖α‖ < 1 := (div_lt_one hαn).mpr hgt
      have h2 : 1 < ‖α‖ / t := (one_lt_div ht).mpr hgt
      linarith
    have hlam1 : lam < 1 := by rw [hlam_eq]; exact (div_lt_one hαn).mpr hgt
    have hmax_eq : max t ‖α‖ = ‖α‖ := max_eq_right (le_of_lt hgt)
    let u : ℂ := (lam : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = lam := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α = -α * (1 - u) := by
      have h1 : α * u = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        have hmul : (‖α‖ : ℂ) * (lam : ℂ) = (t : ℂ) := by
          rw [hlam_eq]
          push_cast
          field_simp [ne_of_gt hαn]
        have hexp : Complex.exp ((φ : ℂ) * Complex.I) *
            Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc α * u
            = ((‖α‖ : ℂ) * (lam : ℂ)) *
                (Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)) := by
                conv_lhs => rw [hpolar]
                dsimp only [u]; ring
          _ = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [hmul, hexp]
      rw [neg_mul, mul_sub, mul_one, h1]
      ring
    have hnorm_fac : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖ = ‖α‖ * ‖1 - u‖ := by
      rw [hfac, norm_mul, norm_neg]
    have h1mu_pos : 0 < ‖1 - u‖ := by
      have : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
      linarith
    have hlog_fac : Real.log ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖ =
        Real.log (max t ‖α‖) + Real.log ‖1 - u‖ := by
      rw [hnorm_fac, hmax_eq, Real.log_mul (ne_of_gt hαn) (ne_of_gt h1mu_pos)]
    have hre_eq : (logPartial N u).re =
        ∑ s ∈ Finset.range N, lam ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
          Real.cos (((s + 1 : ℕ) : ℝ) * (θ - φ)) :=
      re_logPartial_mul_exp N lam (θ - φ)
    have happ := abs_log_norm_one_sub_add_re_logPartial_le N hlam0 hlam1 (le_of_eq hu_norm) hδ
    rw [hlog_fac, ← hre_eq]
    have hsub : Real.log (max t ‖α‖) + Real.log ‖1 - u‖ -
        (Real.log (max t ‖α‖) - (logPartial N u).re) = Real.log ‖1 - u‖ + (logPartial N u).re := by
      ring
    rw [hsub]
    exact happ

/- Section 3: Discrete orthogonality over L-th roots of unity -/

private lemma sum_cos_roots_eq_zero {L : ℕ} (hL : 0 < L) {m : ℤ} (hm : ¬ (L : ℤ) ∣ m) (γ : ℝ) :
    ∑ j ∈ Finset.range L, Real.cos (2 * Real.pi * (m : ℝ) * (j : ℝ) / (L : ℝ) + γ) = 0 := by
  let ω : ℂ := Complex.exp (((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨q, hq⟩ := h1
    have hq' : (2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) = (q : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hq
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul] at him
      simpa using him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
    have hmR : (m : ℝ) = (q : ℝ) * (L : ℝ) := by
      have : (m : ℝ) / (L : ℝ) = (q : ℝ) := by
        have h2 : 2 * Real.pi * ((m : ℝ) / (L : ℝ)) = 2 * Real.pi * (q : ℝ) := by
          rw [← mul_div_assoc, hq']; ring
        exact mul_left_cancel₀ hpi h2
      exact (div_eq_iff hLR).mp this
    have hmZ : m = q * (L : ℤ) := by exact_mod_cast hmR
    exact hm ⟨q, by linarith⟩
  have hωL : ω ^ L = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hLR : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
    have harg : (L : ℂ) * (((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hLR]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hsumC : ∑ j ∈ Finset.range L, ω ^ j = 0 := by
    rw [geom_sum_eq hω_ne, hωL, sub_self, zero_div]
  have hrot : (Complex.exp ((γ : ℂ) * Complex.I) * ∑ j ∈ Finset.range L, ω ^ j).re = 0 := by
    rw [hsumC, mul_zero, Complex.zero_re]
  rw [Finset.mul_sum, Complex.re_sum] at hrot
  convert hrot using 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [ω]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have harg : (γ : ℂ) * Complex.I +
      (j : ℂ) * (((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (m : ℝ) * (j : ℝ) / (L : ℝ) + γ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma avg_cos_zero {L s : ℕ} (hs1 : 1 ≤ s) (hsL : s < L) (φ : ℝ) :
    ∑ j ∈ Finset.range L, Real.cos ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ)) = 0 := by
  have hndvd : ¬ (L : ℤ) ∣ (s : ℤ) := by
    rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hq_ge : 1 ≤ q := by omega
    nlinarith
  have h := sum_cos_roots_eq_zero (by omega : 0 < L) hndvd (-((s : ℝ) * φ))
  convert h using 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  push_cast
  ring

private lemma avg_one_add_cos_mul_cos {L k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsk : s + k < L)
    (ψ φ : ℝ) :
    ∑ j ∈ Finset.range L,
      (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + ψ)) *
        Real.cos ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ)) =
      if s = k then (L : ℝ) / 2 * Real.cos ((k : ℝ) * φ + ψ) else 0 := by
  have hL : 0 < L := by omega
  have hsplit : ∀ j : ℕ,
      (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + ψ)) *
        Real.cos ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ)) =
      Real.cos ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ)) +
      (1 / 2) * Real.cos (2 * Real.pi * (((s + k : ℕ) : ℤ) : ℝ) * (j : ℝ) / (L : ℝ) +
        (ψ - (s : ℝ) * φ)) +
      (1 / 2) * Real.cos (2 * Real.pi * (((s : ℤ) - (k : ℤ)) : ℝ) * (j : ℝ) / (L : ℝ) +
        (-ψ - (s : ℝ) * φ)) := by
    intro j
    have hprod := Real.two_mul_cos_mul_cos
      ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ))
      ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + ψ)
    have hA : (s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ) +
        ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + ψ) =
        2 * Real.pi * (((s + k : ℕ) : ℤ) : ℝ) * (j : ℝ) / (L : ℝ) + (ψ - (s : ℝ) * φ) := by
      push_cast; ring
    have hB : (s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ) -
        ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + ψ) =
        2 * Real.pi * (((s : ℤ) - (k : ℤ)) : ℝ) * (j : ℝ) / (L : ℝ) + (-ψ - (s : ℝ) * φ) := by
      push_cast; ring
    rw [hA, hB] at hprod
    linarith
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range L, Real.cos ((s : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - φ)) = 0 :=
    avg_cos_zero hs (by omega) φ
  have h2 : ∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (((s + k : ℕ) : ℤ) : ℝ) * (j : ℝ) / (L : ℝ) + (ψ - (s : ℝ) * φ)) = 0 := by
    apply sum_cos_roots_eq_zero hL
    rintro ⟨q, hq⟩
    have hpos : (0 : ℤ) < ((s + k : ℕ) : ℤ) := by omega
    have hlt : ((s + k : ℕ) : ℤ) < (L : ℤ) := by omega
    have hq_pos : 0 < q := by nlinarith
    nlinarith
  rw [h1, h2, mul_zero, zero_add, zero_add]
  by_cases hEq : s = k
  · rw [if_pos hEq]
    subst hEq
    have hconst : ∀ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (((s : ℤ) - (s : ℤ)) : ℝ) * (j : ℝ) / (L : ℝ) +
          (-ψ - (s : ℝ) * φ)) = Real.cos ((s : ℝ) * φ + ψ) := by
      intro j _
      have harg : 2 * Real.pi * (((s : ℤ) - (s : ℤ)) : ℝ) * (j : ℝ) / (L : ℝ) +
          (-ψ - (s : ℝ) * φ) = -((s : ℝ) * φ + ψ) := by ring
      rw [harg, Real.cos_neg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · rw [if_neg hEq]
    have h3 : ∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * (((s : ℤ) - (k : ℤ)) : ℝ) * (j : ℝ) / (L : ℝ) +
          (-ψ - (s : ℝ) * φ)) = 0 := by
      have hndvd : ¬ (L : ℤ) ∣ ((s : ℤ) - (k : ℤ)) := by
        rintro ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; subst h0; omega
        have hqabs : 1 ≤ |q| := Int.one_le_abs hq0
        have hdiff : |(s : ℤ) - (k : ℤ)| < (L : ℤ) := by
          rw [abs_lt]; omega
        have habs : |(s : ℤ) - (k : ℤ)| = (L : ℤ) * |q| := by
          rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (L : ℤ))]
        nlinarith
      simpa using sum_cos_roots_eq_zero (m := (s : ℤ) - (k : ℤ)) hL hndvd (-ψ - (s : ℝ) * φ)
    rw [h3, mul_zero]

/- Section 4: Jensen and cosine-sum bounds for monic polynomials -/

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma monic_eval_eq_prod_roots (P : Polynomial ℂ) (hP : P.Monic) (z : ℂ) :
    P.eval z = (P.roots.map (fun α => z - α)).prod := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hfac := hsplit.eq_prod_roots_of_monic hP
  conv_lhs => rw [hfac]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext α
  simp

private lemma sum_log_norm_roots_eq_zero (P : Polynomial ℂ) (hP : P.Monic) (h0 : ‖P.eval 0‖ = 1) :
    (P.roots.map (fun α => Real.log ‖α‖)).sum = 0 := by
  have hprod : (P.roots.map (fun α => ‖α‖)).prod = 1 := by
    have hev := monic_eval_eq_prod_roots P hP 0
    have hn := congrArg norm hev
    rw [h0, norm_multiset_prod, Multiset.map_map] at hn
    have hmap : Multiset.map (norm ∘ fun α : ℂ => 0 - α) P.roots =
        Multiset.map (fun α : ℂ => ‖α‖) P.roots := by
      refine Multiset.map_congr rfl (fun α _ => ?_)
      simp
    rw [hmap] at hn
    exact hn.symm
  have hne : ∀ α ∈ P.roots, ‖α‖ ≠ 0 := by
    intro α hα hα0
    have h0mem : (0 : ℝ) ∈ P.roots.map (fun α => ‖α‖) :=
      Multiset.mem_map.mpr ⟨α, hα, hα0⟩
    have hprod0 := Multiset.prod_eq_zero h0mem
    linarith
  have hlog : Real.log (P.roots.map (fun α => ‖α‖)).prod =
      (P.roots.map (fun α => Real.log ‖α‖)).sum := by
    have h := Real.log_multiset_prod (s := P.roots.map (fun α => ‖α‖)) (by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
      exact hne α hα)
    rw [Multiset.map_map] at h
    exact h
  rw [← hlog, hprod, Real.log_one]

private lemma jensen_and_cos_sum_fixed_t {P : Polynomial ℂ} (hP : P.Monic) (h0 : ‖P.eval 0‖ = 1)
    {M : ℝ} (_hM1 : 1 ≤ M) (hMbnd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ M)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (havoid : ∀ α ∈ P.roots, ‖α‖ ≠ t) :
    (P.roots.map (fun α => Real.log (max t ‖α‖))).sum ≤ Real.log M ∧
    ∀ k : ℕ, 1 ≤ k →
      (P.roots.map (fun α =>
        (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
        2 * (k : ℝ) * (Real.log M - (P.roots.map (fun α => Real.log (max t ‖α‖))).sum) := by
  have hα_ne : ∀ α ∈ P.roots, α ≠ 0 := by
    intro α hα hα0
    have hev := monic_eval_eq_prod_roots P hP 0
    rw [hα0] at hα
    have h0mem : (0 : ℂ) ∈ P.roots.map (fun a => (0 : ℂ) - a) :=
      Multiset.mem_map.mpr ⟨0, hα, by simp⟩
    rw [Multiset.prod_eq_zero h0mem] at hev
    rw [hev, norm_zero] at h0
    norm_num at h0
  have hlog_eval : ∀ θ : ℝ,
      Real.log ‖P.eval ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖)).sum := by
    intro θ
    rw [monic_eval_eq_prod_roots P hP, norm_multiset_prod, Multiset.map_map]
    have h := Real.log_multiset_prod
      (s := P.roots.map (fun α => ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖)) (by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
        refine ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
        intro hEq
        have hn := congrArg norm hEq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn
        exact havoid α hα hn.symm)
    rw [Multiset.map_map] at h
    exact h
  have hlog_le : ∀ θ : ℝ,
      (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - α‖)).sum ≤
        Real.log M := by
    intro θ
    rw [← hlog_eval θ]
    have hzt : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_of_lt ht1
    have hp_pos : 0 < ‖P.eval ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      rw [monic_eval_eq_prod_roots P hP, norm_multiset_prod, Multiset.map_map]
      refine Multiset.prod_pos (fun x hx => ?_)
      rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
      refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      intro hEq
      have hn := congrArg norm hEq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      exact havoid α hα hn.symm
    exact Real.log_le_log hp_pos (hMbnd _ hzt)
  have hlam_lt : ∀ α ∈ P.roots, min (‖α‖ / t) (t / ‖α‖) < 1 := by
    intro α hα
    have hαn : 0 < ‖α‖ := norm_pos_iff.mpr (hα_ne α hα)
    rcases lt_or_gt_of_ne (havoid α hα) with hlt | hgt
    · exact lt_of_le_of_lt (min_le_left _ _) ((div_lt_one ht0).mpr hlt)
    · exact lt_of_le_of_lt (min_le_right _ _) ((div_lt_one hαn).mpr hgt)
  have hlam_nonneg : ∀ α ∈ P.roots, 0 ≤ min (‖α‖ / t) (t / ‖α‖) := by
    intro α hα
    have hαn : 0 < ‖α‖ := norm_pos_iff.mpr (hα_ne α hα)
    exact le_min (div_nonneg (le_of_lt hαn) (le_of_lt ht0))
      (div_nonneg (le_of_lt ht0) (le_of_lt hαn))
  let err (N : ℕ) (α : ℂ) : ℝ :=
    let lam := min (‖α‖ / t) (t / ‖α‖)
    lam ^ (N + 1) * Real.exp (lam / (1 - lam))
  have herr_tendsto : ∀ α ∈ P.roots, Tendsto (fun N : ℕ => err N α) atTop (nhds 0) := by
    intro α hα
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (hlam_nonneg α hα) (hlam_lt α hα)
    have hpow1 : Tendsto (fun N : ℕ => (min (‖α‖ / t) (t / ‖α‖)) ^ (N + 1)) atTop (nhds 0) :=
      hpow.comp (tendsto_add_atTop_nat 1)
    simpa using hpow1.mul_const (Real.exp (min (‖α‖ / t) (t / ‖α‖) / (1 - min (‖α‖ / t) (t / ‖α‖))))
  have hsum_err_tendsto :
      Tendsto (fun N : ℕ => (P.roots.map (err N)).sum) atTop (nhds 0) := by
    have hlist : ∀ l : List ℂ, (∀ α ∈ l, Tendsto (fun N : ℕ => err N α) atTop (nhds 0)) →
        Tendsto (fun N : ℕ => (l.map (err N)).sum) atTop (nhds 0) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        simpa using (hl a (by simp)).add (ih (fun x hx => hl x (by simp [hx])))
    rcases Quotient.exists_rep P.roots with ⟨l, hl⟩
    have hl' : P.roots = (l : Multiset ℂ) := hl.symm
    rw [hl']
    simpa using hlist l (fun α hα => herr_tendsto α (by rw [hl']; exact hα))
  have hevent_half : ∀ᶠ N : ℕ in atTop, ∀ α ∈ P.roots, err N α ≤ 1 / 2 := by
    have h1 : ∀ α ∈ P.roots, ∀ᶠ N : ℕ in atTop, err N α ≤ 1 / 2 := by
      intro α hα
      exact (herr_tendsto α hα).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hlist : ∀ l : List ℂ, (∀ α ∈ l, ∀ᶠ N : ℕ in atTop, err N α ≤ 1 / 2) →
        ∀ᶠ N : ℕ in atTop, ∀ α ∈ l, err N α ≤ 1 / 2 := by
      intro l
      induction l with
      | nil => intro _; exact Eventually.of_forall (fun _ _ h => by simp at h)
      | cons a as ih =>
        intro hl
        filter_upwards [hl a (by simp), ih (fun x hx => hl x (by simp [hx]))] with N ha has α hα
        rcases List.mem_cons.mp hα with rfl | hmem
        · exact ha
        · exact has α hmem
    rcases Quotient.exists_rep P.roots with ⟨l, hl⟩
    have hl' : P.roots = (l : Multiset ℂ) := hl.symm
    rw [hl']
    simpa using hlist l (fun α hα => h1 α (by rw [hl']; exact hα))
  constructor
  · -- Part 1: Jensen bound
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hev_eps : ∀ᶠ N : ℕ in atTop, (P.roots.map (err N)).sum < ε / 2 :=
      hsum_err_tendsto.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN1, hNhalf, hNeps⟩ :=
      ((eventually_ge_atTop 1).and (hevent_half.and hev_eps)).exists
    let L : ℕ := N + 1
    have hLpos : 0 < L := by omega
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
    have havg_le : (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
        (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
          (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum ≤
        Real.log M := by
      calc (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum
          ≤ (1 / (L : ℝ)) * ∑ _j ∈ Finset.range L, Real.log M := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hlog_le _))
                (by positivity)
        _ = Real.log M := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [ne_of_gt hLR]
    have halpha_avg : ∀ α ∈ P.roots,
        Real.log (max t ‖α‖) - 2 * err N α ≤
          (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖ := by
      intro α hα
      have hpt : ∀ j ∈ Finset.range L,
          Real.log (max t ‖α‖) -
            (∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
              Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α))) -
            2 * err N α ≤
          Real.log ‖(t : ℂ) * Complex.exp
            (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖ := by
        intro j _
        have happ := abs_log_norm_sub_approx N ht0 (hα_ne α hα) (havoid α hα)
          (2 * Real.pi * (j : ℝ) / (L : ℝ)) (hNhalf α hα)
        rw [abs_le] at happ
        linarith
      have hsum := Finset.sum_le_sum hpt
      have hcos_zero :
          ∑ j ∈ Finset.range L, ∑ s ∈ Finset.range N,
            (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
              Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun s hs => ?_)
        rw [← Finset.mul_sum]
        have hsL : s + 1 < L := by
          have := Finset.mem_range.mp hs
          omega
        rw [avg_cos_zero (by omega) hsL (Complex.arg α), mul_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcos_zero, sub_zero,
        Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
      have hsimp : 1 / (L : ℝ) * ((L : ℝ) * Real.log (max t ‖α‖) - (L : ℝ) * (2 * err N α)) =
          Real.log (max t ‖α‖) - 2 * err N α := by
        field_simp [ne_of_gt hLR]
      linarith
    have hms_sum :
        (P.roots.map (fun α => Real.log (max t ‖α‖) - 2 * err N α)).sum ≤
          (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum := by
      have hcomm :
          (P.roots.map (fun α => (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum =
          (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum := by
        rw [Finset.mul_sum]
        induction P.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, ih]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [← hcomm]
      exact Multiset.sum_map_le_sum_map _ _ halpha_avg
    have hsplit_ms :
        (P.roots.map (fun α => Real.log (max t ‖α‖) - 2 * err N α)).sum =
          (P.roots.map (fun α => Real.log (max t ‖α‖))).sum -
            2 * (P.roots.map (err N)).sum := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    rw [hsplit_ms] at hms_sum
    linarith
  · -- Part 2: Cosine-sum bound for each k >= 1
    intro k hk
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hev_eps : ∀ᶠ N : ℕ in atTop, (P.roots.map (err N)).sum < ε / (8 * (k : ℝ)) :=
      hsum_err_tendsto.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨N, hNk, hNhalf, hNeps⟩ :=
      ((eventually_ge_atTop k).and (hevent_half.and hev_eps)).exists
    let L : ℕ := N + k + 1
    have hLpos : 0 < L := by omega
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
    have hnonneg : 0 ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
        (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
        (Real.log M - (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
          (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => ?_))
      refine mul_nonneg ?_ (sub_nonneg.mpr (hlog_le _))
      have := Real.neg_one_le_cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)
      linarith
    have hweight_avg :
        (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hcos0 : ∑ j ∈ Finset.range L,
          Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi) = 0 := by
        have hndvd : ¬ (L : ℤ) ∣ (k : ℤ) := by
          rintro ⟨q, hq⟩
          have hkZ : (0 : ℤ) < (k : ℤ) := by omega
          have hLt : (k : ℤ) < (L : ℤ) := by omega
          have : 0 < q := by nlinarith
          nlinarith
        have h := sum_cos_roots_eq_zero hLpos hndvd Real.pi
        convert h using 1
        refine Finset.sum_congr rfl (fun j _ => by congr 1; push_cast; ring)
      rw [hcos0, add_zero]
      field_simp [ne_of_gt hLR]
    have halpha_avg : ∀ α ∈ P.roots,
        Real.log (max t ‖α‖) +
          (1 / (2 * (k : ℝ))) * (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α) -
          4 * err N α ≤
        (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖ := by
      intro α hα
      have hpt : ∀ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            (Real.log (max t ‖α‖) -
              ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
                Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α))) -
            4 * err N α ≤
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖ := by
        intro j _
        have happ := abs_log_norm_sub_approx N ht0 (hα_ne α hα) (havoid α hα)
          (2 * Real.pi * (j : ℝ) / (L : ℝ)) (hNhalf α hα)
        rw [abs_le] at happ
        have hw0 : 0 ≤ 1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi) := by
          have := Real.neg_one_le_cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)
          linarith
        have hw2 : 1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi) ≤ 2 := by
          have := Real.cos_le_one ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)
          linarith
        have herr0 : 0 ≤ err N α := mul_nonneg (pow_nonneg (hlam_nonneg α hα) _)
          (le_of_lt (Real.exp_pos _))
        nlinarith
      have hsum := Finset.sum_le_sum hpt
      have hcos_eval :
          ∑ j ∈ Finset.range L,
            (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
              Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α)) =
          -((L : ℝ) / (2 * (k : ℝ)) * (min (‖α‖ / t) (t / ‖α‖)) ^ k *
            Real.cos ((k : ℝ) * Complex.arg α)) := by
        have hswap :
            ∑ j ∈ Finset.range L,
              (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
              ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
                Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α)) =
            ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.range L,
                (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
                  Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hswap]
        have hterm : ∀ s ∈ Finset.range N,
            (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.range L,
                (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
                  Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α)) =
            if s = k - 1 then
              -((L : ℝ) / (2 * (k : ℝ)) * (min (‖α‖ / t) (t / ‖α‖)) ^ k *
                Real.cos ((k : ℝ) * Complex.arg α))
            else 0 := by
          intro s hs
          have hsN : s < N := Finset.mem_range.mp hs
          rw [avg_one_add_cos_mul_cos hk (by omega) (by omega : s + 1 + k < L) Real.pi (Complex.arg α)]
          by_cases hsk : s = k - 1
          · have hs1k : s + 1 = k := by omega
            rw [if_pos hsk, if_pos hs1k, Real.cos_add_pi]
            have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hs1k]
            field_simp [hkR]
          · have hs1k : s + 1 ≠ k := by omega
            rw [if_neg hsk, if_neg hs1k, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hmem : k - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [if_pos hmem]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))
      have hLHS :
          1 / (L : ℝ) * ∑ j ∈ Finset.range L,
            ((1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
              (Real.log (max t ‖α‖) -
                ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
                  Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α))) -
              4 * err N α) =
          Real.log (max t ‖α‖) +
            (1 / (2 * (k : ℝ))) * (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α) -
            4 * err N α := by
        have hstep1 :
            ∑ j ∈ Finset.range L,
              ((1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
                (Real.log (max t ‖α‖) -
                  ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
                    Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α))) -
                4 * err N α) =
            (∑ j ∈ Finset.range L,
              (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi))) *
                Real.log (max t ‖α‖) -
            (∑ j ∈ Finset.range L,
              (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
                ∑ s ∈ Finset.range N, (min (‖α‖ / t) (t / ‖α‖)) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) *
                  Real.cos (((s + 1 : ℕ) : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ) - Complex.arg α))) -
            (L : ℝ) * (4 * err N α) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hstep1, hcos_eval]
        have hwa : ∑ j ∈ Finset.range L,
            (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) = (L : ℝ) := by
          have h := congrArg (fun x => (L : ℝ) * x) hweight_avg
          rw [← mul_assoc] at h
          have h1 : (L : ℝ) * (1 / (L : ℝ)) = 1 := by field_simp [ne_of_gt hLR]
          rw [h1, one_mul, mul_one] at h
          exact h
        rw [hwa]
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [ne_of_gt hLR, hkR]
        ring
      linarith
    have hsplit_nonneg :
        (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum ≤
        Real.log M := by
      have heq :
          (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            (Real.log M - (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum) =
          Real.log M -
          (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub]
        have h1 : 1 / (L : ℝ) *
            ((∑ j ∈ Finset.range L,
              (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi))) * Real.log M) =
            Real.log M := by
          rw [← mul_assoc, hweight_avg, one_mul]
        rw [h1]
      linarith
    have hcomm :
        (P.roots.map (fun α => (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum =
        (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          (1 + Real.cos ((k : ℝ) * (2 * Real.pi * (j : ℝ) / (L : ℝ)) + Real.pi)) *
            (P.roots.map (fun α => Real.log ‖(t : ℂ) * Complex.exp
              (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) - α‖)).sum := by
      rw [Finset.mul_sum]
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    have hms_le := Multiset.sum_map_le_sum_map _ _ halpha_avg
    have hms_split :
        (P.roots.map (fun α => Real.log (max t ‖α‖) +
          (1 / (2 * (k : ℝ))) * (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α) -
          4 * err N α)).sum =
        (P.roots.map (fun α => Real.log (max t ‖α‖))).sum +
          (1 / (2 * (k : ℝ))) * (P.roots.map (fun α =>
            (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum -
          4 * (P.roots.map (err N)).sum := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    rw [hcomm] at hms_le
    rw [hms_split] at hms_le
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hcomb : (1 / (2 * (k : ℝ))) * (P.roots.map (fun α =>
        (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
        (Real.log M - (P.roots.map (fun α => Real.log (max t ‖α‖))).sum) +
          4 * (P.roots.map (err N)).sum := by linarith
    have hmul2k := mul_le_mul_of_nonneg_left hcomb (le_of_lt hk_pos)
    have hsimp1 : 2 * (k : ℝ) * ((1 / (2 * (k : ℝ))) * (P.roots.map (fun α =>
        (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum) =
        (P.roots.map (fun α =>
          (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum := by
      field_simp [ne_of_gt hk_pos]
    have h8k : 2 * (k : ℝ) * (4 * (P.roots.map (err N)).sum) < ε := by
      have h1 : 8 * (k : ℝ) * (P.roots.map (err N)).sum < 8 * (k : ℝ) * (ε / (8 * (k : ℝ))) :=
        mul_lt_mul_of_pos_left hNeps (by positivity)
      have h2 : 8 * (k : ℝ) * (ε / (8 * (k : ℝ))) = ε := by
        have : (8 * (k : ℝ)) ≠ 0 := by positivity
        field_simp [this]
      linarith
    linarith

private lemma cos_sum_le_four_mul_k_log {P : Polynomial ℂ} (hP : P.Monic) (h0 : ‖P.eval 0‖ = 1)
    {M : ℝ} (hM1 : 1 ≤ M) (hMbnd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ M) :
    ∀ k : ℕ, 1 ≤ k →
      (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
        4 * (k : ℝ) * Real.log M := by
  have hα_ne : ∀ α ∈ P.roots, α ≠ 0 := by
    intro α hα hα0
    have hev := monic_eval_eq_prod_roots P hP 0
    rw [hα0] at hα
    have h0mem : (0 : ℂ) ∈ P.roots.map (fun a => (0 : ℂ) - a) :=
      Multiset.mem_map.mpr ⟨0, hα, by simp⟩
    rw [Multiset.prod_eq_zero h0mem] at hev
    rw [hev, norm_zero] at h0
    norm_num at h0
  -- Find t₀ ∈ (0, 1) strictly larger than all ‖α‖ < 1
  let below : Finset ℝ := (P.roots.toFinset.image norm).filter (· < 1)
  let t₀ : ℝ := if h : below.Nonempty then max (1 / 2) (below.max' h) else 1 / 2
  have ht₀_lt : t₀ < 1 := by
    dsimp only [t₀]
    split_ifs with h
    · exact max_lt (by norm_num) (Finset.mem_filter.mp (Finset.max'_mem below h)).2
    · norm_num
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]
    split_ifs with h
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · norm_num
  have havoid_Ioo : ∀ t ∈ Set.Ioo t₀ 1, ∀ α ∈ P.roots, ‖α‖ ≠ t := by
    intro t ht α hα hEq
    have hlt1 : ‖α‖ < 1 := hEq ▸ ht.2
    have hmem : ‖α‖ ∈ below := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, rfl⟩, hlt1⟩
    have hne : below.Nonempty := ⟨‖α‖, hmem⟩
    have hle : ‖α‖ ≤ t₀ := by
      dsimp only [t₀]
      rw [dif_pos hne]
      exact le_trans (Finset.le_max' below ‖α‖ hmem) (le_max_right _ _)
    linarith [ht.1]
  -- Continuity as t -> 1⁻ of the finite multiset sums
  have hcont_log : ContinuousAt (fun t : ℝ => (P.roots.map (fun α => Real.log (max t ‖α‖))).sum) 1 := by
    have hlist : ∀ l : List ℂ,
        ContinuousAt (fun t : ℝ => (l.map (fun α => Real.log (max t ‖α‖))).sum) 1 := by
      intro l
      induction l with
      | nil => simp [continuousAt_const]
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : ContinuousAt (fun t : ℝ => Real.log (max t ‖a‖)) 1 := by
          refine ContinuousAt.log (continuousAt_id.max continuousAt_const) ?_
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖a‖))
        exact h1.add ih
    rcases Quotient.exists_rep P.roots with ⟨l, hl⟩
    have hl' : P.roots = (l : Multiset ℂ) := hl.symm
    rw [hl']
    simpa using hlist l
  have hcont_cos : ∀ k : ℕ,
      ContinuousAt (fun t : ℝ => (P.roots.map (fun α =>
        (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum) 1 := by
    intro k
    have hlist : ∀ l : List ℂ, (∀ α ∈ l, α ≠ 0) →
        ContinuousAt (fun t : ℝ => (l.map (fun α =>
          (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum) 1 := by
      intro l
      induction l with
      | nil => intro _; simp [continuousAt_const]
      | cons a as ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (hl a (by simp))
        have h1 : ContinuousAt (fun t : ℝ =>
            (min (‖a‖ / t) (t / ‖a‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg a)) 1 := by
          have hc1 : ContinuousAt (fun t : ℝ => ‖a‖ / t) 1 :=
            continuousAt_const.div continuousAt_id one_ne_zero
          have hc2 : ContinuousAt (fun t : ℝ => t / ‖a‖) 1 :=
            continuousAt_id.div continuousAt_const ha
          exact ((hc1.min hc2).pow k).mul continuousAt_const
        exact h1.add (ih (fun x hx => hl x (by simp [hx])))
    rcases Quotient.exists_rep P.roots with ⟨l, hl⟩
    have hl' : P.roots = (l : Multiset ℂ) := hl.symm
    rw [hl']
    simpa using hlist l (fun α hα => hα_ne α (by rw [hl']; exact hα))
  -- Take limit along nhdsWithin 1 (Set.Iio 1)
  have hIoo_mem : Set.Ioo t₀ 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsLT ht₀_lt
  have hne_bot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsLT_neBot 1
  have hjensen1 : (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum ≤ Real.log M := by
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
        (P.roots.map (fun α => Real.log (max t ‖α‖))).sum ≤ Real.log M := by
      filter_upwards [hIoo_mem] with t ht
      exact (jensen_and_cos_sum_fixed_t hP h0 hM1 hMbnd (lt_trans ht₀_pos ht.1) ht.2
        (havoid_Ioo t ht)).1
    exact le_of_tendsto (hcont_log.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hjensen_nonneg : 0 ≤ (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum := by
    refine Multiset.sum_nonneg (fun x hx => ?_)
    rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
    exact Real.log_nonneg (le_max_left 1 ‖α‖)
  intro k hk
  have hcos_lam :
      (P.roots.map (fun α =>
        (min ‖α‖ ‖α‖⁻¹) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
        2 * (k : ℝ) * Real.log M := by
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
        (P.roots.map (fun α =>
          (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
        2 * (k : ℝ) * (Real.log M - (P.roots.map (fun α => Real.log (max t ‖α‖))).sum) := by
      filter_upwards [hIoo_mem] with t ht
      exact (jensen_and_cos_sum_fixed_t hP h0 hM1 hMbnd (lt_trans ht₀_pos ht.1) ht.2
        (havoid_Ioo t ht)).2 k hk
    have htendL : Tendsto (fun t : ℝ =>
        (P.roots.map (fun α =>
          (min (‖α‖ / t) (t / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum)
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds ((P.roots.map (fun α =>
          (min (‖α‖ / 1) (1 / ‖α‖)) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum)) :=
      (hcont_cos k).tendsto.mono_left nhdsWithin_le_nhds
    have htendR : Tendsto (fun t : ℝ =>
        2 * (k : ℝ) * (Real.log M - (P.roots.map (fun α => Real.log (max t ‖α‖))).sum))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (2 * (k : ℝ) * (Real.log M - (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum))) :=
      (tendsto_const_nhds.sub (hcont_log.tendsto.mono_left nhdsWithin_le_nhds)).const_mul _
    have hlim := le_of_tendsto_of_tendsto htendL htendR hev
    simp only [div_one] at hlim
    have hinv_eq : ∀ α : ℂ, 1 / ‖α‖ = ‖α‖⁻¹ := fun α => one_div ‖α‖
    simp_rw [hinv_eq] at hlim
    have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    nlinarith
  -- Bound the difference ∑ (1 - λ^k) cos(k φ) <= k ∑ |log ‖α‖| = 2 k ∑ log(max 1 ‖α‖) <= 2 k log M
  have habs_sum :
      (P.roots.map (fun α => |Real.log ‖α‖|)).sum =
        2 * (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum := by
    have hpt : ∀ α : ℂ, |Real.log ‖α‖| + Real.log ‖α‖ = 2 * Real.log (max 1 ‖α‖) := by
      intro α
      by_cases h1 : 1 ≤ ‖α‖
      · have hlog : 0 ≤ Real.log ‖α‖ := Real.log_nonneg h1
        rw [abs_of_nonneg hlog, max_eq_right h1]; ring
      · push Not at h1
        by_cases h0' : ‖α‖ = 0
        · simp [h0']
        · have hlog : Real.log ‖α‖ ≤ 0 := Real.log_nonpos (norm_nonneg α) (le_of_lt h1)
          rw [abs_of_nonpos hlog, max_eq_left (le_of_lt h1), Real.log_one]; ring
    have hadd :
        (P.roots.map (fun α => |Real.log ‖α‖|)).sum + (P.roots.map (fun α => Real.log ‖α‖)).sum =
          2 * (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum := by
      have hms : (P.roots.map (fun α => |Real.log ‖α‖| + Real.log ‖α‖)).sum =
          (P.roots.map (fun α => 2 * Real.log (max 1 ‖α‖))).sum := by
        congr 1; exact Multiset.map_congr rfl (fun α _ => hpt α)
      have hL : (P.roots.map (fun α => |Real.log ‖α‖| + Real.log ‖α‖)).sum =
          (P.roots.map (fun α => |Real.log ‖α‖|)).sum + (P.roots.map (fun α => Real.log ‖α‖)).sum := by
        induction P.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
      have hR : (P.roots.map (fun α => 2 * Real.log (max 1 ‖α‖))).sum =
          2 * (P.roots.map (fun α => Real.log (max 1 ‖α‖))).sum := by
        induction P.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
      linarith
    rw [sum_log_norm_roots_eq_zero P hP h0, add_zero] at hadd
    exact hadd
  have hdiff_le : ∀ α ∈ P.roots,
      Real.cos ((k : ℝ) * Complex.arg α) ≤
        (min ‖α‖ ‖α‖⁻¹) ^ k * Real.cos ((k : ℝ) * Complex.arg α) + (k : ℝ) * |Real.log ‖α‖| := by
    intro α hα
    have hαn : 0 < ‖α‖ := norm_pos_iff.mpr (hα_ne α hα)
    have hlam_eq : min ‖α‖ ‖α‖⁻¹ = Real.exp (-|Real.log ‖α‖|) := by
      by_cases h1 : 1 ≤ ‖α‖
      · have hlog : 0 ≤ Real.log ‖α‖ := Real.log_nonneg h1
        have hmin : min ‖α‖ ‖α‖⁻¹ = ‖α‖⁻¹ := min_eq_right (by
          have : ‖α‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
          linarith)
        rw [hmin, abs_of_nonneg hlog, Real.exp_neg, Real.exp_log hαn]
      · push Not at h1
        have hlog : Real.log ‖α‖ ≤ 0 := Real.log_nonpos (le_of_lt hαn) (le_of_lt h1)
        have hmin : min ‖α‖ ‖α‖⁻¹ = ‖α‖ := min_eq_left (by
          have : 1 ≤ ‖α‖⁻¹ := one_le_inv₀ hαn |>.mpr (le_of_lt h1)
          linarith)
        rw [hmin, abs_of_nonpos hlog, neg_neg, Real.exp_log hαn]
    have h1m : 1 - (min ‖α‖ ‖α‖⁻¹) ^ k ≤ (k : ℝ) * |Real.log ‖α‖| := by
      rw [hlam_eq, ← Real.exp_nat_mul]
      have hexp := Real.add_one_le_exp (-((k : ℝ) * |Real.log ‖α‖|))
      have harg : (k : ℝ) * -|Real.log ‖α‖| = -((k : ℝ) * |Real.log ‖α‖|) := by ring
      rw [harg]
      linarith
    have h1m0 : 0 ≤ 1 - (min ‖α‖ ‖α‖⁻¹) ^ k := by
      have hle1 : min ‖α‖ ‖α‖⁻¹ ≤ 1 := by
        rw [hlam_eq]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
      have hge0 : 0 ≤ min ‖α‖ ‖α‖⁻¹ := le_min (le_of_lt hαn) (inv_nonneg.mpr (le_of_lt hαn))
      have : (min ‖α‖ ‖α‖⁻¹) ^ k ≤ 1 ^ k := pow_le_pow_left₀ hge0 hle1 k
      simpa using sub_nonneg.mpr this
    have hcos1 := Real.cos_le_one ((k : ℝ) * Complex.arg α)
    nlinarith
  have hms_le := Multiset.sum_map_le_sum_map _ _ hdiff_le
  have hms_split :
      (P.roots.map (fun α =>
        (min ‖α‖ ‖α‖⁻¹) ^ k * Real.cos ((k : ℝ) * Complex.arg α) + (k : ℝ) * |Real.log ‖α‖|)).sum =
      (P.roots.map (fun α => (min ‖α‖ ‖α‖⁻¹) ^ k * Real.cos ((k : ℝ) * Complex.arg α))).sum +
        (k : ℝ) * (P.roots.map (fun α => |Real.log ‖α‖|)).sum := by
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [hms_split, habs_sum] at hms_le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  nlinarith

/- Section 5: Fejér kernel and Erdős–Turán upper bound -/

private noncomputable def fejerKernel (M : ℕ) (φ : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)‖ ^ 2

private lemma fejerKernel_nonneg (M : ℕ) (φ : ℝ) : 0 ≤ fejerKernel M φ := by
  unfold fejerKernel
  positivity

private lemma fejerKernel_eq (M : ℕ) (hM : 1 ≤ M) (φ : ℝ) :
    fejerKernel M φ =
      1 + 2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) * Real.cos ((k : ℝ) * φ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_sq :
      ‖∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)‖ ^ 2 =
        ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, Real.cos (((j : ℝ) - (l : ℝ)) * φ) := by
    have hswap :
        (∑ l ∈ Finset.range M, ∑ j ∈ Finset.range M, Real.cos (((j : ℝ) - (l : ℝ)) * φ)) =
        (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, Real.cos (((j : ℝ) - (l : ℝ)) * φ)) :=
      Finset.sum_comm
    have hC : ((‖∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)) *
          (∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum, ← hswap]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ ((((l : ℝ) * φ : ℝ) : ℂ) * Complex.I) =
        -(((((l : ℝ) * φ : ℝ) : ℂ) * Complex.I)) := by simp
    rw [hconj, ← Complex.exp_add]
    have harg : -(((((l : ℝ) * φ : ℝ) : ℂ) * Complex.I)) +
        ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I) =
        (((((j : ℝ) - (l : ℝ)) * φ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  -- Group double sum by k = |j - l|
  have hgroup :
      ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, Real.cos (((j : ℝ) - (l : ℝ)) * φ) =
        (M : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 M, ((M : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * φ) := by
    clear hnorm_sq hMR hM
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, ih]
      have hdiag : Real.cos (((m : ℝ) - (m : ℝ)) * φ) = 1 := by simp
      rw [hdiag]
      have hsym : ∑ l ∈ Finset.range m, Real.cos (((m : ℝ) - (l : ℝ)) * φ) =
          ∑ j ∈ Finset.range m, Real.cos (((j : ℝ) - (m : ℝ)) * φ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have : ((m : ℝ) - (j : ℝ)) * φ = -(((j : ℝ) - (m : ℝ)) * φ) := by ring
        rw [this, Real.cos_neg]
      have hshift : ∑ l ∈ Finset.range m, Real.cos (((m : ℝ) - (l : ℝ)) * φ) =
          ∑ k ∈ Finset.Ico 1 (m + 1), Real.cos ((k : ℝ) * φ) := by
        refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
        · intro l hl
          have := Finset.mem_range.mp hl
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro l₁ hl₁ l₂ hl₂ h
          have := Finset.mem_range.mp hl₁
          have := Finset.mem_range.mp hl₂
          omega
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro l hl
          have hlm : l ≤ m := le_of_lt (Finset.mem_range.mp hl)
          congr 1
          rw [Nat.cast_sub hlm]
      cases m with
      | zero => simp
      | succ m' =>
        have hIco : Finset.Ico 1 (m' + 1 + 1) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : m' + 1 ∉ Finset.Ico 1 (m' + 1) := by simp
        rw [← hsym, hshift]
        rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hdiff : ∑ k ∈ Finset.Ico 1 (m' + 1),
            ((((m' + 1 + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * φ)) =
          (∑ k ∈ Finset.Ico 1 (m' + 1), (((m' + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * φ)) +
            ∑ k ∈ Finset.Ico 1 (m' + 1), Real.cos ((k : ℝ) * φ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
        rw [hdiff]
        push_cast
        ring
  unfold fejerKernel
  rw [hnorm_sq, hgroup, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  have h1 : 1 / (M : ℝ) * (M : ℝ) = 1 := by field_simp [hMR]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  field_simp [hMR]

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h0 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ deriv g s := by
      intro s hs
      have hd : HasDerivAt g (-Real.sin s + s) s := by
        have h1 := Real.hasDerivAt_cos s
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-s) s := by
          have hp := (hasDerivAt_pow 2 s).div_const 2
          have hsub := (hasDerivAt_const s (1 : ℝ)).sub hp
          have heq : (0 : ℝ) - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = -s := by norm_num
          rwa [heq] at hsub
        have h3 := h1.sub h2
        have heq : -Real.sin s - -s = -Real.sin s + s := by ring
        rwa [heq] at h3
      rw [hd.deriv]
      have := Real.sin_le hs.1
      linarith
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · refine DifferentiableOn.mono (t := Set.univ) ?_ (Set.subset_univ _)
        intro s _
        exact (Real.differentiableAt_cos.sub
          ((differentiableAt_const 1).sub ((differentiableAt_pow 2).div_const 2))).differentiableWithinAt
      · intro s hs
        exact hg' s (interior_subset hs)
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only [g] at this
    simp at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact h0 x hx
  · have := h0 (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at this
    exact this

private lemma fejerKernel_ge_quarter_of_small {M : ℕ} (hM : 1 ≤ M) {φ : ℝ}
    (hφ : (M : ℝ) * |φ| ≤ 1) :
    (M : ℝ) / 4 ≤ fejerKernel M φ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hre_ge : (M : ℝ) / 2 ≤
      (∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)).re := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ Finset.range M, (1 / 2 : ℝ) ≤
        (Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)).re := by
      intro j hj
      rw [Complex.exp_ofReal_mul_I_re]
      have hjM : (j : ℝ) ≤ (M : ℝ) := by
        have := Finset.mem_range.mp hj
        exact_mod_cast le_of_lt this
      have habs : |(j : ℝ) * φ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        calc (j : ℝ) * |φ| ≤ (M : ℝ) * |φ| := mul_le_mul_of_nonneg_right hjM (abs_nonneg φ)
          _ ≤ 1 := hφ
      have hsq : ((j : ℝ) * φ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ((j : ℝ) * φ)]
      have hcos := one_sub_sq_div_two_le_cos ((j : ℝ) * φ)
      linarith
    calc (M : ℝ) / 2
        = ∑ _j ∈ Finset.range M, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range M, (Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)).re :=
            Finset.sum_le_sum hterm
  have hnorm_ge : (M : ℝ) / 2 ≤
      ‖∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  unfold fejerKernel
  have hsq : ((M : ℝ) / 2) ^ 2 ≤
      ‖∑ j ∈ Finset.range M, Complex.exp (((j : ℝ) * φ : ℝ) * Complex.I)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_ge 2
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
  have hsimp : 1 / (M : ℝ) * ((M : ℝ) / 2) ^ 2 = (M : ℝ) / 4 := by
    field_simp [ne_of_gt hMpos]
    ring
  linarith

private lemma abs_arg_lt_two_r {α : ℂ} {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8)
    (hdist : ‖1 - α‖ < r) :
    |Complex.arg α| < 2 * r := by
  have hre_pos : 0 < α.re := by
    have h1 : (1 - α).re ≤ ‖1 - α‖ := Complex.re_le_norm (1 - α)
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith
  have hα_norm : 7 / 8 < ‖α‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖α‖ ≤ ‖1 - α‖ := norm_sub_norm_le 1 α
    rw [norm_one] at h1
    linarith
  have hα_pos : 0 < ‖α‖ := by linarith
  have harg_lt : |Complex.arg α| < Real.pi / 2 := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    exact h
  have hsin_le : |Real.sin (Complex.arg α)| < 8 / 7 * r := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hα_pos]
    have him : |α.im| < r := by
      have h1 : |(1 - α).im| ≤ ‖1 - α‖ := Complex.abs_im_le_norm (1 - α)
      simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h1
      linarith
    rw [div_lt_iff₀ hα_pos]
    nlinarith
  have hmul_sin : (2 / Real.pi) * |Complex.arg α| ≤ |Real.sin (Complex.arg α)| := by
    rcases le_total 0 (Complex.arg α) with h | h
    · have hle : Complex.arg α ≤ Real.pi / 2 := le_of_lt (by rwa [abs_of_nonneg h] at harg_lt)
      have h1 := Real.mul_le_sin h hle
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi h (le_trans hle (by linarith [Real.pi_pos]))
      rw [abs_of_nonneg h, abs_of_nonneg hsn]
      exact h1
    · have h0 : 0 ≤ -Complex.arg α := by linarith
      have hle : -Complex.arg α ≤ Real.pi / 2 := le_of_lt (by rwa [abs_of_nonpos h] at harg_lt)
      have h1 := Real.mul_le_sin h0 hle
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi h0 (le_trans hle (by linarith [Real.pi_pos]))
      rw [Real.sin_neg] at h1 hsn
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
      exact h1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h1 : |Complex.arg α| < (Real.pi / 2) * (8 / 7 * r) := by
    have h2 : 2 / Real.pi * |Complex.arg α| < 8 / 7 * r := lt_of_le_of_lt hmul_sin hsin_le
    have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < Real.pi / 2)
    have h4 : Real.pi / 2 * (2 / Real.pi * |Complex.arg α|) = |Complex.arg α| := by
      field_simp [ne_of_gt hpi0]
    linarith
  have hpi_r : (Real.pi / 2) * (8 / 7 * r) < 2 * r := by nlinarith
  linarith

private lemma roots_near_one_bound {P : Polynomial ℂ} (hP : P.Monic) (h0 : ‖P.eval 0‖ = 1)
    {n : ℕ} (hn3 : 3 ≤ n) (hdeg : P.natDegree < n)
    (hMbnd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ (n : ℝ))
    {r : ℝ} (hr_lo : 1 / (n : ℝ) ≤ r) (hr_hi : r ≤ 1 / 2) :
    ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤
      40 * ((n : ℝ) * r + Real.sqrt ((n : ℝ) * Real.log n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hcard_le_n : (P.roots.card : ℝ) ≤ (n : ℝ) := by
    have h1 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    exact_mod_cast le_trans h1 (le_of_lt hdeg)
  have hfilt_le_n : ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤ (n : ℝ) := by
    have h1 : (P.roots.filter (fun α => ‖1 - α‖ < r)).card ≤ P.roots.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    exact le_trans (Nat.cast_le.mpr h1) hcard_le_n
  by_cases hr8 : 1 / 8 ≤ r
  · have hsq : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
    nlinarith
  · push Not at hr8
    have hM1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    -- Step 1: For any integer M >= 1 with M <= 1 / (2 r), N <= 4 n / M + 16 M log n
    have hstep : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ 1 / (2 * r) →
        ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤
          4 * (n : ℝ) / (M : ℝ) + 16 * (M : ℝ) * Real.log n := by
      intro M hM1' hMr
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Lower bound: (M / 4) * N <= ∑_{α ∈ P.roots} fejerKernel M (arg α)
      have hlow : (M : ℝ) / 4 * ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤
          (P.roots.map (fun α => fejerKernel M (Complex.arg α))).sum := by
        have h1 :
            ((P.roots.filter (fun α => ‖1 - α‖ < r)).map (fun α => fejerKernel M (Complex.arg α))).sum ≤
            (P.roots.map (fun α => fejerKernel M (Complex.arg α))).sum := by
          have hsub := Multiset.filter_le (fun α : ℂ => ‖1 - α‖ < r) P.roots
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
          conv_rhs => rw [ht]
          rw [Multiset.map_add, Multiset.sum_add]
          have ht0 : 0 ≤ (t.map (fun α => fejerKernel M (Complex.arg α))).sum :=
            Multiset.sum_nonneg (fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨α, _, rfl⟩
              exact fejerKernel_nonneg M (Complex.arg α))
          linarith
        have h2 : (M : ℝ) / 4 * ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤
            ((P.roots.filter (fun α => ‖1 - α‖ < r)).map
              (fun α => fejerKernel M (Complex.arg α))).sum := by
          have hconst : (M : ℝ) / 4 * ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) =
              ((P.roots.filter (fun α => ‖1 - α‖ < r)).map (fun _ => (M : ℝ) / 4)).sum := by
            rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
          rw [hconst]
          refine Multiset.sum_map_le_sum_map _ _ (fun α hα => ?_)
          have hdist : ‖1 - α‖ < r := (Multiset.mem_filter.mp hα).2
          have harg := abs_arg_lt_two_r hr_pos hr8 hdist
          have hMφ : (M : ℝ) * |Complex.arg α| ≤ 1 := by
            calc (M : ℝ) * |Complex.arg α|
                ≤ (1 / (2 * r)) * (2 * r) :=
                  mul_le_mul hMr (le_of_lt harg) (abs_nonneg _) (by positivity)
              _ = 1 := by field_simp [ne_of_gt hr_pos]
          exact fejerKernel_ge_quarter_of_small hM1' hMφ
        linarith
      -- Upper bound: ∑ fejerKernel M (arg α) <= n + 4 M^2 log n
      have hhigh : (P.roots.map (fun α => fejerKernel M (Complex.arg α))).sum ≤
          (n : ℝ) + 4 * (M : ℝ) ^ 2 * Real.log n := by
        have hfeq : (P.roots.map (fun α => fejerKernel M (Complex.arg α))).sum =
            (P.roots.card : ℝ) +
              2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum := by
          have hpt : ∀ α : ℂ, fejerKernel M (Complex.arg α) =
              1 + 2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                Real.cos ((k : ℝ) * Complex.arg α) := fun α => fejerKernel_eq M hM1' (Complex.arg α)
          have hmap : P.roots.map (fun α => fejerKernel M (Complex.arg α)) =
              P.roots.map (fun α => 1 + 2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                Real.cos ((k : ℝ) * Complex.arg α)) :=
            Multiset.map_congr rfl (fun α _ => hpt α)
          rw [hmap]
          induction P.roots using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
              Nat.cast_one, ih]
            have hadd :
                2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) * Real.cos ((k : ℝ) * Complex.arg a) +
                2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                  (s.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum =
                2 * ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                  (Real.cos ((k : ℝ) * Complex.arg a) +
                    (s.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum) := by
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl (fun k _ => by ring)
            linarith
        rw [hfeq]
        have hsum_le :
            ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
              (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
            2 * (M : ℝ) ^ 2 * Real.log n := by
          have hterm : ∀ k ∈ Finset.Ico 1 M,
              (1 - (k : ℝ) / (M : ℝ)) *
                (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
              4 * (M : ℝ) * Real.log n := by
            intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hkM⟩
            have hcos := cos_sum_le_four_mul_k_log hP h0 hM1 hMbnd k hk1
            have h1mk0 : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
              have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast le_of_lt hkM)
              linarith
            have h1mk1 : 1 - (k : ℝ) / (M : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := by positivity
              linarith
            have hkMR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hkM
            calc (1 - (k : ℝ) / (M : ℝ)) *
                  (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum
                ≤ (1 - (k : ℝ) / (M : ℝ)) * (4 * (k : ℝ) * Real.log n) :=
                  mul_le_mul_of_nonneg_left hcos h1mk0
              _ ≤ 1 * (4 * (M : ℝ) * Real.log n) := by
                  refine mul_le_mul h1mk1 ?_ (by positivity) zero_le_one
                  nlinarith
              _ = 4 * (M : ℝ) * Real.log n := one_mul _
          -- Sharper bound using ∑_{k=1}^{M-1} k <= M^2 / 2
          have hterm2 : ∀ k ∈ Finset.Ico 1 M,
              (1 - (k : ℝ) / (M : ℝ)) *
                (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum ≤
              (k : ℝ) * (4 * Real.log n) := by
            intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hkM⟩
            have hcos := cos_sum_le_four_mul_k_log hP h0 hM1 hMbnd k hk1
            have h1mk0 : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
              have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast le_of_lt hkM)
              linarith
            have h1mk1 : 1 - (k : ℝ) / (M : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := by positivity
              linarith
            calc (1 - (k : ℝ) / (M : ℝ)) *
                  (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum
                ≤ (1 - (k : ℝ) / (M : ℝ)) * (4 * (k : ℝ) * Real.log n) :=
                  mul_le_mul_of_nonneg_left hcos h1mk0
              _ ≤ 1 * (4 * (k : ℝ) * Real.log n) := by
                  refine mul_le_mul_of_nonneg_right h1mk1 (by positivity)
              _ = (k : ℝ) * (4 * Real.log n) := by ring
          have hsumk : ∑ k ∈ Finset.Ico 1 M, (k : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
            have hnat : 2 * ∑ k ∈ Finset.range M, k ≤ M * M := by
              have h1 := Finset.sum_range_id_mul_two M
              have : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
              linarith
            have hsub : ∑ k ∈ Finset.Ico 1 M, (k : ℝ) = ∑ k ∈ Finset.range M, (k : ℝ) := by
              have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
                ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
            rw [hsub]
            have hnatR : ((2 * ∑ k ∈ Finset.range M, k : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            push_cast at hnatR
            linarith
          calc ∑ k ∈ Finset.Ico 1 M, (1 - (k : ℝ) / (M : ℝ)) *
                (P.roots.map (fun α => Real.cos ((k : ℝ) * Complex.arg α))).sum
              ≤ ∑ k ∈ Finset.Ico 1 M, (k : ℝ) * (4 * Real.log n) := Finset.sum_le_sum hterm2
            _ = (∑ k ∈ Finset.Ico 1 M, (k : ℝ)) * (4 * Real.log n) := by rw [Finset.sum_mul]
            _ ≤ ((M : ℝ) ^ 2 / 2) * (4 * Real.log n) :=
                mul_le_mul_of_nonneg_right hsumk (by positivity)
            _ = 2 * (M : ℝ) ^ 2 * Real.log n := by ring
        linarith
      have hcomb : (M : ℝ) / 4 * ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) ≤
          (n : ℝ) + 4 * (M : ℝ) ^ 2 * Real.log n := le_trans hlow hhigh
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 / (M : ℝ))
      have hL : 4 / (M : ℝ) * ((M : ℝ) / 4 *
          ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ)) =
          ((P.roots.filter (fun α => ‖1 - α‖ < r)).card : ℝ) := by
        field_simp [ne_of_gt hMpos]
      have hR : 4 / (M : ℝ) * ((n : ℝ) + 4 * (M : ℝ) ^ 2 * Real.log n) =
          4 * (n : ℝ) / (M : ℝ) + 16 * (M : ℝ) * Real.log n := by
        field_simp [ne_of_gt hMpos]
        ring
      linarith
    -- Step 2: Choose M = min ⌊1 / (2 r)⌋₊ ⌈√(n / log n)⌉₊
    let Mr : ℕ := Nat.floor (1 / (2 * r))
    let Ms : ℕ := Nat.ceil (Real.sqrt ((n : ℝ) / Real.log n))
    let M : ℕ := min Mr Ms
    have h12r_gt4 : (4 : ℝ) < 1 / (2 * r) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hMr_ge4 : 4 ≤ Mr := by
      exact Nat.le_floor (le_of_lt h12r_gt4)
    have hMr_le : (Mr : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
    have hMr_ge : 1 / (4 * r) ≤ (Mr : ℝ) := by
      have hlt := Nat.lt_floor_add_one (1 / (2 * r))
      have h1 : (1 : ℝ) ≤ 1 / (4 * r) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : 1 / (2 * r) - 1 / (4 * r) = 1 / (4 * r) := by
        field_simp [ne_of_gt hr_pos]; ring
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / Real.log n) := by
      rw [Real.one_le_sqrt]
      exact (one_le_div hlog_pos).mpr hlog_le_n
    have hMs_ge1 : 1 ≤ Ms := by
      have : (1 : ℝ) ≤ (Ms : ℝ) := le_trans hsqrt_ge1 (Nat.le_ceil _)
      exact_mod_cast this
    have hMs_ge : Real.sqrt ((n : ℝ) / Real.log n) ≤ (Ms : ℝ) := Nat.le_ceil _
    have hMs_le : (Ms : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / Real.log n) := by
      have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / Real.log n))
      linarith
    have hM_ge1 : 1 ≤ M := le_min (by omega) hMs_ge1
    have hM_le_r : (M : ℝ) ≤ 1 / (2 * r) :=
      le_trans (Nat.cast_le.mpr (min_le_left Mr Ms)) hMr_le
    have hM_le_s : (M : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / Real.log n) :=
      le_trans (Nat.cast_le.mpr (min_le_right Mr Ms)) hMs_le
    have hbound := hstep M hM_ge1 hM_le_r
    have hsqrt_mul : Real.sqrt ((n : ℝ) / Real.log n) * Real.log n =
        Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_mul (le_of_lt hn_pos)]
      have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
        Real.mul_self_sqrt (le_of_lt hlog_pos)
      have hne : Real.sqrt (Real.log n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
      field_simp [hne]
      rw [Real.sq_sqrt (le_of_lt hlog_pos)]
    have hterm2 : 16 * (M : ℝ) * Real.log n ≤ 32 * Real.sqrt ((n : ℝ) * Real.log n) := by
      calc 16 * (M : ℝ) * Real.log n
          ≤ 16 * (2 * Real.sqrt ((n : ℝ) / Real.log n)) * Real.log n := by
              nlinarith
        _ = 32 * (Real.sqrt ((n : ℝ) / Real.log n) * Real.log n) := by ring
        _ = 32 * Real.sqrt ((n : ℝ) * Real.log n) := by rw [hsqrt_mul]
    have hterm1 : 4 * (n : ℝ) / (M : ℝ) ≤ 16 * (n : ℝ) * r + 4 * Real.sqrt ((n : ℝ) * Real.log n) := by
      rcases le_total Mr Ms with hle | hle
      · have hMeq : M = Mr := min_eq_left hle
        rw [hMeq]
        have h1 : 4 * (n : ℝ) / (Mr : ℝ) ≤ 4 * (n : ℝ) / (1 / (4 * r)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMr_ge
        have h2 : 4 * (n : ℝ) / (1 / (4 * r)) = 16 * (n : ℝ) * r := by
          field_simp [ne_of_gt hr_pos]; ring
        have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
        linarith
      · have hMeq : M = Ms := min_eq_right hle
        rw [hMeq]
        have h1 : 4 * (n : ℝ) / (Ms : ℝ) ≤ 4 * (n : ℝ) / Real.sqrt ((n : ℝ) / Real.log n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMs_ge
        have h2 : 4 * (n : ℝ) / Real.sqrt ((n : ℝ) / Real.log n) =
            4 * Real.sqrt ((n : ℝ) * Real.log n) := by
          rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_mul (le_of_lt hn_pos)]
          have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
          have hne2 : Real.sqrt (Real.log n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog_pos)
          field_simp [hne, hne2]
          rw [Real.sq_sqrt (le_of_lt hn_pos)]
        have hnr0 : 0 ≤ (n : ℝ) * r := by positivity
        linarith
    have hnr0 : 0 ≤ (n : ℝ) * r := by positivity
    have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
    linarith

/- Section 6: Reduction from arbitrary {0, 1}-polynomial f to rotated monic P -/

private lemma factor_out_zero_roots {f : Polynomial ℂ} (hf0 : f ≠ 0)
    (hcoeff : ∀ k : ℕ, f.coeff k = 0 ∨ f.coeff k = 1) :
    ∃ (k : ℕ) (g : Polynomial ℂ),
      f = X ^ k * g ∧ g.Monic ∧ g.coeff 0 = 1 ∧ g.natDegree ≤ f.natDegree ∧
      ∀ j : ℕ, g.coeff j = 0 ∨ g.coeff j = 1 := by
  have hex : ∃ j : ℕ, f.coeff j ≠ 0 := by
    by_contra h
    push Not at h
    apply hf0
    ext j
    exact h j
  let k : ℕ := Nat.find hex
  have hk_ne : f.coeff k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, f.coeff j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hex hj hne
  have hk_le : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero hk_ne
  let g : Polynomial ℂ :=
    ∑ j ∈ Finset.range (f.natDegree - k + 1), C (f.coeff (j + k)) * X ^ j
  have hg_coeff : ∀ j : ℕ, g.coeff j = f.coeff (j + k) := by
    intro j
    dsimp only [g]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hj : j < f.natDegree - k + 1
    · rw [if_pos (Finset.mem_range.mpr hj)]
    · rw [if_neg (by simp [hj])]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_eq : f = X ^ k * g := by
    ext j
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hkj
    · rw [hg_coeff, Nat.sub_add_cancel hkj]
    · exact hk_min j (by omega)
  have hg_c0 : g.coeff 0 = 1 := by
    rw [hg_coeff, zero_add]
    rcases hcoeff k with h0 | h1
    · exact absurd h0 hk_ne
    · exact h1
  have hg_deg : g.natDegree = f.natDegree - k := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
      rw [hg_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hg_coeff, Nat.sub_add_cancel hk_le]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_coeff, Nat.sub_add_cancel hk_le]
    have hlc_ne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
    rcases hcoeff f.natDegree with h0 | h1
    · exact absurd h0 hlc_ne
    · exact h1
  exact ⟨k, g, hf_eq, hg_monic, hg_c0, by omega, fun j => by rw [hg_coeff]; exact hcoeff (j + k)⟩

private lemma rotated_monic_poly {g : Polynomial ℂ} (hg : g.Monic) (hg0 : g.coeff 0 = 1)
    {n : ℕ} (hdeg : g.natDegree < n) (hcoeff : ∀ j : ℕ, g.coeff j = 0 ∨ g.coeff j = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ P : Polynomial ℂ,
      P.Monic ∧ P.natDegree = g.natDegree ∧ ‖P.eval 0‖ = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ (n : ℝ)) ∧
      P.roots = g.roots.map (fun w => ζ⁻¹ * w) := by
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
  let d := g.natDegree
  let P : Polynomial ℂ := C (ζ⁻¹ ^ d) * g.comp (C ζ * X)
  have hP_eval : ∀ z : ℂ, P.eval z = ζ⁻¹ ^ d * g.eval (ζ * z) := by
    intro z
    simp [P, Polynomial.eval_comp]
  have hP_deg : P.natDegree = d := by
    have hcomp_deg : (g.comp (C ζ * X)).natDegree = d := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hζ_ne, mul_one]
    have hc_ne : ζ⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hζ_ne)
    rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    dsimp only [P]
    rw [Polynomial.coeff_C_mul]
    have hcoeff_comp : (g.comp (C ζ * X)).coeff d = g.leadingCoeff * ζ ^ d := by
      have hlc := Polynomial.leadingCoeff_comp (p := g) (q := C ζ * X) (by
        rw [Polynomial.natDegree_C_mul_X _ hζ_ne]; norm_num)
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_comp,
        Polynomial.natDegree_C_mul_X _ hζ_ne, mul_one] at hlc
      rw [hlc, Polynomial.leadingCoeff_C_mul_X]
    rw [hcoeff_comp, hg.leadingCoeff, one_mul, ← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
  have hP0 : ‖P.eval 0‖ = 1 := by
    rw [hP_eval 0, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero, hg0, mul_one, norm_pow, norm_inv,
      hζ, inv_one, one_pow]
  have hPbnd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ (n : ℝ) := by
    intro z hz
    rw [hP_eval z, norm_mul, norm_pow, norm_inv, hζ, inv_one, one_pow, one_mul]
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (ζ * z) ^ j‖
        ≤ ∑ j ∈ Finset.range (g.natDegree + 1), ‖g.coeff j * (ζ * z) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (g.natDegree + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [norm_mul, norm_pow, norm_mul, hζ, one_mul]
          have hc1 : ‖g.coeff j‖ ≤ 1 := by
            rcases hcoeff j with hc0 | hc1
            · simp [hc0]
            · simp [hc1]
          have hz1 : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
          calc ‖g.coeff j‖ * ‖z‖ ^ j ≤ 1 * 1 := mul_le_mul hc1 hz1 (pow_nonneg (norm_nonneg z) j) zero_le_one
            _ = 1 := one_mul 1
      _ = ((g.natDegree + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (n : ℝ) := by exact_mod_cast hdeg
  have hP_roots : P.roots = g.roots.map (fun w => ζ⁻¹ * w) := by
    have hsplit_g : g.Splits := IsAlgClosed.splits g
    have hfac_g := hsplit_g.eq_prod_roots_of_monic hg
    have hP_eq : P = ((g.roots.map (fun w => ζ⁻¹ * w)).map (fun a => X - C a)).prod := by
      have hcard_g : g.roots.card = d := hsplit_g.natDegree_eq_card_roots.symm
      dsimp only [P]
      conv_lhs => rw [hfac_g]
      rw [Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      have hprod_C : C (ζ⁻¹ ^ d) = (g.roots.map (fun _ => C ζ⁻¹)).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard_g, map_pow]
      rw [hprod_C, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl (fun w _ => ?_)
      simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ_ne, map_one, one_mul]
    rw [hP_eq]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  exact ⟨P, hP_monic, hP_deg, hP0, hPbnd, hP_roots⟩

end OMA.P_mo_315925_R1_H1

theorem OMA.solution : OMA.R_mo_315925_R1.H1 := by
  refine ⟨40, by norm_num, ?_⟩
  intro n _ hn3 f hf0 hdeg hcoeff r hr_lo hr_hi
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I / (n : ℂ) =
        (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    dsimp only [ζ]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨k, g, hf_eq, hg_monic, hg0, hg_deg, hg_coeff⟩ :=
    OMA.P_mo_315925_R1_H1.factor_out_zero_roots hf0 hcoeff
  obtain ⟨P, hP_monic, hP_deg, hP0, hPbnd, hP_roots⟩ :=
    OMA.P_mo_315925_R1_H1.rotated_monic_poly hg_monic hg0 (lt_of_le_of_lt hg_deg hdeg)
      hg_coeff hζ_norm
  have hf_roots : f.roots = (Polynomial.X ^ k : Polynomial ℂ).roots + g.roots := by
    rw [hf_eq, Polynomial.roots_mul]
    rw [← hf_eq]
    exact hf0
  have hzero_not_near : ¬ ‖ζ - 0‖ < r := by
    rw [sub_zero, hζ_norm]
    linarith
  have hX_filt : ((Polynomial.X ^ k : Polynomial ℂ).roots.filter (fun w => ‖ζ - w‖ < r)) = 0 := by
    rw [Polynomial.roots_X_pow]
    ext w
    simp only [Multiset.count_filter, Multiset.count_zero]
    split_ifs with h1
    · have hw0 : w ≠ 0 := fun h => by subst h; exact hzero_not_near h1
      simp [hw0]
    · rfl
  have hcard_eq :
      (f.roots.filter (fun w => ‖ζ - w‖ < r)).card =
        (P.roots.filter (fun α => ‖1 - α‖ < r)).card := by
    rw [hf_roots, Multiset.filter_add, hX_filt, zero_add, hP_roots, Multiset.filter_map,
      Multiset.card_map]
    congr 1
    refine Multiset.filter_congr (fun w _ => ?_)
    have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
    have hdist : ‖1 - ζ⁻¹ * w‖ = ‖ζ - w‖ := by
      have h1 : 1 - ζ⁻¹ * w = ζ⁻¹ * (ζ - w) := by
        rw [mul_sub, inv_mul_cancel₀ hζ_ne]
      rw [h1, norm_mul, norm_inv, hζ_norm, inv_one, one_mul]
    simp only [Function.comp_apply, hdist]
  rw [hcard_eq]
  exact OMA.P_mo_315925_R1_H1.roots_near_one_bound hP_monic hP0 hn3
    (hP_deg.symm ▸ lt_of_le_of_lt hg_deg hdeg) hPbnd hr_lo hr_hi
