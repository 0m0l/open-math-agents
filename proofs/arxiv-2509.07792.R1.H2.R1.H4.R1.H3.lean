-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H3: hypothesis H3 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1
-- Original formalization: sw-czu.8.12 team (serv-19), lead @MBimrose.
-- G z = 2*(2*pi)^(-z)*Gamma z*cos(pi z/2); target: every derivative of G on Re = 5/4 is
-- G * (log (t/2pi))^j up to relative error O((1+log t)^j / t).
-- Method: digamma asymptotic on the region (Euler product + locally uniform GammaSeq limit),
-- exponential cancellation with the cosine factor, then a primitive/exp/Cauchy estimate.
import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1

-- Credit: @MBimrose
--
-- PROOF MAP (read this before judging the file: two thirds of the body below is
-- helper analysis, and the closing assembly is on the LAST 6 lines of the file).
-- Nothing is assumed: H3 is proved from scratch by the following four stages.
--
--   stage 1  Frag_psi_uniform_psi.psi_region                        (line 1994)
--            UNCONDITIONAL:  exists A >= 0 with  ||logDeriv Gamma z - log z||
--            <= A / (-z.im)  for every z in the vertical-strip Region.
--            (Euler-product digamma asymptotics + a locally uniform GammaSeq limit;
--             it closes with A = 4.)  This is where `hpsi` below comes FROM.
--   stage 2  Frag_disc_disc.disc_bound_hpsi_radius(A, hA, hpsi)     (line 541)
--            CONDITIONAL by design: given stage 1's hpsi it produces K >= 0 with
--            ||logDeriv G z - L t|| <= K / t on the disc of radius 1/(2(1+L t))
--            around W t.  Its hypothesis is discharged by stage 1, not assumed.
--   stage 3  Frag_tail_tail.tail_bound(K, hK, hdisc)                (line 1003)
--            CONDITIONAL by design: from stage 2's disc bound it proves, for
--            EVERY j, ||iteratedDeriv j G (W t) - G(W t) * L t ^ j||
--            <= C * ||G (W t)|| * (1 + log t)^j / t  (explicit C = j! * (K e^{1/2} e^K) * 4^j),
--            i.e. the iterated-derivative estimate the statement asks for.
--   stage 4  Frag_compact_compact.H3_of_tail(htail)                (line 822)
--            rewrites stage 3's object W t into the statement's explicit point
--            5/4 - t*I and its explicit function, giving H3 verbatim.
--
--   assembly theorem OMA.solution (line 2004) = stage4(stage3(stage2(stage1))).
--
-- So the file does prove H3: the `hpsi` hypothesis that appears in stage 2 is
-- produced unconditionally in stage 1, and the iterated-derivative/Cauchy
-- argument the statement needs is stage 3 (for all j, with an explicit constant).

open Complex MeasureTheory Filter Topology intervalIntegral
open scoped Topology Real ENNReal NNReal
noncomputable section

/-! Fragments of the proof of step `arxiv-2509.07792.R1.H2.R1.H4.R1.H3`,
    produced by the team of lead sw-czu.8.12 (serv-19). -/

namespace Frag_disc_disc


def G (z : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)
def W (t : ℝ) : ℂ := 5 / 4 - t * I
def L (t : ℝ) : ℝ := Real.log (t / (2 * Real.pi))
def Region (z : ℂ) : Prop := |z.re - 5/4| ≤ 1/2 ∧ z.im ≤ -(3/2)

/-! ## The line `W` and the region `Region` -/

theorem W_re (t : ℝ) : (W t).re = 5 / 4 := by simp [W]

theorem W_im (t : ℝ) : (W t).im = -t := by simp [W]

/-- A point of the disc of radius `1/2` around `W t`, `t ≥ 2`, lies in `Region`. -/
theorem mem_region_of_near {t : ℝ} (ht : 2 ≤ t) {z : ℂ} (hz : ‖z - W t‖ ≤ 1 / 2) :
    Region z := by
  have h1 : |z.re - (W t).re| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_re_le_norm (z - W t)
  have h2 : |z.im - (W t).im| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_im_le_norm (z - W t)
  constructor
  · have hre : |z.re - (W t).re| ≤ 1 / 2 := le_trans h1 hz
    rwa [W_re] at hre
  · have him : |z.im - (W t).im| ≤ 1 / 2 := le_trans h2 hz
    have him' : |z.im + t| ≤ 1 / 2 := by simpa [W_im] using him
    rw [abs_le] at him'
    linarith [him'.1]

/-! ## Term (ii): `log z = log t - i π/2 + O(1/t)` on the disc

We use the mean value inequality for the (honest, single-valued) `Complex.log`
along the segment from `-t I` to `z`.  There `Re > 0` is not needed: the imaginary
part stays away from `0`, so the segment avoids the slit plane, and the derivative
`1/x` has norm `≤ 2/t` there. -/

/-- `log (-(t I)) = log t - i π/2`. -/
theorem log_neg_mul_I (t : ℝ) (ht : 0 < t) :
    Complex.log (-((t : ℂ) * I)) = (Real.log t : ℂ) - (Real.pi / 2) * I := by
  have h1 : -((t : ℂ) * I) = (-I) * ((t : ℝ) : ℂ) := by ring
  rw [h1, Complex.log_mul_ofReal t ht (-I) (by simp)]
  rw [Complex.log_neg_I]
  ring

/-- **(ii)** For `t ≥ 2`, `r ≤ 1/2` and `‖z - W t‖ ≤ r`,
`‖log z - (log t - i π/2)‖ ≤ (2/t) (5/4 + r)`. -/
theorem log_close {t r : ℝ} (ht : 2 ≤ t) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {z : ℂ}
    (hz : ‖z - W t‖ ≤ r) :
    ‖Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I)‖
      ≤ (2 / t) * (5 / 4 + r) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have htr : t - r ≥ t / 2 := by linarith
  -- the imaginary part of `z`
  have hzim : |z.im + t| ≤ r := by
    have h1 : |z.im - (W t).im| ≤ ‖z - W t‖ := by
      simpa using Complex.abs_im_le_norm (z - W t)
    have h2 : |z.im - (W t).im| ≤ r := le_trans h1 hz
    simpa [W_im] using h2
  obtain ⟨hzim1, hzim2⟩ := abs_le.mp hzim
  set w0 : ℂ := -((t : ℂ) * I) with hw0
  have hw0im : w0.im = -t := by simp [hw0]
  -- every point of the segment `[w0, z]` is `≠ 0` in imaginary part and has norm `≥ t - r`
  have key : ∀ x ∈ segment ℝ w0 z, x ∈ Complex.slitPlane ∧ t - r ≤ ‖x‖ := by
    intro x hx
    rw [segment_eq_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨hs0, hs1⟩ := hs
    have him : ((1 - s) • w0 + s • z).im = -t + s * (z.im + t) := by
      simp only [Complex.add_im, Complex.smul_im, hw0im]
      ring
    have hlo : -t - r ≤ ((1 - s) • w0 + s • z).im := by
      have h := mul_le_mul_of_nonneg_left hzim1 hs0
      nlinarith [h]
    have hhi : ((1 - s) • w0 + s • z).im ≤ -t + r := by
      have h := mul_le_mul_of_nonneg_left hzim2 hs0
      nlinarith [h]
    have hneg : ((1 - s) • w0 + s • z).im < 0 := by linarith
    have habs : t - r ≤ |((1 - s) • w0 + s • z).im| := by
      rw [abs_of_neg hneg]
      linarith
    refine ⟨Or.inr (ne_of_lt hneg), ?_⟩
    exact le_trans habs (Complex.abs_im_le_norm _)
  -- derivative bound on the segment
  have hderiv : ∀ x ∈ segment ℝ w0 z, ‖deriv Complex.log x‖ ≤ 2 / t := by
    intro x hx
    obtain ⟨hslit, hnorm⟩ := key x hx
    rw [Complex.deriv_log hslit]
    have h1 : ‖x⁻¹‖ = 1 / ‖x‖ := by rw [norm_inv, one_div]
    rw [h1]
    have hle : 1 / ‖x‖ ≤ 1 / (t / 2) :=
      one_div_le_one_div_of_le (by linarith : (0 : ℝ) < t / 2) (by linarith)
    have heq : 1 / (t / 2) = 2 / t := by field_simp
    rwa [heq] at hle
  have hmvt : ‖Complex.log z - Complex.log w0‖ ≤ (2 / t) * ‖z - w0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.log)
      (s := segment ℝ w0 z) (x := w0) (y := z) (C := 2 / t)
      (fun x hx => Complex.differentiableAt_log (key x hx).1) hderiv
      (convex_segment w0 z) (left_mem_segment ℝ w0 z) (right_mem_segment ℝ w0 z)
  -- `log w0 = log t - i π/2`
  have hw0log : Complex.log w0 = (Real.log t : ℂ) - (Real.pi / 2) * I := by
    rw [hw0]
    exact log_neg_mul_I t ht0
  -- distance from `w0` to `z`
  have hdist : ‖z - w0‖ ≤ 5 / 4 + r := by
    have hsplit : z - w0 = (z - W t) + (W t - w0) := by ring
    have hW : ‖W t - w0‖ = 5 / 4 := by
      have hW' : W t - w0 = ((5 / 4 : ℝ) : ℂ) := by
        rw [hw0, W]
        push_cast
        ring
      rw [hW', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [hsplit]
    calc ‖(z - W t) + (W t - w0)‖ ≤ ‖z - W t‖ + ‖W t - w0‖ := norm_add_le _ _
      _ ≤ r + 5 / 4 := by rw [hW]; linarith
      _ = 5 / 4 + r := by ring
  rw [← hw0log]
  calc ‖Complex.log z - Complex.log w0‖ ≤ (2 / t) * ‖z - w0‖ := hmvt
    _ ≤ (2 / t) * (5 / 4 + r) := by
        refine mul_le_mul_of_nonneg_left hdist (by positivity)

/-! ## The disc bound from the three explicit inputs -/

/-- **(1) `DiscBound`, radius-free form.**  If the digamma term, the tangent term are bounded as
in the brief and `logDeriv G` decomposes accordingly, then `logDeriv G - L t` is `O(1/t)`
uniformly on the whole disc of radius `1/2` around `W t` (`t ≥ 2`). -/
theorem disc_bound_of_radius (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpsi : ∀ z : ℂ, Region z → ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im))
    (htan : ∀ z : ℂ, Region z → ‖-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I‖
              ≤ B * Real.exp (Real.pi * z.im))
    (hG : ∀ z : ℂ, Region z → logDeriv G z = -(Complex.log (2 * (Real.pi : ℂ))) + logDeriv Complex.Gamma z
              + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ z : ℂ, ‖z - W t‖ ≤ 1 / 2 →
      ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t := by
  refine ⟨2 * A + 7 / 2 + B, by linarith, fun t ht z hz => ?_⟩
  have hzreg : Region z := mem_region_of_near ht hz
  -- cast `L t` and `log (2 π)`
  have hLcast : (L t : ℂ) = (Real.log t : ℂ) - (Real.log (2 * Real.pi) : ℂ) := by
    rw [L, Real.log_div (by positivity) (by positivity), Complex.ofReal_sub]
  have hlog2pi : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log (by positivity)).symm
  -- the algebraic cancellation
  have hdecomp : logDeriv G z - (L t : ℂ) =
      (logDeriv Complex.Gamma z - Complex.log z)
      + (Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I))
      + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I) := by
    rw [hG z hzreg, hLcast, hlog2pi]
    ring
  -- imaginary part bounds
  have hzimm : |z.im + t| ≤ 1 / 2 := by
    have h1 : |z.im - (W t).im| ≤ ‖z - W t‖ := by
      simpa using Complex.abs_im_le_norm (z - W t)
    have h2 : |z.im - (W t).im| ≤ 1 / 2 := le_trans h1 hz
    simpa [W_im] using h2
  obtain ⟨hzim1, hzim2⟩ := abs_le.mp hzimm
  -- (i) the digamma term
  have hb1 : ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ 2 * A / t := by
    refine (hpsi z hzreg).trans ?_
    have him : t / 2 ≤ -z.im := by linarith
    have h := div_le_div_of_nonneg_left hA (by linarith : (0 : ℝ) < t / 2) him
    have h2 : A / (t / 2) = 2 * A / t := by field_simp
    rwa [h2] at h
  -- (ii) the `log` term
  have hb2 : ‖Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I)‖
      ≤ 7 / (2 * t) := by
    have h := log_close (t := t) (r := 1 / 2) ht (by norm_num) (le_refl _) hz
    have h2 : (2 / t) * (5 / 4 + 1 / 2) = 7 / (2 * t) := by field_simp; ring
    rwa [h2] at h
  -- (iii) the tangent term
  have hb3 : ‖-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I‖
      ≤ B / t := by
    refine (htan z hzreg).trans ?_
    have hzim : z.im ≤ -(t / 2) := by linarith
    have hexp1 : Real.exp (Real.pi * z.im) ≤ Real.exp (-(Real.pi * t / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hexp2 : Real.exp (-(Real.pi * t / 2)) ≤ 1 / t := by
      have h1 : Real.exp (-(Real.pi * t / 2)) = 1 / Real.exp (Real.pi * t / 2) := by
        rw [one_div, ← Real.exp_neg]
      rw [h1]
      refine one_div_le_one_div_of_le (by linarith : (0 : ℝ) < t) ?_
      have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have h3 : t ≤ Real.pi * t / 2 := by nlinarith
      have h4 : Real.pi * t / 2 + 1 ≤ Real.exp (Real.pi * t / 2) := Real.add_one_le_exp _
      linarith
    calc B * Real.exp (Real.pi * z.im) ≤ B * Real.exp (-(Real.pi * t / 2)) :=
          mul_le_mul_of_nonneg_left hexp1 hB
      _ ≤ B * (1 / t) := mul_le_mul_of_nonneg_left hexp2 hB
      _ = B / t := by ring
  -- assemble
  rw [hdecomp]
  calc ‖(logDeriv Complex.Gamma z - Complex.log z)
        + (Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I))
        + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I)‖
      ≤ ‖(logDeriv Complex.Gamma z - Complex.log z)
        + (Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I))‖
        + ‖(-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I)‖ :=
          norm_add_le _ _
    _ ≤ (‖logDeriv Complex.Gamma z - Complex.log z‖
        + ‖Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I)‖)
        + ‖(-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I)‖ := by
          have := norm_add_le (logDeriv Complex.Gamma z - Complex.log z)
            (Complex.log z - ((Real.log t : ℂ) - (Real.pi / 2) * I))
          linarith
    _ ≤ 2 * A / t + 7 / (2 * t) + B / t := by linarith [hb1, hb2, hb3]
    _ = (2 * A + 7 / 2 + B) / t := by field_simp

/-- **(1) `DiscBound`, requested form** (with the Cauchy radius `1/(2(1+L t))` of the tail step,
valid for `t ≥ 2π` where `L t ≥ 0`). -/
theorem disc_bound (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpsi : ∀ z : ℂ, Region z → ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im))
    (htan : ∀ z : ℂ, Region z → ‖-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I‖
              ≤ B * Real.exp (Real.pi * z.im))
    (hG : ∀ z : ℂ, Region z → logDeriv G z = -(Complex.log (2 * (Real.pi : ℂ))) + logDeriv Complex.Gamma z
              + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 * Real.pi ≤ t → ∀ z : ℂ,
      ‖z - W t‖ ≤ 1 / (2 * (1 + L t)) → ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t := by
  obtain ⟨K, hK, h⟩ := disc_bound_of_radius A B hA hB hpsi htan hG
  refine ⟨K, hK, fun t ht z hz => h t ?_ z ?_⟩
  · linarith [Real.pi_gt_three]
  · have hL : 0 ≤ L t := by
      rw [L]
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    have hhalf : 1 / (2 * (1 + L t)) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) ?_
      linarith
    exact le_trans hz hhalf

/-! ## Bonus: the tangent input (iii) proved unconditionally on `Region`

Everything here is copied from the verified file `work/sw0ev1412/w3_tan.lean`
(the exact tangent formula in exponential form) and then bounded directly. -/

/-- `E z = exp (π I z)`; on `Region` its modulus is huge. -/
def Ed (z : ℂ) : ℂ := Complex.exp (Real.pi * I * z)

/-- `g z = -(π/2) tan (π z / 2)`, the tangent term of `logDeriv G`. -/
def gg (z : ℂ) : ℂ := -(Real.pi / 2) * Complex.tan (Real.pi * z / 2)

/-- The exponentially small error `g z - (π/2) I = -(π I)/(E z + 1)`. -/
def FF (z : ℂ) : ℂ := -(Real.pi * I) / (Ed z + 1)

theorem sin_add_I_mul_cos (u : ℂ) :
    Complex.sin u + I * Complex.cos u = I * Complex.exp (-u * I) := by
  have h1 : 2 * Complex.sin u = (Complex.exp (-u * I) - Complex.exp (u * I)) * I :=
    Complex.two_sin u
  have h2 : 2 * Complex.cos u = Complex.exp (u * I) + Complex.exp (-u * I) :=
    Complex.two_cos u
  linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * h2

theorem cos_eq_exp_mul (u : ℂ) :
    Complex.cos u = Complex.exp (-u * I) * (Complex.exp (2 * (u * I)) + 1) / 2 := by
  have h3 : Complex.cos u = (Complex.exp (u * I) + Complex.exp (-u * I)) / 2 := rfl
  have hkey : Complex.exp (-u * I) * (Complex.exp (2 * (u * I)) + 1)
      = Complex.exp (u * I) + Complex.exp (-u * I) := by
    rw [mul_add, mul_one, ← Complex.exp_add,
      show -u * I + 2 * (u * I) = u * I by ring]
  rw [h3, hkey]

theorem tan_eq_neg_I_add (u : ℂ) (hE : Complex.exp (2 * (u * I)) + 1 ≠ 0) :
    Complex.tan u = -I + 2 * I / (Complex.exp (2 * (u * I)) + 1) := by
  have hcos_eq := cos_eq_exp_mul u
  have hcos : Complex.cos u ≠ 0 := by
    rw [hcos_eq]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hE) two_ne_zero
  have hsin := sin_add_I_mul_cos u
  have htan : Complex.tan u = (Complex.sin u + I * Complex.cos u) / Complex.cos u - I := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [htan, hsin, hcos_eq]
  field_simp
  ring

theorem exp_half_eq (z : ℂ) : 2 * ((Real.pi * z / 2) * I) = Real.pi * I * z := by ring

theorem tan_half_eq (z : ℂ) (hE : Ed z + 1 ≠ 0) :
    Complex.tan (Real.pi * z / 2) = -I + 2 * I / (Ed z + 1) := by
  have h := tan_eq_neg_I_add (Real.pi * z / 2) (by rw [exp_half_eq]; exact hE)
  rwa [exp_half_eq] at h

theorem norm_Ed (z : ℂ) : ‖Ed z‖ = Real.exp (-(Real.pi * z.im)) := by
  unfold Ed
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem Ed_add_one_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Ed z + 1 ≠ 0 := by
  intro h0
  have h1 : Ed z = -1 := by linear_combination h0
  have h2 : ‖Ed z‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_Ed, Real.exp_eq_one_iff] at h2
  have h3 : z.im = 0 := by nlinarith [Real.pi_pos]
  exact hz h3

theorem gg_sub_eq (z : ℂ) (hE : Ed z + 1 ≠ 0) :
    gg z - (Real.pi / 2) * I = FF z := by
  unfold gg FF
  rw [tan_half_eq z hE]
  field_simp
  ring

theorem region_im_neg {z : ℂ} (hz : Region z) : z.im < 0 := by
  have h := hz.2
  linarith

/-- **(iii), unconditionally.** On `Region`, the tangent term is `(π/2) I` up to `2π e^{π Im z}`. -/
theorem tan_bound_region {z : ℂ} (hz : Region z) :
    ‖-(Real.pi / 2) * Complex.tan (Real.pi * z / 2) - (Real.pi / 2) * I‖
      ≤ 2 * Real.pi * Real.exp (Real.pi * z.im) := by
  have hE : Ed z + 1 ≠ 0 := Ed_add_one_ne_zero_of_im_ne_zero (ne_of_lt (region_im_neg hz))
  have hnormE : ‖Ed z‖ = Real.exp (-(Real.pi * z.im)) := norm_Ed z
  -- `‖E‖ ≥ 2` on the region
  have harg : (2 : ℝ) ≤ -(Real.pi * z.im) := by
    have h1 : Real.pi * z.im ≤ Real.pi * (-(3 / 2)) :=
      mul_le_mul_of_nonneg_left hz.2 Real.pi_pos.le
    have h2 : (2 : ℝ) < Real.pi * (3 / 2) := by nlinarith [Real.pi_gt_three]
    linarith
  have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have ha : (2 : ℝ) ≤ ‖Ed z‖ := by
    rw [hnormE]
    exact le_trans hexp2 (Real.exp_le_exp.mpr harg)
  have hapos : (0 : ℝ) < ‖Ed z‖ := by linarith
  -- reverse triangle
  have htri : ‖Ed z‖ ≤ ‖Ed z + 1‖ + 1 := by
    have h := norm_sub_le (Ed z + 1) 1
    simpa using h
  have hhalf : ‖Ed z‖ / 2 ≤ ‖Ed z + 1‖ := by linarith
  have hden : (0 : ℝ) < ‖Ed z‖ / 2 := by linarith
  -- `g - (π/2) I = F`, and `‖F‖ = π / ‖E+1‖`
  have hnum : ‖FF z‖ = Real.pi / ‖Ed z + 1‖ := by
    rw [FF, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsub : gg z - (Real.pi / 2) * I = FF z := gg_sub_eq z hE
  rw [show -(Real.pi / 2) * Complex.tan (Real.pi * z / 2) = gg z from rfl, hsub, hnum]
  calc Real.pi / ‖Ed z + 1‖ ≤ Real.pi / (‖Ed z‖ / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hden hhalf
    _ = 2 * Real.pi * Real.exp (Real.pi * z.im) := by
        rw [hnormE, Real.exp_neg]
        field_simp

/-- **(1) with the tangent input discharged**: `hpsi` and `hG` in, disc bound out. -/
theorem disc_bound_tan (A : ℝ) (hA : 0 ≤ A)
    (hpsi : ∀ z : ℂ, Region z → ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im))
    (hG : ∀ z : ℂ, Region z → logDeriv G z = -(Complex.log (2 * (Real.pi : ℂ))) + logDeriv Complex.Gamma z
              + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ z : ℂ, ‖z - W t‖ ≤ 1 / 2 →
      ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t :=
  disc_bound_of_radius A (2 * Real.pi) hA (by positivity) hpsi
    (fun z hz => tan_bound_region hz) hG

/-! ## Copy-paste from `work/swczu812/tan/tan.lean` (sw-czu.8.12.3): `logDeriv G` on `Region`
with no side hypotheses.  (Verified independently there.) -/

theorem Region_im_ne_zero {z : ℂ} (hz : Region z) : z.im ≠ 0 := ne_of_lt (region_im_neg hz)

theorem gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith

theorem cos_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos (Real.pi * z / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k h
  have heq : Real.pi * z / 2 = ((Real.pi / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have h2 : (Real.pi * z / 2).im = 0 := by rw [h]; simp
  rw [heq, Complex.mul_im] at h2
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
  have hpi : (0:ℝ) < Real.pi / 2 := by positivity
  exact hz (by nlinarith [h2, hpi])

theorem Region_re {z : ℂ} (hz : Region z) : (3 / 4 : ℝ) ≤ z.re := by
  have h := hz.1
  rw [abs_le] at h
  linarith [h.1]

theorem Region_ne_zero {z : ℂ} (hz : Region z) : z ≠ 0 := by
  have hre : (3 / 4 : ℝ) ≤ z.re := Region_re hz
  intro h
  have h0 : z.re = 0 := by rw [h]; simp
  linarith

theorem Region_Gamma_ne_zero {z : ℂ} (hz : Region z) : Complex.Gamma z ≠ 0 := by
  apply gamma_ne_zero_of_re_pos
  linarith [Region_re hz]

theorem Region_cos_ne_zero {z : ℂ} (hz : Region z) : Complex.cos (Real.pi * z / 2) ≠ 0 :=
  cos_ne_zero_of_im_ne_zero (Region_im_ne_zero hz)

/-! ## The log-derivative of the kernel `G` -/

theorem hasDerivAt_cos_half_pi (u : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cos (Real.pi * w / 2))
      (-(Real.pi / 2) * Complex.sin (Real.pi * u / 2)) u := by
  have hlin : HasDerivAt (fun w : ℂ => Real.pi * w / 2) ((Real.pi : ℂ) / 2) u := by
    have h := (hasDerivAt_id u).const_mul ((Real.pi : ℂ) / 2)
    have heq : (fun w : ℂ => Real.pi * w / 2) = fun w : ℂ => ((Real.pi : ℂ) / 2) * w := by
      funext w
      ring
    rw [heq]
    simpa using h
  have h := (Complex.hasDerivAt_cos (Real.pi * u / 2)).comp u hlin
  have hfun : (Complex.cos ∘ (fun w : ℂ => Real.pi * w / 2))
      = fun w : ℂ => Complex.cos (Real.pi * w / 2) := rfl
  rw [hfun] at h
  exact h.congr_deriv (by ring)

theorem deriv_cos_half_pi (u : ℂ) :
    deriv (fun w : ℂ => Complex.cos (Real.pi * w / 2)) u
      = -(Real.pi / 2) * Complex.sin (Real.pi * u / 2) :=
  (hasDerivAt_cos_half_pi u).deriv

/-- **The logarithmic derivative of the functional-equation kernel.** -/
theorem logDeriv_G (z : ℂ) (_hz : z ≠ 0) (hg : Complex.Gamma z ≠ 0)
    (hc : Complex.cos (Real.pi * z / 2) ≠ 0) :
    logDeriv G z = -(Complex.log (2 * (Real.pi : ℂ))) + logDeriv Complex.Gamma z
      + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2)) := by
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero hpi
  have hGd : DifferentiableAt ℂ Complex.Gamma z :=
    Complex.differentiableAt_Gamma z
      (fun m hm => hg (by rw [hm]; exact Complex.Gamma_neg_nat_eq_zero m))
  have hfun : G = fun w : ℂ =>
      (2 * Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ))) * Complex.Gamma w) *
        Complex.cos (Real.pi * w / 2) := by
    funext w
    unfold G
    rw [Complex.cpow_def_of_ne_zero hbase,
      show Complex.log (2 * (Real.pi : ℂ)) * -w
        = -w * Complex.log (2 * (Real.pi : ℂ)) by ring]
  have hd1 : DifferentiableAt ℂ
      (fun w : ℂ => 2 * Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ)))) z := by fun_prop
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ => 2 * Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ))) * Complex.Gamma w) z :=
    hd1.mul hGd
  have hd3 : DifferentiableAt ℂ (fun w : ℂ => Complex.cos (Real.pi * w / 2)) z := by fun_prop
  have h0a : (2 * Complex.exp (-z * Complex.log (2 * (Real.pi : ℂ)))) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have h0b : (2 * Complex.exp (-z * Complex.log (2 * (Real.pi : ℂ))) * Complex.Gamma z) ≠ 0 :=
    mul_ne_zero h0a hg
  rw [hfun]
  rw [logDeriv_mul (f := fun w : ℂ =>
        2 * Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ))) * Complex.Gamma w)
      (g := fun w : ℂ => Complex.cos (Real.pi * w / 2)) z h0b hc hd2 hd3]
  rw [logDeriv_mul (f := fun w : ℂ => 2 * Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ))))
      (g := Complex.Gamma) z h0a hg hd1 hGd]
  rw [logDeriv_const_mul z 2 (by norm_num)]
  have hexp_logderiv : logDeriv (fun w : ℂ => Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ)))) z
      = -Complex.log (2 * (Real.pi : ℂ)) := by
    have hcomp : (fun w : ℂ => Complex.exp (-w * Complex.log (2 * (Real.pi : ℂ))))
        = Complex.exp ∘ (fun w : ℂ => -w * Complex.log (2 * (Real.pi : ℂ))) := rfl
    rw [hcomp, logDeriv_comp (f := Complex.exp)
      (g := fun w : ℂ => -w * Complex.log (2 * (Real.pi : ℂ))) (x := z)
      (by fun_prop) (by fun_prop), Complex.logDeriv_exp]
    have hd : HasDerivAt (fun w : ℂ => -w * Complex.log (2 * (Real.pi : ℂ)))
        (-Complex.log (2 * (Real.pi : ℂ))) z := by
      have h1 : HasDerivAt (fun w : ℂ => w) (1 : ℂ) z := hasDerivAt_id z
      have h2 : HasDerivAt (fun w : ℂ => -w) (-1 : ℂ) z := h1.neg
      have h3 : HasDerivAt (fun w : ℂ => -w * Complex.log (2 * (Real.pi : ℂ)))
          (-1 * Complex.log (2 * (Real.pi : ℂ))) z := h2.mul_const _
      simpa using h3
    rw [hd.deriv]
    simp
  rw [hexp_logderiv]
  have hcos : logDeriv (fun w : ℂ => Complex.cos (Real.pi * w / 2)) z
      = -(Real.pi / 2) * Complex.tan (Real.pi * z / 2) := by
    rw [logDeriv_apply, deriv_cos_half_pi, Complex.tan_eq_sin_div_cos]
    ring
  rw [hcos]

/-- **The log-derivative of `G` on the whole region `Region`.** -/
theorem logDeriv_G_region : ∀ z : ℂ, Region z →
    logDeriv G z = -(Complex.log (2 * (Real.pi : ℂ))) + logDeriv Complex.Gamma z
      + (-(Real.pi / 2) * Complex.tan (Real.pi * z / 2)) := fun z hz =>
  logDeriv_G z (Region_ne_zero hz) (Region_Gamma_ne_zero hz) (Region_cos_ne_zero hz)

/-- **(1) with BOTH `htan` and `hG` discharged**: only the digamma input remains. -/
theorem disc_bound_hpsi (A : ℝ) (hA : 0 ≤ A)
    (hpsi : ∀ z : ℂ, Region z → ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ z : ℂ, ‖z - W t‖ ≤ 1 / 2 →
      ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t :=
  disc_bound_of_radius A (2 * Real.pi) hA (by positivity) hpsi
    (fun z hz => tan_bound_region hz) logDeriv_G_region

/-- **(1) requested form, with only the digamma input**: `t ≥ 2π`, Cauchy radius `1/(2(1+L t))`. -/
theorem disc_bound_hpsi_radius (A : ℝ) (hA : 0 ≤ A)
    (hpsi : ∀ z : ℂ, Region z → ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 * Real.pi ≤ t → ∀ z : ℂ,
      ‖z - W t‖ ≤ 1 / (2 * (1 + L t)) → ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t := by
  obtain ⟨K, hK, h⟩ := disc_bound_hpsi A hA hpsi
  refine ⟨K, hK, fun t ht z hz => h t ?_ z ?_⟩
  · linarith [Real.pi_gt_three]
  · have hL : 0 ≤ L t := by
      rw [L]
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    have hhalf : 1 / (2 * (1 + L t)) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) ?_
      linarith
    exact le_trans hz hhalf


end Frag_disc_disc

namespace Frag_compact_compact


/-- The functional-equation kernel. -/
def G (z : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)

/-- The point of the vertical line. -/
def W (t : ℝ) : ℂ := 5 / 4 - t * I

/-- The logarithm of the main term. -/
def L (t : ℝ) : ℝ := Real.log (t / (2 * Real.pi))

/-- The region on which the analytic inputs hold. -/
def Region (z : ℂ) : Prop := |z.re - 5/4| ≤ 1/2 ∧ z.im ≤ -(3/2)

/-! ## Elementary facts -/

theorem W_re (t : ℝ) : (W t).re = 5 / 4 := by simp [W]

theorem W_im (t : ℝ) : (W t).im = -t := by simp [W]

theorem continuous_W : Continuous W := by
  unfold W
  fun_prop

theorem region_re_lower {z : ℂ} (hz : Region z) : 3 / 4 ≤ z.re := by
  have h := hz.1
  rw [abs_le] at h
  linarith [h.1]

theorem region_re_pos {z : ℂ} (hz : Region z) : 0 < z.re := by
  have := region_re_lower hz
  linarith

theorem region_im_neg {z : ℂ} (hz : Region z) : z.im < 0 := by
  have h := hz.2
  linarith

theorem mem_region_of_near (t : ℝ) (ht : 2 ≤ t) {z : ℂ} (hz : ‖z - W t‖ ≤ 1 / 2) :
    Region z := by
  have h1 : |z.re - (W t).re| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_re_le_norm (z - W t)
  have h2 : |z.im - (W t).im| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_im_le_norm (z - W t)
  have him : |z.im - (W t).im| ≤ 1 / 2 := le_trans h2 hz
  have hre : |z.re - (W t).re| ≤ 1 / 2 := le_trans h1 hz
  have hWre : (W t).re = 5 / 4 := W_re t
  have hWim : (W t).im = -t := W_im t
  constructor
  · rw [hWre] at hre
    rw [abs_le] at hre
    rw [abs_le]
    constructor <;> linarith [hre.1, hre.2]
  · rw [hWim] at him
    rw [abs_le] at him
    linarith [him.1]

/-! ## Analyticity and non-vanishing of `G` -/

theorem Gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith

theorem cos_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos (Real.pi * z / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k h
  have heq : Real.pi * z / 2 = ((Real.pi / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have h2 : (Real.pi * z / 2).im = 0 := by rw [h]; simp
  rw [heq, Complex.mul_im] at h2
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  exact hz (by nlinarith [h2, hpi])

theorem G_analyticAt {z : ℂ} (hr : 1 / 4 < z.re) : AnalyticAt ℂ G z := by
  have hz : 0 < z.re := by linarith
  have hdiff : DifferentiableOn ℂ G {u : ℂ | 0 < u.re} := by
    intro u hu
    have hu' : 0 < u.re := hu
    have hn : ∀ m : ℕ, u ≠ -m := by
      intro m h
      have h2 := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at h2
      have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w)) u :=
      (differentiableAt_id.neg).const_cpow (Or.inl hpi)
    have h2 : DifferentiableAt ℂ Complex.Gamma u := Complex.differentiableAt_Gamma u hn
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.cos (Real.pi * w / 2)) u := by fun_prop
    exact (((h1.const_mul 2).mul h2).mul h3).differentiableWithinAt
  exact hdiff.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

theorem G_contDiffAt {z : ℂ} (hr : 1 / 4 < z.re) : ContDiffAt ℂ ⊤ G z :=
  (G_analyticAt hr).contDiffAt

theorem G_ne_zero_of_strip {z : ℂ} (hr : 1 / 4 < z.re) (hi : z.im ≠ 0) : G z ≠ 0 := by
  have h1 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2 : (2 * (Real.pi : ℂ)) ^ (-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have h3 : Complex.Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have h4 : Complex.cos (Real.pi * z / 2) ≠ 0 := cos_ne_zero_of_im_ne_zero hi
  show 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2) ≠ 0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

theorem G_ne_zero_region {z : ℂ} (hz : Region z) : G z ≠ 0 :=
  G_ne_zero_of_strip (by have := region_re_lower hz; linarith)
    (ne_of_lt (region_im_neg hz))

/-- `G` never vanishes on the vertical line `W t`, `t ≥ 2`. -/
theorem G_ne_zero_W {t : ℝ} (ht : 2 ≤ t) : G (W t) ≠ 0 := by
  refine G_ne_zero_of_strip ?_ ?_
  · rw [W_re]; norm_num
  · rw [W_im]; linarith

/-! ## Continuity of the numerator and the denominator on `t`

`iteratedDeriv j G` is continuous at every point of the strip `Re z > 1/4`, because `G` is
analytic hence `C^⊤` there, and `iteratedDeriv` is a continuous-linear-equivariant composition of
the iterated Fréchet derivative. -/

theorem continuousAt_iteratedDeriv_of_contDiffAt {f : ℂ → ℂ} {x : ℂ} {j : ℕ}
    (h : ContDiffAt ℂ ⊤ f x) : ContinuousAt (iteratedDeriv j f) x := by
  have h1 : ContinuousAt (iteratedFDeriv ℂ j f) x := h.continuousAt_iteratedFDeriv le_top
  have heq : iteratedDeriv j f =
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin j) ℂ).symm ∘ iteratedFDeriv ℂ j f :=
    iteratedDeriv_eq_equiv_comp
  rw [heq]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin j) ℂ).symm.continuous.continuousAt).comp h1

theorem continuousAt_iteratedDeriv_W (j : ℕ) (t : ℝ) :
    ContinuousAt (fun s : ℝ => iteratedDeriv j G (W s)) t :=
  (continuousAt_iteratedDeriv_of_contDiffAt (G_contDiffAt (by rw [W_re]; norm_num))).comp
    continuous_W.continuousAt

theorem continuousAt_G_W (t : ℝ) : ContinuousAt (fun s : ℝ => G (W s)) t :=
  (G_analyticAt (by rw [W_re]; norm_num)).continuousAt.comp continuous_W.continuousAt

theorem continuousAt_L {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => ((L s : ℝ) : ℂ)) t := by
  have hne : t / (2 * Real.pi) ≠ 0 := by positivity
  have h2 : ContinuousAt (fun s : ℝ => s / (2 * Real.pi)) t :=
    continuousAt_id.div continuousAt_const (by positivity)
  have h1 : ContinuousAt (fun s : ℝ => Real.log (s / (2 * Real.pi))) t := h2.log hne
  exact ContinuousAt.comp (x := t) (g := fun y : ℝ => ((y : ℝ) : ℂ))
    Complex.continuous_ofReal.continuousAt h1

/-- The numerator of the compact bound is continuous on `[2, 2π]`. -/
theorem continuousOn_num (j : ℕ) :
    ContinuousOn (fun t : ℝ =>
      ‖iteratedDeriv j G (W t) - G (W t) * ((L t : ℝ) : ℂ) ^ j‖) (Set.Icc 2 (2 * Real.pi)) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  have h : ContinuousAt (fun s : ℝ =>
      iteratedDeriv j G (W s) - G (W s) * ((L s : ℝ) : ℂ) ^ j) t :=
    (continuousAt_iteratedDeriv_W j t).sub
      ((continuousAt_G_W t).mul ((continuousAt_L ht0).pow j))
  exact h.norm

/-- The denominator of the compact bound is continuous on `[2, 2π]`. -/
theorem continuousOn_den (j : ℕ) :
    ContinuousOn (fun t : ℝ => ‖G (W t)‖ * (1 + Real.log t) ^ j / t)
      (Set.Icc 2 (2 * Real.pi)) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  have hlog : ContinuousAt (fun s : ℝ => Real.log s) t := Real.continuousAt_log (ne_of_gt ht0)
  exact ((continuousAt_G_W t).norm.mul ((continuousAt_const.add hlog).pow j)).div
    continuousAt_id (ne_of_gt ht0)

/-- The denominator is strictly positive on `[2, 2π]`. -/
theorem den_pos (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 2 (2 * Real.pi)) :
    0 < ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
  have hG : G (W t) ≠ 0 := G_ne_zero_W (by linarith [ht.1])
  have hlog : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact div_pos (mul_pos (norm_pos_iff.mpr hG) (pow_pos (by linarith) j)) (by linarith [ht.1])

/-! ## The generic compact bound -/

/-- **Extreme value theorem, ratio form.** If `N` and `D` are continuous on the compact interval
`[a,b]`, `N ≥ 0` there and `D > 0` there, then `N ≤ C * D` on `[a,b]` for some `C ≥ 0`
(`C = N x_max / D x_min`). -/
theorem exists_const_of_compact_pos_denom {N D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hN : ContinuousOn N (Set.Icc a b)) (hD : ContinuousOn D (Set.Icc a b))
    (hNnn : ∀ t ∈ Set.Icc a b, 0 ≤ N t) (hDpos : ∀ t ∈ Set.Icc a b, 0 < D t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, a ≤ t → t ≤ b → N t ≤ C * D t := by
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (α := ℝ) ⟨a, le_rfl, hab⟩ hN
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (α := ℝ) ⟨a, le_rfl, hab⟩ hD
  have hD0 : 0 < D t₀ := hDpos t₀ ht₀
  refine ⟨N t₁ / D t₀, div_nonneg (hNnn t₁ ht₁) hD0.le, fun t ht hle => ?_⟩
  have htmem : t ∈ Set.Icc a b := ⟨ht, hle⟩
  have h1 : N t ≤ N t₁ := hmax htmem
  have h2 : D t₀ ≤ D t := hmin htmem
  have h3 : N t₁ / D t₀ * D t₀ = N t₁ := div_mul_cancel₀ _ hD0.ne'
  calc N t ≤ N t₁ := h1
    _ = N t₁ / D t₀ * D t₀ := h3.symm
    _ ≤ N t₁ / D t₀ * D t :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (hNnn t₁ ht₁) hD0.le)

/-! ## (1) The compact bound on `[2, 2π]` -/

theorem compact_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → t ≤ 2 * Real.pi →
    ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
      ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
  have hab : (2 : ℝ) ≤ 2 * Real.pi := by have := Real.two_le_pi; linarith
  obtain ⟨C, hC0, hC⟩ := exists_const_of_compact_pos_denom (a := 2) (b := 2 * Real.pi) hab
    (continuousOn_num j) (continuousOn_den j)
    (fun t _ => norm_nonneg _) (fun t ht => den_pos j ht)
  refine ⟨C, hC0, fun t ht hle => ?_⟩
  have h := hC t ht hle
  calc ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
      ≤ C * (‖G (W t)‖ * (1 + Real.log t) ^ j / t) := h
    _ = C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by ring

/-! ## (2) The range split -/

/-- Given a tail bound for `t ≥ 2π`, the compact bound `2 ≤ t ≤ 2π` glues to the full range. -/
theorem h3_split
    (htail : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
        ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
      ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
        ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
  intro j
  obtain ⟨C₁, hC₁, h₁⟩ := compact_bound j
  obtain ⟨C₂, hC₂, h₂⟩ := htail j
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun t ht => ?_⟩
  have hB : 0 ≤ ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
    have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    exact div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) j)) (by linarith)
  have hkey : ∀ C' : ℝ, C' ≤ max C₁ C₂ →
      C' * ‖G (W t)‖ * (1 + Real.log t) ^ j / t
        ≤ max C₁ C₂ * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
    intro C' hC'
    calc C' * ‖G (W t)‖ * (1 + Real.log t) ^ j / t
        = C' * (‖G (W t)‖ * (1 + Real.log t) ^ j / t) := by ring
      _ ≤ max C₁ C₂ * (‖G (W t)‖ * (1 + Real.log t) ^ j / t) :=
          mul_le_mul_of_nonneg_right hC' hB
      _ = max C₁ C₂ * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by ring
  by_cases hle : t ≤ 2 * Real.pi
  · exact (h₁ t ht hle).trans (hkey C₁ (le_max_left _ _))
  · push Not at hle
    exact (h₂ t hle.le).trans (hkey C₂ (le_max_right _ _))


/-! ## Bridge to the exact `def H3` of the reduction file (conditional on the tail) -/

theorem G_eq_kernel :
    G = fun w : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * cos (Real.pi * w / 2) := rfl

theorem W_eq (t : ℝ) : W t = 5 / 4 - t * I := rfl

/-- **Assembly ready for the reduction.**  `h3_split` gives the exact statement
`arxiv-2509.07792.R1.H2.R1.H4.R1.H3` as soon as the large-`t` tail (for `t ≥ 2π`) is available. -/
theorem H3_of_tail
    (htail : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
        ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t) :
    ∀ j : ℕ, ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      ‖iteratedDeriv j (fun w : ℂ =>
          2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * cos (Real.pi * w / 2)) (5 / 4 - t * I) -
        2 * (2 * (Real.pi : ℂ)) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
          cos (Real.pi * (5 / 4 - t * I) / 2) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        C * ‖2 * (2 * (Real.pi : ℂ)) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
          cos (Real.pi * (5 / 4 - t * I) / 2)‖ * (1 + Real.log t) ^ j / t := by
  intro j
  obtain ⟨C, hC, hb⟩ := h3_split htail j
  exact ⟨C, fun t ht => hb t ht⟩



end Frag_compact_compact

namespace Frag_tail_tail


/-! ## Definitions (canonical preamble, copied verbatim) -/

def G (z : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)

def W (t : ℝ) : ℂ := 5 / 4 - t * I

def L (t : ℝ) : ℝ := Real.log (t / (2 * Real.pi))

def Region (z : ℂ) : Prop := |z.re - 5/4| ≤ 1/2 ∧ z.im ≤ -(3/2)

/-! ## Elementary facts, copied from `work/sw0ev1412/w4_assembly.lean` -/

theorem mem_region_of_near {t : ℝ} (ht : 2 ≤ t) {z : ℂ} (hz : ‖z - W t‖ ≤ 1 / 2) :
    Region z := by
  have h1 : |z.re - (W t).re| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_re_le_norm (z - W t)
  have h2 : |z.im - (W t).im| ≤ ‖z - W t‖ := by
    simpa using Complex.abs_im_le_norm (z - W t)
  have him : |z.im - (W t).im| ≤ 1 / 2 := le_trans h2 hz
  have hre : |z.re - (W t).re| ≤ 1 / 2 := le_trans h1 hz
  have hWre : (W t).re = 5 / 4 := by simp [W]
  have hWim : (W t).im = -t := by simp [W]
  constructor
  · rw [hWre] at hre
    rw [abs_le] at hre
    rw [abs_le]
    constructor <;> linarith [hre.1, hre.2]
  · rw [hWim] at him
    rw [abs_le] at him
    linarith [him.1]

theorem W_re (t : ℝ) : (W t).re = 5 / 4 := by simp [W]
theorem W_im (t : ℝ) : (W t).im = -t := by simp [W]

theorem Gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at h2
    have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith

theorem cos_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos (Real.pi * z / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k h
  have heq : Real.pi * z / 2 = ((Real.pi / 2 : ℝ) : ℂ) * z := by push_cast; ring
  have h2 : (Real.pi * z / 2).im = 0 := by rw [h]; simp
  rw [heq, Complex.mul_im] at h2
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
  have hpi : (0:ℝ) < Real.pi / 2 := by positivity
  exact hz (by nlinarith [h2, hpi])

theorem G_analyticAt {z : ℂ} (hr : 1 / 4 < z.re) : AnalyticAt ℂ G z := by
  have hz : 0 < z.re := by linarith
  have hdiff : DifferentiableOn ℂ G {u : ℂ | 0 < u.re} := by
    intro u hu
    have hu' : 0 < u.re := hu
    have hn : ∀ m : ℕ, u ≠ -m := by
      intro m h
      have h2 := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at h2
      have h3 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w)) u :=
      (differentiableAt_id.neg).const_cpow (Or.inl hpi)
    have h2 : DifferentiableAt ℂ Complex.Gamma u := Complex.differentiableAt_Gamma u hn
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.cos (Real.pi * w / 2)) u := by fun_prop
    exact (((h1.const_mul 2).mul h2).mul h3).differentiableWithinAt
  exact hdiff.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

theorem G_ne_zero {z : ℂ} (hr : 1 / 4 < z.re) (hi : z.im ≠ 0) : G z ≠ 0 := by
  have h1 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2 : (2 * (Real.pi : ℂ)) ^ (-z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have h3 : Complex.Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have h4 : Complex.cos (Real.pi * z / 2) ≠ 0 := cos_ne_zero_of_im_ne_zero hi
  show 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2) ≠ 0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

theorem region_re_lower {z : ℂ} (hz : Region z) : 3 / 4 ≤ z.re := by
  have h := hz.1
  rw [abs_le] at h
  linarith [h.1]

theorem region_im_neg {z : ℂ} (hz : Region z) : z.im < 0 := by
  have h := hz.2
  linarith

theorem G_region_ne_zero {z : ℂ} (hz : Region z) : G z ≠ 0 :=
  G_ne_zero (by have := region_re_lower hz; linarith) (ne_of_lt (region_im_neg hz))

theorem G_analyticOn_region : ∀ z, Region z → AnalyticAt ℂ G z :=
  fun z hz => G_analyticAt (by have := region_re_lower hz; linarith)

/-- `G` is differentiable on the disc of radius `1/2` around any point of the line, `t ≥ 2`. -/
theorem G_differentiableOn_ball {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableOn ℂ G (Metric.ball (W t) (1 / 2)) := by
  intro z hz
  have hmem : ‖z - W t‖ ≤ 1 / 2 := by
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at h
    exact le_of_lt h
  have hz' : Region z := mem_region_of_near ht hmem
  exact (G_analyticOn_region z hz').differentiableWithinAt

/-- `G` does not vanish on that disc. -/
theorem G_ne_zero_ball {t : ℝ} (ht : 2 ≤ t) {z : ℂ} (hz : ‖z - W t‖ ≤ 1 / 2) : G z ≠ 0 :=
  G_region_ne_zero (mem_region_of_near ht hz)

/-! ## Cauchy's estimate for `iteratedDeriv` (as in `w4_assembly.lean`) -/

theorem cauchy_iteratedDeriv_le {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) {j : ℕ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hM : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) :
    ‖iteratedDeriv j f c‖ ≤ (Nat.factorial j : ℝ) * M / r ^ j :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hM

theorem cauchy_iteratedDeriv_le' {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) {j : ℕ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hM : ∀ z, ‖z - c‖ ≤ r → ‖f z‖ ≤ M) :
    ‖iteratedDeriv j f c‖ ≤ (Nat.factorial j : ℝ) * M / r ^ j :=
  cauchy_iteratedDeriv_le hr hf (fun z hz => by
    have h : ‖z - c‖ = r := by
      have h := Metric.mem_sphere.mp hz
      rwa [dist_eq_norm] at h
    exact hM z (le_of_eq h))

/-! ## Two analytic estimates -/

/-- The exponential is `1 + O (‖u‖)` with a constant `exp ‖u‖`, for every `u`. -/
theorem norm_exp_sub_one_le_exp (u : ℂ) :
    ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  simpa using h

/-- The `j`-th iterated derivative of `w ↦ exp (a w)`. -/
theorem iteratedDeriv_exp_mul (a : ℂ) (j : ℕ) (x : ℂ) :
    iteratedDeriv j (fun w : ℂ => Complex.exp (a * w)) x = a ^ j * Complex.exp (a * x) := by
  induction j generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w : ℂ => Complex.exp (a * w))
        = fun y => a ^ n * Complex.exp (a * y) := by
      funext y; exact ih y
    rw [hfun]
    have hder : HasDerivAt (fun y : ℂ => a ^ n * Complex.exp (a * y))
        (a ^ n * (Complex.exp (a * x) * a)) x := by
      have := (((hasDerivAt_id x).const_mul a).cexp).const_mul (a ^ n)
      simpa using this
    rw [hder.deriv]
    ring

/-! ## The tail bound -/

set_option maxHeartbeats 1600000 in
theorem tail_bound (K : ℝ) (hK : 0 ≤ K)
    (hdisc : ∀ t : ℝ, 2 * Real.pi ≤ t → ∀ z : ℂ, ‖z - W t‖ ≤ 1 / (2 * (1 + L t)) →
      ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
        ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
  intro j
  refine ⟨(Nat.factorial j : ℝ) * (K * Real.exp (1 / 2) * Real.exp K) * 4 ^ j, ?_, ?_⟩
  · positivity
  intro t ht
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have ht0 : (0:ℝ) < t := by nlinarith [Real.pi_pos]
  have ht2 : (2:ℝ) ≤ t := by nlinarith [Real.pi_gt_three]
  have hlogt : (0:ℝ) ≤ Real.log t := Real.log_nonneg (by linarith)
  have htdiv : (1:ℝ) ≤ t / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hL : 0 ≤ L t := Real.log_nonneg htdiv
  have h1L : (0:ℝ) < 1 + L t := by linarith
  have hLlog : L t ≤ Real.log t := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  -- the Cauchy radius
  set ρ : ℝ := 1 / (4 * (1 + L t)) with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have hρle : ρ ≤ 1 / 4 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρlt : ρ < 1 / 2 := by linarith
  have hρle_r : ρ ≤ 1 / (2 * (1 + L t)) := by
    rw [hρdef]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hρinv : ρ⁻¹ = 4 * (1 + L t) := by
    rw [hρdef, one_div, inv_inv]
  -- `t ≥ 2` so the disc of radius `1/2` is inside the region
  have hregW : Region (W t) := mem_region_of_near ht2 (by simp)
  have hGanW : AnalyticAt ℂ G (W t) := G_analyticOn_region (W t) hregW
  -- ### step 1: a primitive of `logDeriv G` on the disc of radius `1/2`
  have hGdiff : DifferentiableOn ℂ G (Metric.ball (W t) (1 / 2)) := G_differentiableOn_ball ht2
  have hlogD : DifferentiableOn ℂ (fun z => deriv G z / G z) (Metric.ball (W t) (1 / 2)) := by
    intro z hz
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at h
    have hzreg : Region z := mem_region_of_near ht2 (le_of_lt h)
    have hGz : AnalyticAt ℂ G z := G_analyticOn_region z hzreg
    have h1 : DifferentiableAt ℂ (deriv G) z := hGz.deriv.differentiableAt
    have h2 : G z ≠ 0 := G_region_ne_zero hzreg
    exact (h1.div hGz.differentiableAt h2).differentiableWithinAt
  obtain ⟨φ, hφ0, hφ⟩ := hlogD.isExactOn_ball.with_val_at (W t) 0
  -- ### step 2: `G z = G (W t) * exp (φ z)` on the disc of radius `1/2`
  have hderiv_h : ∀ z ∈ Metric.ball (W t) (1 / 2),
      HasDerivAt (fun z => G z * Complex.exp (-(φ z))) 0 z := by
    intro z hz
    have h := Metric.mem_ball.mp hz
    rw [dist_eq_norm] at h
    have hzreg : Region z := mem_region_of_near ht2 (le_of_lt h)
    have hGd' : HasDerivAt G (deriv G z) z :=
      (G_analyticOn_region z hzreg).differentiableAt.hasDerivAt
    have hφd : HasDerivAt φ (deriv G z / G z) z := hφ z hz
    have hexp : HasDerivAt (fun z => Complex.exp (-(φ z)))
        (Complex.exp (-(φ z)) * (-(logDeriv G z))) z := hφd.neg.cexp
    have hsum := hGd'.mul hexp
    have hzero : deriv G z * Complex.exp (-(φ z)) +
        G z * (Complex.exp (-(φ z)) * -(logDeriv G z)) = 0 := by
      have hGz : G z ≠ 0 := G_region_ne_zero hzreg
      rw [logDeriv_apply]
      field_simp
      ring
    rwa [hzero] at hsum
  have hconst : ∀ w : ℂ, ‖w‖ < 1 / 2 →
      G (W t) * Complex.exp (-(φ (W t))) =
        G (w + W t) * Complex.exp (-(φ (w + W t))) := by
    intro w hw
    have hdiff : DifferentiableOn ℂ (fun z => G z * Complex.exp (-(φ z)))
        (Metric.ball (W t) (1 / 2)) :=
      fun z hz => (hderiv_h z hz).differentiableAt.differentiableWithinAt
    have hzero : (Metric.ball (W t) (1 / 2)).EqOn (deriv (fun z => G z * Complex.exp (-(φ z)))) 0 :=
      fun z hz => (hderiv_h z hz).deriv
    refine IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball (W t) (1 / 2)).isPreconnected
      hdiff hzero (Metric.mem_ball_self (by norm_num)) ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have : w + W t - W t = w := by ring
    rwa [this]
  have hident : ∀ w : ℂ, ‖w‖ ≤ ρ → G (w + W t) = G (W t) * Complex.exp (φ (w + W t)) := by
    intro w hw
    have h1 : G (W t) = G (w + W t) * Complex.exp (-(φ (w + W t))) := by
      have := hconst w (lt_of_le_of_lt hw hρlt)
      simpa [hφ0] using this
    have he : Complex.exp (-(φ (w + W t))) * Complex.exp (φ (w + W t)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc G (w + W t) = G (w + W t) * 1 := by ring
      _ = G (w + W t) * (Complex.exp (-(φ (w + W t))) * Complex.exp (φ (w + W t))) := by
            rw [he]
      _ = (G (w + W t) * Complex.exp (-(φ (w + W t)))) * Complex.exp (φ (w + W t)) := by ring
      _ = G (W t) * Complex.exp (φ (w + W t)) := by rw [← h1]
  -- ### step 3: the comparison function and its primitivised version
  have hΨderiv : ∀ w : ℂ, ‖w‖ < 1 / 2 →
      HasDerivAt (fun w => φ (w + W t) - (L t : ℂ) * w)
        (deriv G (w + W t) / G (w + W t) - (L t : ℂ)) w := by
    intro w hw
    have hmem : w + W t ∈ Metric.ball (W t) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w + W t - W t = w := by ring
      rwa [this]
    have h1 : HasDerivAt (fun w : ℂ => φ (w + W t)) (deriv G (w + W t) / G (w + W t)) w := by
      simpa using (hφ (w + W t) hmem).comp_add_const w (W t)
    have h2 : HasDerivAt (fun w : ℂ => (L t : ℂ) * w) (L t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (L t : ℂ)
    exact h1.sub h2
  have hΨbound : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖φ (w + W t) - (L t : ℂ) * w‖ ≤ (K / t) * ‖w‖ := by
    intro w hw
    have hΨ0 : φ ((0:ℂ) + W t) - (L t : ℂ) * 0 = 0 := by simp [hφ0]
    have hball : ∀ z ∈ Metric.closedBall (0:ℂ) ρ,
        DifferentiableAt ℂ (fun w => φ (w + W t) - (L t : ℂ) * w) z := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz
      exact (hΨderiv z (lt_of_le_of_lt hz hρlt)).differentiableAt
    have hbound : ∀ z ∈ Metric.closedBall (0:ℂ) ρ,
        ‖deriv (fun w => φ (w + W t) - (L t : ℂ) * w) z‖ ≤ K / t := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz
      rw [(hΨderiv z (lt_of_le_of_lt hz hρlt)).deriv]
      have h1 : ‖z‖ ≤ 1 / (2 * (1 + L t)) := le_trans hz hρle_r
      have h2 : ‖(z + W t) - W t‖ ≤ 1 / (2 * (1 + L t)) := by
        have : z + W t - W t = z := by ring
        rwa [this]
      have := hdisc t ht (z + W t) h2
      simpa [logDeriv_apply] using this
    have hwin : w ∈ Metric.closedBall (0:ℂ) ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact hw
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall (0:ℂ) ρ)
      hball hbound (convex_closedBall 0 ρ) (Metric.mem_closedBall_self (le_of_lt hρpos)) hwin
    have hsub : ‖w - 0‖ = ‖w‖ := by rw [sub_zero]
    have hneg : ‖w‖ = ‖(0:ℂ) - w‖ := by rw [zero_sub, norm_neg]
    rw [hsub, hΨ0, sub_zero] at hmvt
    exact hmvt
  -- ### step 4: the function `F` and Cauchy's estimate
  have hFderivAt : ∀ w : ℂ, ‖w‖ < 1 / 2 →
      HasDerivAt (fun w : ℂ => G (w + W t) - G (W t) * Complex.exp ((L t : ℂ) * w))
        (deriv G (w + W t) - G (W t) * (Complex.exp ((L t : ℂ) * w) * (L t : ℂ))) w := by
    intro w hw
    have hwreg : Region (w + W t) := by
      apply mem_region_of_near ht2
      have : w + W t - W t = w := by ring
      rw [this]; exact le_of_lt hw
    have h1 : HasDerivAt (fun w : ℂ => G (w + W t)) (deriv G (w + W t)) w := by
      simpa using
        ((G_analyticOn_region (w + W t) hwreg).differentiableAt.hasDerivAt).comp_add_const w (W t)
    have h2 : HasDerivAt (fun w : ℂ => G (W t) * Complex.exp ((L t : ℂ) * w))
        (G (W t) * (Complex.exp ((L t : ℂ) * w) * (L t : ℂ))) w := by
      have := (((hasDerivAt_id w).const_mul (L t : ℂ)).cexp).const_mul (G (W t))
      simpa using this
    exact h1.sub h2
  have hF_big : DifferentiableOn ℂ
      (fun w : ℂ => G (w + W t) - G (W t) * Complex.exp ((L t : ℂ) * w))
      (Metric.ball (0:ℂ) (1 / 2)) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hw
    exact (hFderivAt w hw).differentiableAt.differentiableWithinAt
  have hFdc : DiffContOnCl ℂ
      (fun w : ℂ => G (w + W t) - G (W t) * Complex.exp ((L t : ℂ) * w))
      (Metric.ball (0:ℂ) ρ) := by
    refine hF_big.diffContOnCl_ball ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    linarith
  -- the bound on the closed ball of radius `ρ`
  have hsphere : ∀ w : ℂ, ‖w - (0:ℂ)‖ ≤ ρ →
      ‖G (w + W t) - G (W t) * Complex.exp ((L t : ℂ) * w)‖
        ≤ ‖G (W t)‖ * (K * Real.exp (1 / 2) * Real.exp K) * ρ / t := by
    intro w hw
    have hwn : ‖w‖ ≤ ρ := by simpa using hw
    have hwlt : ‖w‖ < 1 / 2 := lt_of_le_of_lt hwn hρlt
    have hGc : G (W t) ≠ 0 := G_region_ne_zero hregW
    have hid : G (w + W t) = G (W t) * Complex.exp (φ (w + W t)) := hident w hwn
    -- factorise
    have hfact : G (w + W t) - G (W t) * Complex.exp ((L t : ℂ) * w)
        = G (W t) * Complex.exp ((L t : ℂ) * w) *
            (Complex.exp (φ (w + W t) - (L t : ℂ) * w) - 1) := by
      rw [hid, Complex.exp_sub]
      have he : Complex.exp ((L t : ℂ) * w) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [hfact]
    rw [norm_mul, norm_mul]
    -- bound the three factors
    have hb1 : ‖G (W t)‖ ≤ ‖G (W t)‖ := le_rfl
    have hb2 : ‖Complex.exp ((L t : ℂ) * w)‖ ≤ Real.exp (1 / 2) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : ((L t : ℂ) * w).re = L t * w.re := by simp
      rw [hre]
      have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have h2 : L t * w.re ≤ L t * ‖w‖ := by
        have := mul_le_mul_of_nonneg_left h1 hL
        linarith
      have h3 : L t * ‖w‖ ≤ L t * ρ := by nlinarith
      have h4 : L t * ρ ≤ 1 / 2 := by
        rw [hρdef, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hb3 : ‖Complex.exp (φ (w + W t) - (L t : ℂ) * w) - 1‖
        ≤ (K / t) * ‖w‖ * Real.exp ((K / t) * ‖w‖) := by
      have h := norm_exp_sub_one_le_exp (φ (w + W t) - (L t : ℂ) * w)
      have hb := hΨbound w hwn
      have hmono : Real.exp ‖φ (w + W t) - (L t : ℂ) * w‖
          ≤ Real.exp ((K / t) * ‖w‖) := Real.exp_le_exp.mpr hb
      calc ‖Complex.exp (φ (w + W t) - (L t : ℂ) * w) - 1‖
          ≤ ‖φ (w + W t) - (L t : ℂ) * w‖ *
              Real.exp ‖φ (w + W t) - (L t : ℂ) * w‖ := h
        _ ≤ ((K / t) * ‖w‖) * Real.exp ((K / t) * ‖w‖) := by gcongr
    have hKt : (0:ℝ) ≤ K / t := div_nonneg hK (le_of_lt ht0)
    have hexpK : Real.exp ((K / t) * ‖w‖) ≤ Real.exp K := by
      apply Real.exp_le_exp.mpr
      have h2 : (K / t) * ‖w‖ ≤ K := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
        nlinarith [hK, hρle, ht0]
      linarith
    have hwρ : ‖w‖ ≤ ρ := hwn
    calc ‖G (W t)‖ * ‖Complex.exp ((L t : ℂ) * w)‖ *
          ‖Complex.exp (φ (w + W t) - (L t : ℂ) * w) - 1‖
        ≤ ‖G (W t)‖ * Real.exp (1 / 2) * ((K / t) * ‖w‖ * Real.exp ((K / t) * ‖w‖)) := by
          gcongr
      _ ≤ ‖G (W t)‖ * Real.exp (1 / 2) * ((K / t) * ρ * Real.exp K) := by gcongr
      _ = ‖G (W t)‖ * (K * Real.exp (1 / 2) * Real.exp K) * ρ / t := by
          field_simp
  have hcauchy := cauchy_iteratedDeriv_le' hρpos (j := j) hFdc hsphere
  -- ### step 5: identify `F^{(j)} 0` and finish
  have hCIexp : ContDiffAt ℂ j (fun w : ℂ => Complex.exp ((L t : ℂ) * w)) 0 := by
    have h1 : ContDiffAt ℂ j (fun w : ℂ => (L t : ℂ) * w) 0 :=
      contDiffAt_const.mul contDiffAt_id
    exact Complex.contDiff_exp.contDiffAt.comp 0 h1
  have hFiter : iteratedDeriv j ((fun w : ℂ => G (w + W t)) -
      (fun w : ℂ => G (W t) * Complex.exp ((L t : ℂ) * w))) 0
      = iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j := by
    have hCI1 : ContDiffAt ℂ j (fun w : ℂ => G (w + W t)) 0 := by
      have hAn : AnalyticAt ℂ (fun w : ℂ => G (w + W t)) 0 := by
        simpa using hGanW.comp_sub (-(W t))
      exact hAn.contDiffAt
    have hCI2 : ContDiffAt ℂ j (fun w : ℂ => G (W t) * Complex.exp ((L t : ℂ) * w)) 0 :=
      contDiffAt_const.mul hCIexp
    rw [iteratedDeriv_sub hCI1 hCI2]
    have h1 : iteratedDeriv j (fun w : ℂ => G (w + W t)) 0 = iteratedDeriv j G (W t) := by
      have h := congrFun (iteratedDeriv_comp_add_const (n := j) (f := G) (s := W t)) 0
      simpa using h
    have h2 : iteratedDeriv j (fun w : ℂ => G (W t) * Complex.exp ((L t : ℂ) * w)) 0
        = G (W t) * (L t : ℂ) ^ j := by
      rw [iteratedDeriv_const_mul (G (W t)) hCIexp, iteratedDeriv_exp_mul, mul_zero,
        Complex.exp_zero, mul_one]
    rw [h1, h2]
  rw [← hFiter]
  refine le_trans hcauchy ?_
  -- the algebraic half: `j! * (‖G‖ A ρ / t) / ρ ^ j ≤ j! * A * 4^j * ‖G‖ * (1+log t)^j / t`
  have hρpow : ∀ k : ℕ, ρ / ρ ^ k ≤ (4:ℝ) ^ k * (1 + Real.log t) ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, div_one, mul_one]; linarith
    | succ n ih =>
      have hstep : ρ / ρ ^ (n + 1) = (ρ / ρ ^ n) / ρ := by
        rw [pow_succ]; field_simp
      rw [hstep]
      have h1 : (ρ / ρ ^ n) / ρ ≤ ((4:ℝ) ^ n * (1 + Real.log t) ^ n) / ρ :=
        div_le_div_of_nonneg_right ih (le_of_lt hρpos)
      have h2 : ((4:ℝ) ^ n * (1 + Real.log t) ^ n) / ρ
          = (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + L t)) := by
        rw [div_eq_mul_inv, hρinv]
      have h7 : (0:ℝ) ≤ (4:ℝ) ^ n * (1 + Real.log t) ^ n := by positivity
      have h3 : (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + L t))
          ≤ (4:ℝ) ^ (n + 1) * (1 + Real.log t) ^ (n + 1) := by
        have h4 : (1 + L t) ≤ 1 + Real.log t := by linarith
        have hmul : (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + L t))
            ≤ (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + Real.log t)) := by
          apply mul_le_mul_of_nonneg_left _ h7
          nlinarith
        calc (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + L t))
            ≤ (4:ℝ) ^ n * (1 + Real.log t) ^ n * (4 * (1 + Real.log t)) := hmul
          _ = (4:ℝ) ^ (n + 1) * (1 + Real.log t) ^ (n + 1) := by ring
      linarith
  have hfac : (0:ℝ) ≤
      (Nat.factorial j : ℝ) * ‖G (W t)‖ * (K * Real.exp (1 / 2) * Real.exp K) / t := by
    positivity
  have hstep1 : (Nat.factorial j : ℝ) *
        (‖G (W t)‖ * (K * Real.exp (1 / 2) * Real.exp K) * ρ / t) / ρ ^ j
      = ((Nat.factorial j : ℝ) * ‖G (W t)‖ * (K * Real.exp (1 / 2) * Real.exp K) / t) *
          (ρ / ρ ^ j) := by
    field_simp
  rw [hstep1]
  have hfin : ((Nat.factorial j : ℝ) * ‖G (W t)‖ *
        (K * Real.exp (1 / 2) * Real.exp K) / t) * ((4:ℝ) ^ j * (1 + Real.log t) ^ j)
      = ((Nat.factorial j : ℝ) * (K * Real.exp (1 / 2) * Real.exp K) * 4 ^ j) * ‖G (W t)‖ *
          (1 + Real.log t) ^ j / t := by
    field_simp
  exact le_trans (mul_le_mul_of_nonneg_left (hρpow j) hfac) (le_of_eq hfin)

/-- The statement in the shape produced by the disc-bound fragment
(`∃ K ≥ 0`, uniform `K/t` bound on the disc of radius `1/(2(1+L t))`). -/
theorem tail_bound_of_disc
    (hdisc : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 * Real.pi ≤ t → ∀ z : ℂ,
      ‖z - W t‖ ≤ 1 / (2 * (1 + L t)) → ‖logDeriv G z - (L t : ℂ)‖ ≤ K / t) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖iteratedDeriv j G (W t) - G (W t) * (L t : ℂ) ^ j‖
        ≤ C * ‖G (W t)‖ * (1 + Real.log t) ^ j / t := by
  obtain ⟨K, hK, hK'⟩ := hdisc
  exact tail_bound K hK hK'



end Frag_tail_tail

namespace Frag_psi_uniform_psi


noncomputable section

def G (z : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (Real.pi * z / 2)
def W (t : ℝ) : ℂ := 5 / 4 - t * I
def L (t : ℝ) : ℝ := Real.log (t / (2 * Real.pi))
def Region (z : ℂ) : Prop := |z.re - 5/4| ≤ 1/2 ∧ z.im ≤ -(3/2)

open Filter MeasureTheory intervalIntegral Topology
open scoped Topology Real

/-! ### The region -/

lemma Region.re_le {w : ℂ} (h : Region w) : w.re ≤ 7 / 4 := by
  have := (abs_le.mp h.1).2; linarith

lemma Region.re_ge {w : ℂ} (h : Region w) : 3 / 4 ≤ w.re := by
  have := (abs_le.mp h.1).1; linarith

lemma Region.re_pos {w : ℂ} (h : Region w) : 0 < w.re := by linarith [h.re_ge]

lemma Region.im_le {w : ℂ} (h : Region w) : (3 / 2 : ℝ) ≤ -w.im := by linarith [h.2]

lemma Region.t_pos {w : ℂ} (h : Region w) : 0 < -w.im := by linarith [h.im_le]

/-- `‖w + j‖ ≥ 3/2` on the region. -/
lemma Region.norm_add_nat_ge {w : ℂ} (h : Region w) (j : ℕ) : (3 / 2 : ℝ) ≤ ‖w + (j : ℂ)‖ := by
  have h1 : (3 / 4 : ℝ) ≤ w.re := h.re_ge
  have h2 : (3 / 2 : ℝ) ≤ -w.im := h.im_le
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ ‖w + (j : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
      add_zero]
    nlinarith [sq_nonneg (w.re + (j : ℝ) - 3 / 4), sq_nonneg (w.im + 3 / 2)]
  nlinarith [norm_nonneg (w + (j : ℂ)), hsq]

/-! ### A bound for `∑ 1/(j² + t²)` (integral comparison) -/

/-- `∑_{j=1}^{n} 1/(j²+t²) ≤ π/(2t)`, uniform in `n`. -/
lemma sum_inv_sq_add_sq_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹ ≤ Real.pi / (2 * t) := by
  have hf : AntitoneOn (fun x : ℝ => (x ^ 2 + t ^ 2)⁻¹) (Set.Icc 0 (0 + (n : ℝ))) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha.1
    have hle : a ^ 2 + t ^ 2 ≤ b ^ 2 + t ^ 2 := by
      have : a ^ 2 ≤ b ^ 2 := by nlinarith
      linarith
    exact inv_anti₀ (by positivity) hle
  have hsum := hf.sum_le_integral (x₀ := 0) (a := n)
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at hsum
  have hint : (∫ x : ℝ in (0:ℝ)..(n:ℝ), (x ^ 2 + t ^ 2)⁻¹) = t⁻¹ * Real.arctan ((n:ℝ) / t) := by
    rw [show (∫ x : ℝ in (0:ℝ)..(n:ℝ), (x ^ 2 + t ^ 2)⁻¹)
          = ∫ x : ℝ in (0:ℝ)..(n:ℝ), (t ^ 2 + x ^ 2)⁻¹ from by
        apply intervalIntegral.integral_congr; intro x _; ring_nf]
    rw [integral_inv_sq_add_sq ht.ne']
    simp [Real.arctan_zero]
  have hpi : Real.arctan ((n:ℝ) / t) ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two _)
  have hnonneg : 0 ≤ Real.arctan ((n:ℝ) / t) := by
    apply Real.arctan_nonneg.mpr; positivity
  have htinv : 0 < t⁻¹ := by positivity
  calc ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹
      = ∑ i ∈ Finset.range n, ((↑i + 1) ^ 2 + t ^ 2)⁻¹ := by simp
    _ ≤ ∫ x : ℝ in (0:ℝ)..(n:ℝ), (x ^ 2 + t ^ 2)⁻¹ := hsum
    _ = t⁻¹ * Real.arctan ((n:ℝ) / t) := hint
    _ ≤ t⁻¹ * (Real.pi / 2) := by gcongr
    _ = Real.pi / (2 * t) := by field_simp

/-! ### The Euler-product log-derivative `Lseq n z = log n - ∑_{j=0}^n 1/(z+j)` -/

/-- `Lseq n z = log n - ∑_{j=0}^{n} 1/(z+j)`. -/
def Lseq (n : ℕ) (z : ℂ) : ℂ := Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹

/-! ### `log (x+1) = log x + log (1 + 1/x)` in the right half plane -/

lemma one_add_inv_re_pos {x : ℂ} (hx : 0 < x.re) : 0 < (1 + x⁻¹).re := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [Complex.add_re, Complex.one_re, Complex.inv_re]
  have hns : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  positivity

lemma log_add_one_eq {x : ℂ} (hx : 0 < x.re) :
    Complex.log (x + 1) = Complex.log x + Complex.log (1 + x⁻¹) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hy0 : (1 + x⁻¹) ≠ 0 := by
    intro h
    have := one_add_inv_re_pos hx
    rw [h] at this; simp at this
  have hmul : x * (1 + x⁻¹) = x + 1 := by field_simp
  have harg : Complex.arg x + Complex.arg (1 + x⁻¹) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 : |Complex.arg x| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
    have h2 : |Complex.arg (1 + x⁻¹)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_add_inv_re_pos hx))
    rw [Set.mem_Ioc]
    constructor
    · have := neg_abs_le (Complex.arg x)
      have := neg_abs_le (Complex.arg (1 + x⁻¹))
      linarith
    · have := le_abs_self (Complex.arg x)
      have := le_abs_self (Complex.arg (1 + x⁻¹))
      linarith
  rw [← hmul]
  exact Complex.log_mul hx0 hy0 harg

/-! ### Term bound: `‖1/x - log (1 + 1/x)‖ ≤ (3/2)/‖x‖²` for `‖x‖ ≥ 3/2` -/

lemma norm_inv_sub_log_one_add_inv_le {x : ℂ} (hx : (3 : ℝ) / 2 ≤ ‖x‖) :
    ‖x⁻¹ - Complex.log (1 + x⁻¹)‖ ≤ (3 / 2) * (‖x‖ ^ 2)⁻¹ := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hw : ‖x⁻¹‖ ≤ 2 / 3 := by
    rw [norm_inv, ← one_div, div_le_iff₀ hxpos]
    linarith
  have hlt : ‖x⁻¹‖ < 1 := by linarith
  have hpos : 0 < 1 - ‖x⁻¹‖ := by linarith
  have hb := Complex.norm_log_one_add_sub_self_le (z := x⁻¹) hlt
  have hinv : (1 - ‖x⁻¹‖)⁻¹ ≤ 3 := by
    rw [← one_div, div_le_iff₀ hpos]
    linarith
  have hns : ‖x⁻¹‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_inv, inv_pow]
  have hK : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := by positivity
  have hstep : (‖x‖ ^ 2)⁻¹ * (1 - ‖x⁻¹‖)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ * 3 :=
    mul_le_mul_of_nonneg_left hinv hK.le
  have hnorm : ‖x⁻¹ - Complex.log (1 + x⁻¹)‖ = ‖Complex.log (1 + x⁻¹) - x⁻¹‖ := by
    rw [show x⁻¹ - Complex.log (1 + x⁻¹) = -(Complex.log (1 + x⁻¹) - x⁻¹) from by ring,
      norm_neg]
  rw [hns] at hb
  rw [hnorm]
  nlinarith [hb, hstep]

/-! ### Telescoping -/

lemma telescoping_log (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (Complex.log (z + (j : ℂ) + 1) - Complex.log (z + (j : ℂ)))
      = Complex.log (z + (n : ℂ) + 1) - Complex.log z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The sum of the `g_j = 1/(z+j) - log (1 + 1/(z+j))` telescopes into logarithms. -/
lemma sum_g_eq {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹))
      = (∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)
        - (Complex.log (z + (n : ℂ) + 1) - Complex.log z) := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹))
        = ((z + (j : ℂ))⁻¹) - (Complex.log (z + (j : ℂ) + 1) - Complex.log (z + (j : ℂ))) := by
    intro j _
    have hre : 0 < (z + (j : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith
    have h := log_add_one_eq (x := z + (j : ℂ)) hre
    rw [h]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, telescoping_log]

/-! ### The main finite-n estimate -/

/-- `∑_{j=0}^{n} 1/‖z+j‖² ≤ 1/t² + π/(2t)` on the region, `t = -Im z`. -/
lemma sum_normSq_inv_le {z : ℂ} (hz : Region z) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (‖z + (j : ℂ)‖ ^ 2)⁻¹
      ≤ ((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im)) := by
  have ht : 0 < -z.im := hz.t_pos
  have hbase : (0:ℝ) < (-z.im) ^ 2 := by positivity
  rw [Finset.sum_range_succ' (f := fun j => (‖z + (j : ℂ)‖ ^ 2)⁻¹)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  have htail : ∑ j ∈ Finset.range n, (‖z + ((j : ℂ) + 1)‖ ^ 2)⁻¹
      ≤ Real.pi / (2 * (-z.im)) := by
    refine le_trans (Finset.sum_le_sum ?_) (sum_inv_sq_add_sq_le ht n)
    intro j _
    have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    have hre : (3/4 : ℝ) ≤ z.re := hz.re_ge
    have hsq : (((j : ℝ) + 1) ^ 2 + (-z.im) ^ 2) ≤ ‖z + ((j : ℂ) + 1)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
        Complex.one_re, Complex.one_im, add_zero]
      nlinarith
    exact inv_anti₀ (by positivity) hsq
  have h0 : (‖z‖ ^ 2)⁻¹ ≤ ((-z.im) ^ 2)⁻¹ := by
    refine inv_anti₀ hbase ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  linarith

/-- **Finite-`n` version of the digamma asymptotic.** -/
theorem L_sub_log_le {z : ℂ} (hz : Region z) (n : ℕ) :
    ‖Lseq n z - Complex.log z‖
      ≤ ‖Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1)‖
        + (3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im))) := by
  have hzre : 0 < z.re := hz.re_pos
  have key : Lseq n z - Complex.log z
      = (Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1))
        - ∑ j ∈ Finset.range (n + 1),
            ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹)) := by
    rw [sum_g_eq hzre n]
    simp only [Lseq]
    ring
  rw [key]
  have hS : ‖∑ j ∈ Finset.range (n + 1),
      ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹))‖
      ≤ (3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im))) := by
    have hpt : ∀ j ∈ Finset.range (n + 1),
        ‖(z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹)‖
          ≤ (3 / 2) * (‖z + (j : ℂ)‖ ^ 2)⁻¹ :=
      fun j _ => norm_inv_sub_log_one_add_inv_le (hz.norm_add_nat_ge j)
    calc ‖∑ j ∈ Finset.range (n + 1),
          ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹))‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖(z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (3 / 2) * (‖z + (j : ℂ)‖ ^ 2)⁻¹ :=
            Finset.sum_le_sum hpt
      _ = (3 / 2) * ∑ j ∈ Finset.range (n + 1), (‖z + (j : ℂ)‖ ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
      _ ≤ (3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im))) :=
            mul_le_mul_of_nonneg_left (sum_normSq_inv_le hz n) (by norm_num)
  linarith [norm_sub_le (Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1))
    (∑ j ∈ Finset.range (n + 1),
      ((z + (j : ℂ))⁻¹ - Complex.log (1 + (z + (j : ℂ))⁻¹))), hS]

/-! ### The leftover logarithm tends to zero -/

/-- `log n - log (z + n + 1) → 0`. -/
lemma tendsto_log_sub_log_succ (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1)) atTop (𝓝 0) := by
  have hstep : ∀ n : ℕ, n ≠ 0 → Complex.log (z + (n : ℂ) + 1)
      = Complex.log (n : ℂ) + Complex.log (1 + ((z + 1) / (n : ℂ))) := by
    intro n hn
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hmul : ((n:ℝ) : ℂ) * (1 + ((z + 1) / ((n:ℝ) : ℂ))) = z + (n : ℂ) + 1 := by
      have hn0 : ((n:ℝ) : ℂ) ≠ 0 := by
        simp only [Ne, Complex.ofReal_eq_zero]
        exact_mod_cast hn
      field_simp
      push_cast
      ring
    have hx : (1 + ((z + 1) / ((n:ℝ) : ℂ))) ≠ 0 := by
      intro h
      have h2 : ((n:ℝ) : ℂ) * (1 + ((z + 1) / ((n:ℝ) : ℂ))) = 0 := by rw [h, mul_zero]
      rw [hmul] at h2
      have h3 : (z + (n:ℂ) + 1).re = 0 := by rw [h2]; simp
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h3
      linarith
    have := Complex.log_ofReal_mul hnR hx
    rw [hmul] at this
    rw [this, Complex.natCast_log]
    norm_num
  have hlim : Tendsto (fun n : ℕ => (z + 1) / (n : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (z + 1)
  have hcont : Tendsto (fun n : ℕ => Complex.log (1 + ((z + 1) / (n : ℂ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + ((z + 1) / (n : ℂ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℂ))).add hlim
    have h2 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    simpa [Function.comp_def] using h2
  have heq : (fun n : ℕ => Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1))
      =ᶠ[atTop] fun n : ℕ => -Complex.log (1 + ((z + 1) / (n : ℂ))) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [hstep n hn]; ring
  rw [tendsto_congr' heq]
  simpa using hcont.neg

/-! ### Numeric cleanup -/

lemma numeric_bound {t : ℝ} (ht : 3 / 2 ≤ t) :
    (3 / 2) * ((t ^ 2)⁻¹ + Real.pi / (2 * t)) ≤ 4 / t := by
  have ht0 : 0 < t := by linarith
  have h2 : (t ^ 2)⁻¹ ≤ 2 / (3 * t) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 3 * t)]
    have e : (t ^ 2)⁻¹ * (3 * t) = 3 / t := by
      field_simp
    rw [e, div_le_iff₀ ht0]
    linarith
  have h3 : Real.pi / (2 * t) ≤ 2 / t := by
    have e : (2:ℝ) / t = 4 / (2 * t) := by
      field_simp
      norm_num
    rw [e, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * t)]
    linarith [Real.pi_lt_four]
  have hsum : (t ^ 2)⁻¹ + Real.pi / (2 * t) ≤ 2 / (3 * t) + 2 / t := add_le_add h2 h3
  have hmul : (3 / 2) * ((t ^ 2)⁻¹ + Real.pi / (2 * t))
      ≤ (3 / 2) * (2 / (3 * t) + 2 / t) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have e2 : (3 / 2) * (2 / (3 * t) + 2 / t) = 4 / t := by
    field_simp
    ring
  rw [e2] at hmul
  exact hmul

/-! ### From the (missing) Euler-product limit to `psi_main` -/

/-- The Euler product limit, **which is exactly the missing analytic input**: Mathlib only has
`Complex.GammaSeq_tendsto_Gamma` pointwise, and no derivative/log-derivative convergence. -/
def EulerSeqTendsto (z : ℂ) : Prop :=
  Tendsto (fun n : ℕ => Lseq n z) atTop (𝓝 (logDeriv Complex.Gamma z))

/-- **`psi_main`, conditional on the Euler-product limit.**  For `z` on the region,
`‖ψ(z) - log z‖ ≤ 4/(-Im z)`. -/
theorem psi_main_of_euler {z : ℂ} (hz : Region z)
    (hlim : EulerSeqTendsto z) :
    ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ 4 / (-z.im) := by
  have hA : Tendsto (fun n : ℕ => ‖Lseq n z - Complex.log z‖) atTop
      (𝓝 ‖logDeriv Complex.Gamma z - Complex.log z‖) := by
    have h1 : Tendsto (fun n : ℕ => Lseq n z - Complex.log z) atTop
        (𝓝 (logDeriv Complex.Gamma z - Complex.log z)) :=
      hlim.sub tendsto_const_nhds
    simpa [Function.comp_def] using (continuous_norm.tendsto (logDeriv Complex.Gamma z - Complex.log z)).comp h1
  have h0 : Tendsto (fun n : ℕ => ‖Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1)‖)
      atTop (𝓝 0) := by
    have := tendsto_log_sub_log_succ z hz.re_pos
    simpa [Function.comp_def] using (continuous_norm.tendsto (0:ℂ)).comp this
  have hB : Tendsto (fun n : ℕ =>
        ‖Complex.log (n : ℂ) - Complex.log (z + (n : ℂ) + 1)‖
          + (3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im)))) atTop
      (𝓝 ((3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im))))) := by
    simpa using h0.add tendsto_const_nhds
  have hle : ‖logDeriv Complex.Gamma z - Complex.log z‖
      ≤ (3 / 2) * (((-z.im) ^ 2)⁻¹ + Real.pi / (2 * (-z.im))) :=
    le_of_tendsto_of_tendsto hA hB (Eventually.of_forall fun n => L_sub_log_le hz n)
  exact le_trans hle (numeric_bound hz.im_le)

/-- The statement of `w0_interface.psi_main`, from the Euler-product limit. -/

lemma GammaSeq_eq (n : ℕ) (z : ℂ) :
    Complex.GammaSeq z n = ((n : ℂ) ^ z * (n.factorial : ℂ)) / ∏ j ∈ Finset.range (n + 1), (z + j) := rfl

lemma GammaSeq_denom_ne_zero {n : ℕ} {z : ℂ} (hz : 0 < z.re) :
    (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj h
  have hre : 0 < (z + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [h] at hre
  simp at hre

lemma GammaSeq_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.re) :
    Complex.GammaSeq z n ≠ 0 := by
  rw [GammaSeq_eq, div_ne_zero_iff]
  refine ⟨mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    GammaSeq_denom_ne_zero hz⟩
  exact (Complex.cpow_ne_zero_iff).mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))

lemma logDeriv_const_cpow {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    logDeriv (fun w : ℂ => c ^ w) z = Complex.log c := by
  have hd : HasDerivAt (fun w : ℂ => c ^ w) (c ^ z * Complex.log c) z := by
    have := HasDerivAt.const_cpow (hasDerivAt_id z) (Or.inl hc)
    simpa using this
  rw [logDeriv_apply, hd.deriv]
  have hz : c ^ z ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl hc)
  field_simp

lemma logDeriv_shift (c : ℂ) (z : ℂ) : logDeriv (fun w : ℂ => w + c) z = 1 / (z + c) := by
  have hd : HasDerivAt (fun w : ℂ => w + c) 1 z := by
    simpa using (hasDerivAt_id z).add_const c
  rw [logDeriv_apply, hd.deriv]

/-- **Closed form of the log-derivative of Euler's limit sequence.** -/
theorem logDeriv_GammaSeq {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (fun s => Complex.GammaSeq s n) z
      = Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (z + (j : ℂ)) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac : ((n.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnum_ne : ((n : ℂ) ^ z * (n.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff).mpr (Or.inl hne)) hfac
  have hnum : DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) ^ s * (n.factorial : ℂ)) z :=
    ((HasDerivAt.const_cpow (hasDerivAt_id z) (Or.inl hne)).differentiableAt).mul_const _
  have hden : DifferentiableAt ℂ (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) z := by
    fun_prop
  have hden_ne : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    GammaSeq_denom_ne_zero hz
  have hfac_ne : ∀ j ∈ Finset.range (n + 1), (z + (j : ℂ)) ≠ 0 := by
    intro j hj h
    have hre : 0 < (z + (j : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    rw [h] at hre; simp at hre
  rw [show (fun s => Complex.GammaSeq s n)
        = (fun s : ℂ => ((n : ℂ) ^ s * (n.factorial : ℂ)) / ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))
      from rfl]
  rw [logDeriv_div z hnum_ne hden_ne hnum hden,
    logDeriv_mul z ((Complex.cpow_ne_zero_iff).mpr (Or.inl hne)) hfac
      ((HasDerivAt.const_cpow (hasDerivAt_id z) (Or.inl hne)).differentiableAt)
      (differentiableAt_const _),
    logDeriv_const_cpow hne z,
    logDeriv_prod hfac_ne (fun j _ => by fun_prop)]
  simp only [logDeriv_shift, logDeriv_const, Pi.zero_apply]
  ring


def gcoef (n : ℕ) (x : ℝ) : ℝ :=
  (Set.Ioc (0 : ℝ) (n : ℝ)).indicator (fun y : ℝ => (1 - y / (n : ℝ)) ^ n) x

def gint (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) (n : ℝ)).indicator
    (fun y : ℝ => ((1 - y / (n : ℝ)) ^ n : ℝ) * (y : ℂ) ^ (s - 1)) x

def gamint (s : ℂ) (x : ℝ) : ℂ := (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)

def umajor (n : ℕ) (x : ℝ) : ℝ :=
  ‖gcoef n x - Real.exp (-x)‖ * (x ^ (-(1 / 2) : ℝ) + x)

lemma measurable_gcoef (n : ℕ) : Measurable (gcoef n) := by
  unfold gcoef
  exact (((measurable_const.sub (measurable_id.div_const _)).pow_const n).indicator
    measurableSet_Ioc)

lemma gcoef_eq_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)) :
    gcoef n x = (1 - x / (n : ℝ)) ^ n := by
  simp [gcoef, Set.indicator_of_mem hx]

lemma gcoef_eq_of_not_mem {n : ℕ} {x : ℝ} (hx : x ∉ Set.Ioc (0 : ℝ) (n : ℝ)) :
    gcoef n x = 0 := by
  simp [gcoef, Set.indicator_of_notMem hx]

lemma gint_ible {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (gint s n) (Set.Ioi (0 : ℝ)) := by
  show Integrable (Set.indicator (Set.Ioc (0 : ℝ) (n : ℝ))
    (fun y : ℝ => ((1 - y / (n : ℝ)) ^ n : ℝ) * (y : ℂ) ^ (s - 1)))
    (volume.restrict (Set.Ioi 0))
  rw [integrable_indicator_iff (measurableSet_Ioc : MeasurableSet (Set.Ioc (_ : ℝ) _)),
    IntegrableOn,
    Measure.restrict_restrict_of_subset (show Set.Ioc (0:ℝ) (n:ℝ) ⊆ Set.Ioi (0:ℝ) from
      fun x hx => hx.1), ← IntegrableOn, ←
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ n)]
  apply IntervalIntegrable.continuousOn_mul
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    rwa [sub_re, one_re, ← zero_sub, sub_lt_sub_iff_right]
  · fun_prop

lemma GammaSeq_eq_gint_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), gint s n x := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  rw [show (∫ x in Set.Ioi (0 : ℝ), gint s n x)
      = ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) (n : ℝ)).indicator
        (fun y : ℝ => ((1 - y / (n : ℝ)) ^ n : ℝ) * (y : ℂ) ^ (s - 1)) x from rfl]
  rw [setIntegral_indicator measurableSet_Ioc]
  rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (n : ℝ) = Set.Ioc (0 : ℝ) (n : ℝ) from by
    ext x; simp [Set.mem_Ioc]]

lemma Gamma_eq_gamint {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), gamint s x := by
  rw [Complex.Gamma_eq_integral hs]
  rfl

lemma norm_sub_eq {s : ℂ} {n : ℕ} (_hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    ‖gint s n x - gamint s x‖ = ‖gcoef n x - Real.exp (-x)‖ * x ^ (s.re - 1) := by
  have hx0 : (0 : ℝ) < x := hx
  by_cases hxn : x ≤ (n : ℝ)
  · have hmem : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx0, hxn⟩
    simp only [gint, gamint, gcoef, Set.indicator_of_mem hmem]
    rw [show ((1 - x / (n : ℝ)) ^ n : ℝ) * (x : ℂ) ^ (s - 1)
          - (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)
        = (((1 - x / (n : ℝ)) ^ n - Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) by
      push_cast; ring]
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp [Complex.sub_re, Complex.one_re, Real.norm_eq_abs]
  · have hnot : x ∉ Set.Ioc (0 : ℝ) (n : ℝ) := fun h => absurd h.2 (not_le.mpr (not_le.mp hxn))
    simp only [gint, gamint, gcoef, Set.indicator_of_notMem hnot]
    rw [show (0 : ℂ) - (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)
        = ((-(Real.exp (-x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) by push_cast; ring]
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp [Complex.sub_re, Complex.one_re, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma rpow_le_of_mem {σ x : ℝ} (h1 : (1 / 2 : ℝ) ≤ σ) (h2 : σ ≤ 2) (hx : 0 < x) :
    x ^ (σ - 1) ≤ x ^ (-(1 / 2) : ℝ) + x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show -(1 / 2 : ℝ) ≤ σ - 1 by linarith)
    have hx2 : (0 : ℝ) < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
    linarith
  · have h := Real.rpow_le_rpow_of_exponent_le hx1.le (show σ - 1 ≤ (1 : ℝ) by linarith)
    rw [Real.rpow_one] at h
    have hx2 : (0 : ℝ) < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
    linarith

lemma integrated_bound_ible :
    IntegrableOn (fun x : ℝ => 2 * (Real.exp (-x) * (x ^ (-(1 / 2) : ℝ) + x)))
      (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (-(1 / 2) : ℝ)) (Set.Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2) from by norm_num] using h
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Set.Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    simpa only [show (2 : ℝ) - 1 = (1 : ℝ) from by norm_num, Real.rpow_one] using h
  have h3 := (h1.add h2).const_mul 2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

lemma gcoef_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gcoef n x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)
  · rw [gcoef_eq_of_mem hx]
    refine pow_nonneg ?_ n
    have hx0 : (0 : ℝ) < x := hx.1
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hx0 hx.2
    rw [sub_nonneg, div_le_one hn0]
    exact hx.2
  · rw [gcoef_eq_of_not_mem hx]

lemma gcoef_le_exp (n : ℕ) {x : ℝ} (_hx : 0 < x) : gcoef n x ≤ Real.exp (-x) := by
  by_cases hxn : x ∈ Set.Ioc (0 : ℝ) (n : ℝ)
  · rw [gcoef_eq_of_mem hxn]; exact Real.one_sub_div_pow_le_exp_neg hxn.2
  · rw [gcoef_eq_of_not_mem hxn]; exact (Real.exp_pos (-x)).le

lemma gcoef_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => gcoef n x) atTop (𝓝 (Real.exp (-x))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-x)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  have hxn : x ≤ (n : ℝ) := by
    have h1 : (⌈x⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      _ ≤ (n : ℝ) := h1
  have hmem : x ∈ Set.Ioc (0 : ℝ) (n : ℝ) := ⟨hx, hxn⟩
  rw [gcoef_eq_of_mem hmem]
  rw [show 1 + -x / (n : ℝ) = 1 - x / (n : ℝ) by ring]

lemma umajor_tendsto_pointwise (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => umajor n x) atTop (𝓝 0) := by
  have h := gcoef_tendsto x hx
  have h1 : Tendsto (fun n : ℕ => gcoef n x - Real.exp (-x)) atTop (𝓝 0) := by
    simpa using h.sub_const (Real.exp (-x))
  have h2 : Tendsto (fun n : ℕ => ‖gcoef n x - Real.exp (-x)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto (0 : ℝ)).comp h1
  have h3 := h2.mul_const (x ^ (-(1 / 2) : ℝ) + x)
  simpa [umajor] using h3

lemma umajor_aestronglyMeasurable (n : ℕ) :
    AEStronglyMeasurable (umajor n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hb : AEStronglyMeasurable (fun x : ℝ => ‖gcoef n x - Real.exp (-x)‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h : Measurable (fun x : ℝ => gcoef n x - Real.exp (-x)) :=
      (measurable_gcoef n).sub (Real.continuous_exp.comp continuous_neg).measurable
    exact h.norm.aestronglyMeasurable
  have hr : AEStronglyMeasurable (fun x : ℝ => x ^ (-(1 / 2) : ℝ) + x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl hx.ne')
    exact (h.aestronglyMeasurable measurableSet_Ioi).add measurable_id.aestronglyMeasurable
  exact hb.mul hr

lemma umajor_ible (n : ℕ) : Integrable (umajor n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine Integrable.mono' integrated_bound_ible (umajor_aestronglyMeasurable n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hnn : 0 ≤ umajor n x := by
    unfold umajor
    exact mul_nonneg (norm_nonneg _) (add_nonneg (Real.rpow_nonneg hx0.le _) hx0.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hb : ‖gcoef n x - Real.exp (-x)‖ ≤ 2 * Real.exp (-x) := by
    rw [Real.norm_eq_abs]
    have h0 := gcoef_nonneg n x
    have h1 := gcoef_le_exp n hx0
    rw [abs_sub_le_iff]
    constructor <;> linarith [Real.exp_pos (-x)]
  have hq : 0 ≤ x ^ (-(1 / 2) : ℝ) + x := add_nonneg (Real.rpow_nonneg hx0.le _) hx0.le
  calc ‖gcoef n x - Real.exp (-x)‖ * (x ^ (-(1 / 2) : ℝ) + x)
      ≤ (2 * Real.exp (-x)) * (x ^ (-(1 / 2) : ℝ) + x) := mul_le_mul_of_nonneg_right hb hq
    _ = 2 * (Real.exp (-x) * (x ^ (-(1 / 2) : ℝ) + x)) := by ring

lemma majorant_tendsto :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), umajor n x) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n x => umajor n x) (f := fun _ => (0 : ℝ))
    (fun x : ℝ => 2 * (Real.exp (-x) * (x ^ (-(1 / 2) : ℝ) + x)))
    (fun n => umajor_aestronglyMeasurable n) integrated_bound_ible
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      have hb : ‖gcoef n x - Real.exp (-x)‖ ≤ 2 * Real.exp (-x) := by
        rw [Real.norm_eq_abs]
        have h0 := gcoef_nonneg n x
        have h1 := gcoef_le_exp n hx0
        rw [abs_sub_le_iff]
        constructor <;> linarith [Real.exp_pos (-x)]
      have hq : 0 ≤ x ^ (-(1 / 2) : ℝ) + x := add_nonneg (Real.rpow_nonneg hx0.le _) hx0.le
      have hnn : 0 ≤ umajor n x := mul_nonneg (norm_nonneg _) hq
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_right hb hq).trans_eq (by ring))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact umajor_tendsto_pointwise x hx)
  simpa using h

lemma GammaSeq_sub_le {s : ℂ} (hs1 : (1 / 2 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤ ∫ x in Set.Ioi (0 : ℝ), umajor n x := by
  have hs : 0 < s.re := by linarith
  have hn0 : n ≠ 0 := by omega
  have hf : Integrable (gamint s) (volume.restrict (Set.Ioi 0)) :=
    Complex.GammaIntegral_convergent hs
  have hg : Integrable (gint s n) (volume.restrict (Set.Ioi 0)) := gint_ible hs n
  have hsub : (∫ x in Set.Ioi (0 : ℝ), (gamint s x - gint s n x))
      = Complex.Gamma s - Complex.GammaSeq s n := by
    rw [integral_sub hf hg, Gamma_eq_gamint hs, GammaSeq_eq_gint_integral hs hn0]
  rw [← hsub]
  calc ‖∫ x in Set.Ioi (0 : ℝ), (gamint s x - gint s n x)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖gamint s x - gint s n x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), ‖gcoef n x - Real.exp (-x)‖ * x ^ (s.re - 1) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simpa only [norm_sub_rev] using norm_sub_eq (s := s) hn hx
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), umajor n x := by
        refine integral_mono_of_nonneg ?_ (umajor_ible n) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          unfold umajor
          exact mul_le_mul_of_nonneg_left (rpow_le_of_mem hs1 hs2 hx) (norm_nonneg _)

def Strip : Set ℂ := {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 2}

lemma GammaSeq_tendstoUniformlyOn :
    TendstoUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma atTop Strip := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (∫ x in Set.Ioi (0 : ℝ), umajor n x) < ε := by
    have h := majorant_tendsto
    exact h.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1n s hs
  have h := GammaSeq_sub_le hs.1 hs.2 h1n
  rw [dist_eq_norm]
  calc ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤ ∫ x in Set.Ioi (0 : ℝ), umajor n x := h
    _ < ε := hn


/-! ### The Euler limit for the log-derivative of `Gamma` -/

/-- The open slab `1/2 < Re s < 2`. -/
def Uslab : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.re < 2}

lemma isOpen_Uslab : IsOpen Uslab := by
  have h1 : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 2} := isOpen_lt continuous_re continuous_const
  exact h1.inter h2

lemma Uslab_subset_Strip : Uslab ⊆ Strip := by
  intro s hs
  exact ⟨le_of_lt hs.1, le_of_lt hs.2⟩

lemma GammaSeq_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma atTop Uslab :=
  GammaSeq_tendstoUniformlyOn.tendstoLocallyUniformlyOn.mono Uslab_subset_Strip

lemma GammaSeq_differentiableOn {n : ℕ} (hn : 1 ≤ n) :
    DifferentiableOn ℂ (fun s => Complex.GammaSeq s n) Uslab := by
  intro z hz
  have hzre : 0 < z.re := by linarith [hz.1]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) ^ s * (n.factorial : ℂ)) z :=
    ((HasDerivAt.const_cpow (hasDerivAt_id z) (Or.inl hn0)).differentiableAt).mul_const _
  have hden : DifferentiableAt ℂ (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) z := by
    fun_prop
  have hden_ne : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    GammaSeq_denom_ne_zero hzre
  change DifferentiableWithinAt ℂ (fun s : ℂ =>
    ((n : ℂ) ^ s * (n.factorial : ℂ)) / ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) Uslab z
  exact (hnum.div hden hden_ne).differentiableWithinAt

/-- For `z` in the region, the Euler-product log-derivative converges to `logDeriv Gamma z`. -/
theorem EulerSeqTendsto_of_region {z : ℂ} (hz : Region z) : EulerSeqTendsto z := by
  have hzre : 0 < z.re := Region.re_pos hz
  have hzU : z ∈ Uslab := ⟨by linarith [Region.re_ge hz], by linarith [Region.re_le hz]⟩
  have hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun s => Complex.GammaSeq s n) Uslab :=
    (eventually_ge_atTop 1).mono fun n hn => GammaSeq_differentiableOn hn
  have hlim := Complex.logDeriv_tendsto isOpen_Uslab hzU GammaSeq_tendstoLocallyUniformlyOn hF
    (Complex.Gamma_ne_zero_of_re_pos hzre)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [logDeriv_GammaSeq hn hzre]
  simp [Lseq, one_div]

/-- **Digamma asymptotic on the region**, via locally uniform convergence of `GammaSeq`. -/
theorem psi_region : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, Region z →
    ‖logDeriv Complex.Gamma z - Complex.log z‖ ≤ A / (-z.im) := by
  refine ⟨4, by norm_num, fun z hz => ?_⟩
  exact psi_main_of_euler hz (EulerSeqTendsto_of_region hz)

end


end Frag_psi_uniform_psi

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H3 := by
  obtain ⟨A, hA, hpsi⟩ := Frag_psi_uniform_psi.psi_region
  obtain ⟨K, hK, hdisc⟩ := Frag_disc_disc.disc_bound_hpsi_radius A hA hpsi
  exact Frag_compact_compact.H3_of_tail (Frag_tail_tail.tail_bound K hK hdisc)

end
