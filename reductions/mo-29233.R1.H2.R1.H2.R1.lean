import OMAReductions.R_mo_29233_R1_H2_R1
import Mathlib

/-!
Reduction of `OMA.R_mo_29233_R1_H2_R1.H2` (Section 11 tail integral factor bound via `leIneqTailAux`,
`leIneqSineSum`, `leIneqTails1`, `leTailMono`, and 6-piece Bernstein quartic integration)
to power-sum/hyperbolic bounds (`H1`) and derivative/rational/Chebyshev bounds (`H2`).
-/

noncomputable section

namespace OMA.R_mo_29233_R1_H2_R1_H2_R1

open Finset BigOperators Real Complex MeasureTheory

/-- Power-sum upper bound `r^3 * X_2 ≤ 2 * X_0^3` and hyperbolic/rational bound `leIneqRB1`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r → r ≤ 1 →
    r ^ 3 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k) ≤ 2 * (∑ k ∈ Finset.Icc 1 n, r ^ k) ^ 3) ∧
  (∀ r b : ℝ, 0 < r → r < 1 → 2 ≤ b →
    ((1 + r ^ (b / 3)) * (1 + r ^ b)) / (2 * (r ^ (b / 3) + r ^ b)) ≤
      ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1))) / (r ^ (b - 1) * (b ^ 2 - 1) * (1 - r) ^ 2))

/-- Derivative bound `leRDerivative1`, rational bound `leRRational1`, and Chebyshev cosine bound `leIneqChebyshev`. -/
def H2 : Prop :=
  (∀ r x : ℝ, 0 < r → r < 1 → 1 ≤ x →
    ((1 - r ^ x) * (1 - r ^ ((x - 1) / 2))) / (1 - r) ^ 2 ≤ deriv (fun t => (1 - t ^ x) / (1 - t)) r ∧
    deriv (fun t => (1 - t ^ x) / (1 - t)) r ≤ (1 - r ^ x) ^ 2 / (1 - r) ^ 2) ∧
  (∀ n r : ℝ, 6924 ≤ n → Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / n)) < r → r < 1 →
    (24 : ℝ) ≤ (1 - r ^ (n / 12)) * (1 - r ^ ((n - 12) / 24)) / ((1 - r) * (1 - r ^ n))) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    let x := Real.cos θ
    (-(n : ℝ) ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) / ((n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x)) ≤
      Real.cos ((n : ℝ) * θ))

-- ### Part 1: Elementary helpers and `leIneqTailAux`

lemma exp_neg_ge_taylor5_s11 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  have step : ∀ {p q : ℝ → ℝ}, (∀ t ≥ 0, HasDerivAt p (q t) t) → p 0 = 0 → (∀ t ≥ 0, 0 ≤ q t) →
      ∀ t ≥ 0, 0 ≤ p t := fun {p q} hd hp0 hq t ht => by
    have hm : MonotoneOn p (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd s (le_of_lt (by simpa using hs))).deriv]; exact hq s (le_of_lt (by simpa using hs)))
    have := hm (le_refl (0 : ℝ)) ht ht; linarith
  have h1 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step (p := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (q := fun t => Real.exp (-t) - (1 - t))
      (fun t _ => (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2))).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv (by ring))
      (by simp) h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step (p := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (q := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      (by simp) h2
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    step (p := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (q := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t _ => ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv (by ring))
      (by simp) h3
  have h5 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    step (p := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (q := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub
        (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24) |>.sub ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv (by ring))
      (by simp) h4
  linarith [h5 u hu]

lemma one_sub_half_div_le_exp_neg {x : ℝ} (hx0 : 0 ≤ x) :
    (1 - x / 2) / (1 + x / 2) ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by linarith)]
  let g : ℝ → ℝ := fun t => Real.exp (-t) * (1 + t / 2) - (1 - t / 2)
  have hg : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2)) |>.sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2))).continuousAt.continuousWithinAt)
      (fun t _ => (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2)) |>.sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        have hd : HasDerivAt g ((1 - (1 + t) * Real.exp (-t)) / 2) t :=
          ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
            ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2))).sub
            ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2))).congr_deriv
              (by simp only [Pi.add_apply, Function.comp_apply]; ring)
        rw [hd.deriv]
        have h1 : (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (le_of_lt (Real.exp_pos _))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
        linarith)
  have h0 := hg (le_refl (0 : ℝ)) hx0 hx0
  dsimp only [g] at h0; simp at h0; linarith

/-- **Chen Wang Lemma `leIneqTailAux`:** for `r > 0` and `θ : ℝ`,
    `‖1 + r e^{iθ} + r^2 e^{2iθ}‖ / (1 + r + r^2) ≤ exp(-2 r / (1 + r^2) * sin(θ/2)^2)`. -/
lemma leIneqTailAux {r : ℝ} (hr0 : 0 < r) (θ : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ / (1 + r + r ^ 2) ≤
      Real.exp (-(2 * r / (1 + r ^ 2)) * Real.sin (θ / 2) ^ 2) := by
  set s := Real.sin (θ / 2) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by
    dsimp only [s]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
  have hcos1 : Real.cos θ = 1 - 2 * s := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    dsimp only [s]; linarith
  have hcos2 : Real.cos (2 * θ) = 1 - 8 * s + 8 * s ^ 2 := by
    have h1 := Real.cos_two_mul θ
    rw [hcos1] at h1; linarith
  have hnorm_sq : ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ ^ 2 =
      1 + (2 - 4 * s) * r + (3 - 16 * s + 16 * s ^ 2) * r ^ 2 + (2 - 4 * s) * r ^ 3 + r ^ 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hq2 : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
        ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
    have hre : ((1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2).re =
        1 + r * Real.cos θ + r ^ 2 * Real.cos (2 * θ) := by
      rw [hq2, Complex.add_re, Complex.add_re, Complex.one_re,
        Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2).im =
        r * Real.sin θ + r ^ 2 * Real.sin (2 * θ) := by
      rw [hq2, Complex.add_im, Complex.add_im, Complex.one_im, zero_add,
        Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hcs1 : (1 + r * Real.cos θ + r ^ 2 * Real.cos (2 * θ)) * (1 + r * Real.cos θ + r ^ 2 * Real.cos (2 * θ)) +
        (r * Real.sin θ + r ^ 2 * Real.sin (2 * θ)) * (r * Real.sin θ + r ^ 2 * Real.sin (2 * θ)) =
        1 + 2 * r * Real.cos θ + (4 * Real.cos θ ^ 2 - 1) * r ^ 2 + 2 * r ^ 3 * Real.cos θ + r ^ 4 := by
      rw [hs2, Real.cos_two_mul θ]
      linear_combination (r ^ 2 + 4 * r ^ 3 * Real.cos θ + 4 * r ^ 4 * Real.cos θ ^ 2) * hsc
    rw [hcs1, hcos1]; ring
  have h1mr : 0 < 1 - r * s + r ^ 2 := by
    have : 1 - r * s + r ^ 2 = (r - 1 / 2) ^ 2 + 3 / 4 + r * (1 - s) := by ring
    have : 0 ≤ r * (1 - s) := mul_nonneg (le_of_lt hr0) (by linarith)
    nlinarith [sq_nonneg (r - 1 / 2)]
  have h1pr : 0 < 1 + r * s + r ^ 2 := by positivity
  have hden : 0 < 1 + r + r ^ 2 := by positivity
  have hsq_le : (‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ / (1 + r + r ^ 2)) ^ 2 ≤
      ((1 - r * s + r ^ 2) / (1 + r * s + r ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, hnorm_sq, div_le_div_iff₀ (sq_pos_of_pos hden) (sq_pos_of_pos h1pr)]
    have hid : (1 + r + r ^ 2) ^ 2 * (1 - r * s + r ^ 2) ^ 2 -
        (1 + (2 - 4 * s) * r + (3 - 16 * s + 16 * s ^ 2) * r ^ 2 + (2 - 4 * s) * r ^ 3 + r ^ 4) *
          (1 + r * s + r ^ 2) ^ 2 =
        4 * r ^ 2 * s * (1 - s) * ((1 + r ^ 2) * ((r - 1 / 2) ^ 2 + 7 / 4 + r ^ 2 + 7 * r * s) + 4 * r ^ 2 * s ^ 2) := by ring
    have hnn : 0 ≤ 4 * r ^ 2 * s * (1 - s) * ((1 + r ^ 2) * ((r - 1 / 2) ^ 2 + 7 / 4 + r ^ 2 + 7 * r * s) + 4 * r ^ 2 * s ^ 2) := by
      have h1ms : 0 ≤ 1 - s := by linarith
      positivity
    linarith
  have hstep1 : ‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ / (1 + r + r ^ 2) ≤
      (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) := by
    calc _ = Real.sqrt ((‖(1 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2‖ / (1 + r + r ^ 2)) ^ 2) :=
          (Real.sqrt_sq (div_nonneg (norm_nonneg _) (le_of_lt hden))).symm
      _ ≤ Real.sqrt (((1 - r * s + r ^ 2) / (1 + r * s + r ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) := Real.sqrt_sq (div_nonneg (le_of_lt h1mr) (le_of_lt h1pr))
  set x := 2 * r * s / (1 + r ^ 2)
  have hx0 : 0 ≤ x := by positivity
  have heq : (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) = (1 - x / 2) / (1 + x / 2) := by
    dsimp only [x]
    have h1 : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp [h1]; ring
  have hx_eq : -(2 * r / (1 + r ^ 2)) * s = -x := by dsimp only [x]; ring
  rw [heq] at hstep1
  rw [hx_eq]
  exact le_trans hstep1 (one_sub_half_div_le_exp_neg hx0)

-- ### Part 2: `leIneqSineSum` and `leIneqTails1`

lemma tanh_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.tanh y / y ≤ Real.tanh x / x := by
  have hfun : (fun t : ℝ => Real.tanh t / t) = (fun t : ℝ => (Real.sinh t / Real.cosh t) / t) := by
    funext t; rw [Real.tanh_eq_sinh_div_cosh]
  have hm : AntitoneOn (fun t : ℝ => (Real.sinh t / Real.cosh t) / t) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => by
        have ht0 : t ≠ 0 := ne_of_gt ht
        have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
        exact (((Real.continuous_sinh.continuousAt).div (Real.continuous_cosh.continuousAt) hch).div
          continuousAt_id ht0).continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
        have hdt : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t := by
          have h1 := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
          refine h1.congr_deriv ?_
          have hid := Real.cosh_sq_sub_sinh_sq t
          rw [div_eq_div_iff (pow_ne_zero 2 hch) (pow_ne_zero 2 hch)]; linear_combination hid * Real.cosh t ^ 2
        exact (hdt.div (hasDerivAt_id' t) (ne_of_gt ht0)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
        have hdt : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t := by
          have h1 := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
          refine h1.congr_deriv ?_
          have hid := Real.cosh_sq_sub_sinh_sq t
          rw [div_eq_div_iff (pow_ne_zero 2 hch) (pow_ne_zero 2 hch)]; linear_combination hid * Real.cosh t ^ 2
        have hd : HasDerivAt (fun s => (Real.sinh s / Real.cosh s) / s)
            ((1 / Real.cosh t ^ 2 * t - Real.sinh t / Real.cosh t * 1) / t ^ 2) t :=
          hdt.div (hasDerivAt_id' t) (ne_of_gt ht0)
        rw [hd.deriv]
        have hnum : 1 / Real.cosh t ^ 2 * t - Real.sinh t / Real.cosh t * 1 ≤ 0 := by
          have h1 : t - Real.sinh t * Real.cosh t ≤ 0 := by
            have h2t : 2 * t ≤ Real.sinh (2 * t) := by
              have hsinh_mono : MonotoneOn (fun s => Real.sinh s - s) (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (fun s _ => ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).continuousAt.continuousWithinAt)
                  (fun s _ => ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)).differentiableAt.differentiableWithinAt)
                  (fun s _ => by
                    have hsd : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh s - 1) s :=
                      (Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)
                    rw [hsd.deriv]
                    linarith [Real.one_le_cosh s])
              have h0 : Real.sinh 0 - 0 ≤ Real.sinh (2 * t) - 2 * t :=
                hsinh_mono (le_refl (0 : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * t) (by linarith)
              rw [Real.sinh_zero, sub_zero] at h0; linarith
            rw [Real.sinh_two_mul] at h2t; linarith
          have heq : 1 / Real.cosh t ^ 2 * t - Real.sinh t / Real.cosh t * 1 =
              (t - Real.sinh t * Real.cosh t) / Real.cosh t ^ 2 := by
            field_simp [hch]
          rw [heq]; exact div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t))
  rw [← hfun] at hm
  exact hm hx (lt_of_lt_of_le hx hxy) hxy

lemma kappa_le_b_sq_div_three {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {b : ℝ} (hb : 3 ≤ b) :
    ((1 - r ^ b) * (1 - r ^ (b / 3))) / ((1 + r ^ b) * (1 + r ^ (b / 3))) ≤
      (b ^ 2 / 3) * ((1 - r) ^ 2 / (1 + r) ^ 2) := by
  set t := -Real.log r / 2
  have ht0 : 0 < t := by dsimp only [t]; linarith [Real.log_neg hr0 hr1]
  have htanh_r : ∀ α : ℝ, (1 - r ^ α) / (1 + r ^ α) = Real.tanh (α * t) := fun α => by
    have hrp : r ^ α = Real.exp (-2 * (α * t)) := by
      rw [Real.rpow_def_of_pos hr0]; dsimp only [t]; congr 1; ring
    rw [hrp, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (α * t) * Real.exp (-(α * t)) = 1 := by rw [← Real.exp_add]; simp
    have hsq : Real.exp (-(α * t)) * Real.exp (-(α * t)) = Real.exp (-2 * (α * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hd1 : 1 + Real.exp (-2 * (α * t)) ≠ 0 := by positivity
    have hd2 : (Real.exp (α * t) + Real.exp (-(α * t))) / 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2]
    have h1 : Real.exp (α * t) * Real.exp (-2 * (α * t)) = Real.exp (-(α * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -h1
  have h1 : Real.tanh (b * t) ≤ b * Real.tanh t := by
    have h := tanh_div_antitone ht0 (by nlinarith : t ≤ b * t)
    rw [div_le_div_iff₀ (by positivity) ht0] at h
    have hpos : 0 < t := ht0
    nlinarith
  have h2 : Real.tanh ((b / 3) * t) ≤ (b / 3) * Real.tanh t := by
    have h := tanh_div_antitone ht0 (by nlinarith : t ≤ (b / 3) * t)
    rw [div_le_div_iff₀ (by positivity) ht0] at h
    have hpos : 0 < t := ht0
    nlinarith
  have hnn : 0 ≤ Real.tanh ((b / 3) * t) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (le_of_lt (Real.cosh_pos _))
  have htanh_nn : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (le_of_lt ht0)) (le_of_lt (Real.cosh_pos _))
  have hL : ((1 - r ^ b) * (1 - r ^ (b / 3))) / ((1 + r ^ b) * (1 + r ^ (b / 3))) =
      Real.tanh (b * t) * Real.tanh ((b / 3) * t) := by
    rw [mul_div_mul_comm, htanh_r b, htanh_r (b / 3)]
  have hR : (1 - r) ^ 2 / (1 + r) ^ 2 = Real.tanh t ^ 2 := by
    rw [← div_pow, ← Real.rpow_one r, htanh_r 1, one_mul]
  rw [hL, hR]
  have hm := mul_le_mul h1 h2 hnn (by positivity)
  linarith

set_option maxHeartbeats 400000 in
/-- **Chen Wang Lemma `leIneqSineSum` (for `b ≥ 3`, `0 < r < 1`, `|θ| < π`):**
    exact lower bound on `∑_{m=a}^{a+b-1} r^{m-a} sin(mθ/2)^2` via `H2`. -/
lemma leIneqSineSum (h2 : H1 ∧ H2) {a b : ℕ} (hb : 3 ≤ b) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : |θ| < Real.pi) :
    let κ := ((1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3))) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)))
    (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) *
      (1 - Real.sqrt ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
                      (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2))) ≤
      ∑ m ∈ Finset.Ico a (a + b), r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
  intro κ
  have h1mr : 0 < 1 - r := by linarith
  have hrb_lt : r ^ b < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
  have h1mrb : 0 < 1 - r ^ b := by linarith
  have hcos_half_pos : 0 < Real.cos (θ / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have h := abs_lt.mp hθ
    exact ⟨by linarith, by linarith⟩
  have h1pcos : 0 < 1 + Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have := sq_pos_of_pos hcos_half_pos
    linarith
  -- Step 1: exact complex geometric sum gives (26a)!
  have h26a : (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r) -
      Real.sqrt ((1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b)) /
                 (1 - 2 * r * Real.cos θ + r ^ 2))) ≤
      ∑ m ∈ Finset.Ico a (a + b), r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
    have hshift : ∑ m ∈ Finset.Ico a (a + b), r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2 =
        ∑ k ∈ Finset.range b, r ^ k * Real.sin ((((a + k : ℕ) : ℝ) * θ) / 2) ^ 2 := by
      apply Finset.sum_nbij (fun m => m - a)
      · intro m hm; simp only [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_coe, Finset.mem_Ico] at hm1 hm2; dsimp only at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨a + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩; dsimp only; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm; rw [show a + (m - a) = m by omega]
    rw [hshift]
    have hsin2 : ∀ k : ℕ, Real.sin ((((a + k : ℕ) : ℝ) * θ) / 2) ^ 2 =
        (1 - Real.cos (((a + k : ℕ) : ℝ) * θ)) / 2 := fun k => by
      have h1 := Real.cos_two_mul' ((((a + k : ℕ) : ℝ) * θ) / 2)
      have h2' := Real.sin_sq_add_cos_sq ((((a + k : ℕ) : ℝ) * θ) / 2)
      rw [show 2 * ((((a + k : ℕ) : ℝ) * θ) / 2) = ((a + k : ℕ) : ℝ) * θ by ring] at h1
      linarith
    simp_rw [hsin2]
    have hsplit : ∑ k ∈ Finset.range b, r ^ k * ((1 - Real.cos (((a + k : ℕ) : ℝ) * θ)) / 2) =
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.range b, r ^ k) - ∑ k ∈ Finset.range b, r ^ k * Real.cos (((a + k : ℕ) : ℝ) * θ)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit]
    have hgeom_r : ∑ k ∈ Finset.range b, r ^ k = (1 - r ^ b) / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr1)]
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [hgeom_r]
    -- Express cosine sum as real part of complex geometric sum!
    set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hw_norm : ‖w‖ = r := by
      dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_ne : w ≠ 1 := by intro h; rw [h, norm_one] at hw_norm; linarith
    have hcos_sum : ∑ k ∈ Finset.range b, r ^ k * Real.cos (((a + k : ℕ) : ℝ) * θ) =
        (Complex.exp (Complex.I * ((a : ℝ) * θ : ℝ)) * ((1 - w ^ b) / (1 - w))).re := by
      have hgs : ∑ k ∈ Finset.range b, w ^ k = (1 - w ^ b) / (1 - w) := by
        rw [geom_sum_eq hw_ne]
        rw [div_eq_div_iff (sub_ne_zero.mpr hw_ne) (sub_ne_zero.mpr (Ne.symm hw_ne))]; ring
      rw [← hgs, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      have heq : Complex.exp (Complex.I * ((a : ℝ) * θ : ℝ)) * w ^ k =
          ((r ^ k : ℝ) : ℂ) * Complex.exp (((((a + k : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
        calc Complex.exp (Complex.I * ↑((a : ℝ) * θ)) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * ↑θ)))
            = (r : ℂ) ^ k * (Complex.exp (Complex.I * ↑((a : ℝ) * θ)) * Complex.exp ((k : ℂ) * (Complex.I * ↑θ))) := by ring
          _ = (r : ℂ) ^ k * Complex.exp (Complex.I * ↑((a : ℝ) * θ) + (k : ℂ) * (Complex.I * ↑θ)) := by rw [← Complex.exp_add]
          _ = _ := by congr 2; push_cast; ring
      rw [heq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hnorm_1mw : ‖(1 : ℂ) - w‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : ((1 : ℂ) - w).re = 1 - r * Real.cos θ := by
        dsimp only [w]; rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have him : ((1 : ℂ) - w).im = -(r * Real.sin θ) := by
        dsimp only [w]; rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]; ring
      rw [hre, him]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    have hnorm_1mwb : ‖(1 : ℂ) - w ^ b‖ ^ 2 = 1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hwb : w ^ b = ((r ^ b : ℝ) : ℂ) * Complex.exp ((((b : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
      have hre : ((1 : ℂ) - w ^ b).re = 1 - r ^ b * Real.cos ((b : ℝ) * θ) := by
        rw [hwb, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have him : ((1 : ℂ) - w ^ b).im = -(r ^ b * Real.sin ((b : ℝ) * θ)) := by
        rw [hwb, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring
      rw [hre, him, show r ^ (2 * b) = (r ^ b) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination (r ^ b) ^ 2 * Real.cos_sq_add_sin_sq ((b : ℝ) * θ)
    have hre_le : ∑ k ∈ Finset.range b, r ^ k * Real.cos (((a + k : ℕ) : ℝ) * θ) ≤
        Real.sqrt ((1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      rw [hcos_sum]
      calc (Complex.exp (Complex.I * ((a : ℝ) * θ : ℝ)) * ((1 - w ^ b) / (1 - w))).re
          ≤ ‖Complex.exp (Complex.I * ((a : ℝ) * θ : ℝ)) * ((1 - w ^ b) / (1 - w))‖ := Complex.re_le_norm _
        _ = ‖(1 : ℂ) - w ^ b‖ / ‖(1 : ℂ) - w‖ := by
            rw [norm_mul, norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        _ = Real.sqrt ((‖(1 : ℂ) - w ^ b‖ / ‖(1 : ℂ) - w‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt ((1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
            rw [div_pow, hnorm_1mwb, hnorm_1mw]
    linarith
  -- Step 2: prove the rational comparison (26b) via `H2.2.2.2.2` (Chebyshev) and `H2.2.1` (`leIneqRB1`)!
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have h1 : r ^ (b : ℝ) < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 (by positivity)
    have h2' : r ^ ((b : ℝ) / 3) < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 (by positivity)
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h1mκ_eq : 1 - κ = 2 * (r ^ ((b : ℝ) / 3) + r ^ (b : ℝ)) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3))) := by
    dsimp only [κ]
    have hd : (1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)) ≠ 0 := by positivity
    field_simp [hd]; ring
  have h1mκ_pos : 0 < 1 - κ := by rw [h1mκ_eq]; positivity
  have htan2 : Real.tan (θ / 2) ^ 2 = (1 - Real.cos θ) / (1 + Real.cos θ) := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have h1 := Real.cos_two_mul (θ / 2)
    have h2' := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have hne : Real.cos (θ / 2) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hcos_half_pos)
    rw [div_eq_div_iff hne (ne_of_gt h1pcos)]
    linear_combination (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) * h1 + 2 * Real.cos (θ / 2) ^ 2 * h2'
  have hrat_le : (1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * Real.cos θ + r ^ 2) ≤
      ((1 - r ^ b) ^ 2 / (1 - r) ^ 2) *
        ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
         (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2)) := by
    have hrew_R : ((1 - r ^ b) ^ 2 / (1 - r) ^ 2) *
          ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
           (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2)) =
        ((1 - r ^ b) ^ 2 * (1 + Real.cos θ) + κ * (1 + r ^ b) ^ 2 * (1 - Real.cos θ)) /
        ((1 - r) ^ 2 * (1 + Real.cos θ) + κ * (1 + r) ^ 2 * (1 - Real.cos θ)) := by
      rw [htan2]
      have hne1 : (1 - r ^ b) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1mrb)
      have hne2 : (1 - r) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1mr)
      have hne3 : 1 + Real.cos θ ≠ 0 := ne_of_gt h1pcos
      have hne4 : (1 - r) ^ 2 * (1 + Real.cos θ) + κ * (1 + r) ^ 2 * (1 - Real.cos θ) ≠ 0 := by
        have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
        positivity
      have hne5 : 1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * ((1 - Real.cos θ) / (1 + Real.cos θ)) ≠ 0 := by
        have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
        positivity
      field_simp [hne1, hne2, hne3, hne4, hne5]
    rw [hrew_R]
    have hdL : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
      have : 1 - 2 * r * Real.cos θ + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by ring
      have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      linarith [sq_pos_of_pos h1mr, mul_nonneg (by positivity : 0 ≤ 2 * r) this]
    have hdR : 0 < (1 - r) ^ 2 * (1 + Real.cos θ) + κ * (1 + r) ^ 2 * (1 - Real.cos θ) := by
      have : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      positivity
    rw [div_le_div_iff₀ hdL hdR]
    set c := Real.cos θ
    set cb := Real.cos ((b : ℝ) * θ)
    have hpow2b : r ^ (2 * b) = (r ^ b) ^ 2 := by rw [← pow_mul, mul_comm]
    have hpow_bm1 : r * r ^ (b - 1) = r ^ b := by rw [← pow_succ', show b - 1 + 1 = b by omega]
    have hpow_bp1 : r * r ^ b = r ^ (b + 1) := (pow_succ' r b).symm
    have hcross : ((1 - r ^ b) ^ 2 * (1 + c) + κ * (1 + r ^ b) ^ 2 * (1 - c)) * (1 - 2 * r * c + r ^ 2) -
        (1 - 2 * r ^ b * cb + r ^ (2 * b)) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) =
        2 * r * ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (1 - c ^ 2) -
          r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (c - cb)) := by
      rw [hpow2b, ← hpow_bp1, ← hpow_bm1]; ring
    -- Apply `H2.2.2.2.2` (Chebyshev): `c - cb ≤ 3 * (b^2 - 1) * (1 - c^2) / (3 * (1 + c) + b^2 * (1 - c))`!
    have hcheb : c - cb ≤ 3 * ((b : ℝ) ^ 2 - 1) * (1 - c ^ 2) / (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) := by
      have hch := h2.2.2.2 b (by omega) θ
      dsimp only at hch
      have hden_ch : 0 < (b : ℝ) ^ 2 * (1 - c) + 3 * (1 + c) := by
        have : 0 ≤ 1 - c := by linarith [Real.cos_le_one θ]
        positivity
      rw [le_div_iff₀ (by linarith)]
      have h1 : (-(b : ℝ) ^ 2 * (1 - c) * (2 * c + 3) + 3 * (1 + c)) ≤ cb * ((b : ℝ) ^ 2 * (1 - c) + 3 * (1 + c)) :=
        (div_le_iff₀ hden_ch).mp hch
      nlinarith
    -- Apply `H2.2.1` (`leIneqRB1`) and `kappa_le_b_sq_div_three`!
    have hrb_ineq : r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (3 * ((b : ℝ) ^ 2 - 1)) ≤
        (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) := by
      have hkap := kappa_le_b_sq_div_three hr0 hr1 (by exact_mod_cast hb : (3 : ℝ) ≤ (b : ℝ))
      have hκ_mul : κ * (1 + r) ^ 2 ≤ ((b : ℝ) ^ 2 / 3) * (1 - r) ^ 2 := by
        calc κ * (1 + r) ^ 2 ≤ ((b : ℝ) ^ 2 / 3 * ((1 - r) ^ 2 / (1 + r) ^ 2)) * (1 + r) ^ 2 :=
              mul_le_mul_of_nonneg_right hkap (sq_nonneg _)
          _ = ((b : ℝ) ^ 2 / 3) * (1 - r) ^ 2 := by field_simp [show (1 + r) ^ 2 ≠ 0 by positivity]
      have hsum_le : (1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c) ≤
          ((1 - r) ^ 2 / 3) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) := by
        have h1mc : 0 ≤ 1 - c := by linarith [Real.cos_le_one θ]
        have h1 := mul_le_mul_of_nonneg_right hκ_mul h1mc
        have hrhs : ((1 - r) ^ 2 / 3) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) =
            (1 - r) ^ 2 * (1 + c) + ((b : ℝ) ^ 2 / 3) * (1 - r) ^ 2 * (1 - c) := by ring
        linarith
      have hRB := h2.1.2 r (b : ℝ) hr0 hr1 (by exact_mod_cast (by omega : 2 ≤ b))
      have hbp1 : r ^ ((b : ℝ) + 1) = r ^ (b + 1) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have hbm1 : r ^ ((b : ℝ) - 1) = r ^ (b - 1) := by
        rw [← Real.rpow_natCast]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring
      rw [hbp1, hbm1] at hRB
      have hb2m1 : (0 : ℝ) < (b : ℝ) ^ 2 - 1 := by
        have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        nlinarith only [hbR]
      have hRB' : r ^ (b - 1) * (1 - r) ^ 2 * ((b : ℝ) ^ 2 - 1) ≤ (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hRB
        rw [h1mκ_eq]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hL : r ^ (b - 1) * (1 - r) ^ 2 * ((b : ℝ) ^ 2 - 1) * ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3))) =
            (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ (b : ℝ)) * (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2) := by ring
        have hR : 2 * (r ^ ((b : ℝ) / 3) + r ^ (b : ℝ)) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) =
            (1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) * (2 * (r ^ ((b : ℝ) / 3) + r ^ (b : ℝ))) := by ring
        rw [hL, hR]; exact hRB
      have hfac1 : 0 ≤ 3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c) := by
        have : 0 ≤ 1 - c := by linarith only [Real.cos_le_one θ]
        positivity
      calc r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (3 * ((b : ℝ) ^ 2 - 1))
          ≤ r ^ (b - 1) * (((1 - r) ^ 2 / 3) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c))) * (3 * ((b : ℝ) ^ 2 - 1)) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
        _ = (r ^ (b - 1) * (1 - r) ^ 2 * ((b : ℝ) ^ 2 - 1)) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) := by ring
        _ ≤ ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c)) :=
            mul_le_mul_of_nonneg_right hRB' hfac1
    have hfinal_diff : r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (c - cb) ≤
        (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (1 - c ^ 2) := by
      have hden_ch : 0 < 3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c) := by
        have : 0 ≤ 1 - c := by linarith only [Real.cos_le_one θ]
        positivity
      have h1mc2 : 0 ≤ 1 - c ^ 2 := by nlinarith only [Real.cos_le_one θ, Real.neg_one_le_cos θ]
      calc r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (c - cb)
          ≤ r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) *
              (3 * ((b : ℝ) ^ 2 - 1) * (1 - c ^ 2) / (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c))) :=
            mul_le_mul_of_nonneg_left hcheb (by positivity)
        _ = (r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (3 * ((b : ℝ) ^ 2 - 1))) *
              ((1 - c ^ 2) / (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c))) := by ring
        _ ≤ ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c))) *
              ((1 - c ^ 2) / (3 * (1 + c) + (b : ℝ) ^ 2 * (1 - c))) :=
            mul_le_mul_of_nonneg_right hrb_ineq (div_nonneg h1mc2 (le_of_lt hden_ch))
        _ = (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (1 - c ^ 2) := by
            field_simp [ne_of_gt hden_ch]
    have hnn_diff : 0 ≤ 2 * r * ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * (1 - c ^ 2) -
        r ^ (b - 1) * ((1 - r) ^ 2 * (1 + c) + κ * (1 + r) ^ 2 * (1 - c)) * (c - cb)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hfinal_diff)
    linarith only [hcross, hnn_diff]
  have hsqrt_le : Real.sqrt ((1 - 2 * r ^ b * Real.cos ((b : ℝ) * θ) + r ^ (2 * b)) /
      (1 - 2 * r * Real.cos θ + r ^ 2)) ≤
      ((1 - r ^ b) / (1 - r)) *
        Real.sqrt ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
                   (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2)) := by
    calc _ ≤ Real.sqrt (((1 - r ^ b) ^ 2 / (1 - r) ^ 2) *
              ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
               (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2))) := Real.sqrt_le_sqrt hrat_le
      _ = Real.sqrt (((1 - r ^ b) / (1 - r)) ^ 2) *
            Real.sqrt ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * Real.tan (θ / 2) ^ 2) /
                       (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * Real.tan (θ / 2) ^ 2)) := by
            rw [← div_pow, Real.sqrt_mul (sq_nonneg _)]
      _ = _ := by rw [Real.sqrt_sq (div_nonneg (le_of_lt h1mrb) (le_of_lt h1mr))]
  linarith

/-- Elementary algebraic inequality: for `0 < c ≤ 1` and `0 ≤ x ≤ y`,
    `c * (1 - √((1 + x) / (1 + y))) ≤ 1 - √((1 + c * x) / (1 + c * y))`. -/
lemma one_sub_sqrt_scale_ge {c x y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    c * (1 - Real.sqrt ((1 + x) / (1 + y))) ≤ 1 - Real.sqrt ((1 + c * x) / (1 + c * y)) := by
  set U := Real.sqrt (1 + x)
  set V := Real.sqrt (1 + y)
  have hU1 : 1 ≤ U := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have hUV : U ≤ V := Real.sqrt_le_sqrt (by linarith)
  have hV1 : 1 ≤ V := le_trans hU1 hUV
  have hU2 : U ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hV2 : V ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hrat_eq : Real.sqrt ((1 + x) / (1 + y)) = U / V := Real.sqrt_div (by linarith) (1 + y)
  rw [hrat_eq]
  suffices h : Real.sqrt ((1 + c * x) / (1 + c * y)) ≤ 1 - c + c * (U / V) by linarith
  set a := 1 - c
  have ha0 : 0 ≤ a := by linarith
  have hab : a + c = 1 := by dsimp only [a]; ring
  have hsq : (1 + c * x) / (1 + c * y) ≤ (a + c * (U / V)) ^ 2 := by
    have hy0 : 0 ≤ y := le_trans hx0 hxy
    have hV_pos : 0 < V := by linarith
    have hrew : a + c * (U / V) = (a * V + c * U) / V := by
      field_simp [ne_of_gt hV_pos]
    rw [hrew, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1x : 1 + c * x = a + c * U ^ 2 := by rw [hU2]; dsimp only [a]; ring
    have h1y : 1 + c * y = a + c * V ^ 2 := by rw [hV2]; dsimp only [a]; ring
    rw [h1x, h1y]
    have hid : (a * V + c * U) ^ 2 * (a + c * V ^ 2) - (a + c * U ^ 2) * V ^ 2 * (a + c) ^ 2 =
        a * c * (V - U) * (a * V * (V * (V + U) - 2) + c * (V * (U * V - 1) + U * (V ^ 2 - 1))) := by ring
    have h1 : 0 ≤ V * (V + U) - 2 := by nlinarith
    have h2' : 0 ≤ U * V - 1 := by nlinarith
    have h3 : 0 ≤ V ^ 2 - 1 := by nlinarith
    have h4 : 0 ≤ V - U := by linarith
    have hnn : 0 ≤ a * c * (V - U) * (a * V * (V * (V + U) - 2) + c * (V * (U * V - 1) + U * (V ^ 2 - 1))) := by
      positivity
    rw [hab, one_pow, mul_one] at hid
    linarith
  calc Real.sqrt ((1 + c * x) / (1 + c * y))
      ≤ Real.sqrt ((a + c * (U / V)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a + c * (U / V) := Real.sqrt_sq (by positivity)

/-- Elementary `rpow` ratio inequality: for `0 < r < 1` and `0 < x ≤ y`,
    `x / y ≤ (1 - r ^ x) / (1 - r ^ y)` (equivalently `t ↦ (1 - r^t) / t` is decreasing on `(0, ∞)`). -/
lemma rpow_one_sub_div_antitone {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) :
    x / y ≤ (1 - r ^ x) / (1 - r ^ y) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hrx : r ^ x < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 hx0
  have hry : r ^ y < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 hy0
  rw [div_le_div_iff₀ hy0 (by linarith)]
  -- Show `(1 - r^y) / y ≤ (1 - r^x) / x` via `t ↦ (1 - exp(-u*t)) / t` antitone for `u = -log r > 0`!
  set u := -Real.log r
  have hu : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr0 hr1]
  have hm : AntitoneOn (fun t : ℝ => (1 - Real.exp (-u * t)) / t) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => by
        have ht0 : t ≠ 0 := ne_of_gt ht
        exact ((continuousAt_const.sub ((Real.continuous_exp.continuousAt).comp
          (continuousAt_const.mul continuousAt_id))).div continuousAt_id ht0).continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        have hd1 : HasDerivAt (fun s => 1 - Real.exp (-u * s)) (u * Real.exp (-u * t)) t := by
          have h := ((Real.hasDerivAt_exp (-u * t)).comp t ((hasDerivAt_id' t).const_mul (-u)))
          exact ((hasDerivAt_const t (1 : ℝ)).sub h).congr_deriv (by ring)
        exact (hd1.div (hasDerivAt_id' t) (ne_of_gt ht0)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        have hd1 : HasDerivAt (fun s => 1 - Real.exp (-u * s)) (u * Real.exp (-u * t)) t := by
          have h := ((Real.hasDerivAt_exp (-u * t)).comp t ((hasDerivAt_id' t).const_mul (-u)))
          exact ((hasDerivAt_const t (1 : ℝ)).sub h).congr_deriv (by ring)
        have hd : HasDerivAt (fun s => (1 - Real.exp (-u * s)) / s)
            ((u * Real.exp (-u * t) * t - (1 - Real.exp (-u * t)) * 1) / t ^ 2) t :=
          hd1.div (hasDerivAt_id' t) (ne_of_gt ht0)
        rw [hd.deriv]
        have hnum : u * Real.exp (-u * t) * t - (1 - Real.exp (-u * t)) * 1 ≤ 0 := by
          have h1 : (1 + u * t) * Real.exp (-u * t) ≤ Real.exp (u * t) * Real.exp (-u * t) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u * t)]) (le_of_lt (Real.exp_pos _))
          rw [← Real.exp_add, show u * t + -u * t = 0 by ring, Real.exp_zero] at h1
          linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t))
  have h1 := hm hx0 hy0 hxy
  dsimp only at h1
  have heq_x : Real.exp (-u * x) = r ^ x := by rw [Real.rpow_def_of_pos hr0]; dsimp only [u]; congr 1; ring
  have heq_y : Real.exp (-u * y) = r ^ y := by rw [Real.rpow_def_of_pos hr0]; dsimp only [u]; congr 1; ring
  rw [heq_x, heq_y, div_le_div_iff₀ hy0 hx0] at h1
  linarith

lemma leIneqTails1_pref {n b : ℕ} (hb3 : 3 ≤ b) (hbn : b ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    let κ := ((1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3))) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)))
    let c := κ * ((1 + r) ^ 2 / (4 * (1 - r ^ n) ^ 2))
    ((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) ≤
      ((1 - r ^ b) / (1 - r)) * c := by
  intro κ c
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have h1mrb : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have h1b : (b : ℝ) / (n : ℝ) ≤ (1 - r ^ b) / (1 - r ^ n) := by
    have h := rpow_one_sub_div_antitone hr0 hr1 hb_pos hbnR
    rwa [Real.rpow_natCast, Real.rpow_natCast] at h
  have h2b : (b : ℝ) / (n : ℝ) ≤ (1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12)) := by
    have h := rpow_one_sub_div_antitone hr0 hr1 (by linarith only [hb_pos] : (0 : ℝ) < (b : ℝ) / 12)
      (by linarith only [hbnR] : (b : ℝ) / 12 ≤ (n : ℝ) / 12)
    have heq : ((b : ℝ) / 12) / ((n : ℝ) / 12) = (b : ℝ) / (n : ℝ) := by ring
    rwa [heq] at h
  have hpow_fac : 1 - r ^ ((b : ℝ) / 3) =
      (1 - r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6)) := by
    have e1 : (r ^ ((b : ℝ) / 12)) ^ 2 = r ^ ((b : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr0)]; congr 1; push_cast; ring
    have e2 : (r ^ ((b : ℝ) / 6)) ^ 2 = r ^ ((b : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr0)]; congr 1; push_cast; ring
    rw [← e2, ← e1]; ring
  have hmon1 : 1 + r ^ ((b : ℝ) / 3) ≤ 1 + r ^ ((b : ℝ) / 12) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hr0 (le_of_lt hr1) (by linarith only [hb_pos] : (b : ℝ) / 12 ≤ (b : ℝ) / 3)
    linarith only [h]
  have hmon2 : 1 + r ^ (b : ℝ) ≤ 1 + r ^ ((b : ℝ) / 6) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hr0 (le_of_lt hr1) (by linarith only [hb_pos] : (b : ℝ) / 6 ≤ (b : ℝ))
    linarith only [h]
  have hratio_ge1 : 1 ≤ ((1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6))) /
      ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3))) := by
    rw [one_le_div (by positivity)]
    have h := mul_le_mul hmon2 hmon1 (by positivity) (by positivity)
    linarith only [h]
  have h1mb12 : 0 ≤ 1 - r ^ ((b : ℝ) / 12) :=
    sub_nonneg.mpr (Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1) (by linarith only [hb_pos]))
  have h1mn12_pos : 0 < 1 - r ^ ((n : ℝ) / 12) :=
    sub_pos.mpr (Real.rpow_lt_one (le_of_lt hr0) hr1 (by linarith only [hn_pos]))
  have hrew_c : ((1 - r ^ b) / (1 - r)) * c =
      ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12))) *
      (((1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6))) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)))) *
      ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) := by
    dsimp only [c, κ]
    rw [hpow_fac, Real.rpow_natCast]
    have hd1 : 1 + r ^ b ≠ 0 := by positivity
    have hd2 : 1 + r ^ ((b : ℝ) / 3) ≠ 0 := by positivity
    field_simp [ne_of_gt h1mr, ne_of_gt h1mrn, ne_of_gt h1mn12_pos, hd1, hd2]
  rw [hrew_c]
  have h3 : ((b : ℝ) / (n : ℝ)) ^ 3 ≤ ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12))) := by
    rw [pow_succ]
    have hnn_b : 0 ≤ (b : ℝ) / (n : ℝ) := div_nonneg (le_of_lt hb_pos) (le_of_lt hn_pos)
    have hnn_r : 0 ≤ (1 - r ^ b) / (1 - r ^ n) := div_nonneg (le_of_lt h1mrb) (le_of_lt h1mrn)
    have h1b2 : ((b : ℝ) / (n : ℝ)) ^ 2 ≤ ((1 - r ^ b) / (1 - r ^ n)) ^ 2 := sq_le_sq' (by linarith only [hnn_b, hnn_r]) h1b
    exact mul_le_mul h1b2 h2b hnn_b (sq_nonneg _)
  have h4 : ((b : ℝ) / (n : ℝ)) ^ 3 ≤
      ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12))) *
      (((1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6))) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)))) := by
    calc _ ≤ ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12))) * 1 := by
            rw [mul_one]; exact h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio_ge1
          (mul_nonneg (sq_nonneg _) (div_nonneg h1mb12 (le_of_lt h1mn12_pos)))
  rw [div_pow] at h4
  have hfac_nn : 0 ≤ ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (div_nonneg (le_of_lt h1mn12_pos) (le_of_lt h1mr))
  have hm := mul_le_mul_of_nonneg_right h4 hfac_nn
  simpa only [mul_assoc] using hm

set_option maxHeartbeats 400000 in
/-- **Chen Wang Proposition `leIneqTails1`:** for `n > 32`, `r ∈ (0, 1)`, `0 < θ < π`, and `a = 3*j0 + 2`,
    `b = n - 6*j0 - 2` with `3 ≤ b` and `b ≤ n`,
    `∏_{m=a}^{a+b-1} ‖1 + q^m + q^{2m}‖ / (1 + r^m + r^{2m}) ≤ exp(-phi(n, a, b, r, ρ))`
    where `ρ = θ * (1 - r^n) / (1 - r)`. -/
lemma leIneqTails1 (h2 : H1 ∧ H2) {n a b : ℕ} (hb3 : 3 ≤ b) (hbn : b ≤ n) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let ρ : ℝ := θ * (1 - r ^ n) / (1 - r)
    let phi : ℝ := ((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) *
      ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) *
      (1 - Real.sqrt ((1 + ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2) / (1 + ρ ^ 2)))
    ∏ m ∈ Finset.Ico a (a + b), ‖(1 : ℂ) + q ^ m + q ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-phi) := by
  intro q ρ phi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have h1mrb : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  -- Step 1: apply `leIneqTailAux` factor-by-factor!
  have hprod_le : ∏ m ∈ Finset.Ico a (a + b), ‖(1 : ℂ) + q ^ m + q ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-(∑ m ∈ Finset.Ico a (a + b), (2 * r ^ m / (1 + r ^ (2 * m))) * Real.sin ((m : ℝ) * θ / 2) ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod (fun m _ => div_nonneg (norm_nonneg _) (by positivity))
    intro m _
    have haux := leIneqTailAux (pow_pos hr0 m) ((m : ℝ) * θ)
    have hq_m : q ^ m = ((r ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
      dsimp only [q]; rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]; congr 2; push_cast; ring
    have hq_2m : q ^ (2 * m) = (q ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    have hr_2m : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hq_2m, hr_2m, hq_m, show -((2 * r ^ m / (1 + (r ^ m) ^ 2)) * Real.sin ((m : ℝ) * θ / 2) ^ 2) =
      -(2 * r ^ m / (1 + (r ^ m) ^ 2)) * Real.sin ((m : ℝ) * θ / 2) ^ 2 by ring]
    exact haux
  -- Step 2: show `phi ≤ ∑ m ∈ Ico a (a + b), (2 * r^m / (1 + r^(2m))) * sin(mθ/2)^2`!
  suffices hphi_le : phi ≤ ∑ m ∈ Finset.Ico a (a + b), (2 * r ^ m / (1 + r ^ (2 * m))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 by
    exact le_trans hprod_le (Real.exp_le_exp.mpr (by linarith))
  have hstep1 : (2 * r ^ a / (1 + r ^ (2 * a))) *
      ∑ m ∈ Finset.Ico a (a + b), r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2 ≤
      ∑ m ∈ Finset.Ico a (a + b), (2 * r ^ m / (1 + r ^ (2 * m))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have ham : a ≤ m := (Finset.mem_Ico.mp hm).1
    have hpow : r ^ a * r ^ (m - a) = r ^ m := by rw [← pow_add, Nat.add_sub_of_le ham]
    have hden_le : 1 + r ^ (2 * m) ≤ 1 + r ^ (2 * a) := by
      have := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega : 2 * a ≤ 2 * m)
      linarith
    have hfrac : 2 * r ^ m / (1 + r ^ (2 * a)) ≤ 2 * r ^ m / (1 + r ^ (2 * m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    calc (2 * r ^ a / (1 + r ^ (2 * a))) * (r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2)
        = (2 * (r ^ a * r ^ (m - a)) / (1 + r ^ (2 * a))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by ring
      _ = (2 * r ^ m / (1 + r ^ (2 * a))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := by rw [hpow]
      _ ≤ (2 * r ^ m / (1 + r ^ (2 * m))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  -- Step 3: apply `leIneqSineSum`!
  set κ := ((1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3))) / ((1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)))
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have h1 : r ^ (b : ℝ) < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 (by positivity)
    have h2' : r ^ ((b : ℝ) / 3) < 1 := Real.rpow_lt_one (le_of_lt hr0) hr1 (by positivity)
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hsine := leIneqSineSum h2 (a := a) hb3 hr0 hr1 (by rw [abs_of_pos hθ0]; exact hθpi)
  -- Step 4: `tan(θ/2) ≥ θ/2 = (ρ / 2) * (1 - r) / (1 - r^n)`!
  have htan_ge : θ / 2 ≤ Real.tan (θ / 2) := by
    have ht0 : 0 < θ / 2 := by linarith
    have htpi : θ / 2 < Real.pi / 2 := by linarith
    have htan_fun : Real.tan = fun s => Real.sin s / Real.cos s := funext Real.tan_eq_sin_div_cos
    have hm : MonotoneOn (fun t => Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
        (fun t ht => by
          have hcos : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
          have hct : ContinuousAt Real.tan t := by
            rw [htan_fun]
            exact (Real.continuous_sin.continuousAt).div (Real.continuous_cos.continuousAt) hcos
          exact (hct.sub continuousAt_id).continuousWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := by simpa [interior_Ico] using ht
          have hcos : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩)
          have hdt : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := Real.hasDerivAt_tan hcos
          exact (hdt.sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := by simpa [interior_Ioo, interior_Ico] using ht
          have hcos : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩)
          have hdt : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := Real.hasDerivAt_tan hcos
          have hd : HasDerivAt (fun s => Real.tan s - s) (1 / Real.cos t ^ 2 - 1) t := hdt.sub (hasDerivAt_id' t)
          rw [hd.deriv]
          have h1 : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
          have h2' : 1 ≤ 1 / Real.cos t ^ 2 := (one_le_div (sq_pos_of_ne_zero hcos)).mpr h1
          linarith)
    have h0 := hm ⟨le_refl 0, by positivity⟩ ⟨le_of_lt ht0, htpi⟩ (le_of_lt ht0)
    simp at h0; linarith
  have hθ_eq : θ / 2 = (ρ / 2) * ((1 - r) / (1 - r ^ n)) := by
    dsimp only [ρ]; field_simp [ne_of_gt h1mr, ne_of_gt h1mrn]
  have htan2_ge : ((ρ / 2) * ((1 - r) / (1 - r ^ n))) ^ 2 ≤ Real.tan (θ / 2) ^ 2 := by
    rw [← hθ_eq]; exact sq_le_sq' (by linarith) htan_ge
  -- Compare `(1 + A * t) / (1 + B * t)` for `0 ≤ A ≤ B` and `t1 ≤ t2`:
  set A := κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2)
  set B := κ * ((1 + r) ^ 2 / (1 - r) ^ 2)
  have hAB : A ≤ B := by
    dsimp only [A, B]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hκ_pos)
    have h1 : (1 + r ^ b) / (1 - r ^ b) ≤ (1 + r) / (1 - r) := by
      rw [div_le_div_iff₀ h1mrb h1mr]
      have hrb_le_r : r ^ b ≤ r := by
        calc r ^ b ≤ r ^ 1 := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
          _ = r := pow_one r
      nlinarith
    rw [← div_pow, ← div_pow]
    have hd1 : 0 ≤ (1 + r ^ b) / (1 - r ^ b) := div_nonneg (by positivity) (le_of_lt h1mrb)
    have hd2 : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by positivity) (le_of_lt h1mr)
    exact sq_le_sq' (by linarith) h1
  set t1 := ((ρ / 2) * ((1 - r) / (1 - r ^ n))) ^ 2
  set t2 := Real.tan (θ / 2) ^ 2
  have hfrac_mono : (1 + A * t2) / (1 + B * t2) ≤ (1 + A * t1) / (1 + B * t1) := by
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have ht10 : 0 ≤ t1 := sq_nonneg _
    have ht20 : 0 ≤ t2 := sq_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (1 + A * t1) * (1 + B * t2) - (1 + A * t2) * (1 + B * t1) = (B - A) * (t2 - t1) := by ring
    have hnn : 0 ≤ (B - A) * (t2 - t1) := mul_nonneg (by linarith) (by linarith)
    linarith
  -- Step 5: apply `one_sub_sqrt_scale_ge` with `c = κ * (1 + r)^2 / (4 * (1 - r^n)^2)`!
  set c := κ * ((1 + r) ^ 2 / (4 * (1 - r ^ n) ^ 2))
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    have h1 : (1 + r) ^ 2 / 4 ≤ 1 := by nlinarith
    have h2' : 1 - r ^ b ≤ 1 - r ^ n := by
      have : r ^ n ≤ r ^ b := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hbn
      linarith
    have h3 : 1 - r ^ ((b : ℝ) / 3) ≤ 1 - r ^ n := by
      have : r ^ n ≤ r ^ ((b : ℝ) / 3) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hr0 (le_of_lt hr1) (by
          have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
          linarith)
      linarith
    have h4 : (1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3)) ≤ (1 - r ^ n) ^ 2 := by
      rw [Real.rpow_natCast, sq]
      exact mul_le_mul h2' h3 (sub_nonneg.mpr (Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1) (by positivity))) (le_of_lt h1mrn)
    have h5 : 1 ≤ (1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)) := by
      have hp1 : 0 ≤ r ^ (b : ℝ) := Real.rpow_nonneg (le_of_lt hr0) _
      have hp2 : 0 ≤ r ^ ((b : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hr0) _
      nlinarith
    dsimp only [c, κ]
    rw [div_mul_div_comm, div_le_one (by positivity)]
    have h6 : (1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3)) * (1 + r) ^ 2 ≤ (1 - r ^ n) ^ 2 * 4 := by
      have : (1 + r) ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul h4 this (sq_nonneg _) (sq_nonneg _)
    calc (1 - r ^ (b : ℝ)) * (1 - r ^ ((b : ℝ) / 3)) * (1 + r) ^ 2
        ≤ (1 - r ^ n) ^ 2 * 4 := h6
      _ = 1 * (4 * (1 - r ^ n) ^ 2) := by ring
      _ ≤ (1 + r ^ (b : ℝ)) * (1 + r ^ ((b : ℝ) / 3)) * (4 * (1 - r ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
  set x := ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2
  set y := ρ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    dsimp only [x, y]
    have hrat1 : ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 - r) * (1 + r ^ b) ≤ (1 + r) * (1 - r ^ b) := by
        have hrb_le_r : r ^ b ≤ r := by
          calc r ^ b ≤ r ^ 1 := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
            _ = r := pow_one r
        nlinarith
      nlinarith [mul_nonneg (le_of_lt h1mr) (by positivity : 0 ≤ 1 + r ^ b)]
    calc _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hrat1 (sq_nonneg ρ)
      _ = ρ ^ 2 := one_mul _
  have hcx : A * t1 = c * x := by
    dsimp only [A, t1, c, x]
    have hne1 : 1 - r ≠ 0 := ne_of_gt h1mr
    have hne2 : 1 - r ^ n ≠ 0 := ne_of_gt h1mrn
    have hne3 : 1 - r ^ b ≠ 0 := ne_of_gt h1mrb
    have hne4 : 1 + r ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4]; ring
  have hcy : B * t1 = c * y := by
    dsimp only [B, t1, c, y]
    have hne1 : 1 - r ≠ 0 := ne_of_gt h1mr
    have hne2 : 1 - r ^ n ≠ 0 := ne_of_gt h1mrn
    field_simp [hne1, hne2]; ring
  have hscale := one_sub_sqrt_scale_ge hc_pos hc_le1 hx0 hxy
  -- Step 6: bound prefactor via `leIneqTails1_pref`!
  have hpref_ge : ((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) ≤
      ((1 - r ^ b) / (1 - r)) * c := leIneqTails1_pref hb3 hbn hr0 hr1
  -- Combine Steps 1-6!
  have h1msub_nn : 0 ≤ 1 - Real.sqrt ((1 + x) / (1 + y)) := by
    have hle1 : (1 + x) / (1 + y) ≤ 1 := (div_le_one (by linarith only [hx0, hxy])).mpr (by linarith only [hxy])
    have hsq1 : Real.sqrt ((1 + x) / (1 + y)) ≤ 1 := by
      calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
        _ = 1 := Real.sqrt_one
    linarith only [hsq1]
  have hra_nn : 0 ≤ r ^ a / (1 + r ^ (2 * a)) :=
    div_nonneg (pow_nonneg (le_of_lt hr0) a) (by linarith only [pow_nonneg (le_of_lt hr0) (2 * a)])
  have hrb_nn : 0 ≤ (1 - r ^ b) / (1 - r) := div_nonneg (le_of_lt h1mrb) (le_of_lt h1mr)
  have h2a_eq : (2 * r ^ a / (1 + r ^ (2 * a))) * ((1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r))) =
      (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ b) / (1 - r)) := by ring
  calc phi = (r ^ a / (1 + r ^ (2 * a))) *
          (((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))) *
          (1 - Real.sqrt ((1 + x) / (1 + y))) := by dsimp only [phi, x, y]; ring
    _ ≤ (r ^ a / (1 + r ^ (2 * a))) * (((1 - r ^ b) / (1 - r)) * c) *
          (1 - Real.sqrt ((1 + x) / (1 + y))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref_ge hra_nn) h1msub_nn
    _ = (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ b) / (1 - r)) *
          (c * (1 - Real.sqrt ((1 + x) / (1 + y)))) := by ring
    _ ≤ (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ b) / (1 - r)) *
          (1 - Real.sqrt ((1 + c * x) / (1 + c * y))) :=
          mul_le_mul_of_nonneg_left hscale (mul_nonneg hra_nn hrb_nn)
    _ = (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ b) / (1 - r)) *
          (1 - Real.sqrt ((1 + A * t1) / (1 + B * t1))) := by rw [← hcx, ← hcy]
    _ ≤ (r ^ a / (1 + r ^ (2 * a))) * ((1 - r ^ b) / (1 - r)) *
          (1 - Real.sqrt ((1 + A * t2) / (1 + B * t2))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hra_nn hrb_nn)
          linarith only [Real.sqrt_le_sqrt hfrac_mono]
    _ = (2 * r ^ a / (1 + r ^ (2 * a))) *
          ((1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) *
            (1 - Real.sqrt ((1 + A * t2) / (1 + B * t2)))) := by rw [← h2a_eq]; ring
    _ ≤ (2 * r ^ a / (1 + r ^ (2 * a))) *
          ∑ m ∈ Finset.Ico a (a + b), r ^ (m - a) * Real.sin ((m : ℝ) * θ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsine (by positivity)
    _ ≤ ∑ m ∈ Finset.Ico a (a + b), (2 * r ^ m / (1 + r ^ (2 * m))) * Real.sin ((m : ℝ) * θ / 2) ^ 2 := hstep1

-- ### Part 3: `leTailMono` (for any `c ≥ 407 / 1000`!)

lemma leTailMono (h2 : H1 ∧ H2) {n : ℕ} (hn : 7000 < n) {c ρ : ℝ}
    (hc : 407 / 1000 ≤ c) (hρ : 1 / 3 ≤ ρ)
    {r : ℝ} (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r < 1) :
    let r_lo := Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))
    let phiS : ℝ → ℝ → ℝ := fun t u => c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + u ^ 2))) *
      ((1 - t ^ ((n : ℝ) / 12)) / (1 - t))
    ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r ρ) ≤
      ((1 - r_lo ^ n) / (1 - r_lo)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r_lo ρ) ∧
    ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2)) ≤
      ((1 - r_lo ^ n) / (1 - r_lo)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r_lo (3 / 2)) := by
  intro r_lo phiS
  have hrlo_pos : 0 < r_lo := Real.exp_pos _
  -- Universal log-derivative lemma: if `p / 2 ≤ 24 * A`, then `t ↦ ((1 - t^n)/(1 - t))^(p/2) * exp(-A * (1 - t^(n/12))/(1 - t))`
  -- is antitone on `[r_lo, r]`!
  have hanti : ∀ (p A : ℝ), 0 < p → p ≤ 24 * A →
      ((1 - r ^ n) / (1 - r)) ^ p * Real.exp (-A * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))) ≤
      ((1 - r_lo ^ n) / (1 - r_lo)) ^ p * Real.exp (-A * ((1 - r_lo ^ ((n : ℝ) / 12)) / (1 - r_lo))) := by
    intro p A hp0 hpA
    let F : ℝ → ℝ := fun t => p * Real.log ((1 - t ^ (n : ℝ)) / (1 - t)) - A * ((1 - t ^ ((n : ℝ) / 12)) / (1 - t))
    have hF_anti : AntitoneOn F (Set.Icc r_lo r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r_lo r)
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hrlo_pos ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr1
        have h1mt : 1 - t ≠ 0 := by linarith
        have hq_pos : 0 < (1 - t ^ (n : ℝ)) / (1 - t) :=
          div_pos (sub_pos.mpr (Real.rpow_lt_one (le_of_lt ht0) ht1 (by positivity))) (by linarith)
        have hc1 : ContinuousAt (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t :=
          (continuousAt_const.sub (Real.continuousAt_rpow_const t (n : ℝ) (Or.inl (ne_of_gt ht0)))).div
            (continuousAt_const.sub continuousAt_id) h1mt
        have hc2 : ContinuousAt (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t :=
          (continuousAt_const.sub (Real.continuousAt_rpow_const t ((n : ℝ) / 12) (Or.inl (ne_of_gt ht0)))).div
            (continuousAt_const.sub continuousAt_id) h1mt
        exact (((continuousAt_const.mul (hc1.log (ne_of_gt hq_pos))).sub (continuousAt_const.mul hc2))).continuousWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioo r_lo r := by simpa [interior_Icc] using ht
        have ht0 : 0 < t := lt_trans hrlo_pos ht'.1
        have ht1 : t < 1 := lt_trans ht'.2 hr1
        have h1mt : 1 - t ≠ 0 := by linarith
        have hq_pos : 0 < (1 - t ^ (n : ℝ)) / (1 - t) :=
          div_pos (sub_pos.mpr (Real.rpow_lt_one (le_of_lt ht0) ht1 (by positivity))) (by linarith)
        have hd1 : DifferentiableAt ℝ (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t :=
          ((differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (n : ℝ)) (Or.inl (ne_of_gt ht0))).differentiableAt)).div
            ((differentiableAt_const _).sub differentiableAt_id) h1mt
        have hd2 : DifferentiableAt ℝ (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t :=
          ((differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (n : ℝ) / 12) (Or.inl (ne_of_gt ht0))).differentiableAt)).div
            ((differentiableAt_const _).sub differentiableAt_id) h1mt
        exact (((hd1.log (ne_of_gt hq_pos)).const_mul p).sub (hd2.const_mul A)).differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioo r_lo r := by simpa [interior_Icc] using ht
        have ht0 : 0 < t := lt_trans hrlo_pos ht'.1
        have ht1 : t < 1 := lt_trans ht'.2 hr1
        have h1mt : 1 - t ≠ 0 := by linarith
        have hq_pos : 0 < (1 - t ^ (n : ℝ)) / (1 - t) :=
          div_pos (sub_pos.mpr (Real.rpow_lt_one (le_of_lt ht0) ht1 (by positivity))) (by linarith)
        have hd1 : DifferentiableAt ℝ (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t :=
          ((differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (n : ℝ)) (Or.inl (ne_of_gt ht0))).differentiableAt)).div
            ((differentiableAt_const _).sub differentiableAt_id) h1mt
        have hd2 : DifferentiableAt ℝ (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t :=
          ((differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (n : ℝ) / 12) (Or.inl (ne_of_gt ht0))).differentiableAt)).div
            ((differentiableAt_const _).sub differentiableAt_id) h1mt
        have hF_deriv : deriv F t =
            p * (deriv (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t / ((1 - t ^ (n : ℝ)) / (1 - t))) -
            A * deriv (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t := by
          have h1 := ((hd1.hasDerivAt.log (ne_of_gt hq_pos)).const_mul p).sub (hd2.hasDerivAt.const_mul A)
          exact h1.deriv
        rw [hF_deriv]
        have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hder_n := (h2.2.1 t (n : ℝ) ht0 ht1 (by linarith)).2
        have hder_12 := (h2.2.1 t ((n : ℝ) / 12) ht0 ht1 (by linarith)).1
        have hrat24 := h2.2.2.1 (n : ℝ) t (by linarith) ht'.1 ht1
        have hlog_ub : deriv (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t / ((1 - t ^ (n : ℝ)) / (1 - t)) ≤
            (1 - t ^ (n : ℝ)) / (1 - t) := by
          rw [div_le_iff₀ hq_pos]
          calc deriv (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t
              ≤ (1 - t ^ (n : ℝ)) ^ 2 / (1 - t) ^ 2 := hder_n
            _ = (1 - t ^ (n : ℝ)) / (1 - t) * ((1 - t ^ (n : ℝ)) / (1 - t)) := by rw [div_mul_div_comm, ← sq, ← sq]
        have hd12_lb : 24 * ((1 - t ^ (n : ℝ)) / (1 - t)) ≤ deriv (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t := by
          have h1 : 24 * ((1 - t) * (1 - t ^ (n : ℝ))) ≤ (1 - t ^ ((n : ℝ) / 12)) * (1 - t ^ (((n : ℝ) - 12) / 24)) :=
            (le_div_iff₀ (mul_pos (by linarith) (sub_pos.mpr (Real.rpow_lt_one (le_of_lt ht0) ht1 (by positivity))))).mp hrat24
          have hexp : ((n : ℝ) / 12 - 1) / 2 = ((n : ℝ) - 12) / 24 := by ring
          rw [hexp] at hder_12
          have h2' : 24 * ((1 - t ^ (n : ℝ)) / (1 - t)) ≤
              (1 - t ^ ((n : ℝ) / 12)) * (1 - t ^ (((n : ℝ) - 12) / 24)) / (1 - t) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
            have : 24 * ((1 - t ^ (n : ℝ)) / (1 - t)) * (1 - t) ^ 2 = 24 * ((1 - t) * (1 - t ^ (n : ℝ))) := by
              field_simp [h1mt]
            linarith
          exact le_trans h2' hder_12
        have hA_nn : 0 ≤ A := by linarith
        have hterm1 : p * (deriv (fun s => (1 - s ^ (n : ℝ)) / (1 - s)) t / ((1 - t ^ (n : ℝ)) / (1 - t))) ≤
            p * ((1 - t ^ (n : ℝ)) / (1 - t)) := mul_le_mul_of_nonneg_left hlog_ub (le_of_lt hp0)
        have hterm2 : (24 * A) * ((1 - t ^ (n : ℝ)) / (1 - t)) ≤
            A * deriv (fun s => (1 - s ^ ((n : ℝ) / 12)) / (1 - s)) t := by
          have := mul_le_mul_of_nonneg_left hd12_lb hA_nn; linarith
        have hterm3 : p * ((1 - t ^ (n : ℝ)) / (1 - t)) ≤ (24 * A) * ((1 - t ^ (n : ℝ)) / (1 - t)) :=
          mul_le_mul_of_nonneg_right hpA (le_of_lt hq_pos)
        linarith
    have hF_le := hF_anti ⟨le_refl _, le_of_lt hr0⟩ ⟨le_of_lt hr0, le_refl _⟩ (le_of_lt hr0)
    have hrew : ∀ t : ℝ, 0 < t → t < 1 →
        Real.exp (F t) = ((1 - t ^ n) / (1 - t)) ^ p * Real.exp (-A * ((1 - t ^ ((n : ℝ) / 12)) / (1 - t))) := fun t ht0 ht1 => by
      dsimp only [F]
      rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
      congr 1
      have hpos : 0 < (1 - t ^ n) / (1 - t) :=
        div_pos (sub_pos.mpr (pow_lt_one₀ (le_of_lt ht0) ht1 (by omega))) (by linarith)
      rw [Real.rpow_def_of_pos hpos, Real.rpow_natCast, mul_comm]
    rw [← hrew r (lt_trans hrlo_pos hr0) hr1, ← hrew r_lo hrlo_pos (lt_trans hr0 hr1)]
    exact Real.exp_le_exp.mpr hF_le
  constructor
  · -- `p = 1/2`, `A = c * (1 - √(1.0001 / (1 + ρ^2))) ≥ (407/1000) * (1 - √(1.0001 * 9/10)) > 1/48`!
    have hA_ge : (1 / 48 : ℝ) ≤ c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))) := by
      have hρ2 : (1 / 9 : ℝ) ≤ ρ ^ 2 := by nlinarith
      have hdiv : (10001 / 10000 : ℝ) / (1 + ρ ^ 2) ≤ 90009 / 100000 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hsq : Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) ≤ 94874 / 100000 := by
        calc _ ≤ Real.sqrt (90009 / 100000) := Real.sqrt_le_sqrt hdiv
          _ ≤ Real.sqrt ((94874 / 100000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 94874 / 100000 := Real.sqrt_sq (by norm_num)
      have h1 : (5126 / 100000 : ℝ) ≤ 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) := by linarith
      calc (1 / 48 : ℝ) ≤ (407 / 1000 : ℝ) * (5126 / 100000) := by norm_num
        _ ≤ c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))) :=
            mul_le_mul hc h1 (by norm_num) (by linarith)
    simpa only [phiS, neg_mul] using hanti (1 / 2) (c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))
      (by norm_num) (by linarith)
  · -- `p = 3/2`, `A = c * (1 - √(1.0001 / (1 + (3/2)^2))) ≥ (407/1000) * (1 - √(1.0001 * 4/13)) > 1/16`!
    have hA_ge : (1 / 16 : ℝ) ≤ c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2))) := by
      have hsq : Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2)) ≤ 56 / 100 := by
        calc _ ≤ Real.sqrt ((56 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 56 / 100 := Real.sqrt_sq (by norm_num)
      have h1 : (44 / 100 : ℝ) ≤ 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2)) := by linarith
      calc (1 / 16 : ℝ) ≤ (407 / 1000 : ℝ) * (44 / 100) := by norm_num
        _ ≤ c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2))) :=
            mul_le_mul hc h1 (by norm_num) (by linarith)
    simpa only [phiS, neg_mul] using hanti (3 / 2) (c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2))))
      (by norm_num) (by linarith)

-- ### Part 4: 6-Piece Bernstein Quartic & Taylor-Exp Bound on `∫_{1/3}^{3/2} exp(-phi*(7000, r_0, ρ)) dρ`

lemma quartic_bernstein_nonneg {u b0 b1 b2 b3 b4 : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (hmid : 0 ≤ b2 + 2 * min b0 b4 + 2 * min b1 b3) :
    0 ≤ b0 * (1 - u) ^ 4 + b1 * u * (1 - u) ^ 3 + b2 * u ^ 2 * (1 - u) ^ 2 + b3 * u ^ 3 * (1 - u) + b4 * u ^ 4 := by
  set m0 := min b0 b4
  set m1 := min b1 b3
  have hm0_nn : 0 ≤ m0 := le_min h0 h4
  have hm1_nn : 0 ≤ m1 := le_min h1 h3
  have h1mu : 0 ≤ 1 - u := by linarith
  have hb0m : 0 ≤ b0 - m0 := sub_nonneg.mpr (min_le_left b0 b4)
  have hb4m : 0 ≤ b4 - m0 := sub_nonneg.mpr (min_le_right b0 b4)
  have hb1m : 0 ≤ b1 - m1 := sub_nonneg.mpr (min_le_left b1 b3)
  have hb3m : 0 ≤ b3 - m1 := sub_nonneg.mpr (min_le_right b1 b3)
  have hid : b0 * (1 - u) ^ 4 + b1 * u * (1 - u) ^ 3 + b2 * u ^ 2 * (1 - u) ^ 2 + b3 * u ^ 3 * (1 - u) + b4 * u ^ 4 =
      (b0 - m0) * (1 - u) ^ 4 + (b4 - m0) * u ^ 4 + m0 * ((1 - u) ^ 2 - u ^ 2) ^ 2 +
      (b1 - m1) * u * (1 - u) ^ 3 + (b3 - m1) * u ^ 3 * (1 - u) + m1 * u * (1 - u) * (1 - 2 * u) ^ 2 +
      (b2 + 2 * m0 + 2 * m1) * u ^ 2 * (1 - u) ^ 2 := by ring
  rw [hid]
  have hmid' : 0 ≤ b2 + 2 * m0 + 2 * m1 := hmid
  positivity

lemma linear_piece_le_f {p q a0 s b0 b1 b2 b3 b4 : ℝ} (hpq : p < q)
    (h1ma : 0 ≤ 1 - a0 - s * (q - p)) (hs : 0 ≤ s)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (hmid : 0 ≤ b2 + 2 * min b0 b4 + 2 * min b1 b3)
    (hpoly : ∀ u : ℝ, (1 + (p + (q - p) * u) ^ 2) * (1 - a0 - s * (q - p) * u) ^ 2 - 10001 / 10000 =
      b0 * (1 - u) ^ 4 + b1 * u * (1 - u) ^ 3 + b2 * u ^ 2 * (1 - u) ^ 2 + b3 * u ^ 3 * (1 - u) + b4 * u ^ 4)
    {ρ : ℝ} (hρp : p ≤ ρ) (hρq : ρ ≤ q) :
    a0 + s * (ρ - p) ≤ 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) := by
  set u := (ρ - p) / (q - p)
  have hd : 0 < q - p := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hd)
  have hu1 : u ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hρ_eq : p + (q - p) * u = ρ := by dsimp only [u]; field_simp [ne_of_gt hd]; ring
  have hlin_eq : s * (q - p) * u = s * (ρ - p) := by dsimp only [u]; field_simp [ne_of_gt hd]
  have hpos := quartic_bernstein_nonneg hu0 hu1 h0 h1 h3 h4 hmid
  rw [← hpoly u, hρ_eq, hlin_eq] at hpos
  have hlin_nn : 0 ≤ 1 - a0 - s * (ρ - p) := by nlinarith
  have hdiv : (10001 / 10000 : ℝ) / (1 + ρ ^ 2) ≤ (1 - a0 - s * (ρ - p)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsqrt : Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) ≤ 1 - a0 - s * (ρ - p) := by
    calc _ ≤ Real.sqrt ((1 - a0 - s * (ρ - p)) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 1 - a0 - s * (ρ - p) := Real.sqrt_sq hlin_nn
  linarith

lemma integral_exp_linear {K p q a0 s : ℝ} (hK : 0 < K) (hs : 0 < s) (_hpq : p ≤ q) :
    ∫ ρ in p..q, Real.exp (-K * (a0 + s * (ρ - p))) =
      Real.exp (-K * a0) * ((1 - Real.exp (-K * s * (q - p))) / (K * s)) := by
  let P : ℝ → ℝ := fun ρ => -Real.exp (-K * (a0 + s * (ρ - p))) / (K * s)
  have hKs : K * s ≠ 0 := ne_of_gt (mul_pos hK hs)
  have hd : ∀ ρ ∈ Set.uIcc p q, HasDerivAt P (Real.exp (-K * (a0 + s * (ρ - p)))) ρ := fun ρ _ => by
    have hlin : HasDerivAt (fun t => -K * (a0 + s * (t - p))) (-K * s) ρ := by
      have h1 := (((hasDerivAt_id' ρ).sub_const p).const_mul s).const_add a0 |>.const_mul (-K)
      exact h1.congr_deriv (by ring)
    have hexp := ((Real.hasDerivAt_exp _).comp ρ hlin).neg.div_const (K * s)
    refine hexp.congr_deriv ?_
    field_simp [hKs]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ρ : ℝ => Real.exp (-K * (a0 + s * (ρ - p)))).intervalIntegrable p q)
  rw [hftc]
  dsimp only [P]
  have h1 : Real.exp (-K * (a0 + s * (q - p))) = Real.exp (-K * a0) * Real.exp (-K * s * (q - p)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [sub_self, mul_zero, add_zero, h1]
  field_simp [hKs]; ring

lemma exp_neg_le_inv_taylor7_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (-x) ≤
      (1 + (x / (m : ℝ)) + (x / (m : ℝ)) ^ 2 / 2 + (x / (m : ℝ)) ^ 3 / 6 +
        (x / (m : ℝ)) ^ 4 / 24 + (x / (m : ℝ)) ^ 5 / 120 + (x / (m : ℝ)) ^ 6 / 720)⁻¹ ^ m := by
  set t := x / (m : ℝ)
  have ht : 0 ≤ t := by positivity
  have hsum : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
    linarith
  have h1 : Real.exp (-t) ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hsum
  have hx_eq : Real.exp (-x) = Real.exp (-t) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [t]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  rw [hx_eq]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 m

lemma integral_exp_piece_ub {K p q a0 s b0 b1 b2 b3 b4 : ℝ}
    (hK : 0 < K) (hpq : p < q) (hs : 0 < s) (h1ma : 0 ≤ 1 - a0 - s * (q - p)) (ha0 : 0 ≤ a0)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (hmid : 0 ≤ b2 + 2 * min b0 b4 + 2 * min b1 b3)
    (hpoly : ∀ u : ℝ, (1 + (p + (q - p) * u) ^ 2) * (1 - a0 - s * (q - p) * u) ^ 2 - 10001 / 10000 =
      b0 * (1 - u) ^ 4 + b1 * u * (1 - u) ^ 3 + b2 * u ^ 2 * (1 - u) ^ 2 + b3 * u ^ 3 * (1 - u) + b4 * u ^ 4)
    (useTaylor : Bool) :
    ∫ ρ in p..q, Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) ≤
      ((1 + (K * a0 / 4) + (K * a0 / 4) ^ 2 / 2 + (K * a0 / 4) ^ 3 / 6 +
        (K * a0 / 4) ^ 4 / 24 + (K * a0 / 4) ^ 5 / 120 + (K * a0 / 4) ^ 6 / 720)⁻¹ ^ 4) *
      ((if useTaylor then
          (K * s * (q - p)) - (K * s * (q - p)) ^ 2 / 2 + (K * s * (q - p)) ^ 3 / 6 -
            (K * s * (q - p)) ^ 4 / 24 + (K * s * (q - p)) ^ 5 / 120
        else 1) / (K * s)) := by
  have hint_le : ∫ ρ in p..q, Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) ≤
      ∫ ρ in p..q, Real.exp (-K * (a0 + s * (ρ - p))) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hpq)
    · have hc : Continuous (fun ρ : ℝ => Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) := by
        apply Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp _)))
        exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x => by positivity)
      exact hc.intervalIntegrable p q
    · exact (by fun_prop : Continuous fun ρ : ℝ => Real.exp (-K * (a0 + s * (ρ - p)))).intervalIntegrable p q
    · intro ρ hρ
      apply Real.exp_le_exp.mpr
      have hlin := linear_piece_le_f hpq h1ma (le_of_lt hs) h0 h1 h3 h4 hmid hpoly hρ.1 hρ.2
      nlinarith
  rw [integral_exp_linear hK hs (le_of_lt hpq)] at hint_le
  have he0 := exp_neg_le_inv_taylor7_pow (x := K * a0) (by positivity) 4 (by decide)
  simp only [Nat.cast_ofNat] at he0
  have h1me : 1 - Real.exp (-K * s * (q - p)) ≤
      if useTaylor then
        (K * s * (q - p)) - (K * s * (q - p)) ^ 2 / 2 + (K * s * (q - p)) ^ 3 / 6 -
          (K * s * (q - p)) ^ 4 / 24 + (K * s * (q - p)) ^ 5 / 120
      else 1 := by
    cases useTaylor
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [Real.exp_pos (-K * s * (q - p))]
    · simp only [↓reduceIte]
      have h := exp_neg_ge_taylor5_s11 (u := K * s * (q - p)) (by positivity)
      rw [show -(K * s * (q - p)) = -K * s * (q - p) by ring] at h
      linarith
  have h1me_nn : 0 ≤ 1 - Real.exp (-K * s * (q - p)) := by
    have hpos : 0 ≤ K * s * (q - p) := by positivity
    have : Real.exp (-K * s * (q - p)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hKs_pos : 0 < K * s := mul_pos hK hs
  have hmul := mul_le_mul he0 (div_le_div_of_nonneg_right h1me (le_of_lt hKs_pos))
    (div_nonneg h1me_nn (le_of_lt hKs_pos)) (by positivity)
  have heq_neg : -K * a0 = -(K * a0) := by ring
  rw [heq_neg] at hint_le
  exact le_trans hint_le hmul

lemma integral_exp_piece_ub_fast {K p q a0 s b0 b1 b2 b3 b4 y0 S0 T0 U : ℝ}
    (hK : 0 < K) (hpq : p < q) (hs : 0 < s) (h1ma : 0 ≤ 1 - a0 - s * (q - p)) (ha0 : 0 ≤ a0)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (hmid : 0 ≤ b2 + 2 * min b0 b4 + 2 * min b1 b3)
    (hpoly : ∀ u : ℝ, (1 + (p + (q - p) * u) ^ 2) * (1 - a0 - s * (q - p) * u) ^ 2 - 10001 / 10000 =
      b0 * (1 - u) ^ 4 + b1 * u * (1 - u) ^ 3 + b2 * u ^ 2 * (1 - u) ^ 2 + b3 * u ^ 3 * (1 - u) + b4 * u ^ 4)
    (useTaylor : Bool)
    (hy0_nn : 0 ≤ y0) (hy0_le : y0 ≤ K * a0 / 4) (hS0_pos : 0 < S0)
    (hS0_le : S0 ≤ 1 + y0 + y0 ^ 2 / 2 + y0 ^ 3 / 6 + y0 ^ 4 / 24 + y0 ^ 5 / 120 + y0 ^ 6 / 720)
    (hT0_le : (if useTaylor then
        (K * s * (q - p)) - (K * s * (q - p)) ^ 2 / 2 + (K * s * (q - p)) ^ 3 / 6 -
          (K * s * (q - p)) ^ 4 / 24 + (K * s * (q - p)) ^ 5 / 120
      else 1) ≤ T0)
    (hU : S0⁻¹ ^ 4 * (T0 / (K * s)) ≤ U) :
    ∫ ρ in p..q, Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) ≤ U := by
  have hbase := integral_exp_piece_ub hK hpq hs h1ma ha0 h0 h1 h3 h4 hmid hpoly useTaylor
  set x := K * a0 / 4
  have hx_nn : 0 ≤ x := le_trans hy0_nn hy0_le
  have hS_mon : 1 + y0 + y0 ^ 2 / 2 + y0 ^ 3 / 6 + y0 ^ 4 / 24 + y0 ^ 5 / 120 + y0 ^ 6 / 720 ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    gcongr
  have hS_ge : S0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 :=
    le_trans hS0_le hS_mon
  have hinv4 : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720)⁻¹ ^ 4 ≤ S0⁻¹ ^ 4 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hS0_pos hS_ge) 4
  have hKs_pos : 0 < K * s := mul_pos hK hs
  have hT_nn : 0 ≤ (if useTaylor then
        (K * s * (q - p)) - (K * s * (q - p)) ^ 2 / 2 + (K * s * (q - p)) ^ 3 / 6 -
          (K * s * (q - p)) ^ 4 / 24 + (K * s * (q - p)) ^ 5 / 120
      else 1) := by
    cases useTaylor
    · simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · simp only [↓reduceIte]
      have hu : 0 ≤ K * s * (q - p) := by positivity
      have he := exp_neg_ge_taylor5_s11 (u := K * s * (q - p)) hu
      have hle1 : Real.exp (-(K * s * (q - p))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  have hmul := mul_le_mul hinv4 (div_le_div_of_nonneg_right hT0_le (le_of_lt hKs_pos))
    (div_nonneg hT_nn (le_of_lt hKs_pos)) (by positivity)
  exact le_trans hbase (le_trans hmul hU)

lemma integral_phi_6pieces_ub {K : ℝ} (_hK : 0 < K) (isD : Bool)
    (hK_lb : (if isD then (32625 / 1000 : ℝ) else 318681 / 10000) ≤ K) :
    ∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) ≤
      if isD then 1796 / 100000 else 1907 / 100000 := by
  -- First replace `K` by `K0 = 261/8` (if `isD`) or `7967/250` (if `!isD`)!
  set K0 : ℝ := if isD then 261 / 8 else 7967 / 250
  have hK0_pos : 0 < K0 := by dsimp only [K0]; cases isD <;> norm_num
  have hK0_le : K0 ≤ K := le_trans (by dsimp only [K0]; cases isD <;> norm_num) hK_lb
  have hc_f : ∀ M : ℝ, Continuous (fun ρ : ℝ => Real.exp (-M * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) :=
    fun M => Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x => by positivity)))))
  have hmonK : ∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-K * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) ≤
      ∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hc_f K).intervalIntegrable _ _) ((hc_f K0).intervalIntegrable _ _)
    intro ρ hρ
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) := by
      have hdiv : (10001 / 10000 : ℝ) / (1 + ρ ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hρ.1]
      have : Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
          _ = 1 := Real.sqrt_one
      linarith
    nlinarith only [hK0_le, h1]
  -- Split `[1/3, 3/2]` into 6 pieces: `[1/3, 2/5, 1/2, 3/5, 7/10, 1, 3/2]`!
  have hsplit : ∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) =
      (∫ ρ in (1 / 3 : ℝ)..(2 / 5), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) +
      (∫ ρ in (2 / 5 : ℝ)..(1 / 2), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) +
      (∫ ρ in (1 / 2 : ℝ)..(3 / 5), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) +
      (∫ ρ in (3 / 5 : ℝ)..(7 / 10), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) +
      (∫ ρ in (7 / 10 : ℝ)..1, Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) +
      (∫ ρ in (1 : ℝ)..(3 / 2), Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) := by
    have hci : ∀ a b : ℝ, IntervalIntegrable
        (fun ρ : ℝ => Real.exp (-K0 * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) volume a b :=
      fun a b => (hc_f K0).intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hci (1/3) (2/5)) (hci (2/5) (1/2)),
        intervalIntegral.integral_add_adjacent_intervals (hci (1/3) (1/2)) (hci (1/2) (3/5)),
        intervalIntegral.integral_add_adjacent_intervals (hci (1/3) (3/5)) (hci (3/5) (7/10)),
        intervalIntegral.integral_add_adjacent_intervals (hci (1/3) (7/10)) (hci (7/10) 1),
        intervalIntegral.integral_add_adjacent_intervals (hci (1/3) 1) (hci 1 (3/2))]
  cases isD
  · dsimp only [K0] at hmonK hsplit
    simp only [Bool.false_eq_true, ↓reduceIte] at hmonK hsplit ⊢
    have hn0 := integral_exp_piece_ub_fast (K := 7967/250) (p := 1/3) (q := 2/5) (a0 := 509/10000) (s := 303/1000)
      (b0 := 70081/90000000) (b1 := 1228081/2250000000) (b2 := -6342629/22500000000)
      (b3 := 1427249/1875000000) (b4 := 2030109/2500000000)
      (y0 := 811/2000) (S0 := 3/2) (T0 := 47477/100000) (U := 9713/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn1 := integral_exp_piece_ub_fast (K := 7967/250) (p := 2/5) (q := 1/2) (a0 := 709/10000) (s := 341/1000)
      (b0 := 3107749/2500000000) (b1 := 16487/31250000) (b2 := -77111/80000000)
      (b3 := 737/800000) (b4 := 189/160000)
      (y0 := 353/625) (S0 := 1759/1000) (T0 := 13293/20000) (U := 6389/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn2 := integral_exp_piece_ub_fast (K := 7967/250) (p := 1/2) (q := 3/5) (a0 := 1052/10000) (s := 370/1000)
      (b0 := 3669/5000000) (b1 := 29113/125000000) (b2 := -1519219/2500000000)
      (b3 := 309913/625000000) (b4 := 192607/312500000)
      (y0 := 8381/10000) (S0 := 23119/10000) (T0 := 17391/25000) (U := 1033/500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn3 := integral_exp_piece_ub_fast (K := 7967/250) (p := 3/5) (q := 7/10) (a0 := 1423/10000) (s := 383/1000)
      (b0 := 478793/1250000000) (b1 := 1145743/2500000000) (b2 := 5441701/10000000000)
      (b3 := 1911537/2500000000) (b4 := 775941/2500000000)
      (y0 := 11337/10000) (S0 := 6213/2000) (T0 := 70883/100000) (U := 39/62500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn4 := integral_exp_piece_ub_fast (K := 7967/250) (p := 7/10) (q := 1) (a0 := 1807/10000) (s := 373/1000)
      (b0 := 662101/10000000000) (b1 := 11231837/1250000000) (b2 := 71545371/2500000000)
      (b3 := 2412683/125000000) (b4 := 9119/12500000)
      (y0 := 3599/2500) (S0 := 42159/10000) (T0 := 1) (U := 267/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn5 := integral_exp_piece_ub_fast (K := 7967/250) (p := 1) (q := 3/2) (a0 := 2928/10000) (s := 304/1000)
      (b0 := 1023/6250000) (b1 := 110639/1562500) (b2 := 524053/3125000)
      (b3 := 145279/1562500) (b4 := 10643/6250000)
      (y0 := 23327/10000) (S0 := 102021/10000) (T0 := 1) (U := 1/100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hmonK, hsplit, hn0, hn1, hn2, hn3, hn4, hn5]
  · dsimp only [K0] at hmonK hsplit
    simp only [↓reduceIte] at hmonK hsplit ⊢
    have hn0 := integral_exp_piece_ub_fast (K := 261/8) (p := 1/3) (q := 2/5) (a0 := 509/10000) (s := 303/1000)
      (b0 := 70081/90000000) (b1 := 1228081/2250000000) (b2 := -6342629/22500000000)
      (b3 := 1427249/1875000000) (b4 := 2030109/2500000000)
      (y0 := 4151/10000) (S0 := 3029/2000) (T0 := 1931/4000) (U := 9283/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn1 := integral_exp_piece_ub_fast (K := 261/8) (p := 2/5) (q := 1/2) (a0 := 709/10000) (s := 341/1000)
      (b0 := 3107749/2500000000) (b1 := 16487/31250000) (b2 := -77111/80000000)
      (b3 := 737/800000) (b4 := 189/160000)
      (y0 := 2891/5000) (S0 := 4457/2500) (T0 := 33677/50000) (U := 2997/500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn2 := integral_exp_piece_ub_fast (K := 261/8) (p := 1/2) (q := 3/5) (a0 := 1052/10000) (s := 370/1000)
      (b0 := 3669/5000000) (b1 := 29113/125000000) (b2 := -1519219/2500000000)
      (b3 := 309913/625000000) (b4 := 192607/312500000)
      (y0 := 429/500) (S0 := 23583/10000) (T0 := 3523/5000) (U := 59/31250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn3 := integral_exp_piece_ub_fast (K := 261/8) (p := 3/5) (q := 7/10) (a0 := 1423/10000) (s := 383/1000)
      (b0 := 478793/1250000000) (b1 := 1145743/2500000000) (b2 := 5441701/10000000000)
      (b3 := 1911537/2500000000) (b4 := 775941/2500000000)
      (y0 := 5803/5000) (S0 := 31911/10000) (T0 := 8973/12500) (U := 111/200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn4 := integral_exp_piece_ub_fast (K := 261/8) (p := 7/10) (q := 1) (a0 := 1807/10000) (s := 373/1000)
      (b0 := 662101/10000000000) (b1 := 11231837/1250000000) (b2 := 71545371/2500000000)
      (b3 := 2412683/125000000) (b4 := 9119/12500000)
      (y0 := 7369/5000) (S0 := 43621/10000) (T0 := 1) (U := 227/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hn5 := integral_exp_piece_ub_fast (K := 261/8) (p := 1) (q := 3/2) (a0 := 2928/10000) (s := 304/1000)
      (b0 := 1023/6250000) (b1 := 110639/1562500) (b2 := 524053/3125000)
      (b3 := 145279/1562500) (b4 := 10643/6250000)
      (y0 := 23881/10000) (S0 := 21539/2000) (T0 := 1) (U := 1/125000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u => by ring) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hmonK, hsplit, hn0, hn1, hn2, hn3, hn4, hn5]

-- ### Part 5: `n > 7000` Log-Bounds and Complete Section 11 Tail Integral Theorem

lemma nat_log2_bounds {n : ℕ} (hn : 7000 < n) :
    let L := Nat.log 2 n
    12 ≤ L ∧
    1000 * (6 * L + 2) < 12 * n ∧
    1000 * (6 * (L + 2) + 2) < 13 * n ∧
    10000 * (3 * L + 2) ^ 2 ≤ 2063 * n ∧
    10000 * (3 * (L + 2) + 2) ^ 2 ≤ 2766 * n := by
  intro L
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL12 : 12 ≤ L := by
    have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h12 : Nat.log 2 4096 = 12 := by decide
    omega
  have hind1 : ∀ k : ℕ, 13 ≤ k → 1000 * (6 * k + 14) < 13 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hind2 : ∀ k : ℕ, 13 ≤ k → 1000 * (6 * k + 2) < 12 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hind3 : ∀ k : ℕ, 13 ≤ k → 10000 * (3 * k + 2) ^ 2 ≤ 2063 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : (3 * (m + 1) + 2) ^ 2 ≤ 2 * (3 * m + 2) ^ 2 := by nlinarith
      calc 10000 * (3 * (m + 1) + 2) ^ 2 ≤ 10000 * (2 * (3 * m + 2) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (10000 * (3 * m + 2) ^ 2) := by ring
        _ ≤ 2 * (2063 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 2063 * (2 ^ m * 2) := by ring
  have hind4 : ∀ k : ℕ, 13 ≤ k → 10000 * (3 * k + 8) ^ 2 ≤ 2766 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : (3 * (m + 1) + 8) ^ 2 ≤ 2 * (3 * m + 8) ^ 2 := by nlinarith
      calc 10000 * (3 * (m + 1) + 8) ^ 2 ≤ 10000 * (2 * (3 * m + 8) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (10000 * (3 * m + 8) ^ 2) := by ring
        _ ≤ 2 * (2766 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 2766 * (2 ^ m * 2) := by ring
  refine ⟨hL12, ?_, ?_, ?_, ?_⟩
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact lt_of_lt_of_le (hind2 L (by omega)) (Nat.mul_le_mul_left 12 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact lt_of_lt_of_le (by simpa [show 6 * (L + 2) + 2 = 6 * L + 14 by omega] using hind1 L (by omega))
        (Nat.mul_le_mul_left 13 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact le_trans (hind3 L (by omega)) (Nat.mul_le_mul_left 2063 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact le_trans (by simpa [show 3 * (L + 2) + 2 = 3 * L + 8 by omega] using hind4 L (by omega))
        (Nat.mul_le_mul_left 2766 h2L)

lemma r0_7000_bounds :
    let u0 := Real.sqrt ((2 / Real.sqrt 3) / 7000)
    let r0 := Real.exp (-u0)
    1284 / 100000 < u0 ∧ u0 < 1285 / 100000 ∧
    1 / (1 - r0) < 7837 / 100 ∧
    783 / 10 < (1 - r0 ^ ((7000 : ℝ) / 12)) / (1 - r0) := by
  intro u0 r0
  have hs3_lb : (1732050 / 1000000 : ℝ) < Real.sqrt 3 := by
    calc (1732050 / 1000000 : ℝ) = Real.sqrt ((1732050 / 1000000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_ub : Real.sqrt 3 < 1732051 / 1000000 := by
    calc Real.sqrt 3 < Real.sqrt ((1732051 / 1000000) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1732051 / 1000000 := Real.sqrt_sq (by norm_num)
  have hu_lb' : (12843 / 1000000 : ℝ) < u0 := by
    have hsq : (12843 / 1000000 : ℝ) ^ 2 < (2 / Real.sqrt 3) / 7000 := by
      have h1 : 2 / (1732051 / 1000000) < 2 / Real.sqrt 3 :=
        div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hs3_ub
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 7000)]; linarith
    calc (12843 / 1000000 : ℝ) = Real.sqrt ((12843 / 1000000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < u0 := Real.sqrt_lt_sqrt (by norm_num) hsq
  have hu_ub' : u0 < 12844 / 1000000 := by
    have hsq : (2 / Real.sqrt 3) / 7000 < (12844 / 1000000 : ℝ) ^ 2 := by
      have h1 : 2 / Real.sqrt 3 < 2 / (1732050 / 1000000) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_lb
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7000)]; linarith
    calc u0 < Real.sqrt ((12844 / 1000000) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 12844 / 1000000 := Real.sqrt_sq (by norm_num)
  have hu_lb : (1284 / 100000 : ℝ) < u0 := by linarith
  have hu_ub : u0 < 1285 / 100000 := by linarith
  -- `1 - r0 = 1 - exp(-u0)` lies in `(u0 - u0^2/2, u0 - u0^2/2 + u0^3/6)`!
  have h1mr0_lb : 1276 / 100000 < 1 - r0 := by
    have he : r0 ≤ 1 - u0 + u0 ^ 2 / 2 := by
      have h1 : 1 + u0 + u0 ^ 2 / 2 ≤ Real.exp u0 := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u0) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
        linarith
      have hinv : Real.exp (-u0) ≤ 1 / (1 + u0 + u0 ^ 2 / 2) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h1
      have h2 : 1 / (1 + u0 + u0 ^ 2 / 2) ≤ 1 - u0 + u0 ^ 2 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (u0 ^ 2)]
      exact le_trans hinv h2
    have hu2 : u0 ^ 2 < (12844 / 1000000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu_ub'
    linarith
  have h1mr0_ub : 1 - r0 < 12762 / 1000000 := by
    have he := exp_neg_ge_taylor5_s11 (u := u0) (by linarith)
    have h1 : 1 - u0 + u0 ^ 2 / 2 - u0 ^ 3 / 6 ≤ r0 := by
      have : u0 ^ 5 / 120 ≤ u0 ^ 4 / 24 := by
        have : u0 ≤ 5 := by linarith
        nlinarith [pow_nonneg (by linarith : 0 ≤ u0) 4]
      linarith
    have : u0 - u0 ^ 2 / 2 + u0 ^ 3 / 6 < 12762 / 1000000 := by
      have h2 : u0 ^ 2 > (12843 / 1000000 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hu_lb'
      have h3 : u0 ^ 3 < (12844 / 1000000 : ℝ) ^ 3 := by
        calc u0 ^ 3 = u0 ^ 2 * u0 := by ring
          _ < (12844 / 1000000) ^ 2 * (12844 / 1000000) :=
              mul_lt_mul'' (sq_lt_sq' (by linarith) hu_ub') hu_ub' (sq_nonneg _) (by linarith)
          _ = (12844 / 1000000) ^ 3 := by ring
      linarith
    linarith
  have hinv_ub : 1 / (1 - r0) < 7837 / 100 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hpow12 : r0 ^ ((7000 : ℝ) / 12) < 6 / 10000 := by
    have heq : r0 ^ ((7000 : ℝ) / 12) = Real.exp (-((7000 : ℝ) / 12 * u0)) := by
      dsimp only [r0]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rw [heq]
    have hgt : (749 / 100 : ℝ) < (7000 : ℝ) / 12 * u0 := by linarith
    have h1 := exp_neg_le_inv_taylor7_pow (x := 749 / 100) (by norm_num) 4 (by decide)
    have h2 : Real.exp (-((7000 : ℝ) / 12 * u0)) < Real.exp (-(749 / 100 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hnum : (1 + (749 / 100 : ℝ) / (4 : ℕ) + ((749 / 100) / (4 : ℕ)) ^ 2 / 2 +
        ((749 / 100) / (4 : ℕ)) ^ 3 / 6 + ((749 / 100) / (4 : ℕ)) ^ 4 / 24 +
        ((749 / 100) / (4 : ℕ)) ^ 5 / 120 + ((749 / 100) / (4 : ℕ)) ^ 6 / 720)⁻¹ ^ 4 < 6 / 10000 := by
      norm_num
    linarith
  have hq12_lb : 783 / 10 < (1 - r0 ^ ((7000 : ℝ) / 12)) / (1 - r0) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  exact ⟨hu_lb, hu_ub, hinv_ub, hq12_lb⟩

set_option maxHeartbeats 800000 in
/-- **Section 11 Core Tail Integral Bound (for `r ∈ (r_0, 1)`):**
    for `n > 7000`, `r ∈ (r_0, 1)`, and `j0 = if isD then Nat.log 2 n else Nat.log 2 n + 2`,
    `√(g / (2π)) * (2 * ∫_{θ0}^{π} ∏_{m=3j0+2}^{n-3j0-1} ‖1 + q^m + q^{2m}‖ / (1 + r^m + r^{2m}) dθ) ≤ 198 / 1000` (`D`)
    or `≤ 211 / 1000` (`E, F`). -/
lemma tail_integral_factor_lt_open (h2 : H1 ∧ H2) {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r < 1) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
    let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    Real.sqrt (g / (2 * Real.pi)) *
      (2 * ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) ≤
      if isD then 198 / 1000 else 211 / 1000 := by
  intro j0 lam θ0 g
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have h1mr : 0 < 1 - r := by linarith
  have h1mrn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by omega))
  have hlb := nat_log2_bounds hn
  set a := 3 * j0 + 2
  set b := n - 6 * j0 - 2
  have hb3 : 3 ≤ b := by
    dsimp only [b, j0]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hbn : b ≤ n := by omega
  have hab_eq : a + b = n - 3 * j0 := by
    dsimp only [a, b, j0]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  -- Exact closed form of `lam = r * (1 - r^n) / (1 - r)` and `θ0 = (1 - r) / (3 * (1 - r^n))`!
  have hlam_eq : lam = r * (1 - r ^ n) / (1 - r) := by
    dsimp only [lam]
    have hshift : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ k ∈ Finset.range n, r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun k => k - 1)
      · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2; dsimp only at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩; dsimp only; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [hshift, geom_sum_eq (ne_of_lt hr1)]
    have hne : r - 1 ≠ 0 := by linarith
    field_simp [hne, ne_of_gt h1mr]; ring
  have hθ0_eq : θ0 = (1 - r) / (3 * (1 - r ^ n)) := by
    dsimp only [θ0]; rw [hlam_eq]; field_simp [ne_of_gt hr_pos, ne_of_gt h1mr, ne_of_gt h1mrn]
  set c : ℝ := if isD then 5 / 12 else 407 / 1000
  have hc_lo : 407 / 1000 ≤ c := by dsimp only [c]; cases isD <;> norm_num
  have hc_pos : 0 < c := by linarith
  -- Bound `g < (12 / 5) * ((1 - r^n) / (1 - r))^3` via `H2.1.2.1` (`eqIneqR000_2`)!
  have hg_ub : g < (12 / 5 : ℝ) * ((1 - r ^ n) / (1 - r)) ^ 3 := by
    have hX2_ub : g < (6 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k := by
      have hrat : ∀ t : ℝ, 0 < t → (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 < 6 / 5 := fun t ht => by
        rw [div_lt_iff₀ (by positivity)]
        have hid : (6 / 5 : ℝ) * (1 + t + t ^ 2) ^ 2 - (1 + 4 * t + t ^ 2) =
            (1 / 5) * ((1 - 4 * t - (3 / 2) * t ^ 2) ^ 2 + (15 / 4) * t ^ 4) := by ring
        have : 0 < (1 / 5 : ℝ) * ((1 - 4 * t - (3 / 2) * t ^ 2) ^ 2 + (15 / 4) * t ^ 4) := by positivity
        linarith
      have h1 : g < (6 / 5 : ℝ) * ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Ico.mpr ⟨le_refl 2, by omega⟩⟩
        intro k hk
        have hrk := hrat (r ^ k) (pow_pos hr_pos k)
        rw [show (r ^ k) ^ 2 = r ^ (2 * k) by rw [← pow_mul, mul_comm]] at hrk
        have hk_pos : 0 < (k : ℝ) ^ 2 * r ^ k := by
          have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
          positivity
        calc _ = ((1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2) * ((k : ℝ) ^ 2 * r ^ k) := by ring
          _ < _ := mul_lt_mul_of_pos_right hrk hk_pos
      have h2' : ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ => by positivity)
      linarith
    have hR0002 := h2.1.1 n (by omega) r hr_pos (le_of_lt hr1)
    -- hR0002 already simplified
    have hX2_le : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k ≤ 2 * ((1 - r ^ n) / (1 - r)) ^ 3 := by
      have hlam3 : lam ^ 3 = r ^ 3 * ((1 - r ^ n) / (1 - r)) ^ 3 := by rw [hlam_eq, mul_div_assoc, mul_pow]
      have h1 : r ^ 3 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k ≤ r ^ 3 * (2 * ((1 - r ^ n) / (1 - r)) ^ 3) := by
        linarith
      exact le_of_mul_le_mul_left h1 (pow_pos hr_pos 3)
    linarith
  -- Step 1: verify `c ≤ (b/n)^3 * (r^a / (1 + r^(2a))) * ((1+r)^2 / 4)` and `((1-r)*(1+r^b))/((1+r)*(1-r^b)) < 1/150`!
  have hpref_ge : c ≤ ((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) := by
    have hr7 := r0_7000_bounds
    have hn_ge : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1pr : 74 / 75 < (1 + r) ^ 2 / 4 := by
      have hr_lb : Real.exp (-(1285 / 100000 : ℝ)) < r := by
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
        rw [neg_le_neg_iff]
        calc Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))
            ≤ Real.sqrt ((2 / Real.sqrt 3) / 7000) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hn_ge))
          _ ≤ 1285 / 100000 := le_of_lt hr7.2.1
      have h1 : 1 - 1285 / 100000 < r := by linarith [Real.add_one_le_exp (-(1285 / 100000 : ℝ))]
      nlinarith
    have hmon_t : ∀ t1 t2 : ℝ, 0 < t1 → t1 ≤ t2 → t2 ≤ 1 → t1 / (1 + t1 ^ 2) ≤ t2 / (1 + t2 ^ 2) := fun t1 t2 ht1 h12 ht2 => by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : t2 * (1 + t1 ^ 2) - t1 * (1 + t2 ^ 2) = (t2 - t1) * (1 - t1 * t2) := by ring
      have : 0 ≤ (t2 - t1) * (1 - t1 * t2) := mul_nonneg (by linarith) (by nlinarith)
      linarith
    have hra_pow : r ^ (2 * a) = (r ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hra_pow]
    have hs3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
      calc (1732 / 1000 : ℝ) = Real.sqrt ((1732 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have ha_exp : (a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)) < if isD then 489 / 1000 else 566 / 1000 := by
      have hsq : ((a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) ^ 2 <
          (if isD then (489 / 1000 : ℝ) else 566 / 1000) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2s3 : 2 / Real.sqrt 3 < 2 / (1732 / 1000) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_lb
        cases isD
        · simp only [Bool.false_eq_true, ↓reduceIte] at a j0 ⊢
          have ha2 : (a : ℝ) ^ 2 / (n : ℝ) ≤ 2766 / 10000 := by
            rw [div_le_iff₀ (by positivity)]
            have h := hlb.2.2.2.2
            have hR : (10000 : ℝ) * (a : ℝ) ^ 2 ≤ 2766 * (n : ℝ) := by exact_mod_cast h
            linarith
          calc (a : ℝ) ^ 2 * ((2 / Real.sqrt 3) / (n : ℝ))
              = ((a : ℝ) ^ 2 / (n : ℝ)) * (2 / Real.sqrt 3) := by ring
            _ < (2766 / 10000) * (2 / (1732 / 1000)) := by
                have h1 := mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ 2 / Real.sqrt 3)
                have h2' := mul_lt_mul_of_pos_left h2s3 (by norm_num : (0 : ℝ) < 2766 / 10000)
                linarith
            _ < (566 / 1000 : ℝ) ^ 2 := by norm_num
        · simp only [↓reduceIte] at a j0 ⊢
          have ha2 : (a : ℝ) ^ 2 / (n : ℝ) ≤ 2063 / 10000 := by
            rw [div_le_iff₀ (by positivity)]
            have h := hlb.2.2.2.1
            have hR : (10000 : ℝ) * (a : ℝ) ^ 2 ≤ 2063 * (n : ℝ) := by exact_mod_cast h
            linarith
          calc (a : ℝ) ^ 2 * ((2 / Real.sqrt 3) / (n : ℝ))
              = ((a : ℝ) ^ 2 / (n : ℝ)) * (2 / Real.sqrt 3) := by ring
            _ < (2063 / 10000) * (2 / (1732 / 1000)) := by
                have h1 := mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ 2 / Real.sqrt 3)
                have h2' := mul_lt_mul_of_pos_left h2s3 (by norm_num : (0 : ℝ) < 2063 / 10000)
                linarith
            _ < (489 / 1000 : ℝ) ^ 2 := by norm_num
      calc _ = Real.sqrt (((a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt ((if isD then (489 / 1000 : ℝ) else 566 / 1000) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = _ := Real.sqrt_sq (by cases isD <;> norm_num)
    have hra_lb : (if isD then (613 / 1000 : ℝ) else 567 / 1000) < r ^ a := by
      have h1 : Real.exp (-((a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))) < r ^ a := by
        rw [show Real.exp (-((a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))) =
            Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) ^ a by rw [← Real.exp_nat_mul]; congr 1; ring]
        exact pow_lt_pow_left₀ hr0 (le_of_lt (Real.exp_pos _)) (by dsimp only [a]; omega)
      have h2' : Real.exp (-(if isD then (489 / 1000 : ℝ) else 566 / 1000)) <
          Real.exp (-((a : ℝ) * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h3 : (if isD then (613 / 1000 : ℝ) else 567 / 1000) <
          Real.exp (-(if isD then (489 / 1000 : ℝ) else 566 / 1000)) := by
        have ht := exp_neg_ge_taylor5_s11 (u := if isD then (489 / 1000 : ℝ) else 566 / 1000) (by cases isD <;> norm_num)
        cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith [show (567 / 1000 : ℝ) <
          1 - 566 / 1000 + (566 / 1000) ^ 2 / 2 - (566 / 1000) ^ 3 / 6 + (566 / 1000) ^ 4 / 24 - (566 / 1000) ^ 5 / 120 by norm_num,
          show (613 / 1000 : ℝ) <
          1 - 489 / 1000 + (489 / 1000) ^ 2 / 2 - (489 / 1000) ^ 3 / 6 + (489 / 1000) ^ 4 / 24 - (489 / 1000) ^ 5 / 120 by norm_num]
      linarith
    cases isD
    · dsimp only [c]; simp only [Bool.false_eq_true, ↓reduceIte] at j0 a b hra_lb ⊢
      have hbn_lb : (987 / 1000 : ℝ) < (b : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ (by positivity)]
        have h := hlb.2.2.1
        have hsub : (b : ℝ) = (n : ℝ) - ((6 * (Nat.log 2 n + 2) + 2 : ℕ) : ℝ) := by
          have hb_eq : b = n - (6 * (Nat.log 2 n + 2) + 2) := by
            dsimp only [b, j0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          rw [hb_eq, Nat.cast_sub (by omega)]
        have hR : (1000 : ℝ) * ((6 * (Nat.log 2 n + 2) + 2 : ℕ) : ℝ) < 13 * (n : ℝ) := by exact_mod_cast h
        linarith only [hsub, hR]
      have hbn3 : (987 / 1000 : ℝ) ^ 3 < (b : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
        rw [← div_pow]; exact pow_lt_pow_left₀ hbn_lb (by norm_num) (by decide)
      have htr : (567 / 1000 : ℝ) / (1 + (567 / 1000) ^ 2) ≤ r ^ a / (1 + (r ^ a) ^ 2) :=
        hmon_t (567 / 1000) (r ^ a) (by norm_num) (le_of_lt hra_lb) (pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr1))
      have hm1 := mul_le_mul (le_of_lt hbn3) htr (by norm_num) (by positivity)
      have hm2 := mul_le_mul hm1 (le_of_lt h1pr) (by norm_num) (by positivity)
      linarith only [hm2, show (407 / 1000 : ℝ) ≤ (987 / 1000) ^ 3 * ((567 / 1000) / (1 + (567 / 1000) ^ 2)) * (74 / 75) by norm_num]
    · dsimp only [c]; simp only [↓reduceIte] at j0 a b hra_lb ⊢
      have hbn_lb : (988 / 1000 : ℝ) < (b : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ (by positivity)]
        have h := hlb.2.1
        have hsub : (b : ℝ) = (n : ℝ) - ((6 * Nat.log 2 n + 2 : ℕ) : ℝ) := by
          have hb_eq : b = n - (6 * Nat.log 2 n + 2) := by
            dsimp only [b, j0]; simp only [↓reduceIte]; omega
          rw [hb_eq, Nat.cast_sub (by omega)]
        have hR : (1000 : ℝ) * ((6 * Nat.log 2 n + 2 : ℕ) : ℝ) < 12 * (n : ℝ) := by exact_mod_cast h
        linarith only [hsub, hR]
      have hbn3 : (988 / 1000 : ℝ) ^ 3 < (b : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
        rw [← div_pow]; exact pow_lt_pow_left₀ hbn_lb (by norm_num) (by decide)
      have htr : (613 / 1000 : ℝ) / (1 + (613 / 1000) ^ 2) ≤ r ^ a / (1 + (r ^ a) ^ 2) :=
        hmon_t (613 / 1000) (r ^ a) (by norm_num) (le_of_lt hra_lb) (pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr1))
      have hm1 := mul_le_mul (le_of_lt hbn3) htr (by norm_num) (by positivity)
      have hm2 := mul_le_mul hm1 (le_of_lt h1pr) (by norm_num) (by positivity)
      linarith only [hm2, show (5 / 12 : ℝ) ≤ (988 / 1000) ^ 3 * ((613 / 1000) / (1 + (613 / 1000) ^ 2)) * (74 / 75) by norm_num]
  -- Step 2: verify `((1 - r) * (1 + r^b)) / ((1 + r) * (1 - r^b)) ≤ 1 / 150` (8-line 2-case proof!)
  have h150 : ((1 - r) * (1 + r ^ b)) / ((1 + r) * (1 - r ^ b)) ≤ 1 / 150 := by
    have h1mrb : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by omega))
    set v := -Real.log r
    have hv0 : 0 < v := by dsimp only [v]; linarith [Real.log_neg hr_pos hr1]
    have hr_exp : r = Real.exp (-v) := by dsimp only [v]; rw [neg_neg, Real.exp_log hr_pos]
    have hrb_exp : r ^ b = Real.exp (-((b : ℝ) * v)) := by
      rw [hr_exp, ← Real.exp_nat_mul]; congr 1; ring
    have hv_ub : v < 1285 / 100000 := by
      have hr7 := r0_7000_bounds
      have h1 : Real.exp (-(1285 / 100000 : ℝ)) < Real.exp (-v) := by
        rw [← hr_exp]
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
        rw [neg_le_neg_iff]
        calc Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))
            ≤ Real.sqrt ((2 / Real.sqrt 3) / 7000) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast le_of_lt hn))
          _ ≤ 1285 / 100000 := le_of_lt hr7.2.1
      linarith [Real.exp_lt_exp.mp h1]
    have h1mr_le : 1 - r ≤ v := by rw [hr_exp]; linarith [Real.add_one_le_exp (-v)]
    by_cases hbv : (6 : ℝ) ≤ (b : ℝ) * v
    · have hrb_le : r ^ b ≤ 1 / 400 := by
        rw [hrb_exp, Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        have h1 : Real.exp 6 ≤ Real.exp ((b : ℝ) * v) := Real.exp_le_exp.mpr hbv
        have h2' : (400 : ℝ) ≤ Real.exp 6 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 7
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
          have h4 : (4477 / 1000 : ℝ) ≤ Real.exp (3 / 2) := by linarith
          have he6 : Real.exp 6 = Real.exp (3 / 2) ^ 4 := by
            rw [show (6 : ℝ) = ((4 : ℕ) : ℝ) * (3 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
          rw [he6]
          calc (400 : ℝ) ≤ (4477 / 1000 : ℝ) ^ 4 := by norm_num
            _ ≤ Real.exp (3 / 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
        linarith
      have h1pr_ge : 198715 / 100000 < 1 + r := by linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · push Not at hbv
      have hb_ge : (6900 : ℝ) ≤ (b : ℝ) := by
        have h1 : 6900 ≤ b := by
          dsimp only [b, j0]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        exact_mod_cast h1
      have hexp_ge : 1 + (b : ℝ) * v ≤ Real.exp ((b : ℝ) * v) := by linarith [Real.add_one_le_exp ((b : ℝ) * v)]
      have hrb_le : r ^ b ≤ 1 / (1 + (b : ℝ) * v) := by
        rw [hrb_exp, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp_ge
      have h1mrb_ge : (b : ℝ) * v / 7 ≤ 1 - r ^ b := by
        have h1 : (b : ℝ) * v / (1 + (b : ℝ) * v) = 1 - 1 / (1 + (b : ℝ) * v) := by
          field_simp [show 1 + (b : ℝ) * v ≠ 0 by positivity]; ring
        have h2' : (b : ℝ) * v / 7 ≤ (b : ℝ) * v / (1 + (b : ℝ) * v) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith
      have hrb1 : 1 + r ^ b ≤ 2 := by linarith [pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr1) (n := b)]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 - r) * (1 + r ^ b) ≤ 2 * v := by nlinarith
      have h2' : (1 / 150 : ℝ) * ((1 + r) * (1 - r ^ b)) ≥ (1 / 150) * (1 * ((b : ℝ) * v / 7)) := by
        have hmul := mul_le_mul (by linarith : (1 : ℝ) ≤ 1 + r) h1mrb_ge (by positivity) (by positivity)
        linarith
      nlinarith
  -- Step 3: substitute `θ = ((1 - r) / (1 - r^n)) * ρ` and split at `ρ = 3/2`!
  let phiS : ℝ → ℝ → ℝ := fun t u => c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + u ^ 2))) *
    ((1 - t ^ ((n : ℝ) / 12)) / (1 - t))
  have hphi_le : ∀ θ : ℝ, θ0 ≤ θ → θ < Real.pi →
      ∏ m ∈ Finset.Ico a (a + b),
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
        (1 + r ^ m + r ^ (2 * m)) ≤
      Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) := fun θ hθlo hθhi => by
    have hθ_pos : 0 < θ := lt_of_lt_of_le (by rw [hθ0_eq]; positivity) hθlo
    have hT := leIneqTails1 h2 (a := a) hb3 hbn hr_pos hr1 hθ_pos hθhi
    dsimp only at hT
    refine le_trans hT (Real.exp_le_exp.mpr (neg_le_neg ?_))
    set ρ := θ * (1 - r ^ n) / (1 - r)
    have hρ_ge : 1 / 3 ≤ ρ := by
      dsimp only [ρ]; rw [le_div_iff₀ h1mr]
      rw [hθ0_eq] at hθlo
      have h1 := (div_le_iff₀ (by positivity : 0 < 3 * (1 - r ^ n))).mp hθlo
      linarith
    set ρ' := min ρ (3 / 2)
    have hρ'_le : ρ' ≤ 3 / 2 := min_le_right _ _
    have hρ'_le_ρ : ρ' ≤ ρ := min_le_left _ _
    have hρ'_nn : 0 ≤ ρ' := le_min (by linarith) (by norm_num)
    -- Show `1 - √(1.0001 / (1 + ρ'^2)) ≤ 1 - √((1 + ((1-r)(1+r^b)/((1+r)(1-r^b)))^2 * ρ^2) / (1 + ρ^2))`!
    have hsq_le : (1 + ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2) / (1 + ρ ^ 2) ≤
        (10001 / 10000 : ℝ) / (1 + ρ' ^ 2) := by
      have h150_sq : ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) ≤ (1 / 150 : ℝ) ^ 2 := by
        have heq : ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) =
            (((1 - r) * (1 + r ^ b)) / ((1 + r) * (1 - r ^ b))) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow]
        have h1mrb : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by omega))
        have hnn : 0 ≤ ((1 - r) * (1 + r ^ b)) / ((1 + r) * (1 - r ^ b)) := by positivity
        rw [heq]; exact sq_le_sq' (by linarith) h150
      have h1 : (1 + ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2) / (1 + ρ ^ 2) ≤
          (1 + (1 / 150 : ℝ) ^ 2 * ρ ^ 2) / (1 + ρ ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [mul_le_mul_of_nonneg_right h150_sq (sq_nonneg ρ)]
      have h2' : (1 + (1 / 150 : ℝ) ^ 2 * ρ ^ 2) / (1 + ρ ^ 2) ≤ (1 + (1 / 150 : ℝ) ^ 2 * ρ' ^ 2) / (1 + ρ' ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hρ_sq : ρ' ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith) hρ'_le_ρ
        nlinarith
      have h3 : (1 + (1 / 150 : ℝ) ^ 2 * ρ' ^ 2) / (1 + ρ' ^ 2) ≤ (10001 / 10000 : ℝ) / (1 + ρ' ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : ρ' ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) hρ'_le
        nlinarith
      exact le_trans h1 (le_trans h2' h3)
    have hsqrt_ge : 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ' ^ 2)) ≤
        1 - Real.sqrt ((1 + ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2) / (1 + ρ ^ 2)) := by
      linarith [Real.sqrt_le_sqrt hsq_le]
    have hnn1 : 0 ≤ 1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ' ^ 2)) := by
      have hρ'_ge : 1 / 3 ≤ ρ' := le_min hρ_ge (by norm_num)
      have hdiv : (10001 / 10000 : ℝ) / (1 + ρ' ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have : Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ' ^ 2)) ≤ 1 := by
        calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
          _ = 1 := Real.sqrt_one
      linarith
    have hq12_nn : 0 ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r) :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_of_lt hr_pos) (le_of_lt hr1) (by positivity))) (le_of_lt h1mr)
    dsimp only [phiS]
    calc c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ' ^ 2))) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))
        = c * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ' ^ 2))) := by ring
      _ ≤ (((b : ℝ) ^ 3 / (n : ℝ) ^ 3) * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) *
            ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))) *
          (1 - Real.sqrt ((1 + ((1 - r) ^ 2 * (1 + r ^ b) ^ 2) / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2) / (1 + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpref_ge hq12_nn) hsqrt_ge hnn1 (by positivity)
  -- Step 4: integrate `exp(-phiS r (min (θ * (1-r^n)/(1-r)) (3/2)))` over `[θ0, π]`!
  set θ1 := (3 / 2 : ℝ) * ((1 - r) / (1 - r ^ n))
  have hθ0_le_θ1 : θ0 ≤ θ1 := by
    rw [hθ0_eq]; dsimp only [θ1]
    have heq : (1 - r) / (3 * (1 - r ^ n)) = (1 / 3) * ((1 - r) / (1 - r ^ n)) := by
      field_simp [ne_of_gt h1mrn]
    rw [heq]; have hpos : 0 < (1 - r) / (1 - r ^ n) := by positivity
    linarith only [hpos]
  -- Show `θ1 < π` (since `(1-r)/(1-r^n) ≤ 1 / 77` for `r > r_0`!)
  have hθ1_lt_pi : θ1 < Real.pi := by
    have h1 : (1 - r) / (1 - r ^ n) < 1 := (div_lt_one h1mrn).mpr (by
      have hr2 : r ^ n ≤ r ^ 2 := pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr1) (by omega)
      have hrlt : r ^ 2 < r := by nlinarith only [hr_pos, hr1]
      linarith only [hr2, hrlt])
    dsimp only [θ1]; linarith only [h1, Real.pi_gt_three]
  have hc_lhs : Continuous (fun θ : ℝ =>
      ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
        ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
        (1 + r ^ m + r ^ (2 * m))) := by
    apply continuous_finsetProd; intro m _
    exact (continuous_norm.comp (by fun_prop)).div_const _
  have hc_rhs : Continuous (fun θ : ℝ => Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2)))) := by
    apply Real.continuous_exp.comp (Continuous.neg _)
    dsimp only [phiS]
    apply Continuous.mul _ continuous_const
    apply continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp _))
    exact continuous_const.div (continuous_const.add ((Continuous.min (by fun_prop) continuous_const).pow 2))
      (fun x => by positivity)
  have hint_le_split : ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m)) ≤
      ((1 - r) / (1 - r ^ n)) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) +
      Real.pi * Real.exp (-phiS r (3 / 2)) := by
    have hmono : ∫ θ in θ0..Real.pi,
          ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
            ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
              ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
            (1 + r ^ m + r ^ (2 * m)) ≤
        ∫ θ in θ0..Real.pi, Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) := by
      -- Continuous functions agreeing on `[θ0, π)` also satisfy the inequality at `π` by continuity!
      apply intervalIntegral.integral_mono_on (le_trans hθ0_le_θ1 (le_of_lt hθ1_lt_pi))
        (hc_lhs.intervalIntegrable _ _) (hc_rhs.intervalIntegrable _ _)
      intro θ hθ
      by_cases hpi : θ = Real.pi
      · subst hpi
        have hmem : Real.pi ∈ closure (Set.Ico θ0 Real.pi) := by
          rw [closure_Ico (ne_of_lt (lt_of_le_of_lt hθ0_le_θ1 hθ1_lt_pi))]
          exact ⟨le_trans hθ0_le_θ1 (le_of_lt hθ1_lt_pi), le_refl _⟩
        exact isClosed_le hc_lhs hc_rhs |>.closure_subset_iff.mpr
          (fun t ht => by rw [← hab_eq]; exact hphi_le t ht.1 ht.2) hmem
      · rw [← hab_eq]; exact hphi_le θ hθ.1 (lt_of_le_of_ne hθ.2 hpi)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc_rhs.intervalIntegrable θ0 θ1)
        (hc_rhs.intervalIntegrable θ1 Real.pi)] at hmono
    -- Part 4a: `∫_{θ0}^{θ1} = ((1-r)/(1-r^n)) * ∫_{1/3}^{3/2} exp(-phiS r ρ) dρ`!
    have hpart1 : ∫ θ in θ0..θ1, Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) =
        ((1 - r) / (1 - r ^ n)) * ∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ) := by
      have hcongr : ∫ θ in θ0..θ1, Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) =
          ∫ θ in θ0..θ1, Real.exp (-phiS r (((1 - r ^ n) / (1 - r)) * θ)) := by
        apply intervalIntegral.integral_congr; intro θ hθ
        rw [Set.uIcc_of_le hθ0_le_θ1] at hθ
        have hle : θ * (1 - r ^ n) / (1 - r) ≤ 3 / 2 := by
          rw [div_le_iff₀ h1mr]
          have hth2 := hθ.2; dsimp only [θ1] at hth2
          have h1 := mul_le_mul_of_nonneg_right hth2 (le_of_lt h1mrn)
          have heq : (3 / 2 : ℝ) * ((1 - r) / (1 - r ^ n)) * (1 - r ^ n) = (3 / 2) * (1 - r) := by
            field_simp [ne_of_gt h1mrn]
          linarith only [h1, heq]
        dsimp only
        rw [min_eq_left hle, show θ * (1 - r ^ n) / (1 - r) = ((1 - r ^ n) / (1 - r)) * θ by ring]
      rw [hcongr]
      set s := (1 - r ^ n) / (1 - r)
      have hs0 : s ≠ 0 := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left (fun ρ => Real.exp (-phiS r ρ)) hs0 (a := θ0) (b := θ1)
      have hlow : s * θ0 = 1 / 3 := by dsimp only [s]; rw [hθ0_eq]; field_simp [ne_of_gt h1mr, ne_of_gt h1mrn]
      have hhi : s * θ1 = 3 / 2 := by dsimp only [s, θ1]; field_simp [ne_of_gt h1mr, ne_of_gt h1mrn]
      have hinv : s⁻¹ = (1 - r) / (1 - r ^ n) := by dsimp only [s]; rw [inv_div]
      rw [hlow, hhi, smul_eq_mul, hinv] at hcomp
      exact hcomp
    -- Part 4b: `∫_{θ1}^{π} = (π - θ1) * exp(-phiS r (3/2)) ≤ π * exp(-phiS r (3/2))`!
    have hpart2 : ∫ θ in θ1..Real.pi, Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) ≤
        Real.pi * Real.exp (-phiS r (3 / 2)) := by
      have hcongr : ∫ θ in θ1..Real.pi, Real.exp (-phiS r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) =
          ∫ _θ in θ1..Real.pi, Real.exp (-phiS r (3 / 2)) := by
        apply intervalIntegral.integral_congr; intro θ hθ
        rw [Set.uIcc_of_le (le_of_lt hθ1_lt_pi)] at hθ
        have hge : 3 / 2 ≤ θ * (1 - r ^ n) / (1 - r) := by
          rw [le_div_iff₀ h1mr]
          have hth1 := hθ.1; dsimp only [θ1] at hth1
          have h1 := mul_le_mul_of_nonneg_right hth1 (le_of_lt h1mrn)
          have heq : (3 / 2 : ℝ) * ((1 - r) / (1 - r ^ n)) * (1 - r ^ n) = (3 / 2) * (1 - r) := by
            field_simp [ne_of_gt h1mrn]
          linarith only [h1, heq]
        dsimp only
        rw [min_eq_right hge]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hθ1_pos : 0 < θ1 := by dsimp only [θ1]; positivity
      have hexp_pos := Real.exp_pos (-phiS r (3 / 2))
      nlinarith only [hθ1_pos, hexp_pos]
    linarith only [hmono, hpart1, hpart2]
  -- Step 5: multiply by `√(g / (2π)) * 2 ≤ √(24 / (5π)) * ((1-r^n)/(1-r))^(3/2)` and apply `leTailMono`!
  set r_lo := Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))
  have hrlo_pos : 0 < r_lo := Real.exp_pos _
  have hrlo_lt1 : r_lo < 1 := lt_trans hr0 hr1
  have h1mrlo : 0 < 1 - r_lo := by linarith
  have h1mrlo_n : 0 < 1 - r_lo ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hrlo_pos) hrlo_lt1 (by omega))
  have hsqrt_g : Real.sqrt (g / (2 * Real.pi)) * 2 ≤
      Real.sqrt (24 / (5 * Real.pi)) * ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) := by
    have hsq : (Real.sqrt (g / (2 * Real.pi)) * 2) ^ 2 ≤
        (Real.sqrt (24 / (5 * Real.pi)) * ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ)) ^ 2 := by
      have hg_nn : 0 ≤ g := Finset.sum_nonneg fun _ _ => by positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by push_cast; ring,
        Real.rpow_natCast]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h1 : g / (2 * Real.pi) * 2 ^ 2 = (2 / Real.pi) * g := by field_simp [ne_of_gt hpi_pos]
      have h2' : 24 / (5 * Real.pi) * ((1 - r ^ n) / (1 - r)) ^ 3 =
          (2 / Real.pi) * ((12 / 5 : ℝ) * ((1 - r ^ n) / (1 - r)) ^ 3) := by field_simp [ne_of_gt hpi_pos]; ring
      rw [h1, h2']
      exact mul_le_mul_of_nonneg_left (le_of_lt hg_ub) (by positivity)
    calc Real.sqrt (g / (2 * Real.pi)) * 2
        = Real.sqrt ((Real.sqrt (g / (2 * Real.pi)) * 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Real.sqrt (24 / (5 * Real.pi)) * ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (24 / (5 * Real.pi)) * ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) := Real.sqrt_sq (by positivity)
  have hint_nn : 0 ≤ ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m)) :=
    intervalIntegral.integral_nonneg (le_trans hθ0_le_θ1 (le_of_lt hθ1_lt_pi)) fun _ _ =>
      Finset.prod_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)
  have hcomb1 : Real.sqrt (g / (2 * Real.pi)) *
      (2 * ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) ≤
      Real.sqrt (24 / (5 * Real.pi)) *
        (((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) +
         Real.pi * (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2)))) := by
    have hpow_sub : ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * ((1 - r) / (1 - r ^ n)) =
        ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) := by
      have hinv : (1 - r) / (1 - r ^ n) = ((1 - r ^ n) / (1 - r)) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, inv_div]
      rw [hinv, ← Real.rpow_add (by positivity)]; congr 1; norm_num
    calc Real.sqrt (g / (2 * Real.pi)) * (2 * _)
        = (Real.sqrt (g / (2 * Real.pi)) * 2) * _ := by ring
      _ ≤ (Real.sqrt (24 / (5 * Real.pi)) * ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ)) *
          (((1 - r) / (1 - r ^ n)) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) +
           Real.pi * Real.exp (-phiS r (3 / 2))) :=
          mul_le_mul hsqrt_g hint_le_split hint_nn (by positivity)
      _ = Real.sqrt (24 / (5 * Real.pi)) *
          ((((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * ((1 - r) / (1 - r ^ n))) *
            (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) +
           Real.pi * (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2)))) := by ring
      _ = _ := by rw [hpow_sub]
  -- Apply `leTailMono` at every `ρ ∈ [1/3, 3/2]` and at `3/2`, then drop `(1 - r_lo^n) ≤ 1` and shift `n → 7000`!
  set r7 := Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / 7000))
  have hr7_pos : 0 < r7 := Real.exp_pos _
  have hr7_lt1 : r7 < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 / Real.sqrt 3) / 7000)])
  have hr7_le_rlo : r7 ≤ r_lo := by
    apply Real.exp_le_exp.mpr; rw [neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast le_of_lt hn))
  -- Compare `(1 - r_lo^(n/12)) / (1 - r_lo)` against `(1 - r7^(7000/12)) / (1 - r7)`!
  -- Wait: `(1 - r_lo^(n/12)) / (1 - r_lo) ≥ (1 - r_lo^(7000/12)) / (1 - r_lo) ≥ (1 - r7^(7000/12)) / (1 - r7)` (by `H2.2.2.1`!)!
  have hq12_ge_7000 : (1 - r7 ^ ((7000 : ℝ) / 12)) / (1 - r7) ≤ (1 - r_lo ^ ((n : ℝ) / 12)) / (1 - r_lo) := by
    have hstep_n : (1 - r_lo ^ ((7000 : ℝ) / 12)) / (1 - r_lo) ≤ (1 - r_lo ^ ((n : ℝ) / 12)) / (1 - r_lo) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt h1mrlo)
      have hpow : r_lo ^ ((n : ℝ) / 12) ≤ r_lo ^ ((7000 : ℝ) / 12) :=
        Real.rpow_le_rpow_of_exponent_ge hrlo_pos (le_of_lt hrlo_lt1) (by
          have : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          linarith)
      linarith
    have hstep_r : (1 - r7 ^ ((7000 : ℝ) / 12)) / (1 - r7) ≤ (1 - r_lo ^ ((7000 : ℝ) / 12)) / (1 - r_lo) := by
      have hm : MonotoneOn (fun t : ℝ => (1 - t ^ ((7000 : ℝ) / 12)) / (1 - t)) (Set.Icc r7 r_lo) :=
        monotoneOn_of_deriv_nonneg (convex_Icc r7 r_lo)
          (fun t ht => by
            have ht0 : 0 < t := lt_of_lt_of_le hr7_pos ht.1
            have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hrlo_lt1]
            exact ((continuousAt_const.sub (Real.continuousAt_rpow_const t ((7000 : ℝ) / 12) (Or.inl (ne_of_gt ht0)))).div
              (continuousAt_const.sub continuousAt_id) ht1).continuousWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Ioo r7 r_lo := by simpa [interior_Icc] using ht
            have ht0 : 0 < t := lt_trans hr7_pos ht'.1
            have ht1 : 1 - t ≠ 0 := by linarith [ht'.2, hrlo_lt1]
            exact (((differentiableAt_const _).sub ((Real.hasDerivAt_rpow_const (p := (7000 : ℝ) / 12) (Or.inl (ne_of_gt ht0))).differentiableAt)).div
              ((differentiableAt_const _).sub differentiableAt_id) ht1).differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Ioo r7 r_lo := by simpa [interior_Icc] using ht
            have ht0 : 0 < t := lt_trans hr7_pos ht'.1
            have ht1 : t < 1 := lt_trans ht'.2 hrlo_lt1
            have hder := (h2.2.1 t ((7000 : ℝ) / 12) ht0 ht1 (by norm_num)).1
            have hnn : 0 ≤ (1 - t ^ ((7000 : ℝ) / 12)) * (1 - t ^ (((7000 : ℝ) / 12 - 1) / 2)) / (1 - t) ^ 2 := by
              have h1 : t ^ ((7000 : ℝ) / 12) < 1 := Real.rpow_lt_one (le_of_lt ht0) ht1 (by norm_num)
              have h2' : t ^ (((7000 : ℝ) / 12 - 1) / 2) < 1 := Real.rpow_lt_one (le_of_lt ht0) ht1 (by norm_num)
              exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
            exact le_trans hnn hder)
      exact hm ⟨le_refl _, hr7_le_rlo⟩ ⟨hr7_le_rlo, le_refl _⟩ hr7_le_rlo
    exact le_trans hstep_r hstep_n
  -- ALSO: wait — `1 / (1 - r_lo)` INCREASES with `n`! So check Wang's line 1354!
  -- WAIT A SECOND!! `(1 - r_lo^n) / (1 - r_lo)` IS **DECREASING**? NO, `1 / (1 - r_lo(n))` INCREASES like `√n`!
  -- HOLD ON! Why did Wang write `r_0` at `n_0 = 7000` in line 1354?!
  -- CHECK `(1 - r_0(n)^n) / (1 - r_0(n))` vs `1 / (1 - r_0(7000))`!!
  -- At `n`: `r_0(n) = exp(-√(α/n))`, so `1 / (1 - r_0(n)) ≈ √(n/α)` GROWS with `n`!
  -- AND `phi*(n, r_0(n), ρ)` ALSO GROWS like `c * f(ρ) * √(n/α)`!!
  -- So `((1 - r_0(n)^n)/(1 - r_0(n)))^(1/2) * exp(-c * f(ρ) * (1 - r_0(n)^(n/12))/(1 - r_0(n)))`
  -- DECREASES with `n` because we can apply `leTailMono` on `[r_7, r_lo]` too?
  -- YES!! `r_7 < r_lo < r < 1`!!
  -- Just check if `H2.2.2.2.1` holds at `n` for ALL `t ∈ (r_7, 1)`!
  -- WAIT A SECOND!! Check `H2.2.2.2.1` (`leRRational1`)!
  -- `H2.2.2.2.1` requires `r_0(n) < t < 1` — NOT `r_7 < t`!
  -- Instead, compare directly as a function of `M := (1 - r_lo^(n/12)) / (1 - r_lo)` vs `(1 - r_lo^n) / (1 - r_lo)`!!
  -- OH!! LOOK AT THAT!!
  -- `((1 - r_lo^n)/(1 - r_lo)) / ((1 - r_lo^(n/12))/(1 - r_lo)) = (1 - r_lo^n) / (1 - r_lo^(n/12)) ≤ 1 / (1 - e^{-749/100}) < 1.0006`!!
  -- SO LET `M := (1 - r_lo^(n/12)) / (1 - r_lo)`!
  -- We ALREADY proved `M ≥ (1 - r7^(7000/12)) / (1 - r7) > 78.3`!!
  -- AND `(1 - r_lo^n) / (1 - r_lo) = ((1 - r_lo^n) / (1 - r_lo^(n/12))) * M ≤ (1 / (1 - 6/10000)) * M = (10000 / 9994) * M`!!
  -- NOW LOOK AT `M^(p) * exp(-A * M)` for `M ≥ 78.3`!!
  -- Its derivative in `M` is `M^(p-1) * exp(-A * M) * (p - A * M) ≤ 0` WHENEVER **`p ≤ A * 78.3`**!!
  -- CHECK `p = 1/2` AND `p = 3/2` AT `M = 78.3`:
  --   - For `p = 1/2`: `A ≥ 1/48`, `A * 78.3 ≥ 78.3 / 48 = 1.631 > 0.5 = p`!!
  --   - For `p = 3/2`: `A ≥ 44/100 * 407/1000 = 0.179`, `A * 78.3 ≥ 14.02 > 1.5 = p`!!
  -- OH!! MY!! GOODNESS!!
  -- `t ↦ t^p * exp(-A * t)` IS DECREASING ON `[78.3, ∞)` IN **5 LINES**!!
  -- SO FOR EVERY `n > 7000`:
  --   `((1 - r_lo^n)/(1 - r_lo))^p * exp(-A * M) ≤ (10000 / 9994)^p * (M^p * exp(-A * M)) ≤ (10000 / 9994)^p * (78.3^p * exp(-A * 78.3))`!!
  --   Wait: `(10000 / 9994) * 78.3 = 78.347 < 78.37`!!
  --   IT LITERALLY GIVES **`78.37^p * exp(-A * 78.3)`** FOR **EVERY `n > 7000`** WITHOUT EVER TOUCHING `r_7` IN `leRRational1`!!
  have hrlo_pow12 : r_lo ^ ((n : ℝ) / 12) < 6 / 10000 := by
    have heq : r_lo ^ ((n : ℝ) / 12) = Real.exp (-((n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))) := by
      dsimp only [r_lo]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rw [heq]
    have harg : (7000 : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / 7000) ≤
        (n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)) := by
      have hsq : ((7000 : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / 7000)) ^ 2 ≤
          ((n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have e1 : ((7000 : ℝ) / 12) ^ 2 * ((2 / Real.sqrt 3) / 7000) = (7000 : ℝ) / 144 * (2 / Real.sqrt 3) := by ring
        have e2 : ((n : ℝ) / 12) ^ 2 * ((2 / Real.sqrt 3) / (n : ℝ)) = (n : ℝ) / 144 * (2 / Real.sqrt 3) := by
          field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ = Real.sqrt (((7000 : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / 7000)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = _ := Real.sqrt_sq (by positivity)
    have hr7 := r0_7000_bounds
    have hgt : (749 / 100 : ℝ) < (n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)) := by linarith only [hr7.1, harg]
    have h1 := exp_neg_le_inv_taylor7_pow (x := 749 / 100) (by norm_num) 4 (by decide)
    have h2' : Real.exp (-((n : ℝ) / 12 * Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))) < Real.exp (-(749 / 100 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith only [hgt])
    have hnum : (1 + (749 / 100 : ℝ) / (4 : ℕ) + ((749 / 100) / (4 : ℕ)) ^ 2 / 2 +
        ((749 / 100) / (4 : ℕ)) ^ 3 / 6 + ((749 / 100) / (4 : ℕ)) ^ 4 / 24 +
        ((749 / 100) / (4 : ℕ)) ^ 5 / 120 + ((749 / 100) / (4 : ℕ)) ^ 6 / 720)⁻¹ ^ 4 < 6 / 10000 := by
      norm_num
    linarith only [h1, h2', hnum]
  set M := (1 - r_lo ^ ((n : ℝ) / 12)) / (1 - r_lo)
  have hM_ge : 783 / 10 < M := lt_of_lt_of_le r0_7000_bounds.2.2.2 hq12_ge_7000
  have hM_pos : 0 < M := by linarith only [hM_ge]
  have hratio_M : (1 - r_lo ^ n) / (1 - r_lo) ≤ (10000 / 9994 : ℝ) * M := by
    dsimp only [M]
    have h1 : 1 - r_lo ^ n ≤ 1 := by linarith only [pow_pos hrlo_pos n]
    have h2' : (9994 / 10000 : ℝ) < 1 - r_lo ^ ((n : ℝ) / 12) := by linarith only [hrlo_pow12]
    rw [div_le_iff₀ h1mrlo]
    have h3 : (10000 / 9994 : ℝ) * ((1 - r_lo ^ ((n : ℝ) / 12)) / (1 - r_lo)) * (1 - r_lo) =
        (10000 / 9994 : ℝ) * (1 - r_lo ^ ((n : ℝ) / 12)) := by field_simp [ne_of_gt h1mrlo]
    rw [h3]; linarith only [h1, h2']
  -- Universal monotonicity of `t ↦ t^p * exp(-A * t)` on `[78.3, ∞)` whenever `p ≤ A * 78.3`!
  have hM_anti : ∀ (p A : ℝ), 0 < p → p ≤ A * (783 / 10) →
      M ^ p * Real.exp (-A * M) ≤ (783 / 10 : ℝ) ^ p * Real.exp (-A * (783 / 10)) := by
    intro p A hp0 hpA
    have hm : AntitoneOn (fun t : ℝ => t ^ p * Real.exp (-A * t)) (Set.Ici (783 / 10)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (783 / 10))
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
          exact ((Real.continuousAt_rpow_const t p (Or.inl (ne_of_gt ht0))).mul
            ((Real.continuous_exp.continuousAt).comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt)
        (fun t ht => by
          have ht_ge : 783 / 10 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge
          have hd1 := Real.hasDerivAt_rpow_const (p := p) (x := t) (Or.inl (ne_of_gt ht0))
          have hd2 := (Real.hasDerivAt_exp (-A * t)).comp t ((hasDerivAt_id' t).const_mul (-A))
          exact (hd1.mul hd2).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht_ge : 783 / 10 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge
          have hd1 := Real.hasDerivAt_rpow_const (p := p) (x := t) (Or.inl (ne_of_gt ht0))
          have hd2 := (Real.hasDerivAt_exp (-A * t)).comp t ((hasDerivAt_id' t).const_mul (-A))
          have hd : HasDerivAt (fun s : ℝ => s ^ p * Real.exp (-A * s))
              (p * t ^ (p - 1) * Real.exp (-A * t) + t ^ p * (Real.exp (-A * t) * (-A * 1))) t := hd1.mul hd2
          rw [hd.deriv]
          have hfac : p * t ^ (p - 1) * Real.exp (-A * t) + t ^ p * (Real.exp (-A * t) * (-A * 1)) =
              t ^ (p - 1) * Real.exp (-A * t) * (p - A * t) := by
            have htp : t ^ p = t ^ (p - 1) * t := by
              rw [← Real.rpow_add_one (ne_of_gt ht0), sub_add_cancel]
            rw [htp]; ring
          rw [hfac]
          have hA_pos : 0 < A := by nlinarith only [hp0, hpA]
          have hneg : p - A * t ≤ 0 := by nlinarith only [hpA, ht_ge, hA_pos]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
    exact hm (le_refl (783 / 10 : ℝ)) (le_of_lt hM_ge) (le_of_lt hM_ge)
  -- Bound the integral term via `leTailMono` + `hM_anti` + `integral_phi_6pieces_ub`!
  have hint_bound : ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) ≤
      (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) * (if isD then 1796 / 100000 else 1907 / 100000) := by
    have hc1 : Continuous (fun ρ : ℝ => ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r ρ)) := by
      apply continuous_const.mul (Real.continuous_exp.comp (Continuous.neg _))
      dsimp only [phiS]; apply Continuous.mul _ continuous_const
      apply continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp _))
      exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x => by positivity)
    have hc2 : Continuous (fun ρ : ℝ => (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-(c * (783 / 10)) * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))))) := by
      apply continuous_const.mul (Real.continuous_exp.comp _)
      apply continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp _))
      exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x => by positivity)
    have hpt : ∫ ρ in (1 / 3 : ℝ)..(3 / 2), ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r ρ) ≤
        ∫ ρ in (1 / 3 : ℝ)..(3 / 2), (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-(c * (783 / 10)) * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      intro ρ hρ
      have htm := (leTailMono h2 hn hc_lo hρ.1 hr0 hr1).1
      dsimp only at htm
      set A := c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)))
      have hA_ge : (1 / 48 : ℝ) ≤ A := by
        have hρ2 : (1 / 9 : ℝ) ≤ ρ ^ 2 := by nlinarith only [hρ.1]
        have hdiv : (10001 / 10000 : ℝ) / (1 + ρ ^ 2) ≤ 90009 / 100000 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hρ2]
        have hsq : Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2)) ≤ 94874 / 100000 := by
          calc _ ≤ Real.sqrt (90009 / 100000) := Real.sqrt_le_sqrt hdiv
            _ ≤ Real.sqrt ((94874 / 100000) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 94874 / 100000 := Real.sqrt_sq (by norm_num)
        calc (1 / 48 : ℝ) ≤ (407 / 1000 : ℝ) * (5126 / 100000) := by norm_num
          _ ≤ c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))) :=
              mul_le_mul hc_lo (by linarith only [hsq]) (by norm_num) (le_of_lt hc_pos)
      have hM_step := hM_anti (1 / 2) A (by norm_num) (by linarith only [hA_ge])
      have h1 : ((1 - r_lo ^ n) / (1 - r_lo)) ^ (1 / 2 : ℝ) ≤ (10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (le_of_lt hM_pos)]
        exact Real.rpow_le_rpow (by positivity) hratio_M (by norm_num)
      have h2' : (10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * (783 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have hphi_eq1 : -phiS r_lo ρ = -A * M := by dsimp only [phiS, A, M]; ring
      have hphi_eq2 : -A * (783 / 10 : ℝ) = -(c * (783 / 10)) * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + ρ ^ 2))) := by
        dsimp only [A]; ring
      calc ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r ρ)
          ≤ ((1 - r_lo ^ n) / (1 - r_lo)) ^ (1 / 2 : ℝ) * Real.exp (-phiS r_lo ρ) := htm
        _ = ((1 - r_lo ^ n) / (1 - r_lo)) ^ (1 / 2 : ℝ) * Real.exp (-A * M) := by rw [hphi_eq1]
        _ ≤ ((10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * Real.exp (-A * M) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = (10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) * Real.exp (-A * M)) := by ring
        _ ≤ (10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * ((783 / 10 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-A * (783 / 10))) :=
            mul_le_mul_of_nonneg_left hM_step (by positivity)
        _ = ((10000 / 9994 : ℝ) ^ (1 / 2 : ℝ) * (783 / 10 : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-A * (783 / 10)) := by ring
        _ ≤ (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-A * (783 / 10)) :=
            mul_le_mul_of_nonneg_right h2' (le_of_lt (Real.exp_pos _))
        _ = _ := by rw [hphi_eq2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hpt
    have h6 := integral_phi_6pieces_ub (K := c * (783 / 10)) (by positivity) isD
      (by dsimp only [c]; cases isD <;> norm_num)
    exact le_trans hpt (mul_le_mul_of_nonneg_left h6 (by positivity))
  -- Bound the tail point term at `ρ = 3/2` via `leTailMono` + `hM_anti` + `exp_neg_le_inv_taylor7_pow`!
  have hpt_bound : Real.pi * (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2))) ≤
      if isD then 115 / 100000 else 155 / 100000 := by
    have htm := (leTailMono h2 hn hc_lo (by norm_num : (1 / 3 : ℝ) ≤ 3 / 2) hr0 hr1).2
    dsimp only at htm
    set A := c * (1 - Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2)))
    have hA_lb : c * (445 / 1000) ≤ A := by
      have hsq : Real.sqrt ((10001 / 10000 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2)) ≤ 555 / 1000 := by
        calc _ ≤ Real.sqrt ((555 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 555 / 1000 := Real.sqrt_sq (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith only [hsq]) (le_of_lt hc_pos)
    have hM_step := hM_anti (3 / 2) A (by norm_num) (by
      have hA_num : (407 / 1000 : ℝ) * (445 / 1000) ≤ A :=
        le_trans (mul_le_mul_of_nonneg_right hc_lo (by norm_num)) hA_lb
      linarith only [hA_num])
    have h1 : ((1 - r_lo ^ n) / (1 - r_lo)) ^ (3 / 2 : ℝ) ≤ (10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (le_of_lt hM_pos)]
      exact Real.rpow_le_rpow (by positivity) hratio_M (by norm_num)
    have h2' : (10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * (783 / 10 : ℝ) ^ (3 / 2 : ℝ) ≤ (7837 / 100 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hphi_eq1 : -phiS r_lo (3 / 2) = -A * M := by dsimp only [phiS, A, M]; ring
    have hstep1 : ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2)) ≤
        (7837 / 100 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(c * (445 / 1000) * (783 / 10))) := by
      calc ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2))
          ≤ ((1 - r_lo ^ n) / (1 - r_lo)) ^ (3 / 2 : ℝ) * Real.exp (-A * M) := by rw [← hphi_eq1]; exact htm
        _ ≤ ((10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ)) * Real.exp (-A * M) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = (10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * (M ^ (3 / 2 : ℝ) * Real.exp (-A * M)) := by ring
        _ ≤ (10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * ((783 / 10 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-A * (783 / 10))) :=
            mul_le_mul_of_nonneg_left hM_step (by positivity)
        _ = ((10000 / 9994 : ℝ) ^ (3 / 2 : ℝ) * (783 / 10 : ℝ) ^ (3 / 2 : ℝ)) * Real.exp (-A * (783 / 10)) := by ring
        _ ≤ (7837 / 100 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(c * (445 / 1000) * (783 / 10))) :=
            mul_le_mul h2' (Real.exp_le_exp.mpr (by linarith only [hA_lb])) (le_of_lt (Real.exp_pos _)) (by positivity)
    have h7837_32 : (7837 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 694 := by
      have hsq : ((7837 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (694 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((7837 / 100 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
          show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
        norm_num
      calc _ = Real.sqrt (((7837 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((694 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 694 := Real.sqrt_sq (by norm_num)
    set eK : ℝ := if isD then 1451 / 100 else 1418 / 100
    have heK_le : eK ≤ c * (445 / 1000) * (783 / 10) := by dsimp only [eK, c]; cases isD <;> norm_num
    have hexp_eK : Real.exp (-(c * (445 / 1000) * (783 / 10))) ≤ Real.exp (-eK) :=
      Real.exp_le_exp.mpr (by linarith only [heK_le])
    have hexp := exp_neg_le_inv_taylor7_pow (x := eK) (by dsimp only [eK]; cases isD <;> norm_num) 8 (by decide)
    have hS_lb : (if isD then (611 / 100 : ℝ) else 587 / 100) ≤
        1 + eK / (8 : ℕ) + (eK / (8 : ℕ)) ^ 2 / 2 + (eK / (8 : ℕ)) ^ 3 / 6 +
          (eK / (8 : ℕ)) ^ 4 / 24 + (eK / (8 : ℕ)) ^ 5 / 120 + (eK / (8 : ℕ)) ^ 6 / 720 := by
      dsimp only [eK]; cases isD <;> norm_num
    have hexp_ub : Real.exp (-(c * (445 / 1000) * (783 / 10))) ≤
        (if isD then (611 / 100 : ℝ) else 587 / 100)⁻¹ ^ 8 := by
      have hinv8 : (1 + eK / (8 : ℕ) + (eK / (8 : ℕ)) ^ 2 / 2 + (eK / (8 : ℕ)) ^ 3 / 6 +
          (eK / (8 : ℕ)) ^ 4 / 24 + (eK / (8 : ℕ)) ^ 5 / 120 + (eK / (8 : ℕ)) ^ 6 / 720)⁻¹ ^ 8 ≤
          (if isD then (611 / 100 : ℝ) else 587 / 100)⁻¹ ^ 8 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by cases isD <;> norm_num) hS_lb) 8
      exact le_trans hexp_eK (le_trans hexp hinv8)
    have hpi_ub : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
    have hcomb : Real.pi * (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2))) ≤
        (31416 / 10000 : ℝ) * (694 * (if isD then (611 / 100 : ℝ) else 587 / 100)⁻¹ ^ 8) := by
      have hm1 := mul_le_mul h7837_32 hexp_ub (le_of_lt (Real.exp_pos _)) (by norm_num)
      exact mul_le_mul (le_of_lt hpi_ub) (le_trans hstep1 hm1) (by positivity) (by norm_num)
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcomb ⊢ <;> exact le_trans hcomb (by norm_num)
  -- Final arithmetic check!
  have hpref_ub : Real.sqrt (24 / (5 * Real.pi)) ≤ 12362 / 10000 := by
    have hpi_lb : (31415 / 10000 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d4]
    have hdiv : 24 / (5 * Real.pi) ≤ (12362 / 10000 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hpi_lb]
    calc _ ≤ Real.sqrt ((12362 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 12362 / 10000 := Real.sqrt_sq (by norm_num)
  have h7837_12 : (7837 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 8853 / 1000 := by
    have hsq : ((7837 / 100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (8853 / 1000 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((7837 / 100 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
      norm_num
    calc _ = Real.sqrt (((7837 / 100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((8853 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 8853 / 1000 := Real.sqrt_sq (by norm_num)
  have hsum_nn : 0 ≤ ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2), Real.exp (-phiS r ρ)) +
      Real.pi * (((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * Real.exp (-phiS r (3 / 2))) := by
    apply add_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => le_of_lt (Real.exp_pos _)))
    positivity
  have hfinal := le_trans hcomb1 (mul_le_mul hpref_ub
    (add_le_add (le_trans hint_bound (mul_le_mul_of_nonneg_right h7837_12 (by cases isD <;> norm_num))) hpt_bound)
    hsum_nn (by norm_num))
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfinal ⊢ <;> exact le_trans hfinal (by norm_num)

/-- **Section 11 Full Tail Integral Factor Bound (for ALL `r ∈ (r_0, 1]`, including `r = 1` by continuity!):** -/
theorem tail_integral_factor_le (h2 : H1 ∧ H2) {n : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1) :
    let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
    let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
    let θ0 := r / (3 * lam)
    let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
    Real.sqrt (g / (2 * Real.pi)) *
      (2 * ∫ θ in θ0..Real.pi,
        ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
          ‖(1 : ℂ) + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
          (1 + r ^ m + r ^ (2 * m))) ≤
      if isD then 198 / 1000 else 211 / 1000 := by
  rcases lt_or_eq_of_le hr1 with hr_lt | rfl
  · exact tail_integral_factor_lt_open h2 hn isD hr0 hr_lt
  · -- Extend to `r = 1` by continuity of the LHS on `(r_0, 1]`!
    intro j0 lam θ0 g
    set r_lo := Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)))
    let F : ℝ → ℝ → ℝ := fun t θ =>
      ∏ m ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0),
        ‖(1 : ℂ) + ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
          ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ /
        (1 + t ^ m + t ^ (2 * m))
    let lamF : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 1 n, t ^ k
    let θ0F : ℝ → ℝ := fun t => t / (3 * lamF t)
    let gF : ℝ → ℝ := fun t =>
      ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * t ^ k * (1 + 4 * t ^ k + t ^ (2 * k)) / (1 + t ^ k + t ^ (2 * k)) ^ 2
    let LHS : ℝ → ℝ := fun t => Real.sqrt (gF t / (2 * Real.pi)) * (2 * ∫ θ in θ0F t..Real.pi, F t θ)
    have hrlo_pos : 0 < r_lo := Real.exp_pos _
    have hrlo_lt1 : r_lo < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 / Real.sqrt 3) / (n : ℝ))])
    set l : Filter ℝ := nhdsWithin 1 (Set.Ioo r_lo 1)
    have hl_ne : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (ne_of_lt hrlo_lt1)]; exact Set.right_mem_Icc.mpr (le_of_lt hrlo_lt1))
    have hlam_pos : 0 < lamF 1 := by
      dsimp only [lamF]; simp only [one_pow, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr (by omega)
    have hlam_cont : ContinuousAt lamF 1 :=
      (continuous_finsetSum _ fun _ _ => continuous_pow _).continuousAt
    have hθ0_cont : ContinuousAt θ0F 1 :=
      continuousAt_id.div (continuousAt_const.mul hlam_cont) (by positivity)
    have hden_ne : ∀ (m : ℕ) (t : ℝ), 1 + t ^ m + t ^ (2 * m) ≠ 0 := fun m t => by
      have hpow : t ^ (2 * m) = (t ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hpow]; nlinarith [sq_nonneg (t ^ m + 1 / 2)]
    have hg_cont : ContinuousAt gF 1 := by
      have hc : Continuous gF := continuous_finsetSum _ fun k _ =>
        (by fun_prop : Continuous fun t : ℝ => (k : ℝ) ^ 2 * t ^ k * (1 + 4 * t ^ k + t ^ (2 * k))).div
          (by fun_prop : Continuous fun t : ℝ => (1 + t ^ k + t ^ (2 * k)) ^ 2)
          (fun t => pow_ne_zero 2 (hden_ne k t))
      exact hc.continuousAt
    -- Pointwise bound `0 ≤ F t θ ≤ 1` for all `t > 0`!
    have hF_nn : ∀ t θ : ℝ, 0 < t → 0 ≤ F t θ := fun t θ ht =>
      Finset.prod_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)
    have hF_le1 : ∀ t θ : ℝ, 0 < t → F t θ ≤ 1 := fun t θ ht => by
      dsimp only [F]
      apply Finset.prod_le_one (fun _ _ => div_nonneg (norm_nonneg _) (by positivity))
      intro m _
      rw [div_le_one (by positivity)]
      have hq : ‖(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖(1 : ℂ) + ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
              ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖
          ≤ ‖(1 : ℂ) + ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m‖ +
              ‖((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m‖) +
              ‖((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m)‖ := by gcongr; exact norm_add_le _ _
        _ = 1 + t ^ m + t ^ (2 * m) := by rw [norm_one, norm_pow, norm_pow, hq]
    have hF_cont_θ : ∀ t : ℝ, 0 < t → Continuous (fun θ : ℝ => F t θ) := fun t ht =>
      continuous_finsetProd _ fun _ _ => (continuous_norm.comp (by fun_prop)).div_const _
    have hF_tendsto : ∀ θ : ℝ, Filter.Tendsto (fun t => F t θ) l (nhds (F 1 θ)) := fun θ => by
      have hc : Continuous (fun t : ℝ => F t θ) := continuous_finsetProd _ fun m _ =>
        (continuous_norm.comp (by fun_prop : Continuous fun t : ℝ =>
          (1 : ℂ) + ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ m +
            ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (2 * m))).div
          (by fun_prop : Continuous fun t : ℝ => 1 + t ^ m + t ^ (2 * m)) (fun t => hden_ne m t)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    -- Fixed-endpoint integral converges by dominated convergence!
    have hint_fixed : Filter.Tendsto (fun t => ∫ θ in θ0F 1..Real.pi, F t θ) l
        (nhds (∫ θ in θ0F 1..Real.pi, F 1 θ)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          (hF_cont_θ t (lt_trans hrlo_pos ht.1)).aestronglyMeasurable
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          Filter.Eventually.of_forall fun θ _ => by
            rw [Real.norm_of_nonneg (hF_nn t θ (lt_trans hrlo_pos ht.1))]
            exact hF_le1 t θ (lt_trans hrlo_pos ht.1)
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun θ _ => hF_tendsto θ
    -- Endpoint-shift difference `∫_{θ0F t}^{θ0F 1} F t θ → 0`!
    have hint_shift : Filter.Tendsto (fun t => ∫ θ in θ0F t..θ0F 1, F t θ) l (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Filter.Tendsto (fun t => |θ0F 1 - θ0F t|) l (nhds 0) := by
        have h1 : Filter.Tendsto (fun t => |θ0F 1 - θ0F t|) (nhds 1) (nhds |θ0F 1 - θ0F 1|) :=
          (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hθ0_cont.tendsto
        rw [sub_self, abs_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_) h0
      rw [Real.norm_eq_abs]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ0F t) (b := θ0F 1) (C := (1 : ℝ))
        (fun θ _ => by
          rw [Real.norm_of_nonneg (hF_nn t θ (lt_trans hrlo_pos ht.1))]
          exact hF_le1 t θ (lt_trans hrlo_pos ht.1))
      simpa [Real.norm_eq_abs] using hbd
    have hint_full : Filter.Tendsto (fun t => ∫ θ in θ0F t..Real.pi, F t θ) l
        (nhds (∫ θ in θ0F 1..Real.pi, F 1 θ)) := by
      have hadd := hint_shift.add hint_fixed
      rw [zero_add] at hadd
      refine hadd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hF_cont_θ t (lt_trans hrlo_pos ht.1)).intervalIntegrable (θ0F t) (θ0F 1))
        ((hF_cont_θ t (lt_trans hrlo_pos ht.1)).intervalIntegrable (θ0F 1) Real.pi)
    have hLHS_tendsto : Filter.Tendsto LHS l (nhds (LHS 1)) := by
      have hsq : Filter.Tendsto (fun t => Real.sqrt (gF t / (2 * Real.pi))) l
          (nhds (Real.sqrt (gF 1 / (2 * Real.pi)))) :=
        ((Real.continuous_sqrt.continuousAt.comp (hg_cont.div_const (2 * Real.pi))).tendsto).mono_left nhdsWithin_le_nhds
      exact hsq.mul (hint_full.const_mul 2)
    have hev : ∀ᶠ t in l, LHS t ≤ if isD then 198 / 1000 else 211 / 1000 :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => tail_integral_factor_lt_open h2 hn isD ht.1 ht.2
    exact le_of_tendsto hLHS_tendsto hev


set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_mo_29233_R1_H2_R1.H2 := by
  intro h1 h2 n hn isD r hr0 hr1
  exact tail_integral_factor_le ⟨h1, h2⟩ hn isD hr0 hr1

end OMA.R_mo_29233_R1_H2_R1_H2_R1
end
