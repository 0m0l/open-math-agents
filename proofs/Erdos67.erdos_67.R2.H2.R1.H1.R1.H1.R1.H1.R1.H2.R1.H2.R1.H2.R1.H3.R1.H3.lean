import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open Finset MeasureTheory Set Complex
open scoped Classical

namespace EMVdC

lemma hasDerivAt_ofReal_cpow (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
    simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)))
      (Complex.exp (s * (Real.log x : ℂ)) * (s * (x : ℂ)⁻¹)) x :=
    (hlog.const_mul s).cexp
  have hfun : (fun t : ℝ => (t : ℂ) ^ s) =ᶠ[nhds x] (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ))) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le, mul_comm]
  have hval : Complex.exp (s * (Real.log x : ℂ)) * (s * (x : ℂ)⁻¹) = s * (x : ℂ) ^ (s - 1) := by
    rw [Complex.ofReal_log hx.le, mul_comm s, ← Complex.cpow_def_of_ne_zero hx0,
      Complex.cpow_sub _ _ hx0, Complex.cpow_one]; ring
  rw [hval] at hexp
  exact hexp.congr_of_eventuallyEq hfun

lemma norm_ofReal_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]


lemma sin_ge_two_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x :=
  Real.mul_le_sin hx0 hx1

lemma inv_exp_I_sub_one (Δ : ℝ) (hsin : Real.sin (Δ / 2) ≠ 0) :
    (Complex.exp (↑Δ * Complex.I) - 1) *
      ((-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Δ / 2) / Real.sin (Δ / 2) : ℝ) : ℂ)) = 1 := by
  have h1 : Complex.exp (↑Δ * Complex.I) =
      ((Real.cos Δ : ℝ) : ℂ) + ((Real.sin Δ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h1]
  have hcos : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
    have := Real.cos_two_mul' (Δ / 2)
    have h2 : 2 * (Δ / 2) = Δ := by ring
    rw [h2] at this
    have hpyth := Real.sin_sq_add_cos_sq (Δ / 2)
    linarith
  have hsin2 : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
    have := Real.sin_two_mul (Δ / 2)
    have h2 : 2 * (Δ / 2) = Δ := by ring
    rw [h2] at this; exact this
  have hsinC : ((Real.sin (Δ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  set s : ℂ := ((Real.sin (Δ / 2) : ℝ) : ℂ)
  set c : ℂ := ((Real.cos (Δ / 2) : ℝ) : ℂ)
  have hpyth : s ^ 2 + c ^ 2 = 1 := by simp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq (Δ / 2)
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  rw [hcos, hsin2]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_div]
  change (1 - 2 * s ^ 2 + 2 * s * c * Complex.I - 1) * (-1 / 2 - Complex.I / 2 * (c / s)) = 1
  field_simp [hsinC]
  linear_combination 2 * s * hpyth - 2 * s * c ^ 2 * hI2

lemma cot_half_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y < 2 * Real.pi) :
    Real.cos (y / 2) / Real.sin (y / 2) ≤ Real.cos (x / 2) / Real.sin (x / 2) := by
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.sin (y / 2) * Real.cos (x / 2) - Real.cos (y / 2) * Real.sin (x / 2) =
      Real.sin ((y - x) / 2) := by
    rw [show (y - x) / 2 = y / 2 - x / 2 by ring, Real.sin_sub]
  have hnn : 0 ≤ Real.sin ((y - x) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

lemma abs_cot_half_le {Δ δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (h1 : δ ≤ Δ) (h2 : Δ ≤ 2 * Real.pi - δ) :
    |Real.cos (Δ / 2) / Real.sin (Δ / 2)| ≤ 4 / δ := by
  have hsin_pos : 0 < Real.sin (Δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ge : Real.sin (δ / 2) ≤ Real.sin (Δ / 2) := by
    by_cases hmid : Δ / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
    · push Not at hmid
      have hsym : Real.sin (Δ / 2) = Real.sin (Real.pi - Δ / 2) := (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_lb : δ / Real.pi ≤ Real.sin (δ / 2) := by
    have := sin_ge_two_div_pi_mul (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
    linarith [show (2 / Real.pi) * (δ / 2) = δ / Real.pi by ring]
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  rw [abs_div, abs_of_pos hsin_pos]
  calc |Real.cos (Δ / 2)| / Real.sin (Δ / 2)
      ≤ 1 / Real.sin (Δ / 2) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
    _ ≤ 1 / (δ / Real.pi) := one_div_le_one_div_of_le (by positivity) (le_trans hsin_lb hsin_ge)
    _ = Real.pi / δ := by field_simp
    _ ≤ 4 / δ := div_le_div_of_nonneg_right hpi hδ0.le

/-- Kusmin–Landau (1st derivative test) via Abel summation on `e^{i θ(n)}`. -/
lemma kusmin_landau (θ : ℕ → ℝ) (A B : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hmono : MonotoneOn (fun n => θ (n + 1) - θ n) {n | A ≤ n ∧ n < B})
    (hbd : ∀ n, A ≤ n → n < B → δ ≤ θ (n + 1) - θ n ∧ θ (n + 1) - θ n ≤ 2 * Real.pi - δ) :
    ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ ≤ 8 / δ + 2 := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  push Not at hAB
  let w : ℕ → ℂ := fun n =>
    (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)
  let s : ℕ → ℂ := fun n => Complex.exp (↑(θ n) * Complex.I)
  have hterm : ∀ n ∈ Finset.Ico A B, s n = w n * (s (n + 1) - s n) := by
    intro n hn
    have h1 := hbd n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2
    have hsin : Real.sin ((θ (n + 1) - θ n) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hfac : s (n + 1) - s n = s n * (Complex.exp (↑(θ (n + 1) - θ n) * Complex.I) - 1) := by
      simp only [s, mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; congr 1; ring
    rw [hfac, ← mul_assoc, mul_comm (w n), mul_assoc, mul_comm (w n)]
    dsimp only [w]
    rw [inv_exp_I_sub_one _ hsin, mul_one]
  -- Abel summation: ∑_{n=A}^{B-1} w n * (s (n+1) - s n) = w (B-1) * s B - w A * s A - ∑_{n=A}^{B-2} (w (n+1) - w n) * s (n+1)
  have habel : ∑ n ∈ Finset.Ico A B, w n * (s (n + 1) - s n) =
      w (B - 1) * s B - w A * s A - ∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1) := by
    have hB1 : B = (B - 1) + 1 := by omega
    have hind : ∀ m : ℕ, A ≤ m → ∑ n ∈ Finset.Ico A (m + 1), w n * (s (n + 1) - s n) =
        w m * s (m + 1) - w A * s A - ∑ n ∈ Finset.Ico A m, (w (n + 1) - w n) * s (n + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; ring
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top (by omega : A ≤ k + 1), ih, Finset.sum_Ico_succ_top hk]
        ring
    conv_lhs => rw [hB1]
    rw [hind (B - 1) (by omega), ← hB1]
  have hw_norm : ∀ n, A ≤ n → n < B → ‖w n‖ ≤ 1 / 2 + 2 / δ := by
    intro n hn1 hn2
    have h1 := hbd n hn1 hn2
    have hcot := abs_cot_half_le hδ0 hδ h1.1 h1.2
    simp only [w]
    calc ‖(-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)‖
        ≤ ‖(-1 / 2 : ℂ)‖ + ‖(Complex.I / 2) * ((Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = 1 / 2 + (1 / 2) * |Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2)| := by
          rw [norm_mul, norm_div, norm_neg, norm_div, norm_one, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 / 2 + (1 / 2) * (4 / δ) := by gcongr
      _ = 1 / 2 + 2 / δ := by ring
  have hs_norm : ∀ n, ‖s n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I (θ n)
  let c : ℕ → ℝ := fun n => Real.cos ((θ (n + 1) - θ n) / 2) / Real.sin ((θ (n + 1) - θ n) / 2)
  have hdiff_sum : ‖∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1)‖ ≤ 4 / δ := by
    calc ‖∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1)‖
        ≤ ∑ n ∈ Finset.Ico A (B - 1), ‖(w (n + 1) - w n) * s (n + 1)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico A (B - 1), (1 / 2) * (c n - c (n + 1)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [norm_mul, hs_norm, mul_one]
          have hn1 : A ≤ n := (Finset.mem_Ico.1 hn).1
          have hn2 : n + 1 < B := by have := (Finset.mem_Ico.1 hn).2; omega
          have hΔ_le : θ (n + 1) - θ n ≤ θ (n + 2) - θ (n + 1) :=
            hmono ⟨hn1, by omega⟩ ⟨by omega, hn2⟩ (Nat.le_succ n)
          have hbd1 := hbd n hn1 (by omega)
          have hbd2 := hbd (n + 1) (by omega) hn2
          have hc_le : c (n + 1) ≤ c n := cot_half_antitone (by linarith) hΔ_le (by linarith)
          have hw_sub : w (n + 1) - w n = (Complex.I / 2) * ((c n - c (n + 1) : ℝ) : ℂ) := by
            simp only [w, c]; push_cast; ring
          rw [hw_sub, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ = (1 / 2) * (c A - c (B - 1)) := by
          rw [← Finset.mul_sum]; congr 1
          have htel : ∀ m : ℕ, A ≤ m → ∑ n ∈ Finset.Ico A m, (c n - c (n + 1)) = c A - c m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
          exact htel (B - 1) (by omega)
      _ ≤ (1 / 2) * (4 / δ + 4 / δ) := by
          have hcA := abs_le.1 (abs_cot_half_le hδ0 hδ (hbd A le_rfl hAB).1 (hbd A le_rfl hAB).2)
          have hcB := abs_le.1 (abs_cot_half_le hδ0 hδ (hbd (B - 1) (by omega) (by omega)).1 (hbd (B - 1) (by omega) (by omega)).2)
          linarith
      _ = 4 / δ := by ring
  rw [Finset.sum_congr rfl hterm, habel]
  have h1 := norm_sub_le (w (B - 1) * s B - w A * s A) (∑ n ∈ Finset.Ico A (B - 1), (w (n + 1) - w n) * s (n + 1))
  have h2 := norm_sub_le (w (B - 1) * s B) (w A * s A)
  rw [norm_mul, norm_mul, hs_norm, hs_norm, mul_one, mul_one] at h2
  have h3 := hw_norm (B - 1) (by omega) (by omega)
  have h4 := hw_norm A le_rfl hAB
  linarith [show 2 / δ + 2 / δ + 4 / δ = 8 / δ by ring]

/-- Kusmin–Landau when `θ(n+1) - θ(n)` is antitone (apply to `-θ` and conjugate!). -/
lemma kusmin_landau_anti (θ : ℕ → ℝ) (A B : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hanti : AntitoneOn (fun n => θ (n + 1) - θ n) {n | A ≤ n ∧ n < B})
    (hbd : ∀ n, A ≤ n → n < B → δ ≤ -(θ (n + 1) - θ n) ∧ -(θ (n + 1) - θ n) ≤ 2 * Real.pi - δ) :
    ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ ≤ 8 / δ + 2 := by
  have hconj : ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(θ n) * Complex.I)‖ =
      ‖∑ n ∈ Finset.Ico A B, Complex.exp (↑(-θ n) * Complex.I)‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj]; simp
  rw [hconj]
  refine kusmin_landau (fun n => -θ n) A B δ hδ0 hδ ?_ ?_
  · intro x hx y hy hxy
    have := hanti hx hy hxy; linarith
  · intro n hn1 hn2
    have := hbd n hn1 hn2; constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- Van der Corput 2nd derivative test for `∑_{j < H} (a + j)^{-iu}` when `u > 0`. -/
lemma vdc_2nd_deriv_pos (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (u : ℝ) (hu : 0 < u) :
    let lam := u / (a + H + 1) ^ 2
    ‖∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u)‖ ≤
      (u / (a ^ 2) * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20) := by
  intro lam
  have hlam0 : 0 < lam := by positivity
  -- Rewrite as ∑_{j ∈ Ico 0 H} exp(i * θ j) with θ j = -u * log(a + j)
  let θ : ℕ → ℝ := fun j => -u * Real.log (a + j)
  have hsum_eq : ∑ j ∈ Finset.range H, ((a + j : ℝ) : ℂ) ^ (-Complex.I * u) =
      ∑ j ∈ Finset.Ico 0 H, Complex.exp (↑(θ j) * Complex.I) := by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj0 : 0 < a + j := by positivity
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hj0.ne'), ← Complex.ofReal_log hj0.le]
    congr 1; simp only [θ]; push_cast; ring
  rw [hsum_eq]
  -- Δ j = θ (j + 1) - θ j = -u * log(1 + 1 / (a + j)) is strictly increasing (since log(1 + 1/(a+j)) decreases)!
  let Δ : ℕ → ℝ := fun j => θ (j + 1) - θ j
  have hΔ_step : ∀ j < H, lam ≤ Δ (j + 1) - Δ j := by
    intro j hj
    -- Δ (j + 1) - Δ j = u * (log(a+j+1) - log(a+j) - (log(a+j+2) - log(a+j+1)))
    -- = u * ∫_0^1 (1/(a+j+t) - 1/(a+j+1+t)) dt ≥ u / (a+j+2)^2 ≥ lam
    have h1 : Δ (j + 1) - Δ j = u * (Real.log ((a + j + 1) / (a + j)) - Real.log ((a + j + 2) / (a + j + 1))) := by
      simp only [Δ, θ]; push_cast
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
      ring
    rw [h1]
    have hlog_ge : 1 / (a + H + 1) ^ 2 ≤ Real.log ((a + j + 1) / (a + j)) - Real.log ((a + j + 2) / (a + j + 1)) := by
      have hr : (a + j + 1) / (a + j) / ((a + j + 2) / (a + j + 1)) = 1 + 1 / ((a + j) * (a + j + 2)) := by
        have hne1 : a + j ≠ 0 := by positivity
        have hne2 : a + j + 2 ≠ 0 := by positivity
        have hne3 : a + j + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [← Real.log_div (by positivity) (by positivity), hr]
      have hx0 : 0 < 1 / ((a + j) * (a + j + 2)) := by positivity
      -- log(1 + x) ≥ x / (1 + x) for x > 0 (since log(1/(1+x)) ≤ 1/(1+x) - 1 = -x/(1+x))
      have hlb : (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) ≤
          Real.log (1 + 1 / ((a + j) * (a + j + 2))) := by
        have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + 1 / ((a + j) * (a + j + 2)))⁻¹)
        rw [Real.log_inv] at hinv
        have hrew : 1 - (1 + 1 / ((a + j) * (a + j + 2)))⁻¹ =
            (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) := by
          have hne : (1 : ℝ) + 1 / ((a + j) * (a + j + 2)) ≠ 0 := by positivity
          field_simp; ring
        linarith
      have hden : (1 / ((a + j) * (a + j + 2))) / (1 + 1 / ((a + j) * (a + j + 2))) = 1 / (a + j + 1) ^ 2 := by
        have hne1 : (a + j) * (a + j + 2) ≠ 0 := by positivity
        field_simp; ring
      rw [hden] at hlb
      have hle : a + j + 1 ≤ a + H + 1 := by
        have : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast hj.le
        linarith
      exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)) hlb
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hu.le
    rwa [mul_one_div] at hmul
  have hΔ_mono : MonotoneOn Δ {n | 0 ≤ n ∧ n < H} := by
    intro x hx y hy hxy
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hkH : k < H := by have := hy.2; omega
      have h1 := ih ⟨Nat.zero_le k, hkH⟩
      have h2 := hΔ_step k hkH
      linarith
  have hΔ_range : Δ (H - 1) - Δ 0 ≤ u / a ^ 2 * (H : ℝ) := by
    by_cases hH0 : H = 0
    · subst hH0; simp
    -- Actually, Δ (j + 1) - Δ j ≤ u / a^2 for each j!
    have hstep_ub : ∀ j, Δ (j + 1) - Δ j ≤ u / a ^ 2 := by
      intro j
      have h1 : Δ (j + 1) - Δ j = u * Real.log (1 + 1 / ((a + j) * (a + j + 2))) := by
        simp only [Δ, θ]; push_cast
        have hr : (a + j + 1) / (a + j) / ((a + j + 2) / (a + j + 1)) = 1 + 1 / ((a + j) * (a + j + 2)) := by
          have hne1 : a + j ≠ 0 := by positivity
          have hne2 : a + j + 2 ≠ 0 := by positivity
          have hne3 : a + j + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [← hr, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
        ring
      rw [h1]
      have h2 : Real.log (1 + 1 / ((a + j) * (a + j + 2))) ≤ 1 / ((a + j) * (a + j + 2)) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((a + j) * (a + j + 2)))]
      have h3 : 1 / ((a + j) * (a + j + 2)) ≤ 1 / a ^ 2 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hu.le
      rwa [mul_one_div] at h4
    have htel : ∀ m : ℕ, Δ m - Δ 0 ≤ (m : ℝ) * (u / a ^ 2) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have := hstep_ub k
        push_cast; linarith
    calc Δ (H - 1) - Δ 0 ≤ ((H - 1 : ℕ) : ℝ) * (u / a ^ 2) := htel (H - 1)
      _ ≤ (H : ℝ) * (u / a ^ 2) := by gcongr; exact_mod_cast Nat.sub_le H 1
      _ = u / a ^ 2 * (H : ℝ) := by ring
  -- Partition Finset.Ico 0 H by k = ⌊(Δ j + π) / (2 * π)⌋!
  by_cases hH0 : H = 0
  · subst hH0; simp; positivity
  set k_lo : ℤ := ⌊(Δ 0 + Real.pi) / (2 * Real.pi)⌋
  set k_hi : ℤ := ⌊(Δ (H - 1) + Real.pi) / (2 * Real.pi)⌋
  have hK_card : ((Finset.Icc k_lo k_hi).card : ℝ) ≤ u / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2 := by
    have hk_le : k_lo ≤ k_hi := Int.floor_mono (div_le_div_of_nonneg_right
      (by linarith [hΔ_mono ⟨le_rfl, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.zero_le (H - 1))]) (by positivity))
    rw [Int.card_Icc]
    have hcast : ((k_hi + 1 - k_lo).toNat : ℝ) = (k_hi : ℝ) + 1 - (k_lo : ℝ) := by
      have : (0 : ℤ) ≤ k_hi + 1 - k_lo := by omega
      have h1 : (((k_hi + 1 - k_lo).toNat : ℤ) : ℝ) = ((k_hi + 1 - k_lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg this
      push_cast at h1 ⊢; linarith
    rw [hcast]
    have h1 : (k_hi : ℝ) ≤ (Δ (H - 1) + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have h2 : (Δ 0 + Real.pi) / (2 * Real.pi) - 1 < (k_lo : ℝ) := by linarith [Int.lt_floor_add_one ((Δ 0 + Real.pi) / (2 * Real.pi))]
    have h3 : (Δ (H - 1) + Real.pi) / (2 * Real.pi) - (Δ 0 + Real.pi) / (2 * Real.pi) =
        (Δ (H - 1) - Δ 0) / (2 * Real.pi) := by ring
    have h4 : (Δ (H - 1) - Δ 0) / (2 * Real.pi) ≤ u / a ^ 2 * (H : ℝ) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hΔ_range (by positivity)
    linarith
  have hmaps : ∀ j ∈ Finset.Ico 0 H, ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ ∈ Finset.Icc k_lo k_hi := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    constructor
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hΔ_mono ⟨le_rfl, by omega⟩ ⟨hj.1, hj.2⟩ hj.1]) (by positivity))
    · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hΔ_mono ⟨hj.1, hj.2⟩ ⟨Nat.zero_le _, by omega⟩ (by omega : j ≤ H - 1)]) (by positivity))
  -- For each k ∈ Icc k_lo k_hi, bound the fiber sum by 24 / √lam + 10!
  set δ : ℝ := min (Real.pi / 2) (Real.sqrt lam)
  have hδ0 : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 hlam0)
  have hδ_le_pi : δ ≤ Real.pi := le_trans (min_le_left _ _) (by linarith [Real.pi_pos])
  have hfib : ∀ k ∈ Finset.Icc k_lo k_hi,
      ‖∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖ ≤ 24 / Real.sqrt lam + 20 := by
    intro k _
    set Fk := (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k)
    -- Split Fk into F_L (Δ j ≤ 2πk - δ), F_M (|Δ j - 2πk| < δ), F_R (2πk + δ ≤ Δ j)
    set FL := Fk.filter (fun j => Δ j ≤ 2 * Real.pi * k - δ)
    set FM := Fk.filter (fun j => 2 * Real.pi * k - δ < Δ j ∧ Δ j < 2 * Real.pi * k + δ)
    set FR := Fk.filter (fun j => 2 * Real.pi * k + δ ≤ Δ j)
    have hpart : Fk = FL ∪ FM ∪ FR := by
      ext j; simp only [FL, FM, FR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases le_or_gt (Δ j) (2 * Real.pi * k - δ) with h1 | h1
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · rcases lt_or_ge (Δ j) (2 * Real.pi * k + δ) with h2 | h2
          · exact Or.inl (Or.inr ⟨hj, h1, h2⟩)
          · exact Or.inr ⟨hj, h2⟩
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint FL FM := by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h2.1]
    have hd2 : Disjoint (FL ∪ FM) FR := by
      rw [Finset.disjoint_union_left]
      exact ⟨by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith,
             by rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h1.2]⟩
    -- Any monotone-filtered subset of Ico 0 H is an interval Ico A B!
    have his_Ico : ∀ (S : Finset ℕ), S ⊆ Finset.Ico 0 H →
        (∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z ∈ S) →
        S = ∅ ∨ ∃ A B, A < B ∧ B ≤ H ∧ S = Finset.Ico A B := by
      intro S hsub hconv
      by_cases hne : S.Nonempty
      · right
        set A := S.min' hne
        set B := S.max' hne + 1
        have hAB : A ≤ S.max' hne := Finset.min'_le S _ (Finset.max'_mem S hne)
        refine ⟨A, B, by omega, ?_, ?_⟩
        · have := (Finset.mem_Ico.1 (hsub (Finset.max'_mem S hne))).2; omega
        · ext z; simp only [Finset.mem_Ico]
          constructor
          · intro hz; exact ⟨Finset.min'_le S z hz, by have := Finset.le_max' S z hz; omega⟩
          · rintro ⟨h1, h2⟩; exact hconv A (Finset.min'_mem S hne) (S.max' hne) (Finset.max'_mem S hne) z h1 (by omega)
      · left; exact Finset.not_nonempty_iff_eq_empty.1 hne
    have hFk_bd : ∀ j ∈ Fk, 2 * Real.pi * k - Real.pi ≤ Δ j ∧ Δ j < 2 * Real.pi * k + Real.pi := by
      intro j hj
      have hk := (Finset.mem_filter.1 hj).2
      have h1 : (k : ℝ) ≤ (Δ j + Real.pi) / (2 * Real.pi) := by rw [← hk]; exact Int.floor_le _
      have h2 : (Δ j + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := by rw [← hk]; exact Int.lt_floor_add_one _
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      constructor <;> linarith
    -- Bound FL via kusmin_landau on θ'(j) = θ(j) - 2π(k-1)j!
    have hFL_bd : ‖∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 8 / δ + 2 := by
      have hconv : ∀ x ∈ FL, ∀ y ∈ FL, ∀ z, x ≤ z → z ≤ y → z ∈ FL := by
        intro x hx y hy z hxz hzy
        have hxF := (Finset.mem_filter.1 hx).1; have hyF := (Finset.mem_filter.1 hy).1
        have hxI := Finset.mem_Ico.1 (Finset.mem_filter.1 hxF).1
        have hyI := Finset.mem_Ico.1 (Finset.mem_filter.1 hyF).1
        have hzI : z ∈ Finset.Ico 0 H := Finset.mem_Ico.2 ⟨Nat.zero_le z, by omega⟩
        have hΔ1 : Δ x ≤ Δ z := hΔ_mono ⟨hxI.1, hxI.2⟩ ⟨Nat.zero_le z, by omega⟩ hxz
        have hΔ2 : Δ z ≤ Δ y := hΔ_mono ⟨Nat.zero_le z, by omega⟩ ⟨hyI.1, hyI.2⟩ hzy
        have hzFk : z ∈ Fk := Finset.mem_filter.2 ⟨hzI, le_antisymm
          (by rw [← (Finset.mem_filter.1 hyF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))
          (by rw [← (Finset.mem_filter.1 hxF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))⟩
        exact Finset.mem_filter.2 ⟨hzFk, le_trans hΔ2 (Finset.mem_filter.1 hy).2⟩
      rcases his_Ico FL (fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1) hconv with hE | ⟨A, B, hAB, hBH, hEq⟩
      · rw [hE, Finset.sum_empty, norm_zero]; positivity
      rw [hEq]
      have hshift : ∀ j, Complex.exp (↑(θ j) * Complex.I) = Complex.exp (↑(θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) * Complex.I) := by
        intro j
        have heq : (↑(θ j) * Complex.I) = ↑(θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) * Complex.I +
            (((k - 1 : ℤ) * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hshift]
      refine kusmin_landau (fun j => θ j - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) * (j : ℝ)) A B δ hδ0 hδ_le_pi ?_ ?_
      · intro x hx y hy hxy
        have hxB : x < B := hx.2; have hyB : y < B := hy.2
        have h1 := hΔ_mono ⟨Nat.zero_le x, by omega⟩ ⟨Nat.zero_le y, by omega⟩ hxy
        simp only [Δ] at h1; push_cast; linarith
      · intro j hj1 hj2
        have hjFL : j ∈ FL := hEq ▸ Finset.mem_Ico.2 ⟨hj1, hj2⟩
        have hb1 := hFk_bd j (Finset.mem_filter.1 hjFL).1
        have hb2 := (Finset.mem_filter.1 hjFL).2
        simp only [Δ] at hb1 hb2
        push_cast; constructor <;> linarith [Real.pi_pos]
    -- Bound FR via kusmin_landau on θ'(j) = θ(j) - 2πk j!
    have hFR_bd : ‖∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 8 / δ + 2 := by
      have hconv : ∀ x ∈ FR, ∀ y ∈ FR, ∀ z, x ≤ z → z ≤ y → z ∈ FR := by
        intro x hx y hy z hxz hzy
        have hxF := (Finset.mem_filter.1 hx).1; have hyF := (Finset.mem_filter.1 hy).1
        have hxI := Finset.mem_Ico.1 (Finset.mem_filter.1 hxF).1
        have hyI := Finset.mem_Ico.1 (Finset.mem_filter.1 hyF).1
        have hzI : z ∈ Finset.Ico 0 H := Finset.mem_Ico.2 ⟨Nat.zero_le z, by omega⟩
        have hΔ1 : Δ x ≤ Δ z := hΔ_mono ⟨hxI.1, hxI.2⟩ ⟨Nat.zero_le z, by omega⟩ hxz
        have hΔ2 : Δ z ≤ Δ y := hΔ_mono ⟨Nat.zero_le z, by omega⟩ ⟨hyI.1, hyI.2⟩ hzy
        have hzFk : z ∈ Fk := Finset.mem_filter.2 ⟨hzI, le_antisymm
          (by rw [← (Finset.mem_filter.1 hyF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))
          (by rw [← (Finset.mem_filter.1 hxF).2]; exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))⟩
        exact Finset.mem_filter.2 ⟨hzFk, le_trans (Finset.mem_filter.1 hx).2 hΔ1⟩
      rcases his_Ico FR (fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1) hconv with hE | ⟨A, B, hAB, hBH, hEq⟩
      · rw [hE, Finset.sum_empty, norm_zero]; positivity
      rw [hEq]
      have hshift : ∀ j, Complex.exp (↑(θ j) * Complex.I) = Complex.exp (↑(θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) * Complex.I) := by
        intro j
        have heq : (↑(θ j) * Complex.I) = ↑(θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) * Complex.I +
            ((k * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hshift]
      refine kusmin_landau (fun j => θ j - 2 * Real.pi * (k : ℝ) * (j : ℝ)) A B δ hδ0 hδ_le_pi ?_ ?_
      · intro x hx y hy hxy
        have hxB : x < B := hx.2; have hyB : y < B := hy.2
        have h1 := hΔ_mono ⟨Nat.zero_le x, by omega⟩ ⟨Nat.zero_le y, by omega⟩ hxy
        simp only [Δ] at h1; push_cast; linarith
      · intro j hj1 hj2
        have hjFR : j ∈ FR := hEq ▸ Finset.mem_Ico.2 ⟨hj1, hj2⟩
        have hb1 := hFk_bd j (Finset.mem_filter.1 hjFR).1
        have hb2 := (Finset.mem_filter.1 hjFR).2
        simp only [Δ] at hb1 hb2
        push_cast; constructor <;> linarith [Real.pi_pos]
    -- Bound FM trivially by its cardinality ≤ 2 * δ / lam + 1!
    have hFM_bd : ‖∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)‖ ≤ 2 * δ / lam + 1 := by
      have hcard : (FM.card : ℝ) ≤ 2 * δ / lam + 1 := by
        by_cases hne : FM.Nonempty
        · set j1 := FM.min' hne
          set j2 := FM.max' hne
          have hj1M : j1 ∈ FM := Finset.min'_mem FM hne
          have hj2M : j2 ∈ FM := Finset.max'_mem FM hne
          have hj12 : j1 ≤ j2 := Finset.min'_le FM j2 hj2M
          have hj2H : j2 < H := (Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hj2M).1).1).2
          have hsub : FM ⊆ Finset.Icc j1 j2 := fun j hj => Finset.mem_Icc.2 ⟨Finset.min'_le FM j hj, Finset.le_max' FM j hj⟩
          have hc1 : (FM.card : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ) + 1 := by
            have hle : FM.card ≤ j2 - j1 + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hle
          have hgap : ((j2 - j1 : ℕ) : ℝ) * lam ≤ Δ j2 - Δ j1 := by
            have htel : ∀ m : ℕ, j1 ≤ m → m < H → ((m - j1 : ℕ) : ℝ) * lam ≤ Δ m - Δ j1 := by
              intro m hm1 hmH
              induction m, hm1 using Nat.le_induction with
              | base => simp
              | succ r hr ih =>
                have h1 := ih (by omega)
                have h2 := hΔ_step r (by omega)
                have hcast : ((r + 1 - j1 : ℕ) : ℝ) = ((r - j1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 - j1 = r - j1 + 1)
                rw [hcast]; linarith
            exact htel j2 hj12 hj2H
          have hbd1 := (Finset.mem_filter.1 hj1M).2
          have hbd2 := (Finset.mem_filter.1 hj2M).2
          have hgap2 : ((j2 - j1 : ℕ) : ℝ) ≤ 2 * δ / lam := (le_div_iff₀ hlam0).2 (by linarith)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
      calc ‖∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)‖
          ≤ ∑ j ∈ FM, ‖Complex.exp (↑(θ j) * Complex.I)‖ := norm_sum_le _ _
        _ = (FM.card : ℝ) := by simp [Complex.norm_exp_ofReal_mul_I]
        _ ≤ 2 * δ / lam + 1 := hcard
    -- Combine FL, FM, FR!
    have hsum_part : ∑ j ∈ Fk, Complex.exp (↑(θ j) * Complex.I) =
        (∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)) +
        (∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)) +
        (∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)) := by
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
    set SL : ℂ := ∑ j ∈ FL, Complex.exp (↑(θ j) * Complex.I)
    set SM : ℂ := ∑ j ∈ FM, Complex.exp (↑(θ j) * Complex.I)
    set SR : ℂ := ∑ j ∈ FR, Complex.exp (↑(θ j) * Complex.I)
    rw [hsum_part]
    have htri : ‖SL + SM + SR‖ ≤ ‖SL‖ + ‖SM‖ + ‖SR‖ :=
      (norm_add_le (SL + SM) SR).trans (add_le_add (norm_add_le SL SM) (le_refl ‖SR‖))
    have hδ_inv : 16 / δ + 2 * δ / lam ≤ 24 / Real.sqrt lam + 15 := by
      rcases le_total (Real.pi / 2) (Real.sqrt lam) with hle | hle
      · have hδeq : δ = Real.pi / 2 := min_eq_left hle
        rw [hδeq]
        have h1 : 16 / (Real.pi / 2) ≤ 11 := by
          rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
        have h2 : 2 * (Real.pi / 2) / lam ≤ 2 / Real.sqrt lam := by
          have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam0).ne'
          calc 2 * (Real.pi / 2) / lam
              ≤ 2 * Real.sqrt lam / lam := by gcongr
            _ = 2 * Real.sqrt lam / (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam0.le]
            _ = 2 / Real.sqrt lam := by field_simp [hne]
        have hpos : 0 ≤ 1 / Real.sqrt lam := by positivity
        linarith [show 2 / Real.sqrt lam = 2 * (1 / Real.sqrt lam) by ring,
          show 24 / Real.sqrt lam = 24 * (1 / Real.sqrt lam) by ring]
      · have hδeq : δ = Real.sqrt lam := min_eq_right hle
        rw [hδeq]
        have h2 : 2 * Real.sqrt lam / lam = 2 / Real.sqrt lam := by
          have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam0).ne'
          calc 2 * Real.sqrt lam / lam = 2 * Real.sqrt lam / (Real.sqrt lam * Real.sqrt lam) := by rw [Real.mul_self_sqrt hlam0.le]
            _ = 2 / Real.sqrt lam := by field_simp [hne]
        rw [h2]
        have hpos : 0 ≤ 1 / Real.sqrt lam := by positivity
        linarith [show 16 / Real.sqrt lam + 2 / Real.sqrt lam = 18 * (1 / Real.sqrt lam) by ring,
          show 24 / Real.sqrt lam = 24 * (1 / Real.sqrt lam) by ring]
    linarith [show 8 / δ + 8 / δ = 16 / δ by ring]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ‖∑ k ∈ Finset.Icc k_lo k_hi, ∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖
      ≤ ∑ k ∈ Finset.Icc k_lo k_hi, ‖∑ j ∈ (Finset.Ico 0 H).filter (fun j => ⌊(Δ j + Real.pi) / (2 * Real.pi)⌋ = k),
        Complex.exp (↑(θ j) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc k_lo k_hi, (24 / Real.sqrt lam + 20) := Finset.sum_le_sum hfib
    _ = ((Finset.Icc k_lo k_hi).card : ℝ) * (24 / Real.sqrt lam + 20) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u / a ^ 2 * (H : ℝ) / (2 * Real.pi) + 2) * (24 / Real.sqrt lam + 20) := by gcongr

/-! ## Part 4: Tent kernel for large `|u|` and Duality Proof of Elementary Halász–Montgomery -/


lemma abel_sum_decreasing {H : ℕ} (c : ℕ → ℝ) (z : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc_nonneg : ∀ k, k < H → 0 ≤ c k)
    (hc_anti : ∀ k, k + 1 < H → c (k + 1) ≤ c k)
    (hS : ∀ k, k ≤ H → ‖∑ j ∈ Finset.range k, z j‖ ≤ B) :
    ‖∑ j ∈ Finset.range H, (c j : ℂ) * z j‖ ≤ (if H = 0 then 0 else c 0 * B) := by
  induction H with
  | zero => simp
  | succ n _ =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    -- Summation by parts: ∑_{j=0}^{n} c_j z_j = c_n S(n+1) + ∑_{k=0}^{n-1} (c_k - c_{k+1}) S(k+1)
    let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, z j
    have hid : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (c j : ℂ) * z j =
        (c m : ℂ) * S (m + 1) + ∑ k ∈ Finset.range m, ((c k - c (k + 1) : ℝ) : ℂ) * S (k + 1) := by
      intro m
      induction m with
      | zero => simp [S]
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ]
        have hSsucc : S (m + 2) = S (m + 1) + z (m + 1) := Finset.sum_range_succ z (m + 1)
        rw [hSsucc]
        push_cast; ring
    rw [hid n]
    have h1 : ‖(c n : ℂ) * S (n + 1)‖ ≤ c n * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n (Nat.lt_succ_self n))]
      exact mul_le_mul_of_nonneg_left (hS (n + 1) le_rfl) (hc_nonneg n (Nat.lt_succ_self n))
    have h2 : ‖∑ k ∈ Finset.range n, ((c k - c (k + 1) : ℝ) : ℂ) * S (k + 1)‖ ≤
        ∑ k ∈ Finset.range n, (c k - c (k + 1)) * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkn : k < n := Finset.mem_range.1 hk
      have hdiff : 0 ≤ c k - c (k + 1) := sub_nonneg.2 (hc_anti k (by omega))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_left (hS (k + 1) (by omega)) hdiff
    have htel : ∑ k ∈ Finset.range n, (c k - c (k + 1)) * B = (c 0 - c n) * B := by
      rw [← Finset.sum_mul]
      congr 1
      have htel0 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (c k - c (k + 1)) = c 0 - c m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact htel0 n
    calc ‖(c n : ℂ) * S (n + 1) + ∑ k ∈ Finset.range n, ((c k - c (k + 1) : ℝ) : ℂ) * S (k + 1)‖
        ≤ ‖(c n : ℂ) * S (n + 1)‖ + ‖∑ k ∈ Finset.range n, ((c k - c (k + 1) : ℝ) : ℂ) * S (k + 1)‖ := norm_add_le _ _
      _ ≤ c n * B + (c 0 - c n) * B := by linarith
      _ = c 0 * B := by ring

lemma euler_maclaurin_inv_cpow (M t : ℝ) (hM : 2 ≤ M) (ht : 1 ≤ t) :
    ‖(∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (m : ℂ) ^ (-(1 + Complex.I * t))) -
      (((2 * M : ℂ) ^ (-(Complex.I * t)) - (M : ℂ) ^ (-(Complex.I * t))) / (-(Complex.I * t)))‖ ≤
      8 * (1 + t) / M := by
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := by linarith
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ (-(1 + Complex.I * t))
  set F : ℝ → ℂ := fun x => (x : ℂ) ^ (-(Complex.I * t)) / (-(Complex.I * t))
  have hit_ne : -(Complex.I * (t : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, ht0.ne']
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (f x) x := by
    intro x hx
    have h1 := (hasDerivAt_ofReal_cpow (-(Complex.I * t)) hx).div_const (-(Complex.I * t))
    have h2 : -(Complex.I * (t : ℂ)) * (x : ℂ) ^ (-(Complex.I * (t : ℂ)) - 1) / -(Complex.I * (t : ℂ)) = f x := by
      rw [mul_div_cancel_left₀ _ hit_ne]
      simp only [f]; congr 1; ring
    rwa [h2] at h1
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (-(1 + Complex.I * t) * (x : ℂ) ^ (-(2 + Complex.I * t))) x := by
    intro x hx
    have h1 := hasDerivAt_ofReal_cpow (-(1 + Complex.I * t)) hx
    convert h1 using 1; congr 2; ring
  have hf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Set.Icc a b) := fun a b ha _ x hx =>
    (hf_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hf_norm : ∀ x : ℝ, 0 < x → ‖f x‖ = 1 / x := fun x hx => by
    simp only [f, norm_ofReal_cpow x hx, Complex.neg_re, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num [Real.rpow_neg_one, one_div]
  have hf'_norm : ∀ x : ℝ, 0 < x → ‖-(1 + Complex.I * t) * (x : ℂ) ^ (-(2 + Complex.I * t))‖ ≤ (1 + t) / x ^ 2 := by
    intro x hx
    rw [norm_mul, norm_neg]
    have h1 : ‖(1 : ℂ) + Complex.I * t‖ ≤ 1 + t := by
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h2 : ‖(x : ℂ) ^ (-(2 + Complex.I * t))‖ = 1 / x ^ 2 := by
      rw [norm_ofReal_cpow x hx]
      have hre : (-(2 + Complex.I * (t : ℂ))).re = -2 := by simp
      rw [hre, Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [h2, mul_one_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  -- FTC on [M, 2M]
  have hFTC : ∫ x in M..(2 * M), f x = F (2 * M) - F M := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · rw [Set.uIcc_of_le (by linarith)] at hx
      exact hF_deriv x (by linarith [hx.1])
    · exact (hf_cont M (2 * M) hM0 (by linarith)).intervalIntegrable_of_Icc (by linarith)
  have hF_eq : F (2 * M) - F M = (((2 * M : ℂ) ^ (-(Complex.I * t)) - (M : ℂ) ^ (-(Complex.I * t))) / (-(Complex.I * t))) := by
    simp only [F, sub_div]; push_cast; rfl
  rw [← hF_eq, ← hFTC]
  -- Unit interval bound: ‖f m - ∫ x in m..(m+1), f x‖ ≤ (1 + t) / m^2
  have hunit : ∀ m : ℕ, 1 ≤ m → ‖f m - ∫ x in (m : ℝ)..((m : ℝ) + 1), f x‖ ≤ (1 + t) / (m : ℝ) ^ 2 := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hsub : f m - ∫ x in (m : ℝ)..((m : ℝ) + 1), f x = ∫ x in (m : ℝ)..((m : ℝ) + 1), (f m - f x) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((hf_cont m ((m : ℝ) + 1) hm0 (by linarith)).intervalIntegrable_of_Icc (by linarith)),
        intervalIntegral.integral_const, show ((m : ℝ) + 1 - (m : ℝ)) = 1 by ring, one_smul]
    rw [hsub]
    have hpt : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), ‖f m - f x‖ ≤ (1 + t) / (m : ℝ) ^ 2 := by
      intro x hx
      rw [norm_sub_rev]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fun y => -(1 + Complex.I * t) * (y : ℂ) ^ (-(2 + Complex.I * t)))
        (s := Set.Icc (m : ℝ) ((m : ℝ) + 1)) (C := (1 + t) / (m : ℝ) ^ 2)
        (fun y hy => (hf_deriv y (by linarith [hy.1])).hasDerivWithinAt)
        (fun y hy => (hf'_norm y (by linarith [hy.1])).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hm0.le hy.1 2)))
        (convex_Icc _ _) (Set.left_mem_Icc.2 (by linarith)) hx
      have hdist : ‖x - (m : ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      calc ‖f x - f m‖ ≤ (1 + t) / (m : ℝ) ^ 2 * ‖x - (m : ℝ)‖ := hmvt
        _ ≤ (1 + t) / (m : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = (1 + t) / (m : ℝ) ^ 2 := mul_one _
    calc ‖∫ x in (m : ℝ)..((m : ℝ) + 1), (f m - f x)‖
        ≤ ((1 + t) / (m : ℝ) ^ 2) * |(m : ℝ) + 1 - (m : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            exact hpt x ⟨hx.1.le, hx.2⟩)
      _ = (1 + t) / (m : ℝ) ^ 2 := by norm_num
  -- Sum over m ∈ ⌈M⌉..⌊2M⌋
  set a : ℕ := ⌈M⌉₊
  set b : ℕ := ⌊2 * M⌋₊
  have ha_ge : M ≤ (a : ℝ) := Nat.le_ceil M
  have ha_lt : (a : ℝ) < M + 1 := Nat.ceil_lt_add_one hM0.le
  have hb_le : (b : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hb_gt : 2 * M - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (2 * M)]
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) + 1 := by linarith
    have hlt : (a : ℝ) < (b : ℝ) + 1 := by linarith
    have : a < b + 1 := by exact_mod_cast hlt
    omega
  have ha1 : 1 ≤ a := Nat.ceil_pos.2 hM0
  -- Telescoping integral: ∑_{m ∈ a..b} ∫_m^{m+1} f = ∫_a^{b+1} f
  have hint_sum : ∑ m ∈ Finset.Icc a b, ∫ x in (m : ℝ)..((m : ℝ) + 1), f x = ∫ x in (a : ℝ)..((b : ℝ) + 1), f x := by
    have hrec : ∀ k : ℕ, ∑ m ∈ Finset.Icc a (a + k), ∫ x in (m : ℝ)..((m : ℝ) + 1), f x =
        ∫ x in (a : ℝ)..((a + k : ℕ) + 1 : ℝ), f x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc a (a + (k + 1)) = insert (a + k + 1) (Finset.Icc a (a + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          ((hf_cont a ((a + k : ℕ) + 1 : ℝ) (by positivity) (by push_cast; linarith)).intervalIntegrable_of_Icc (by push_cast; linarith))
          ((hf_cont ((a + k : ℕ) + 1 : ℝ) ((a + (k + 1) : ℕ) + 1 : ℝ) (by positivity) (by push_cast; linarith)).intervalIntegrable_of_Icc (by push_cast; linarith))
        convert h1 using 2 <;> push_cast <;> ring
    have hb_eq : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
    conv_lhs => rw [hb_eq]
    rw [hrec (b - a), ← hb_eq]
  -- Difference between ∫_a^{b+1} f and ∫_M^{2M} f
  have hbd_diff : ‖(∫ x in (a : ℝ)..((b : ℝ) + 1), f x) - (∫ x in M..(2 * M), f x)‖ ≤ 2 / M := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hf_cont M a hM0 ha_ge).intervalIntegrable_of_Icc ha_ge)
      ((hf_cont a (2 * M) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hf_cont a (2 * M) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith))
      ((hf_cont (2 * M) ((b : ℝ) + 1) (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith))
    have heq : (∫ x in (a : ℝ)..((b : ℝ) + 1), f x) - (∫ x in M..(2 * M), f x) =
        (∫ x in (2 * M)..((b : ℝ) + 1), f x) - (∫ x in M..(a : ℝ), f x) := by
      rw [← h1, ← h2]; ring
    rw [heq]
    have hn1 : ‖∫ x in (2 * M)..((b : ℝ) + 1), f x‖ ≤ 1 / M := by
      calc ‖∫ x in (2 * M)..((b : ℝ) + 1), f x‖
          ≤ (1 / M) * |((b : ℝ) + 1) - 2 * M| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
              rw [Set.uIoc_of_le (by linarith)] at hx
              rw [hf_norm x (by linarith [hx.1])]
              exact one_div_le_one_div_of_le hM0 (by linarith [hx.1]))
        _ ≤ (1 / M) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [abs_of_nonneg (by linarith)]; linarith
        _ = 1 / M := mul_one _
    have hn2 : ‖∫ x in M..(a : ℝ), f x‖ ≤ 1 / M := by
      calc ‖∫ x in M..(a : ℝ), f x‖
          ≤ (1 / M) * |(a : ℝ) - M| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
              rw [Set.uIoc_of_le ha_ge] at hx
              rw [hf_norm x (by linarith [hx.1])]
              exact one_div_le_one_div_of_le hM0 hx.1.le)
        _ ≤ (1 / M) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [abs_of_nonneg (by linarith)]; linarith
        _ = 1 / M := mul_one _
    have h2M' : 1 / M + 1 / M = 2 / M := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Sum of unit errors
  have hsum_err : ‖(∑ m ∈ Finset.Icc a b, f m) - (∫ x in (a : ℝ)..((b : ℝ) + 1), f x)‖ ≤ 2 * (1 + t) / M := by
    rw [← hint_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ m ∈ Finset.Icc a b, (f m - ∫ x in (m : ℝ)..((m : ℝ) + 1), f x)‖
        ≤ ∑ m ∈ Finset.Icc a b, ‖f m - ∫ x in (m : ℝ)..((m : ℝ) + 1), f x‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc a b, ((1 + t) / M ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := le_trans ha1 (Finset.mem_Icc.1 hm).1
          have hmM : M ≤ (m : ℝ) := le_trans ha_ge (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
          exact (hunit m hm1).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hM0.le hmM 2))
      _ = ((Finset.Icc a b).card : ℝ) * ((1 + t) / M ^ 2) := by simp
      _ ≤ (2 * M) * ((1 + t) / M ^ 2) := by
          have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * M := by
            have h1 : (Finset.Icc a b).card ≤ b := by rw [Nat.card_Icc]; omega
            exact le_trans (by exact_mod_cast h1) hb_le
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (1 + t) / M := by field_simp
  have h2M : 2 / M ≤ 2 * (1 + t) / M := div_le_div_of_nonneg_right (by linarith) hM0.le
  calc ‖(∑ m ∈ Finset.Icc a b, f m) - ∫ x in M..(2 * M), f x‖
      = ‖((∑ m ∈ Finset.Icc a b, f m) - ∫ x in (a : ℝ)..((b : ℝ) + 1), f x) +
          ((∫ x in (a : ℝ)..((b : ℝ) + 1), f x) - ∫ x in M..(2 * M), f x)‖ := by ring_nf
    _ ≤ ‖(∑ m ∈ Finset.Icc a b, f m) - ∫ x in (a : ℝ)..((b : ℝ) + 1), f x‖ +
        ‖(∫ x in (a : ℝ)..((b : ℝ) + 1), f x) - ∫ x in M..(2 * M), f x‖ := norm_add_le _ _
    _ ≤ 2 * (1 + t) / M + 2 / M := add_le_add hsum_err hbd_diff
    _ ≤ 8 * (1 + t) / M := by
        have : 2 * (1 + t) / M + 2 * (1 + t) / M ≤ 8 * (1 + t) / M := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hM0.le
        linarith

/-! ## Part 3: van der Corput 2nd derivative test for `∑_{m ∈ ⌈M⌉..⌊2M⌋} m^{-(1+it)}` -/

lemma vdc_sum_inv_cpow (M t : ℝ) (hM : 2 ≤ M) (ht : 1 ≤ t) (htM : t ≤ M ^ 2) :
    ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (m : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
      400 * (Real.sqrt t / M + 1 / Real.sqrt t) := by
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := by linarith
  set a : ℕ := ⌈M⌉₊
  set b : ℕ := ⌊2 * M⌋₊
  have ha_ge : M ≤ (a : ℝ) := Nat.le_ceil M
  have ha_lt : (a : ℝ) < M + 1 := Nat.ceil_lt_add_one hM0.le
  have hb_le : (b : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hab : a ≤ b := by
    have hlt : (a : ℝ) < (b : ℝ) + 1 := by linarith [Nat.lt_floor_add_one (2 * M)]
    have : a < b + 1 := by exact_mod_cast hlt
    omega
  have ha1 : 1 ≤ a := by exact_mod_cast (by linarith : (1 : ℝ) ≤ a)
  set H : ℕ := b + 1 - a
  have hH_le : (H : ℝ) ≤ 2 * M := by
    have h1 : H ≤ b := by omega
    exact le_trans (by exact_mod_cast h1) hb_le
  -- Rewrite ∑_{m ∈ a..b} m^{-(1+it)} as ∑_{j < H} (1/(a+j)) * (a+j)^{-it}
  have hrew : ∑ m ∈ Finset.Icc a b, (m : ℂ) ^ (-(1 + Complex.I * t)) =
      ∑ j ∈ Finset.range H, ((1 / ((a : ℝ) + (j : ℝ)) : ℝ) : ℂ) * (((a : ℝ) + (j : ℝ)) : ℂ) ^ (-Complex.I * t) := by
    refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.1 hm; omega
    · intro m₁ hm₁ m₂ hm₂ heq; have := Finset.mem_Icc.1 hm₁; have := Finset.mem_Icc.1 hm₂; omega
    · intro j hj
      have hHdef : H = b + 1 - a := rfl
      have hj' : j < H := Finset.mem_range.1 hj
      refine ⟨a + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hma : a ≤ m := (Finset.mem_Icc.1 hm).1
      have hm_eq : (m : ℝ) = (a : ℝ) + ((m - a : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_cancel' hma).symm
      have hm0 : (0 : ℝ) < m := by linarith
      have hm_eqC : (m : ℂ) = ((a : ℝ) : ℂ) + (((m - a : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← hm_eq, Complex.ofReal_natCast]
      rw [← hm_eq, ← hm_eqC]
      have h1 : (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ) ^ (-1 : ℂ) * (m : ℂ) ^ (-Complex.I * t) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hm0.ne')]; congr 1; ring
      rw [h1, Complex.cpow_neg_one, Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.ofReal_natCast]
  rw [hrew]
  -- Bound every partial sum S(k) for k ≤ H using vdc_2nd_deriv_pos
  set B : ℝ := 400 * (Real.sqrt t + M / Real.sqrt t)
  have hB0 : 0 ≤ B := by positivity
  have hS : ∀ k, k ≤ H → ‖∑ j ∈ Finset.range k, (((a : ℝ) + (j : ℝ)) : ℂ) ^ (-Complex.I * t)‖ ≤ B := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 2 * M := le_trans (by exact_mod_cast hk) hH_le
    have hvdc := vdc_2nd_deriv_pos (a : ℝ) (by linarith) k t ht0
    have hlam_ge : t / (5 * M) ^ 2 ≤ t / ((a : ℝ) + (k : ℝ) + 1) ^ 2 := by
      have hsum : (a : ℝ) + (k : ℝ) + 1 ≤ 5 * M := by linarith
      exact div_le_div_of_nonneg_left ht0.le (by positivity) (pow_le_pow_left₀ (by positivity) hsum 2)
    have hinv_sqrt : 1 / Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2) ≤ 5 * M / Real.sqrt t := by
      have h1 : Real.sqrt t / (5 * M) ≤ Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2) := by
        calc Real.sqrt t / (5 * M) = Real.sqrt (t / (5 * M) ^ 2) := by
              rw [Real.sqrt_div ht0.le, Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hlam_ge
      calc 1 / Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2)
          ≤ 1 / (Real.sqrt t / (5 * M)) := one_div_le_one_div_of_le (by positivity) h1
        _ = 5 * M / Real.sqrt t := by field_simp
    have hfac1 : t / (a : ℝ) ^ 2 * (k : ℝ) / (2 * Real.pi) + 2 ≤ t / M + 2 := by
      have h1 : t / (a : ℝ) ^ 2 * (k : ℝ) ≤ 2 * t / M := by
        calc t / (a : ℝ) ^ 2 * (k : ℝ) ≤ t / M ^ 2 * (2 * M) :=
              mul_le_mul (div_le_div_of_nonneg_left ht0.le (by positivity) (pow_le_pow_left₀ hM0.le ha_ge 2))
                hk_le (Nat.cast_nonneg k) (by positivity)
          _ = 2 * t / M := by field_simp
      have h2 : 2 * t / M / (2 * Real.pi) ≤ t / M := by
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        rw [div_le_iff₀ (by positivity)]
        calc 2 * t / M = t / M * 2 := by ring
          _ ≤ t / M * (2 * Real.pi) := by nlinarith [div_nonneg ht0.le hM0.le]
      linarith [div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hfac2 : 24 / Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2) + 20 ≤ 120 * M / Real.sqrt t + 20 := by
      have h1 : 24 / Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2) = 24 * (1 / Real.sqrt (t / ((a : ℝ) + (k : ℝ) + 1) ^ 2)) := by ring
      have h2 : 24 * (5 * M / Real.sqrt t) = 120 * M / Real.sqrt t := by ring
      have h3 := mul_le_mul_of_nonneg_left hinv_sqrt (by norm_num : (0 : ℝ) ≤ 24)
      linarith
    have hprod : (t / M + 2) * (120 * M / Real.sqrt t + 20) ≤ B := by
      have hst_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      have htM_le : t / M ≤ Real.sqrt t := by
        rw [div_le_iff₀ hM0]
        have : Real.sqrt t ≤ M := by
          rw [Real.sqrt_le_iff]; exact ⟨hM0.le, htM⟩
        nlinarith [Real.sqrt_nonneg t]
      have h1_le : (1 : ℝ) ≤ M / Real.sqrt t := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 ht0), one_mul]
        rw [Real.sqrt_le_iff]; exact ⟨hM0.le, htM⟩
      have hexp : (t / M + 2) * (120 * M / Real.sqrt t + 20) =
          120 * Real.sqrt t + 20 * (t / M) + 240 * (M / Real.sqrt t) + 40 := by
        have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
        have h1 : t / M * (120 * M / Real.sqrt t) = 120 * Real.sqrt t := by
          field_simp [hM0.ne', hst0]; linarith [hst_sq]
        calc (t / M + 2) * (120 * M / Real.sqrt t + 20)
            = t / M * (120 * M / Real.sqrt t) + 20 * (t / M) + 240 * (M / Real.sqrt t) + 40 := by ring
          _ = 120 * Real.sqrt t + 20 * (t / M) + 240 * (M / Real.sqrt t) + 40 := by rw [h1]
      rw [hexp]; simp only [B]; linarith [Real.sqrt_nonneg t]
    dsimp only at hvdc
    simp only [Complex.ofReal_add] at hvdc
    exact hvdc.trans ((mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans hprod)
  have habel := abel_sum_decreasing (H := H) (fun j => 1 / ((a : ℝ) + (j : ℝ)))
    (fun j => (((a : ℝ) + (j : ℝ)) : ℂ) ^ (-Complex.I * t)) B hB0
    (fun j _ => by positivity)
    (fun j _ => one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
    hS
  split_ifs at habel with hH0
  · exact habel.trans (by positivity)
  · calc ‖∑ j ∈ Finset.range H, ((1 / ((a : ℝ) + (j : ℝ)) : ℝ) : ℂ) * (((a : ℝ) + (j : ℝ)) : ℂ) ^ (-Complex.I * t)‖
        ≤ (1 / ((a : ℝ) + (0 : ℕ))) * B := habel
      _ ≤ (1 / M) * B := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hM0 (by simp [ha_ge])) hB0
      _ = 400 * (Real.sqrt t / M + 1 / Real.sqrt t) := by simp only [B]; field_simp

theorem main_proof :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  ⟨400, by norm_num,
    fun M t hM ht => (euler_maclaurin_inv_cpow M t hM ht).trans
      (div_le_div_of_nonneg_right (by linarith) (by linarith)),
    fun M t hM ht htM => vdc_sum_inv_cpow M t hM ht htM⟩

end EMVdC

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  EMVdC.main_proof
