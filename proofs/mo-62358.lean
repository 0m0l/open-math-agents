import OMAStatements.S_mo_62358
import Mathlib
-- Credit: @pankajarm

open Complex Filter Topology

namespace OMA.X62358

open OMA.S_mo_62358

lemma gamma_rec (s : ℂ) : s * (Complex.Gamma (s + 1))⁻¹ = (Complex.Gamma s)⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one s hs, mul_inv, mul_inv_cancel_left₀ hs]

lemma coeff_rec (a b c : ℂ) (n : ℕ) :
    ((n:ℂ) + 1) * (n + c) * hypCoeff a b c (n+1) = (n + a) * (n + b) * hypCoeff a b c n := by
  unfold hypCoeff
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
  have h1 : c + ((n+1:ℕ):ℂ) = (c + n) + 1 := by push_cast; ring
  rw [h1]
  have h2 := gamma_rec (c + n)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← h2]
  set G := (Gamma (c + ↑n + 1))⁻¹
  push_cast
  field_simp
  ring

def Good (b : ℕ → ℂ) : Prop := ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖b n‖ * r ^ n)

lemma good_hyp (a b c : ℂ) : Good (hypCoeff a b c) := by
  intro r hr0 hr1
  set q := (1 + r) / 2 with hq
  set A : ℝ := max (max ‖a‖ ‖b‖) (max ‖c‖ 1) with hA
  have hAa : ‖a‖ ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAb : ‖b‖ ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAc : ‖c‖ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hqr : 0 < q - r := by rw [hq]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * A / (q - r) + A + 1)
  refine summable_of_ratio_norm_eventually_le (r := q) (by rw [hq]; linarith) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : 4 * A / (q - r) + A + 1 ≤ (n:ℝ) := le_trans hN (by exact_mod_cast hn)
  have h4 : 4 * A ≤ (q - r) * n := by
    have : 4 * A / (q - r) ≤ n := by
      have : 0 ≤ A := by linarith
      linarith
    rw [div_le_iff₀ hqr] at this; linarith
  have hD : 1 ≤ (n:ℝ) - A := by
    have : 0 ≤ 4 * A / (q - r) := div_nonneg (by linarith) hqr.le
    linarith
  have hrec := congrArg norm (coeff_rec a b c n)
  simp only [norm_mul] at hrec
  have e1 : ‖(n:ℂ) + a‖ ≤ n + A := by
    calc ‖(n:ℂ) + a‖ ≤ ‖(n:ℂ)‖ + ‖a‖ := norm_add_le _ _
      _ ≤ n + A := by rw [Complex.norm_natCast]; linarith
  have e2 : ‖(n:ℂ) + b‖ ≤ n + A := by
    calc ‖(n:ℂ) + b‖ ≤ ‖(n:ℂ)‖ + ‖b‖ := norm_add_le _ _
      _ ≤ n + A := by rw [Complex.norm_natCast]; linarith
  have e3 : (n:ℝ) - A ≤ ‖(n:ℂ) + c‖ := by
    have := norm_sub_norm_le (n:ℂ) (-c)
    rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add] at this
    linarith
  have e4 : ‖(n:ℂ) + 1‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n+1)
  rw [e4] at hrec
  set X := ‖hypCoeff a b c (n+1)‖
  set Y := ‖hypCoeff a b c n‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hDD : ((n:ℝ) - A) * ((n:ℝ) - A) * X ≤ ((n:ℝ) + A) * ((n:ℝ) + A) * Y := by
    calc ((n:ℝ) - A) * ((n:ℝ) - A) * X ≤ ((n:ℝ) + 1) * ‖(n:ℂ) + c‖ * X := by
          apply mul_le_mul_of_nonneg_right _ hX
          apply mul_le_mul (by linarith) e3 (by linarith) (by linarith)
      _ = ‖(n:ℂ) + a‖ * ‖(n:ℂ) + b‖ * Y := hrec
      _ ≤ ((n:ℝ) + A) * ((n:ℝ) + A) * Y := by
          apply mul_le_mul_of_nonneg_right _ hY
          apply mul_le_mul e1 e2 (norm_nonneg _) (by linarith)
  have hpoly : r * (((n:ℝ) + A) * ((n:ℝ) + A)) ≤ q * (((n:ℝ) - A) * ((n:ℝ) - A)) := by
    have hqr2 : q + r ≤ 2 := by rw [hq]; linarith
    have hn0 : 0 ≤ (n:ℝ) := by positivity
    have hA0 : 0 ≤ A := by linarith
    have t1 : 4 * A * n ≤ (q - r) * n * n := by
      have := mul_le_mul_of_nonneg_right h4 hn0; linarith
    have t2 : (q + r) * (A * n) ≤ 2 * (A * n) := mul_le_mul_of_nonneg_right hqr2 (mul_nonneg hA0 hn0)
    have t3 : 0 ≤ (q - r) * (A * A) := mul_nonneg hqr.le (mul_nonneg hA0 hA0)
    nlinarith
  have key : r * X ≤ q * Y := by
    have hpos : 0 < ((n:ℝ) - A) * ((n:ℝ) - A) := by nlinarith
    have : ((n:ℝ) - A) * ((n:ℝ) - A) * (r * X) ≤ ((n:ℝ) - A) * ((n:ℝ) - A) * (q * Y) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
  have : 0 ≤ r ^ n := by positivity
  nlinarith

end OMA.X62358
namespace OMA.X62358

open OMA.S_mo_62358

lemma good_shift (b : ℕ → ℂ) (hb : Good b) : Good (fun n => ((n:ℂ) + 1) * b (n + 1)) := by
  intro r hr0 hr1
  set R := (1 + r) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hR1 : R < 1 := by rw [hR]; linarith
  have hrR : r < R := by rw [hR]; linarith
  clear_value R
  have hs := hb R hR0.le hR1
  set B := ∑' n, ‖b n‖ * R ^ n
  have hB : ∀ n, ‖b n‖ * R ^ n ≤ B := fun n =>
    hs.le_tsum n (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le _))
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hrR
  have hg1 : Summable (fun n : ℕ => ((n:ℝ) ^ 1 * (r / R) ^ n)) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_of_nonneg hq0]; exact hq1
  have hg0 : Summable (fun n : ℕ => (r / R) ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hg : Summable (fun n : ℕ => B / R * (((n:ℝ) ^ 1 * (r / R) ^ n) + (r / R) ^ n)) :=
    (hg1.add hg0).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  have h1 : ‖((n:ℂ) + 1) * b (n + 1)‖ = ((n:ℝ) + 1) * ‖b (n+1)‖ := by
    rw [norm_mul]; congr 1; exact_mod_cast Complex.norm_natCast (n+1)
  rw [h1]
  have hBn := hB (n+1)
  have e : ‖b (n+1)‖ * r ^ n = ‖b (n+1)‖ * R ^ (n+1) * (r / R) ^ n / R := by
    rw [div_pow]; field_simp; ring
  have h2 : ‖b (n+1)‖ * r ^ n ≤ B * (r / R) ^ n / R := by
    rw [e]; gcongr
  calc ((n:ℝ) + 1) * ‖b (n+1)‖ * r ^ n = ((n:ℝ) + 1) * (‖b (n+1)‖ * r ^ n) := by ring
    _ ≤ ((n:ℝ) + 1) * (B * (r / R) ^ n / R) := by gcongr
    _ = B / R * (((n:ℝ) ^ 1 * (r / R) ^ n) + (r / R) ^ n) := by ring

lemma good_hasSum (b : ℕ → ℂ) (hb : Good b) (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun n => b n * w ^ n) (∑' n, b n * w ^ n) := by
  apply Summable.hasSum
  apply Summable.of_norm
  have := hb ‖w‖ (norm_nonneg _) hw
  simpa [norm_mul, norm_pow] using this

lemma ps_hasDerivAt (b : ℕ → ℂ) (hb : Good b) (w : ℂ) (hw : ‖w‖ < 1) :
    HasDerivAt (fun z => ∑' n, b n * z ^ n) (∑' n : ℕ, ((n:ℂ) + 1) * b (n + 1) * w ^ n) w := by
  set R := (‖w‖ + 1) / 2 with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hR1 : R < 1 := by rw [hR]; linarith
  have hwR : ‖w‖ < R := by rw [hR]; linarith
  have hU : IsOpen (Metric.ball (0:ℂ) R) := Metric.isOpen_ball
  have hwU : w ∈ Metric.ball (0:ℂ) R := by simpa using hwR
  have hle : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0:ℂ) R → ‖b n * z ^ n‖ ≤ ‖b n‖ * R ^ n := by
    intro n z hz
    rw [norm_mul, norm_pow]
    have : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    gcongr
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ => b n * z ^ n) (Metric.ball 0 R) :=
    fun n => ((differentiable_const _).mul (differentiable_pow n)).differentiableOn
  have hd := Complex.differentiableOn_tsum_of_summable_norm (hb R hR0 hR1) hdiff hU hle
  have hs := Complex.hasSum_deriv_of_summable_norm (hb R hR0 hR1) hdiff hU hle hwU
  have hda : DifferentiableAt ℂ (fun z => ∑' n, b n * z ^ n) w :=
    hd.differentiableAt (hU.mem_nhds hwU)
  have key : HasSum (fun n : ℕ => ((n:ℂ) + 1) * b (n + 1) * w ^ n)
      (deriv (fun z => ∑' n, b n * z ^ n) w) := by
    have h2 : (fun n : ℕ => deriv (fun z : ℂ => b n * z ^ n) w)
        = fun n : ℕ => b n * ((n:ℂ) * w ^ (n - 1)) := by
      funext n; simp [deriv_const_mul_field', deriv_pow]
    rw [h2, ← hasSum_nat_add_iff' 1] at hs
    simpa [mul_comm, mul_left_comm, mul_assoc] using hs
  rw [key.tsum_eq]; exact hda.hasDerivAt

end OMA.X62358
namespace OMA.X62358

open OMA.S_mo_62358

lemma hasSum_of_eq {f g : ℕ → ℂ} {s : ℂ} (h : HasSum f s) (e : ∀ n, f n = g n) :
    HasSum g s := by
  have : f = g := funext e
  rw [← this]; exact h

noncomputable def D1 (b : ℕ → ℂ) : ℕ → ℂ := fun n => ((n:ℂ) + 1) * b (n + 1)

noncomputable def PS (b : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n, b n * w ^ n

lemma ps_deriv (b : ℕ → ℂ) (hb : Good b) (w : ℂ) (hw : ‖w‖ < 1) :
    HasDerivAt (PS b) (PS (D1 b) w) w := ps_hasDerivAt b hb w hw

lemma hyp_ode (a b c w : ℂ) (hw : ‖w‖ < 1) :
    w * (1 - w) * PS (D1 (D1 (hypCoeff a b c))) w + (c - (a + b + 1) * w) * PS (D1 (hypCoeff a b c)) w
      - a * b * PS (hypCoeff a b c) w = 0 := by
  set A := hypCoeff a b c with hAdef
  have g0 : Good A := good_hyp a b c
  have g1 : Good (D1 A) := good_shift A g0
  have g2 : Good (D1 (D1 A)) := good_shift _ g1
  have hF := good_hasSum A g0 w hw
  have hF1 := good_hasSum _ g1 w hw
  have hF2 := good_hasSum _ g2 w hw
  set F := ∑' n, A n * w ^ n
  set F1 := ∑' n, D1 A n * w ^ n
  set F2 := ∑' n, D1 (D1 A) n * w ^ n
  have hwF1 : HasSum (fun n : ℕ => (n:ℂ) * A n * w ^ n) (w * F1) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine hasSum_of_eq (hF1.mul_left w) (fun n => ?_)
    simp only [D1]; push_cast; ring
  have hwF2 : HasSum (fun n : ℕ => ((n:ℂ) + 1) * n * A (n + 1) * w ^ n) (w * F2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    refine hasSum_of_eq (hF2.mul_left w) (fun n => ?_)
    simp only [D1]; push_cast; ring
  have hw2F2 : HasSum (fun n : ℕ => (n:ℂ) * ((n:ℂ) - 1) * A n * w ^ n) (w * (w * F2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine hasSum_of_eq (hwF2.mul_left w) (fun n => ?_)
    push_cast; ring
  have hall := ((((hwF2.add (hF1.mul_left c)).sub hw2F2).sub (hwF1.mul_left (a + b + 1))).sub
    (hF.mul_left (a * b)))
  have hz : (fun n : ℕ => ((n:ℂ) + 1) * n * A (n + 1) * w ^ n + c * (D1 A n * w ^ n)
      - (n:ℂ) * ((n:ℂ) - 1) * A n * w ^ n - (a + b + 1) * ((n:ℂ) * A n * w ^ n)
      - a * b * (A n * w ^ n)) = fun _ => 0 := by
    funext n
    have := coeff_rec a b c n
    simp only [D1]
    linear_combination (w ^ n) * this
  rw [hz] at hall
  have h0 := hall.unique hasSum_zero
  unfold PS
  linear_combination h0

end OMA.X62358
namespace OMA.X62358

open OMA.S_mo_62358

lemma legendre_of (ν μ : ℂ) (U : Set ℂ) (hU : IsOpen U) (z0 : ℂ) (hz0 : z0 ∈ U)
    (g H H1 H2 : ℂ → ℂ)
    (hne : ∀ z ∈ U, 1 - z ^ 2 ≠ 0)
    (hg : ∀ z ∈ U, HasDerivAt g (g z * (μ / (1 - z ^ 2))) z)
    (hH : ∀ z ∈ U, HasDerivAt H (H1 z) z) (hH1 : ∀ z ∈ U, HasDerivAt H1 (H2 z) z)
    (hode : (1 - z0 ^ 2) * H2 z0 - 2 * (z0 - μ) * H1 z0 + ν * (ν + 1) * H z0 = 0) :
    SolvesLegendreAt ν μ (fun z => g z * H z) z0 := by
  have hp : ∀ z ∈ U, HasDerivAt (fun z : ℂ => μ / (1 - z ^ 2))
      (μ * (2 * z) / (1 - z ^ 2) ^ 2) z := by
    intro z hz
    refine ((hasDerivAt_const z μ).fun_div ((hasDerivAt_const z (1:ℂ)).fun_sub (hasDerivAt_pow 2 z))
      (hne z hz)).congr_deriv ?_
    push_cast; ring
  have hy : ∀ z ∈ U, HasDerivAt (fun z => g z * H z)
      (g z * (μ / (1 - z ^ 2)) * H z + g z * H1 z) z := fun z hz =>
    (hg z hz).fun_mul (hH z hz)
  have hev : deriv (fun z => g z * H z) =ᶠ[𝓝 z0]
      (fun z => g z * (μ / (1 - z ^ 2)) * H z + g z * H1 z) := by
    filter_upwards [hU.mem_nhds hz0] with z hz using (hy z hz).deriv
  have hD := (((hg z0 hz0).fun_mul (hp z0 hz0)).fun_mul (hH z0 hz0)).fun_add ((hg z0 hz0).fun_mul (hH1 z0 hz0))
  refine ⟨(hy z0 hz0).differentiableAt, hD.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.deriv_eq, hD.deriv, (hy z0 hz0).deriv]
  have hs := hne z0 hz0
  calc _ = g z0 * ((1 - z0 ^ 2) * H2 z0 - 2 * (z0 - μ) * H1 z0 + ν * (ν + 1) * H z0) := by
        field_simp; ring
    _ = 0 := by rw [hode, mul_zero]

lemma cpow_deriv (μ : ℂ) (f : ℂ → ℂ) (f' z : ℂ) (hf : HasDerivAt f f' z)
    (hslit : f z ∈ slitPlane) :
    HasDerivAt (fun z => f z ^ (μ / 2)) (f z ^ (μ / 2) * (μ / 2 * f' / f z)) z := by
  have h := hf.cpow_const (c := μ / 2) hslit
  have hne : f z ≠ 0 := slitPlane_ne_zero hslit
  rw [cpow_sub _ _ hne, cpow_one] at h
  convert h using 1
  ring

lemma hasDerivAt_g2 (μ z : ℂ) (h1 : 1 - z ≠ 0) (h2 : 1 + z ≠ 0)
    (hslit : (1 + z) / (1 - z) ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => ((1 + z) / (1 - z)) ^ (μ / 2))
      (((1 + z) / (1 - z)) ^ (μ / 2) * (μ / (1 - z ^ 2))) z := by
  have hf : HasDerivAt (fun z : ℂ => (1 + z) / (1 - z)) (2 / (1 - z) ^ 2) z := by
    refine (((hasDerivAt_const z (1:ℂ)).fun_add (hasDerivAt_id' z)).fun_div
      ((hasDerivAt_const z (1:ℂ)).fun_sub (hasDerivAt_id' z)) h1).congr_deriv ?_
    ring
  have := cpow_deriv μ (fun z : ℂ => (1 + z) / (1 - z)) _ z hf hslit
  refine this.congr_deriv ?_
  have h3 : 1 - z ^ 2 ≠ 0 := by
    have : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring

lemma hasDerivAt_g3 (μ z : ℂ) (h1 : z - 1 ≠ 0) (h2 : z + 1 ≠ 0)
    (hslit : (z + 1) / (z - 1) ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => ((z + 1) / (z - 1)) ^ (μ / 2))
      (((z + 1) / (z - 1)) ^ (μ / 2) * (μ / (1 - z ^ 2))) z := by
  have hf : HasDerivAt (fun z : ℂ => (z + 1) / (z - 1)) (-2 / (z - 1) ^ 2) z := by
    refine (((hasDerivAt_id' z).fun_add (hasDerivAt_const z (1:ℂ))).fun_div
      ((hasDerivAt_id' z).fun_sub (hasDerivAt_const z (1:ℂ))) h1).congr_deriv ?_
    ring
  have := cpow_deriv μ (fun z : ℂ => (z + 1) / (z - 1)) _ z hf hslit
  refine this.congr_deriv ?_
  have h3 : 1 - z ^ 2 ≠ 0 := by
    have : 1 - z ^ 2 = -((z - 1) * (z + 1)) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h1 h2)
  field_simp
  ring

end OMA.X62358
namespace OMA.X62358

open OMA.S_mo_62358

lemma norm_half (z : ℂ) (hz : ‖z - 1‖ < 2) : ‖(1 - z) / 2‖ < 1 := by
  rw [norm_div, norm_sub_rev]
  have : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [this]; linarith

lemma comp_lin (b : ℕ → ℂ) (hb : Good b) (z : ℂ) (hz : ‖z - 1‖ < 2) :
    HasDerivAt (fun z => PS b ((1 - z) / 2)) (PS (D1 b) ((1 - z) / 2) * (-1 / 2)) z := by
  have hlin : HasDerivAt (fun z : ℂ => (1 - z) / 2) (-1 / 2) z :=
    (((hasDerivAt_const z (1:ℂ)).fun_sub (hasDerivAt_id' z)).div_const 2).congr_deriv (by ring)
  exact (ps_deriv b hb _ (norm_half z hz)).comp z hlin

lemma w2_im (z : ℂ) : ((1 + z) / (1 - z)).im = 2 * z.im / Complex.normSq (1 - z) := by
  rw [div_im]; simp; ring

lemma w2_re (z : ℂ) (h : z.im = 0) :
    ((1 + z) / (1 - z)).re = (1 + z.re) * (1 - z.re) / Complex.normSq (1 - z) := by
  rw [div_re]; simp [h]

lemma w3_eq (z : ℂ) : (z + 1) / (z - 1) = -((1 + z) / (1 - z)) := by
  rw [show z - 1 = -(1 - z) by ring, div_neg, add_comm]

lemma re_bounds (z : ℂ) (hz : ‖z - 1‖ < 2) : -1 < z.re := by
  have := Complex.abs_re_le_norm (z - 1)
  rw [sub_re, one_re] at this
  have := neg_abs_le (z.re - 1)
  linarith

lemma one_sub_ne (z : ℂ) (h : ¬ (z.im = 0 ∧ z.re = 1)) : 1 - z ≠ 0 := by
  intro h0
  have : z = 1 := by linear_combination -h0
  apply h; subst this; simp

lemma one_add_ne (z : ℂ) (hz : ‖z - 1‖ < 2) : 1 + z ≠ 0 := by
  intro h0
  have := re_bounds z hz
  have h2 := congrArg Complex.re h0
  simp at h2; linarith

lemma neg_cpow_eq (w c : ℂ) (hw : w ≠ 0) :
    (-w) ^ c = w ^ c * exp (((arg (-w) - arg w : ℝ) : ℂ) * I * c) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hw), cpow_def_of_ne_zero hw, ← exp_add]
  congr 1
  unfold Complex.log
  rw [norm_neg]; push_cast; ring

lemma slit2 (z : ℂ) (h1 : ‖z - 1‖ < 2) (h2 : ¬ (z.im = 0 ∧ 1 ≤ z.re)) :
    (1 + z) / (1 - z) ∈ slitPlane := by
  have hne : 1 - z ≠ 0 := one_sub_ne z (fun h => h2 ⟨h.1, h.2.ge⟩)
  have hN := Complex.normSq_pos.mpr hne
  rw [mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hlt : z.re < 1 := by
      by_contra hc; exact h2 ⟨him, not_lt.mp hc⟩
    have := re_bounds z h1
    rw [w2_re z him]
    apply div_pos _ hN
    nlinarith
  · right
    rw [w2_im]
    exact div_ne_zero (by simpa using him) hN.ne'

lemma slit3 (z : ℂ) (h1 : ‖z - 1‖ < 2) (h2 : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    (z + 1) / (z - 1) ∈ slitPlane := by
  have hne : 1 - z ≠ 0 := one_sub_ne z (fun h => h2 ⟨h.1, h.2.le⟩)
  have hN := Complex.normSq_pos.mpr hne
  rw [w3_eq, mem_slitPlane_iff, neg_re, neg_im]
  by_cases him : z.im = 0
  · left
    have hlt : 1 < z.re := by
      by_contra hc; exact h2 ⟨him, not_lt.mp hc⟩
    rw [w2_re z him, neg_pos]
    apply div_neg_of_neg_of_pos _ hN
    nlinarith
  · right
    rw [w2_im, neg_ne_zero]
    exact div_ne_zero (by simpa using him) hN.ne'

end OMA.X62358
namespace OMA.X62358

open OMA.S_mo_62358

lemma isOpen_U2 : IsOpen ({z : ℂ | ‖z - 1‖ < 2} ∩ {z : ℂ | ¬ (z.im = 0 ∧ 1 ≤ z.re)}) := by
  apply IsOpen.inter
  · exact isOpen_lt (by fun_prop) continuous_const
  · have : IsClosed {z : ℂ | z.im = 0 ∧ 1 ≤ z.re} :=
      (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)
    exact this.isOpen_compl

lemma isOpen_U3 : IsOpen ({z : ℂ | ‖z - 1‖ < 2} ∩ {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)}) := by
  apply IsOpen.inter
  · exact isOpen_lt (by fun_prop) continuous_const
  · have : IsClosed {z : ℂ | z.im = 0 ∧ z.re ≤ 1} :=
      (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_re continuous_const)
    exact this.isOpen_compl

lemma hyp_H_ode (ν μ z : ℂ) (hz : ‖z - 1‖ < 2) :
    (1 - z ^ 2) * (PS (D1 (D1 (hypCoeff (-ν) (ν + 1) (1 - μ)))) ((1 - z) / 2) / 4)
      - 2 * (z - μ) * (-(PS (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) ((1 - z) / 2)) / 2)
      + ν * (ν + 1) * PS (hypCoeff (-ν) (ν + 1) (1 - μ)) ((1 - z) / 2) = 0 := by
  have := hyp_ode (-ν) (ν + 1) (1 - μ) ((1 - z) / 2) (norm_half z hz)
  linear_combination this

lemma H_derivs (ν μ z : ℂ) (hz : ‖z - 1‖ < 2) :
    HasDerivAt (fun z => PS (hypCoeff (-ν) (ν + 1) (1 - μ)) ((1 - z) / 2))
      (-(PS (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) ((1 - z) / 2)) / 2) z ∧
    HasDerivAt (fun z => -(PS (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) ((1 - z) / 2)) / 2)
      (PS (D1 (D1 (hypCoeff (-ν) (ν + 1) (1 - μ)))) ((1 - z) / 2) / 4) z := by
  have g0 := good_hyp (-ν) (ν + 1) (1 - μ)
  have g1 : Good (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) := good_shift _ g0
  constructor
  · exact (comp_lin _ g0 z hz).congr_deriv (by ring)
  · exact ((comp_lin _ g1 z hz).fun_neg.div_const 2).congr_deriv (by ring)

theorem claim1 (ν μ : ℂ) : ∀ z : ℂ, ‖z - 1‖ < 2 → ¬ (z.im = 0 ∧ 1 ≤ z.re) →
    SolvesLegendreAt ν μ (legendreP2 ν μ) z := by
  intro z hz1 hz2
  have hP2 : legendreP2 ν μ = fun z => ((1 + z) / (1 - z)) ^ (μ / 2) *
      PS (hypCoeff (-ν) (ν + 1) (1 - μ)) ((1 - z) / 2) := rfl
  rw [hP2]
  have hU := isOpen_U2
  refine legendre_of ν μ _ hU z ⟨hz1, hz2⟩ _ _
    (fun z => -(PS (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) ((1 - z) / 2)) / 2)
    (fun z => PS (D1 (D1 (hypCoeff (-ν) (ν + 1) (1 - μ)))) ((1 - z) / 2) / 4)
    ?_ ?_ ?_ ?_ ?_
  · rintro w ⟨hw1, hw2⟩
    have h1 : 1 - w ≠ 0 := one_sub_ne w (fun h => hw2 ⟨h.1, h.2.ge⟩)
    have h2 := one_add_ne w hw1
    rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
    exact mul_ne_zero h1 h2
  · rintro w ⟨hw1, hw2⟩
    exact hasDerivAt_g2 μ w (one_sub_ne w (fun h => hw2 ⟨h.1, h.2.ge⟩)) (one_add_ne w hw1)
      (slit2 w hw1 hw2)
  · rintro w ⟨hw1, _⟩
    exact (H_derivs ν μ w hw1).1
  · rintro w ⟨hw1, _⟩
    exact (H_derivs ν μ w hw1).2
  · exact hyp_H_ode ν μ z hz1

theorem claim2 (ν μ : ℂ) : ∀ z : ℂ, ‖z - 1‖ < 2 → ¬ (z.im = 0 ∧ z.re ≤ 1) →
    SolvesLegendreAt ν μ (legendreP3 ν μ) z := by
  intro z hz1 hz2
  have hP3 : legendreP3 ν μ = fun z => ((z + 1) / (z - 1)) ^ (μ / 2) *
      PS (hypCoeff (-ν) (ν + 1) (1 - μ)) ((1 - z) / 2) := rfl
  rw [hP3]
  have hU := isOpen_U3
  refine legendre_of ν μ _ hU z ⟨hz1, hz2⟩ _ _
    (fun z => -(PS (D1 (hypCoeff (-ν) (ν + 1) (1 - μ))) ((1 - z) / 2)) / 2)
    (fun z => PS (D1 (D1 (hypCoeff (-ν) (ν + 1) (1 - μ)))) ((1 - z) / 2) / 4)
    ?_ ?_ ?_ ?_ ?_
  · rintro w ⟨hw1, hw2⟩
    have h1 : 1 - w ≠ 0 := one_sub_ne w (fun h => hw2 ⟨h.1, h.2.le⟩)
    have h2 := one_add_ne w hw1
    rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
    exact mul_ne_zero h1 h2
  · rintro w ⟨hw1, hw2⟩
    have h1 : 1 - w ≠ 0 := one_sub_ne w (fun h => hw2 ⟨h.1, h.2.le⟩)
    have h2 := one_add_ne w hw1
    exact hasDerivAt_g3 μ w (fun h => h1 (by linear_combination -h))
      (fun h => h2 (by linear_combination h)) (slit3 w hw1 hw2)
  · rintro w ⟨hw1, _⟩
    exact (H_derivs ν μ w hw1).1
  · rintro w ⟨hw1, _⟩
    exact (H_derivs ν μ w hw1).2
  · exact hyp_H_ode ν μ z hz1

theorem claim3 (ν μ : ℂ) (z : ℂ) (hz : ‖z - 1‖ < 2) (him : 0 < z.im) :
    legendreP3 ν μ z = exp (-(Real.pi * I * μ / 2)) * legendreP2 ν μ z := by
  unfold legendreP3 legendreP2
  have hne : 1 - z ≠ 0 := one_sub_ne z (fun h => by linarith [h.1])
  have hN := Complex.normSq_pos.mpr hne
  have hwim : 0 < ((1 + z) / (1 - z)).im := by
    rw [w2_im]; exact div_pos (by linarith) hN
  have hw0 : (1 + z) / (1 - z) ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
  rw [w3_eq, neg_cpow_eq _ _ hw0, arg_neg_eq_arg_sub_pi_of_im_pos hwim]
  have e : exp (((arg ((1 + z) / (1 - z)) - Real.pi - arg ((1 + z) / (1 - z)) : ℝ) : ℂ) * I * (μ / 2))
      = exp (-(Real.pi * I * μ / 2)) := by
    congr 1; push_cast; ring
  rw [e]; ring

theorem claim3' (ν μ : ℂ) (z : ℂ) (hz : ‖z - 1‖ < 2) (him : z.im < 0) :
    legendreP3 ν μ z = exp (Real.pi * I * μ / 2) * legendreP2 ν μ z := by
  unfold legendreP3 legendreP2
  have hne : 1 - z ≠ 0 := one_sub_ne z (fun h => by linarith [h.1])
  have hN := Complex.normSq_pos.mpr hne
  have hwim : ((1 + z) / (1 - z)).im < 0 := by
    rw [w2_im]; exact div_neg_of_neg_of_pos (by linarith) hN
  have hw0 : (1 + z) / (1 - z) ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
  rw [w3_eq, neg_cpow_eq _ _ hw0, arg_neg_eq_arg_add_pi_of_im_neg hwim]
  have e : exp (((arg ((1 + z) / (1 - z)) + Real.pi - arg ((1 + z) / (1 - z)) : ℝ) : ℂ) * I * (μ / 2))
      = exp (Real.pi * I * μ / 2) := by
    congr 1; push_cast; ring
  rw [e]; ring

theorem claim4c (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    legendreP3 ν μ x = exp (Real.pi * I * μ / 2) * legendreP2 ν μ x := by
  unfold legendreP3 legendreP2
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have hw : (1 + (x:ℂ)) / (1 - x) = (((1 + x) / (1 - x) : ℝ) : ℂ) := by push_cast; rfl
  have hw0 : (1 + (x:ℂ)) / (1 - x) ≠ 0 := by
    rw [hw]; exact_mod_cast hpos.ne'
  rw [w3_eq, neg_cpow_eq _ _ hw0, hw, ← ofReal_neg, arg_ofReal_of_neg (by linarith),
    arg_ofReal_of_nonneg hpos.le]
  have e : exp (((Real.pi - 0 : ℝ) : ℂ) * I * (μ / 2)) = exp (Real.pi * I * μ / 2) := by
    congr 1; push_cast; ring
  rw [e]; ring

theorem claim4ab (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    Tendsto (fun ε : ℝ => legendreP3 ν μ (x + ε * I)) (𝓝[>] 0)
        (𝓝 (exp (-(Real.pi * I * μ / 2)) * legendreP2 ν μ x)) ∧
    Tendsto (fun ε : ℝ => legendreP3 ν μ (x + ε * I)) (𝓝[<] 0)
        (𝓝 (exp (Real.pi * I * μ / 2) * legendreP2 ν μ x)) := by
  have hx1 : ‖(x:ℂ) - 1‖ < 2 := by
    rw [show (x:ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hsolve := claim1 ν μ x hx1 (by simp; linarith)
  have hc : ContinuousAt (legendreP2 ν μ) x := hsolve.1.continuousAt
  have hφ : Tendsto (fun ε : ℝ => (x:ℂ) + ε * I) (𝓝 0) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ) + ε * I) := by fun_prop
    simpa using this.tendsto 0
  have hlim := hc.tendsto.comp hφ
  have hnear : ∀ᶠ ε : ℝ in 𝓝 0, ‖(x:ℂ) + ε * I - 1‖ < 2 := by
    have := (hφ.sub_const 1).norm
    exact this.eventually (gt_mem_nhds hx1)
  constructor
  · refine Tendsto.congr' ?_ ((hlim.const_mul (exp (-(Real.pi * I * μ / 2)))).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with ε hε hn
    rw [claim3 ν μ _ hn (by simpa using hε)]
    rfl
  · refine Tendsto.congr' ?_ ((hlim.const_mul (exp (Real.pi * I * μ / 2))).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with ε hε hn
    rw [claim3' ν μ _ hn (by simpa using hε)]
    rfl

theorem solved : type_of% @OMA.S_mo_62358.main := by
  intro ν μ
  exact ⟨claim1 ν μ, claim2 ν μ, fun z hz him => claim3 ν μ z hz him,
    fun z hz him => claim3' ν μ z hz him,
    fun x h1 h2 => ⟨(claim4ab ν μ x h1 h2).1, (claim4ab ν μ x h1 h2).2, claim4c ν μ x h1 h2⟩⟩

end OMA.X62358

theorem OMA.solution : type_of% @OMA.S_mo_62358.main := OMA.X62358.solved
