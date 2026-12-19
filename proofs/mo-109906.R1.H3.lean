import OMAReductions.R_mo_109906_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

noncomputable section

open Finset Polynomial Real Set

namespace OMA.P_mo_109906

open OMA.S_mo_109906

private abbrev y (n : ℕ) (x : ℝ) := (L n).eval x
private abbrev v (n : ℕ) (x : ℝ) := (L n).derivative.eval x
private abbrev N (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem coeff_L (n k : ℕ) :
    (L n).coeff k = (-1 : ℝ) ^ k * (n + 1).choose (k + 1) / k.factorial := by
  classical
  rw [L, finsetSum_coeff]
  by_cases hk : k ∈ range (n + 1)
  · rw [sum_eq_single_of_mem k hk]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      exact coeff_monomial_of_ne _ hj.symm
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk : n + 1 < k + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact sum_eq_zero fun j hj => coeff_monomial_of_ne _ (ne_of_mem_of_not_mem hj hk).symm

private theorem coeff_rec (n k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 2) * (L n).coeff (k + 1) +
      ((n : ℝ) - k) * (L n).coeff k = 0 := by
  by_cases hk : k ≤ n
  · have h := Nat.choose_succ_right_eq (n + 1) (k + 1)
    rw [Nat.add_sub_add_right] at h
    have hh : ((n + 1).choose (k + 2) : ℝ) * ((k : ℝ) + 2) =
        ((n + 1).choose (k + 1) : ℝ) * ((n : ℝ) - k) := by
      exact_mod_cast h
    rw [coeff_L, coeff_L, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination -((-1 : ℝ) ^ k) * hh
  · have h₁ : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h₂ : (n + 1).choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [coeff_L, h₁, h₂]

/-- The coefficient recurrence gives the Laguerre differential equation. -/
private theorem odePoly (n : ℕ) :
    X * ((L n).derivative.derivative - (L n).derivative) +
      C 2 * (L n).derivative + C (n : ℝ) * L n = 0 := by
  ext k
  cases k with
  | zero =>
    simp only [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, coeff_derivative,
      coeff_zero]
    simpa using coeff_rec n 0
  | succ k =>
    simp only [coeff_add, coeff_X_mul, coeff_sub, coeff_C_mul, coeff_derivative,
      Nat.cast_succ, coeff_zero]
    have h := coeff_rec n (k + 1)
    push_cast at h ⊢
    linear_combination h

private theorem ode (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (L n).derivative.derivative.eval x = (1 - 2 / x) * v n x - (n : ℝ) / x * y n x := by
  have h := congrArg (Polynomial.eval x) (odePoly n)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at h
  field_simp
  linear_combination h

private theorem deriv_y (n : ℕ) (x : ℝ) : HasDerivAt (y n) (v n x) x :=
  (L n).hasDerivAt x

private theorem deriv_v (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (v n) ((1 - 2 / x) * v n x - (n : ℝ) / x * y n x) x := by
  rw [← ode n hx]
  exact (L n).derivative.hasDerivAt x

private theorem deriv_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t⁻¹) (-(x⁻¹) ^ 2) x := by
  simpa [id, Pi.inv_def, inv_pow, div_eq_mul_inv] using (hasDerivAt_id x).inv hx.ne'

private theorem monotone_energy {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))

/- At a zero of y, both flank energies equal the squared slope. -/
private def leftEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (v n x) ^ 2 + (n : ℝ) * x⁻¹ * (y n x) ^ 2

private theorem deriv_leftEnergy (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (leftEnergy n)
      (2 * (1 - 2 * x⁻¹) * (v n x) ^ 2 - (n : ℝ) * (x⁻¹) ^ 2 * (y n x) ^ 2) x := by
  have hd := ((deriv_v n hx).pow 2).add
    (((deriv_inv hx).const_mul (n : ℝ)).mul ((deriv_y n x).pow 2))
  convert hd using 1 <;> first | rfl | (simp only [Pi.pow_apply, div_eq_mul_inv]; ring)

private theorem leftEnergy_anti (n : ℕ) : AntitoneOn (leftEnergy n) (Ioc 0 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 2)
  · intro x hx
    exact (deriv_leftEnergy n hx.1).continuousAt.continuousWithinAt
  · intro x hx
    exact (deriv_leftEnergy n (interior_subset hx).1).hasDerivWithinAt
  · intro x hx
    have h : x ∈ Ioc (0 : ℝ) 2 := interior_subset hx
    have hb : 1 - 2 * x⁻¹ ≤ 0 := by
      rw [← div_eq_mul_inv, sub_nonpos, le_div_iff₀ h.1]
      simpa using h.2
    exact sub_nonpos.mpr (le_trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity))

private def rightEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (v n x) ^ 2 - 2 * x⁻¹ * y n x * v n x + (N n * x⁻¹ - 3 * (x⁻¹) ^ 2) * (y n x) ^ 2

private theorem deriv_rightEnergy (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rightEnergy n)
      ((2 - 6 * x⁻¹) * (v n x) ^ 2 + (((n : ℝ) - 1) * (x⁻¹) ^ 2 + 6 * (x⁻¹) ^ 3) * (y n x) ^ 2) x := by
  have hi := deriv_inv hx
  have hy := deriv_y n x
  have hv := deriv_v n hx
  have hd := ((hv.pow 2).sub (((hi.const_mul 2).mul hy).mul hv)).add
    (((hi.const_mul (N n)).sub ((hi.pow 2).const_mul 3)).mul (hy.pow 2))
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv]
  ring

private theorem rightEnergy_mono (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (rightEnergy n) (Ici 3) := by
  apply monotone_energy (convex_Ici 3)
  · intro x hx
    exact deriv_rightEnergy n (lt_of_lt_of_le (by norm_num) hx)
  · intro x hx
    have h : 3 ≤ x := hx
    have hx' : 0 < x := by linarith
    have ha : 0 ≤ 2 - 6 * x⁻¹ := by
      rw [← div_eq_mul_inv, sub_nonneg, div_le_iff₀ hx']
      linarith
    have hb : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    positivity

private theorem abs_le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := by
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

private def term (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-x) ^ k * ((n + 1).choose (k + 1) : ℝ) / k.factorial

private theorem eval_L (n : ℕ) (x : ℝ) :
    y n x = ∑ k ∈ range (n + 1), term n x k := by
  simp only [y, L, eval_finsetSum, eval_monomial]
  apply sum_congr rfl
  intro k _
  rw [term, neg_eq_neg_one_mul, mul_pow]
  ring

private theorem y_nonpos_arg (n : ℕ) {x : ℝ} (hx : x ≤ 0) : 0 < y n x := by
  rw [eval_L, sum_range_succ']
  have ht : 0 ≤ ∑ k ∈ range n, term n x (k + 1) := by
    apply sum_nonneg
    intro k _
    unfold term
    have := neg_nonneg.mpr hx
    positivity
  have h0 : term n x 0 = N n := by simp [term]
  rw [h0]
  positivity

private def start (n : ℕ) : ℝ := 1 / (4 * N n)

/- Up to the starting point, the nonconstant terms are bounded by a geometric series. -/
private theorem y_near_zero (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxs : x ≤ start n) :
    N n / 2 ≤ y n x := by
  have hN : 0 < N n := by positivity
  have hq : x * N n ≤ 1 / 4 := by
    unfold start at hxs
    have := (le_div_iff₀ (show 0 < 4 * N n by positivity)).mp hxs
    linarith
  have ht (k : ℕ) : |term n x k| ≤ N n * (1 / 4 : ℝ) ^ k := by
    have hc : ((n + 1).choose (k + 1) : ℝ) ≤ (N n) ^ (k + 1) := by
      exact_mod_cast Nat.choose_le_pow (n + 1) (k + 1)
    have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    simp only [term, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx, Nat.abs_cast]
    calc
      x ^ k * ((n + 1).choose (k + 1) : ℝ) / k.factorial
          ≤ x ^ k * ((n + 1).choose (k + 1) : ℝ) :=
        div_le_self (by positivity) hf
      _ ≤ x ^ k * (N n) ^ (k + 1) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = N n * (x * N n) ^ k := by rw [pow_succ, mul_pow]; ring
      _ ≤ N n * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) hN.le
  have hs : |∑ k ∈ range n, term n x (k + 1)| ≤ N n / 3 := by
    calc
      _ ≤ ∑ k ∈ range n, |term n x (k + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range n, N n * (1 / 4 : ℝ) ^ (k + 1) := sum_le_sum fun k _ => ht (k + 1)
      _ = (N n / 4) * ∑ k ∈ range n, (1 / 4 : ℝ) ^ k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      _ ≤ N n / 3 := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
        have hprod := mul_nonneg hN.le hp
        norm_num
        nlinarith only [hprod]
  rw [eval_L, sum_range_succ']
  have h0 : term n x 0 = N n := by simp [term]
  rw [h0]
  linarith [(abs_le.mp hs).1]

private theorem root_gt_start (n : ℕ) {x : ℝ} (hx : y n x = 0) : start n < x := by
  have hx' : 0 < x := lt_of_not_ge fun h => (y_nonpos_arg n h).ne' hx
  by_contra! h
  have := y_near_zero n hx'.le h
  rw [hx] at this
  have : 0 < N n / 2 := by positivity
  linarith

/- The weight and shifted derivative cancel the square terms in the energy derivative,
   leaving a mixed term with coefficient R. -/
private def d (x : ℝ) : ℝ := (3 / 4) * x⁻¹ - 1 / 2
private def w (n : ℕ) (x : ℝ) : ℝ := v n x + d x * y n x
private def R (x : ℝ) : ℝ := 1 / 4 + (3 / 16) * (x⁻¹) ^ 2
private def weight (x : ℝ) : ℝ := exp (-x) * x * sqrt x
private def midEnergy (n : ℕ) (x : ℝ) : ℝ :=
  weight x * ((y n x) ^ 2 + (x / N n) * (w n x) ^ 2)

private theorem deriv_w (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (w n) ((1 / 2 - (5 / 4) * x⁻¹) * w n x + (R x - N n * x⁻¹) * y n x) x := by
  have hd := ((deriv_inv hx).const_mul (3 / 4 : ℝ)).sub_const (1 / 2)
  have hw := (deriv_v n hx).add (hd.mul (deriv_y n x))
  convert hw using 1 <;> first | rfl | (simp only [w, d, R, div_eq_mul_inv]; ring)

private theorem deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt weight (2 * d x * weight x) x := by
  have hd := (((hasDerivAt_id x).neg.exp).mul (hasDerivAt_id x)).mul
    (hasDerivAt_sqrt hx.ne')
  have hs : sqrt x ≠ 0 := (sqrt_pos.2 hx).ne'
  convert hd using 1 <;> try rfl
  simp only [d, weight, id, Pi.mul_apply, Pi.neg_apply]
  field_simp
  linear_combination 4 * (sq_sqrt hx.le)

private theorem deriv_midEnergy (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (midEnergy n)
      (weight x * (2 * (x / N n) * R x * y n x * w n x)) x := by
  have hd := (deriv_weight hx).mul
    (((deriv_y n x).pow 2).add
      (((hasDerivAt_id x).div_const (N n)).mul ((deriv_w n hx).pow 2)))
  have hN : N n ≠ 0 := by positivity
  convert hd using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id]
  rw [show v n x = w n x - d x * y n x by unfold w; ring]
  unfold d
  field_simp
  ring

private def g (n : ℕ) (x : ℝ) : ℝ :=
  x / 2 - (3 / (8 * sqrt (N n))) * (sqrt x)⁻¹

private theorem deriv_g (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g n) (1 / 2 + 3 / (16 * sqrt (N n) * (sqrt x) ^ 3)) x := by
  have hs : 0 < sqrt x := sqrt_pos.2 hx
  have hN : sqrt (N n) ≠ 0 := by positivity
  have hd := ((hasDerivAt_id x).div_const 2).sub
    (((hasDerivAt_sqrt hx.ne').inv hs.ne').const_mul (3 / (8 * sqrt (N n))))
  convert hd using 1 <;> try rfl
  field_simp
  ring

private theorem midEnergy_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ midEnergy n x := by
  unfold midEnergy weight
  positivity

private theorem weight_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ weight x := by
  unfold weight
  positivity

/- The derivative of g bounds the possible loss from the mixed term in the energy. -/
private theorem weightedEnergy_mono (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (fun x => exp (g n x) * midEnergy n x) (Ioc 0 3) := by
  apply monotone_energy (convex_Ioc 0 3)
    (fun x hx => ((deriv_g n hx.1).exp).mul (deriv_midEnergy n hx.1))
  intro x hx
  have hx' : 0 < x := hx.1
  have hN : 2 ≤ N n := by
    have := (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    dsimp [N]
    linarith
  have hs : 0 < sqrt x := sqrt_pos.2 hx'
  have hS : 0 < sqrt (N n) := by positivity
  let m := sqrt x / sqrt (N n)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hm2 : m ^ 2 = x / N n := by
    dsimp [m]
    rw [div_pow, sq_sqrt hx'.le, sq_sqrt (by positivity)]
  have hm' : m ≤ 2 := by
    dsimp [m]
    apply (div_le_iff₀ hS).2
    have h₁ := sqrt_le_sqrt (show x ≤ 4 from hx.2.trans (by norm_num))
    have h₂ := sqrt_le_sqrt (show 1 ≤ N n by linarith)
    rw [show sqrt 4 = 2 by norm_num] at h₁
    rw [sqrt_one] at h₂
    linarith
  have heq : m * R x = m / 4 + 3 / (16 * sqrt (N n) * (sqrt x) ^ 3) := by
    have h₁ := sq_sqrt hx'.le
    have h₂ : (sqrt x) ^ 4 = x ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h₁]
    unfold R m
    field_simp
    linear_combination 12 * h₂
  have hg : m * R x ≤ 1 / 2 + 3 / (16 * sqrt (N n) * (sqrt x) ^ 3) := by
    rw [heq]
    linarith
  have hR : 0 ≤ R x := by unfold R; positivity
  have hw0 := weight_nonneg hx'
  have hcross : 0 ≤ weight x * (2 * (x / N n) * R x * y n x * w n x) +
      (m * R x) * midEnergy n x := by
    unfold midEnergy
    rw [← hm2]
    calc
      _ = weight x * (m * R x) * (y n x + m * w n x) ^ 2 := by ring
      _ ≥ 0 := by positivity
  have hmid := midEnergy_nonneg n hx'
  have h := add_nonneg hcross (mul_nonneg (sub_nonneg.mpr hg) hmid)
  have hfinal := mul_nonneg (exp_pos (g n x)).le h
  linear_combination hfinal

private theorem start_pos (n : ℕ) : 0 < start n := by unfold start; positivity

private theorem start_le_one (n : ℕ) : start n ≤ 1 := by
  unfold start
  apply (div_le_iff₀ (by positivity)).2
  have hn : (0 : ℝ) ≤ n := by positivity
  change 1 ≤ 1 * (4 * ((n : ℝ) + 1))
  linarith

private theorem sqrt_start (n : ℕ) : sqrt (start n) = 1 / (2 * sqrt (N n)) := by
  unfold start
  rw [sqrt_div (by norm_num), sqrt_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private theorem midEnergy_start (n : ℕ) :
    exp (-1) * sqrt (N n) / 32 ≤ midEnergy n (start n) := by
  have hstart := start_pos n
  have hy := y_near_zero n hstart.le le_rfl
  have hy2 : (N n / 2) ^ 2 ≤ (y n (start n)) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hy _
  have hs : sqrt (N n) ≠ 0 := by positivity
  have hN : N n ≠ 0 := by positivity
  calc
    _ ≤ exp (-(start n)) * sqrt (N n) / 32 := by
      have h := exp_le_exp.mpr (neg_le_neg (start_le_one n))
      gcongr
    _ = weight (start n) * (N n / 2) ^ 2 := by
      rw [weight, sqrt_start, start]
      field_simp
      linear_combination 32 * (sq_sqrt (show 0 ≤ N n by positivity))
    _ ≤ weight (start n) * ((y n (start n)) ^ 2 + (start n / N n) * (w n (start n)) ^ 2) := by
      have hw := weight_nonneg hstart
      apply mul_le_mul_of_nonneg_left _ hw
      exact hy2.trans (le_add_of_nonneg_right (by positivity))
    _ = _ := rfl

private theorem midEnergy_bound (n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hx : start n ≤ x) (hx3 : x ≤ 3) :
    exp (-4) * sqrt (N n) / 32 ≤ midEnergy n x := by
  have hstart := start_pos n
  have hx0 := hstart.trans_le hx
  have hmono := weightedEnergy_mono n hn ⟨hstart, hx.trans hx3⟩ ⟨hx0, hx3⟩ hx
  have hs : sqrt (N n) ≠ 0 := by positivity
  have hg0 : g n (start n) = start n / 2 - 3 / 4 := by
    rw [g, sqrt_start]
    field_simp
    ring
  have hgx : g n x ≤ 3 / 2 := by
    unfold g
    have h : 0 ≤ 3 / (8 * sqrt (N n)) * (sqrt x)⁻¹ := by positivity
    linarith
  have hg : -3 ≤ g n (start n) - g n x := by
    rw [hg0]
    linarith
  have hbase := midEnergy_start n
  calc
    _ = exp (-3) * (exp (-1) * sqrt (N n) / 32) := by
      rw [show (-4 : ℝ) = -3 + -1 by norm_num, exp_add]
      ring
    _ ≤ exp (-3) * midEnergy n (start n) :=
      mul_le_mul_of_nonneg_left hbase (exp_pos _).le
    _ ≤ exp (g n (start n) - g n x) * midEnergy n (start n) :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hg) (midEnergy_nonneg n hstart)
    _ = (exp (g n (start n)) * midEnergy n (start n)) / exp (g n x) := by
      rw [exp_sub]
      ring
    _ ≤ midEnergy n x := (div_le_iff₀ (exp_pos _)).2 (by simpa [mul_comm] using hmono)

private def scale (x : ℝ) : ℝ := exp (-x) * x ^ 2 * sqrt x

private theorem scale_le {x : ℝ} (hx : 0 < x) (hx3 : x ≤ 3) :
    scale x ≤ 27 := by
  have h₁ : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h₂ : x ^ 2 ≤ 9 := by nlinarith
  have h₃ : sqrt x ≤ 3 := by
    have h := sqrt_le_sqrt (show x ≤ 9 by linarith)
    rwa [show sqrt 9 = 3 by norm_num] at h
  unfold scale
  calc
    _ ≤ (1 : ℝ) * 9 * 3 := by gcongr
    _ = _ := by norm_num

private theorem midEnergy_root (n : ℕ) {x : ℝ}
    (hx : 0 < x) (hx3 : x ≤ 3) (hr : y n x = 0) :
    midEnergy n x ≤ (216 / N n) * (v n x) ^ 2 := by
  have h := scale_le hx hx3
  calc
    _ = (scale x / N n) * (v n x) ^ 2 := by
      simp only [midEnergy, weight, scale, w, hr, mul_zero, add_zero]
      ring
    _ ≤ _ := by
      gcongr
      linarith

/- At the transition point, the weighted energy is controlled by the right flank energy. -/
private theorem midEnergy_at_three (n : ℕ) (hn : 1 ≤ n) :
    midEnergy n 3 ≤ (216 / N n) * rightEnergy n 3 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N n := by positivity
  have hr : rightEnergy n 3 =
      (v n 3) ^ 2 - (2 / 3) * y n 3 * v n 3 + ((n : ℝ) / 3) * (y n 3) ^ 2 := by
    unfold rightEnergy
    ring
  have hw : w n 3 = v n 3 - (1 / 4) * y n 3 := by norm_num [w, d]; ring
  have hb : (N n / 3) * (y n 3) ^ 2 + (w n 3) ^ 2 ≤ 8 * rightEnergy n 3 := by
    rw [hr, hw]
    dsimp [N]
    have hsq := sq_nonneg (v n 3 - y n 3 / 2)
    have hprod := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (y n 3))
    nlinarith only [hsq, hprod, sq_nonneg (v n 3), sq_nonneg (y n 3)]
  have he : 0 ≤ (N n / 3) * (y n 3) ^ 2 + (w n 3) ^ 2 := by positivity
  have hscale : 0 ≤ scale 3 / N n := by unfold scale; positivity
  calc
    _ = (scale 3 / N n) * ((N n / 3) * (y n 3) ^ 2 + (w n 3) ^ 2) := by
      unfold midEnergy weight scale
      field_simp
    _ ≤ (27 / N n) * ((N n / 3) * (y n 3) ^ 2 + (w n 3) ^ 2) := by
      gcongr
      exact scale_le (by norm_num) le_rfl
    _ ≤ (27 / N n) * (8 * rightEnergy n 3) := by gcongr
    _ = _ := by ring

private theorem K_le : K ≤ exp (-4) / (32 * 216) := by
  have he : exp (-3) * exp (-1) = exp (-4) := by
    rw [← exp_add]
    congr 1
    norm_num
  have h₁ : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  calc
    K = exp (-4) * exp (-1) / (4 * (9 * 4096)) := by
      unfold K
      rw [← he]
      ring
    _ ≤ exp (-4) * 1 / (4 * (9 * 4096)) := by gcongr
    _ ≤ _ := by
      have := exp_pos (-4)
      linarith

private theorem uniform (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hr : y n x = 0) :
    K * N n * sqrt (N n) ≤ (v n x) ^ 2 := by
  have hN : 0 < N n := by positivity
  have hx := root_gt_start n hr
  have hx0 := (start_pos n).trans hx
  have h : exp (-4) * sqrt (N n) / 32 ≤ (216 / N n) * (v n x) ^ 2 := by
    by_cases hx3 : x ≤ 3
    · exact (midEnergy_bound n hn hx.le hx3).trans (midEnergy_root n hx0 hx3 hr)
    · have h₃ : (3 : ℝ) ≤ x := le_of_not_ge hx3
      have hR := rightEnergy_mono n hn (le_refl (3 : ℝ)) h₃ h₃
      have hRx : rightEnergy n x = (v n x) ^ 2 := by simp [rightEnergy, hr]
      rw [hRx] at hR
      calc
        _ ≤ midEnergy n 3 := midEnergy_bound n hn
          ((start_le_one n).trans (by norm_num)) le_rfl
        _ ≤ (216 / N n) * rightEnergy n 3 := midEnergy_at_three n hn
        _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have heq : (216 / N n) * (v n x) ^ 2 = (216 * (v n x) ^ 2) / N n := by ring
  rw [heq] at h
  have h' := (le_div_iff₀ hN).mp h
  calc
    _ ≤ (exp (-4) / (32 * 216)) * N n * sqrt (N n) := by
      gcongr
      exact K_le
    _ ≤ _ := by linarith only [h']

end OMA.P_mo_109906

open OMA.S_mo_109906 OMA.P_mo_109906 in
theorem A2Anc.anc : type_of% @OMA.S_mo_109906.main := by
  refine ⟨?_, fun n hn => ⟨fun r hr => uniform n hn hr, ?_, ?_⟩⟩
  · unfold K
    positivity
  · intro a c ha hac hc hra hrc
    have h := leftEnergy_anti n ⟨ha, hac.trans hc⟩ ⟨ha.trans_le hac, hc⟩ hac
    have hs : (v n c) ^ 2 ≤ (v n a) ^ 2 := by
      simpa [leftEnergy, hra, hrc] using h
    exact abs_le_of_sq_le hs
  · intro a c ha hac hra hrc
    have h := rightEnergy_mono n hn ha (ha.trans hac) hac
    have hs : (v n a) ^ 2 ≤ (v n c) ^ 2 := by
      simpa [rightEnergy, hra, hrc] using h
    exact abs_le_of_sq_le hs

theorem OMA.solution : OMA.R_mo_109906_R1.H3 := by
  intro n hn
  exact (A2Anc.anc.2 n hn).2.1
