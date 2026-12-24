import OMAStatements.S_mo_320502
import Mathlib

-- Credit: @pankajarm
/-!
Disproof. Let `P = X^4 - 2X^3 + X - 1` (Pisot, root `β ≈ 1.8668`) and `A = X^3 - X^2 + 1`, which
has the real root `≈ -0.7549`. On `|z| = 1` one has
`|P|^2 - |A|^2 = 4 (1 - c) (1 + c) (2c - 1)^2 ≥ 0` with `c = Re z`. For `6 ∣ n` large the
polynomial `Q_n = X^n P - A` is the minimal polynomial of a Pisot number `β_n ∈ (1, 2)`:
* the maximum modulus principle for `A (z - β) / (P (1 - β z))` outside the disc gives
  `n |z - β|^2 ≤ 3` for every root `|z| > 1`, and a divided difference shows that there is only one;
* there is no root on the circle; a product-of-roots argument shows `Q_n = (minpoly β_n)^k`, and
  `Q_n(1) = -2` forces `k = 1`.
So `β_n → β` and the degree `n + 4` tends to infinity, but by the intermediate value theorem `Q_n`
has a real root in `(-0.8, -0.7)`.
-/

namespace X320502

lemma circ_PA (z : ℂ) (h : ‖z‖ = 1) :
    ‖z ^ 4 - 2 * z ^ 3 + z - 1‖ ^ 2 - ‖z ^ 3 - z ^ 2 + 1‖ ^ 2
      = 4 * (1 - z.re) * (1 + z.re) * (2 * z.re - 1) ^ 2 := by
  obtain ⟨a, b⟩ := z
  have h2 : a ^ 2 + b ^ 2 = 1 := by
    have := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [h, Complex.normSq_apply] at this
    simp only at this
    linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im]
  linear_combination (a ^ 6 - 4 * a ^ 5 + 3 * a ^ 4 * b ^ 2 + 4 * a ^ 4 - 8 * a ^ 3 * b ^ 2
    + 3 * a ^ 2 * b ^ 4 + 8 * a ^ 2 * b ^ 2 + 13 * a ^ 2 - 4 * a * b ^ 4 - 8 * a * b ^ 2 - 14 * a
    + b ^ 6 + 4 * b ^ 4 + 5 * b ^ 2 + 4) * h2

lemma circ_A (z : ℂ) (h : ‖z‖ = 1) : ‖1 - z + z ^ 3‖ = ‖z ^ 3 - z ^ 2 + 1‖ := by
  obtain ⟨a, b⟩ := z
  have h2 : a ^ 2 + b ^ 2 = 1 := by
    have := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [h, Complex.normSq_apply] at this
    simp only at this
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im]
  linear_combination (2 * a ^ 3 - 3 * a ^ 2 + 2 * a * b ^ 2 + 2 * a + b ^ 2) * h2

lemma circ_lin (s : ℝ) (z : ℂ) (h : ‖z‖ = 1) : ‖1 + s * z‖ = ‖z + s‖ := by
  obtain ⟨a, b⟩ := z
  have h2 : a ^ 2 + b ^ 2 = 1 := by
    have := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [h, Complex.normSq_apply] at this
    simp only at this
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im]
  linear_combination (s ^ 2 - 1) * h2

lemma circ_quad (t : ℝ) (z : ℂ) (h : ‖z‖ = 1) :
    ‖1 - z + t * z ^ 2‖ = ‖z ^ 2 - z + t‖ := by
  obtain ⟨a, b⟩ := z
  have h2 : a ^ 2 + b ^ 2 = 1 := by
    have := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [h, Complex.normSq_apply] at this
    simp only at this
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im]
  linear_combination (a ^ 2 * t ^ 2 - a ^ 2 - 2 * a * t + 2 * a + b ^ 2 * t ^ 2 - b ^ 2
    + t ^ 2 - 1) * h2

lemma quad_ne (t : ℝ) (ht : 1 / 2 < t) (ht1 : t < 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 - w + t * w ^ 2 ≠ 0 := by
  obtain ⟨a, b⟩ := w
  have h2 : a ^ 2 + b ^ 2 ≤ 1 := by
    have := Complex.sq_norm (⟨a, b⟩ : ℂ)
    rw [Complex.normSq_apply] at this
    simp only at this
    nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp [pow_succ, Complex.add_re, Complex.mul_re, Complex.mul_im] at hr hi
  have hb : b * (2 * t * a - 1) = 0 := by linear_combination hi
  rcases mul_eq_zero.1 hb with hb | hb
  · subst hb
    nlinarith [sq_nonneg (2 * t * a - 1)]
  · -- `t (a² + b²) = 1`
    have : t * (a ^ 2 + b ^ 2) = 1 := by linear_combination -hr + a * hb
    nlinarith

lemma factorP (β : ℝ) (hβ : β ^ 4 - 2 * β ^ 3 + β - 1 = 0) (z : ℂ) :
    z ^ 4 - 2 * z ^ 3 + z - 1
      = (z + ((β - 1 : ℝ) : ℂ)) * (z ^ 2 - z + ((β ^ 2 - β - 1 : ℝ) : ℂ)) * (z - β) := by
  have h : (β : ℂ) ^ 4 - 2 * (β : ℂ) ^ 3 + β - 1 = 0 := by exact_mod_cast hβ
  push_cast
  linear_combination h

/-- Maximum modulus: the Blaschke-type bound inside the disc. -/
lemma maxmod (β : ℝ) (hβ : β ^ 4 - 2 * β ^ 3 + β - 1 = 0) (h1 : 1.8 < β) (h2 : β < 1.9)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖w * (1 - w + w ^ 3)‖ ≤ ‖(1 + ((β - 1 : ℝ) : ℂ) * w)
      * (1 - w + ((β ^ 2 - β - 1 : ℝ) : ℂ) * w ^ 2) * (w - β)‖ := by
  have ht : 1 / 2 < β ^ 2 - β - 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (β ^ 2 - β - 1), sq_nonneg (β - 1.8)]
  have ht1 : β ^ 2 - β - 1 < 1 := by nlinarith
  have hne : ∀ v : ℂ, ‖v‖ ≤ 1 → (1 + ((β - 1 : ℝ) : ℂ) * v)
      * (1 - v + ((β ^ 2 - β - 1 : ℝ) : ℂ) * v ^ 2) * (v - β) ≠ 0 := by
    intro v hv
    refine mul_ne_zero (mul_ne_zero ?_ (quad_ne _ ht ht1 v hv)) ?_
    · intro h0
      have h3 : ((β - 1 : ℝ) : ℂ) * v = -1 := by linear_combination h0
      have h4 := congrArg norm h3
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_neg, norm_one] at h4
      nlinarith [norm_nonneg v]
    · intro h0
      have h3 : v = β := by linear_combination h0
      rw [h3, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hv
      linarith
  have key : ‖(w * (1 - w + w ^ 3)) / ((1 + ((β - 1 : ℝ) : ℂ) * w)
      * (1 - w + ((β ^ 2 - β - 1 : ℝ) : ℂ) * w ^ 2) * (w - β))‖ ≤ 1 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      (f := fun w : ℂ => (w * (1 - w + w ^ 3)) / ((1 + ((β - 1 : ℝ) : ℂ) * w)
      * (1 - w + ((β ^ 2 - β - 1 : ℝ) : ℂ) * w ^ 2) * (w - β))) Metric.isBounded_ball ?_ ?_ ?_
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ one_ne_zero]
      apply DifferentiableOn.div
      · fun_prop
      · fun_prop
      · intro v hv
        exact hne v (by simpa using hv)
    · intro v hv
      rw [frontier_ball _ one_ne_zero] at hv
      have hv1 : ‖v‖ = 1 := by simpa using hv
      rw [norm_div]
      apply div_le_one_of_le₀ _ (norm_nonneg _)
      rw [norm_mul, hv1, one_mul, circ_A v hv1, norm_mul, norm_mul, circ_lin _ v hv1,
        circ_quad _ v hv1, ← norm_mul, ← norm_mul, ← factorP β hβ]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have := circ_PA v hv1
      have hre := abs_le.1 (hv1 ▸ Complex.abs_re_le_norm v)
      have : 0 ≤ 4 * (1 - v.re) * (1 + v.re) * (2 * v.re - 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      linarith
    · rw [closure_ball _ one_ne_zero]
      simpa using hw
  rw [norm_div, div_le_one (norm_pos_iff.2 (hne w hw))] at key
  exact key

/-- The same bound outside the disc. -/
lemma outside (β : ℝ) (hβ : β ^ 4 - 2 * β ^ 3 + β - 1 = 0) (h1 : 1.8 < β) (h2 : β < 1.9)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖z ^ 3 - z ^ 2 + 1‖ ≤ ‖(z + ((β - 1 : ℝ) : ℂ)) * (z ^ 2 - z + ((β ^ 2 - β - 1 : ℝ) : ℂ))‖
      * ‖1 - β * z‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
    linarith
  have hw : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h := maxmod β hβ h1 h2 z⁻¹ hw
  have h3 := mul_le_mul_of_nonneg_left h (norm_nonneg (z ^ 4))
  rw [← norm_mul, ← norm_mul] at h3
  rw [← norm_mul]
  have e1 : z ^ 4 * (z⁻¹ * (1 - z⁻¹ + z⁻¹ ^ 3)) = z ^ 3 - z ^ 2 + 1 := by
    field_simp
  have e2 : z ^ 4 * ((1 + ((β - 1 : ℝ) : ℂ) * z⁻¹)
      * (1 - z⁻¹ + ((β ^ 2 - β - 1 : ℝ) : ℂ) * z⁻¹ ^ 2) * (z⁻¹ - β))
      = (z + ((β - 1 : ℝ) : ℂ)) * (z ^ 2 - z + ((β ^ 2 - β - 1 : ℝ) : ℂ)) * (1 - β * z) := by
    field_simp
  rwa [e1, e2] at h3

lemma ident_sq (β : ℝ) (z : ℂ) :
    ‖1 - β * z‖ ^ 2 = ‖z - β‖ ^ 2 + (β ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
  obtain ⟨a, b⟩ := z
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Any solution outside the closed disc is within `O(n^{-1/2})` of `β`. -/
lemma near (β : ℝ) (hβ : β ^ 4 - 2 * β ^ 3 + β - 1 = 0) (h1 : 1.8 < β) (h2 : β < 1.9)
    (n : ℕ) (z : ℂ) (hz : 1 < ‖z‖)
    (hQ : z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) = z ^ 3 - z ^ 2 + 1) :
    n * ‖z - β‖ ^ 2 ≤ 3 := by
  have ho := outside β hβ h1 h2 z hz.le
  rw [← hQ, factorP β hβ z, norm_mul, norm_mul _ (z - β), norm_pow] at ho
  set R := ‖(z + ((β - 1 : ℝ) : ℂ)) * (z ^ 2 - z + ((β ^ 2 - β - 1 : ℝ) : ℂ))‖ with hR
  have hRpos : 0 < R := by
    rcases (norm_nonneg _ : 0 ≤ R).lt_or_eq with h | h
    · exact h
    · exfalso
      have hP : z ^ 4 - 2 * z ^ 3 + z - 1 = 0 := by
        rw [factorP β hβ z, norm_eq_zero.1 h.symm, zero_mul]
      rw [hP, mul_zero] at hQ
      -- `P z = 0` and `A z = 0` are incompatible
      have h5 : z * (z ^ 2 - z) = -1 := by linear_combination -hQ
      have h6 : (z ^ 2 - z) ^ 2 - (z ^ 2 - z) - 1 = 0 := by linear_combination hP
      have h7 : z ^ 2 - z - 1 = 0 := by
        linear_combination (-z ^ 2) * h6 + (z * (z ^ 2 - z) - 1 - z) * h5
      have h8 : (1 : ℂ) = 0 := by linear_combination (z ^ 2 - z) * h7 - h6
      exact one_ne_zero h8
  have h3 : ‖z‖ ^ n * ‖z - β‖ ≤ ‖1 - β * z‖ := by
    have : R * (‖z‖ ^ n * ‖z - β‖) ≤ R * ‖1 - β * z‖ := by linarith
    exact le_of_mul_le_mul_left this hRpos
  have h4 : (‖z‖ ^ n * ‖z - β‖) ^ 2 ≤ ‖1 - β * z‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  rw [ident_sq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h4
  have h5 : 1 + n * (‖z‖ ^ 2 - 1) ≤ (‖z‖ ^ 2) ^ n := by
    have := one_add_mul_le_pow (a := ‖z‖ ^ 2 - 1) (by nlinarith) n
    simpa using this
  have h6 : 0 < ‖z‖ ^ 2 - 1 := by nlinarith
  have h7 : (‖z‖ ^ 2 - 1) * (n * ‖z - β‖ ^ 2) ≤ (‖z‖ ^ 2 - 1) * (β ^ 2 - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖z - β‖)]
  have h8 := le_of_mul_le_mul_left h7 h6
  nlinarith

/-- No solution on the unit circle when `n` is a multiple of `6`. -/
lemma not_circle (n : ℕ) (hn : 6 ∣ n) (z : ℂ) (hz : ‖z‖ = 1) :
    z ^ n * (z ^ 4 - 2 * z ^ 3 + z - 1) ≠ z ^ 3 - z ^ 2 + 1 := by
  intro hQ
  obtain ⟨k, rfl⟩ := hn
  have h := circ_PA z hz
  have h1 := congrArg norm hQ
  rw [norm_mul, norm_pow, hz, one_pow, one_mul] at h1
  rw [h1, sub_self] at h
  have him : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have h6 : z ^ 6 = 1 ∧ z ^ 4 - 2 * z ^ 3 + z - 1 ≠ z ^ 3 - z ^ 2 + 1 := by
    have h' : (1 - z.re) * (1 + z.re) * (2 * z.re - 1) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · have hi : z.im = 0 := by
        have : z.im ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rcases mul_eq_zero.1 h' with h' | h'
      · have : z = 1 := by
          apply Complex.ext <;> simp [hi]
          linarith
        subst this
        norm_num
      · have : z = -1 := by
          apply Complex.ext <;> simp [hi]
          linarith
        subst this
        norm_num
    · have hr : z.re = 1 / 2 := by
        have := pow_eq_zero_iff two_ne_zero |>.1 h'
        linarith
      have hq : z ^ 2 - z + 1 = 0 := by
        apply Complex.ext
        · simp [pow_succ, Complex.mul_re, hr]
          rw [hr] at him
          linarith
        · simp [pow_succ, Complex.mul_im, hr]
          ring
      refine ⟨by linear_combination (z ^ 4 + z ^ 3 - z - 1) * hq, fun h9 => ?_⟩
      have : z = 0 := by linear_combination h9 - (z ^ 2 - 2 * z - 2) * hq
      rw [this] at hz
      simp at hz
  rw [pow_mul, h6.1, one_pow, one_mul] at hQ
  exact h6.2 hQ

lemma pow_diff (q : ℝ) (hq : 0 ≤ q) (w v : ℂ) (hw : ‖w‖ ≤ q) (hv : ‖v‖ ≤ q) (n : ℕ) :
    ‖w ^ (n + 1) - v ^ (n + 1)‖ ≤ (n + 1) * q ^ n * ‖w - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : w ^ (n + 1 + 1) - v ^ (n + 1 + 1)
        = w * (w ^ (n + 1) - v ^ (n + 1)) + (w - v) * v ^ (n + 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖w‖ * ‖w ^ (n + 1) - v ^ (n + 1)‖ ≤ q * ((n + 1) * q ^ n * ‖w - v‖) :=
      mul_le_mul hw ih (norm_nonneg _) hq
    have h2 : ‖w - v‖ * ‖v‖ ^ (n + 1) ≤ ‖w - v‖ * q ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (norm_nonneg _)
    push_cast
    calc _ ≤ q * ((n + 1) * q ^ n * ‖w - v‖) + ‖w - v‖ * q ^ (n + 1) := add_le_add h1 h2
      _ = _ := by ring

/-- Local uniqueness near `β`. -/
lemma uniq (β : ℝ) (h1 : 1.8 < β) (h2 : β < 1.9)
    (n : ℕ) (hn : 16 * (3 / 5 : ℝ) ^ (n + 1) + 13 * ((n + 1) * (3 / 5 : ℝ) ^ n) < 1)
    (x y : ℂ) (hx : ‖x - β‖ ≤ 1 / 10) (hy : ‖y - β‖ ≤ 1 / 10)
    (hQx : x ^ (n + 1) * (x ^ 4 - 2 * x ^ 3 + x - 1) = x ^ 3 - x ^ 2 + 1)
    (hQy : y ^ (n + 1) * (y ^ 4 - 2 * y ^ 3 + y - 1) = y ^ 3 - y ^ 2 + 1) : x = y := by
  have hbn : ‖(β : ℂ)‖ = β := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have low : ∀ z : ℂ, ‖z - β‖ ≤ 1 / 10 → 1.7 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    intro z hz
    have a1 := norm_sub_norm_le (β : ℂ) z
    have a2 := norm_sub_norm_le z (β : ℂ)
    rw [norm_sub_rev, hbn] at a1
    rw [hbn] at a2
    constructor <;> linarith
  obtain ⟨hx1, hx2⟩ := low x hx
  obtain ⟨hy1, hy2⟩ := low y hy
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hxi : ‖x⁻¹‖ ≤ 3 / 5 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hyi : ‖y⁻¹‖ ≤ 3 / 5 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have ex : x ^ 4 - 2 * x ^ 3 + x - 1 = (x ^ 3 - x ^ 2 + 1) * x⁻¹ ^ (n + 1) := by
    rw [← hQx, inv_pow]
    field_simp
  have ey : y ^ 4 - 2 * y ^ 3 + y - 1 = (y ^ 3 - y ^ 2 + 1) * y⁻¹ ^ (n + 1) := by
    rw [← hQy, inv_pow]
    field_simp
  have e : (x - y) * ((x + y - 1) * (x ^ 2 - x + (y ^ 2 - y) - 1))
      = (x - y) * (x ^ 2 + x * y + y ^ 2 - (x + y)) * x⁻¹ ^ (n + 1)
        + (y ^ 3 - y ^ 2 + 1) * (x⁻¹ ^ (n + 1) - y⁻¹ ^ (n + 1)) := by
    linear_combination ex - ey
  have d1 : ‖x⁻¹ - y⁻¹‖ ≤ ‖x - y‖ := by
    have : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by field_simp
    rw [this, norm_mul, norm_mul, norm_sub_rev]
    have : ‖x⁻¹‖ * ‖y⁻¹‖ ≤ 1 := by nlinarith [norm_nonneg x⁻¹, norm_nonneg y⁻¹]
    exact mul_le_of_le_one_right (norm_nonneg _) this
  have d2 := (pow_diff (3 / 5) (by norm_num) x⁻¹ y⁻¹ hxi hyi n).trans
    (mul_le_mul_of_nonneg_left d1 (by positivity))
  have d3 : ‖y ^ 3 - y ^ 2 + 1‖ ≤ 13 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (y ^ 3) (y ^ 2)
    rw [norm_pow, norm_pow] at this
    have a3 : ‖y‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hy2 3
    have a4 : ‖y‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
    rw [norm_one]
    linarith
  have d4 : ‖x ^ 2 + x * y + y ^ 2 - (x + y)‖ ≤ 16 := by
    refine (norm_sub_le _ _).trans ?_
    have a0 := norm_add_le x y
    have a1 := norm_add_le (x ^ 2 + x * y) (y ^ 2)
    have a2 := norm_add_le (x ^ 2) (x * y)
    rw [norm_pow] at a1 a2
    rw [norm_mul] at a2
    have a3 : ‖x‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
    have a4 : ‖y‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
    have a5 : ‖x‖ * ‖y‖ ≤ 2 * 2 := mul_le_mul hx2 hy2 (norm_nonneg _) (by norm_num)
    linarith
  have d5 : ‖x⁻¹ ^ (n + 1)‖ ≤ (3 / 5 : ℝ) ^ (n + 1) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hxi _
  have up : ‖(x - y) * ((x + y - 1) * (x ^ 2 - x + (y ^ 2 - y) - 1))‖
      ≤ ‖x - y‖ * (16 * (3 / 5 : ℝ) ^ (n + 1) + 13 * ((n + 1) * (3 / 5 : ℝ) ^ n)) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have b1 : ‖x - y‖ * ‖x ^ 2 + x * y + y ^ 2 - (x + y)‖ * ‖x⁻¹ ^ (n + 1)‖
        ≤ ‖x - y‖ * 16 * (3 / 5 : ℝ) ^ (n + 1) := by gcongr
    have b2 : ‖y ^ 3 - y ^ 2 + 1‖ * ‖x⁻¹ ^ (n + 1) - y⁻¹ ^ (n + 1)‖
        ≤ 13 * ((n + 1) * (3 / 5) ^ n * ‖x - y‖) :=
      mul_le_mul d3 d2 (norm_nonneg _) (by norm_num)
    linarith
  -- lower bound for the divided difference
  have l1 : 1 ≤ ‖x + y - 1‖ := by
    have : x + y - 1 = ((2 * β - 1 : ℝ) : ℂ) - ((β - x) + (β - y)) := by push_cast; ring
    rw [this]
    have a1 := norm_sub_norm_le ((2 * β - 1 : ℝ) : ℂ) ((β - x) + (β - y))
    have a2 := norm_add_le ((β : ℂ) - x) (β - y)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at a1
    rw [norm_sub_rev, norm_sub_rev (β : ℂ) y] at a2
    linarith
  have l2 : ∀ z : ℂ, ‖z - β‖ ≤ 1 / 10 → ‖z ^ 2 - z - ((β ^ 2 - β : ℝ) : ℂ)‖ ≤ 3 / 10 := by
    intro z hz
    have : z ^ 2 - z - ((β ^ 2 - β : ℝ) : ℂ) = (z - β) * ((z - β) + ((2 * β - 1 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [this, norm_mul]
    have a1 := norm_add_le (z - β) ((2 * β - 1 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at a1
    have := mul_le_mul hz (a1.trans (show _ ≤ (3 : ℝ) by linarith)) (norm_nonneg _) (by norm_num)
    linarith
  have l3 : 1 ≤ ‖x ^ 2 - x + (y ^ 2 - y) - 1‖ := by
    have : x ^ 2 - x + (y ^ 2 - y) - 1 = ((2 * (β ^ 2 - β) - 1 : ℝ) : ℂ)
        + ((x ^ 2 - x - ((β ^ 2 - β : ℝ) : ℂ)) + (y ^ 2 - y - ((β ^ 2 - β : ℝ) : ℂ))) := by
      push_cast; ring
    rw [this]
    have a1 := norm_sub_le_norm_add ((2 * (β ^ 2 - β) - 1 : ℝ) : ℂ)
      ((x ^ 2 - x - ((β ^ 2 - β : ℝ) : ℂ)) + (y ^ 2 - y - ((β ^ 2 - β : ℝ) : ℂ)))
    have a2 := norm_add_le (x ^ 2 - x - ((β ^ 2 - β : ℝ) : ℂ)) (y ^ 2 - y - ((β ^ 2 - β : ℝ) : ℂ))
    have a3 : 1.8 < 2 * (β ^ 2 - β) - 1 := by nlinarith
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at a1
    linarith [l2 x hx, l2 y hy]
  rw [norm_mul, norm_mul] at up
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h9 := le_of_mul_le_mul_left up hpos
  nlinarith

end X320502

namespace X320502

open Polynomial Filter Topology

/-- The polynomial `X^n P - A`. -/
noncomputable def Q (n : ℕ) : ℤ[X] :=
  X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) - (X ^ 3 - X ^ 2 + 1)

lemma aeval_Q {S : Type*} [CommRing S] (n : ℕ) (x : S) :
    aeval x (Q n) = x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1) := by
  have h2 : aeval x (2 : ℤ[X]) = 2 := map_ofNat _ 2
  simp [Q, h2]

lemma degP : (X ^ 4 - 2 * X ^ 3 + X - 1 : ℤ[X]).natDegree = 4 := by compute_degree!

lemma monicP : (X ^ 4 - 2 * X ^ 3 + X - 1 : ℤ[X]).Monic := by monicity!

lemma degA : (X ^ 3 - X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!

lemma monic_nP (n : ℕ) : (X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) : ℤ[X]).Monic :=
  (monic_X_pow n).mul monicP

lemma deg_nP (n : ℕ) : (X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) : ℤ[X]).natDegree = n + 4 := by
  rw [(monic_X_pow n).natDegree_mul monicP, natDegree_X_pow, degP]

lemma deg_lt (n : ℕ) : (X ^ 3 - X ^ 2 + 1 : ℤ[X]).degree
    < (X ^ n * (X ^ 4 - 2 * X ^ 3 + X - 1) : ℤ[X]).degree := by
  apply degree_lt_degree
  rw [degA, deg_nP]
  omega

lemma monic_Q (n : ℕ) : (Q n).Monic := (monic_nP n).sub_of_left (deg_lt n)

lemma deg_Q (n : ℕ) : (Q n).natDegree = n + 4 := by
  rw [Q, natDegree_sub_eq_left_of_natDegree_lt, deg_nP]
  rw [degA, deg_nP]
  omega

lemma prod_lt (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ < 1) : s = 0 ∨ ‖s.prod‖ < 1 := by
  induction s using Multiset.induction with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    right
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) with h | h
    · simpa [h] using ha
    · nlinarith [norm_nonneg a, norm_nonneg s.prod]

/-- If all roots of `F` except `b` are in the open disc, and `F 0 = ±1`, then every monic
divisor of `F` is a power of the minimal polynomial of `b`. -/
lemma pow_of_dvd (F : ℤ[X]) (hF0 : IsUnit (F.coeff 0)) (b : ℝ) (hb : IsIntegral ℤ b)
    (hroot : ∀ z : ℂ, aeval z F = 0 → z ≠ b → ‖z‖ < 1) :
    ∀ d : ℕ, ∀ G : ℤ[X], G.Monic → G.natDegree ≤ d → G ∣ F → ∃ k : ℕ, G = minpoly ℤ b ^ k := by
  intro d
  induction d with
  | zero =>
    intro G hG hd _
    exact ⟨0, by rw [pow_zero]; exact hG.natDegree_eq_zero.1 (by omega)⟩
  | succ d ih =>
    intro G hG hd hdvd
    by_cases h0 : G.natDegree = 0
    · exact ⟨0, by rw [pow_zero]; exact hG.natDegree_eq_zero.1 h0⟩
    have hG0 : IsUnit (G.coeff 0) := by
      obtain ⟨H, rfl⟩ := hdvd
      rw [mul_coeff_zero] at hF0
      exact isUnit_of_mul_isUnit_left hF0
    have hm := hG.map (algebraMap ℤ ℂ)
    have hcard : (G.map (algebraMap ℤ ℂ)).roots.card = G.natDegree := by
      rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), hG.natDegree_map]
    have hprod : ‖(G.map (algebraMap ℤ ℂ)).roots.prod‖ = 1 := by
      have h1 := (IsAlgClosed.splits (G.map (algebraMap ℤ ℂ))).coeff_zero_eq_prod_roots_of_monic hm
      have h2 := congrArg norm h1
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, coeff_map] at h2
      rw [← h2]
      rcases Int.isUnit_iff.1 hG0 with h | h <;> simp [h]
    have hbG : aeval b G = 0 := by
      by_contra hne
      have hall : ∀ z ∈ (G.map (algebraMap ℤ ℂ)).roots, ‖z‖ < 1 := by
        intro z hz
        have hz0 : aeval z G = 0 := by
          have := (mem_roots hm.ne_zero).1 hz
          rwa [IsRoot, eval_map_algebraMap] at this
        refine hroot z ?_ ?_
        · obtain ⟨H, rfl⟩ := hdvd
          rw [map_mul, hz0, zero_mul]
        · rintro rfl
          apply hne
          have h3 : aeval ((algebraMap ℝ ℂ) b) G = 0 := hz0
          rw [aeval_algebraMap_apply] at h3
          exact (map_eq_zero _).1 h3
      rcases prod_lt _ hall with h | h
      · rw [h, Multiset.card_zero] at hcard
        exact h0 hcard.symm
      · linarith
    have hmin := minpoly.monic hb
    obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hb hbG
    have hHm : H.Monic := hmin.of_mul_monic_left (hH ▸ hG)
    have hdeg : G.natDegree = (minpoly ℤ b).natDegree + H.natDegree := by
      rw [hH, hmin.natDegree_mul hHm]
    have hpos := minpoly.natDegree_pos hb
    obtain ⟨k, hk⟩ := ih H hHm (by omega) ((Dvd.intro_left _ hH.symm).trans hdvd)
    exact ⟨k + 1, by rw [hH, hk, pow_succ']⟩

lemma minpoly_eq (n : ℕ) (hn : n ≠ 0) (b : ℝ) (hb : aeval b (Q n) = 0)
    (hroot : ∀ z : ℂ, aeval z (Q n) = 0 → z ≠ b → ‖z‖ < 1) : minpoly ℤ b = Q n := by
  have hbi : IsIntegral ℤ b := ⟨Q n, monic_Q n, hb⟩
  have hc : (Q n).coeff 0 = -1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [Q, hn]
  obtain ⟨k, hk⟩ := pow_of_dvd (Q n) (by rw [hc]; exact isUnit_one.neg) b hbi hroot _ (Q n)
    (monic_Q n) le_rfl dvd_rfl
  have h1 := congrArg (eval 1) hk
  have h2 : eval 1 (Q n) = -2 := by simp [Q]
  rw [h2, eval_pow] at h1
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · simp at h1
    · rfl
    · exfalso
      set a := eval 1 (minpoly ℤ b)
      have hd : a * a ∣ 2 := by
        rw [← Int.dvd_neg]
        exact ⟨a ^ k, by rw [h1]; ring⟩
      have hle : a.natAbs * a.natAbs ≤ 2 := by
        have := Int.natAbs_dvd_natAbs.2 hd
        rw [Int.natAbs_mul] at this
        exact Nat.le_of_dvd (by norm_num) this
      have ha : a.natAbs ≤ 1 := by nlinarith
      have h3 := congrArg Int.natAbs h1
      rw [Int.natAbs_pow] at h3
      have h4 : a.natAbs ^ (k + 1 + 1) ≤ 1 := pow_le_one₀ (by omega) ha
      rw [← h3] at h4
      norm_num at h4
  rw [hk, hk1, pow_one]

lemma exists_beta : ∃ β : ℝ, β ^ 4 - 2 * β ^ 3 + β - 1 = 0 ∧ 1.8 < β ∧ β < 1.9 := by
  have h := intermediate_value_Ioo (a := (1.8 : ℝ)) (b := 1.9) (by norm_num)
    (f := fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x - 1) (by fun_prop)
  obtain ⟨β, hβ, h0⟩ := h (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨β, h0, hβ.1, hβ.2⟩

lemma exists_root (n : ℕ) (hn : 3 ≤ n) : ∃ b : ℝ, b ∈ Set.Ioo 1 2 ∧ aeval b (Q n) = 0 := by
  have h := intermediate_value_Ioo (a := (1 : ℝ)) (b := 2) (by norm_num)
    (f := fun x : ℝ => x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1)) (by fun_prop)
  have h8 : (2 : ℝ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  obtain ⟨b, hb, h0⟩ := h (show (0 : ℝ) ∈ _ by
    constructor
    · norm_num
    · norm_num at h8 ⊢
      linarith)
  exact ⟨b, hb, by rw [aeval_Q]; exact h0⟩

/-- A real root in `(-0.8, -0.7)`. -/
lemma exists_small (n : ℕ) (hn : Even n) (h : 3 * (0.8 : ℝ) ^ n < 0.1) :
    ∃ c : ℝ, c ∈ Set.Ioo (-0.8) (-0.7) ∧ aeval c (Q n) = 0 := by
  have h7 : (0.7 : ℝ) ^ n ≤ 0.8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h7' : (0 : ℝ) ≤ 0.7 ^ n := by positivity
  have h8' : (0 : ℝ) ≤ 0.8 ^ n := by positivity
  have h' := intermediate_value_Ioo' (a := (-0.8 : ℝ)) (b := -0.7) (by norm_num)
    (f := fun x : ℝ => x ^ n * (x ^ 4 - 2 * x ^ 3 + x - 1) - (x ^ 3 - x ^ 2 + 1)) (by fun_prop)
  obtain ⟨b, hb, h0⟩ := h' (show (0 : ℝ) ∈ _ by
    constructor
    · simp only [hn.neg_pow]
      nlinarith
    · simp only [hn.neg_pow]
      nlinarith)
  exact ⟨b, hb, by rw [aeval_Q]; exact h0⟩

/-- Smallness conditions on the exponent. -/
def Good (n : ℕ) : Prop :=
  300 ≤ n ∧ 3 * (0.8 : ℝ) ^ (n + 1) < 0.1 ∧
    16 * (3 / 5 : ℝ) ^ (n + 1) + 13 * ((n + 1) * (3 / 5 : ℝ) ^ n) < 1

lemma good_eventually : ∀ᶠ n in atTop, Good n := by
  have t1 : Tendsto (fun n : ℕ => 3 * (0.8 : ℝ) ^ (n + 1)) atTop (𝓝 (3 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul 3
  have a1 : Tendsto (fun n : ℕ => (3 / 5 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have a2 : Tendsto (fun n : ℕ => (n : ℝ) * (3 / 5 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have t2 : Tendsto (fun n : ℕ => 16 * (3 / 5 : ℝ) ^ (n + 1)
      + 13 * ((n + 1) * (3 / 5 : ℝ) ^ n)) atTop (𝓝 (16 * 0 + 13 * (0 + 0))) := by
    refine ((a1.comp (tendsto_add_atTop_nat 1)).const_mul 16).add (Tendsto.const_mul 13 ?_)
    refine (a2.add a1).congr fun n => ?_
    ring
  filter_upwards [eventually_ge_atTop 300, t1.eventually_lt_const (by norm_num : 3 * 0 < (0.1 : ℝ)),
    t2.eventually_lt_const (by norm_num : 16 * 0 + 13 * (0 + 0) < (1 : ℝ))] with n h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Everything about a single exponent. -/
lemma single (β : ℝ) (hβ : β ^ 4 - 2 * β ^ 3 + β - 1 = 0) (h1 : 1.8 < β) (h2 : β < 1.9)
    (n : ℕ) (hg : Good n) (h6 : 6 ∣ n + 1) (b : ℝ) (hb : b ∈ Set.Ioo 1 2)
    (hbQ : aeval b (Q (n + 1)) = 0) :
    (∀ z : ℂ, aeval z (Q (n + 1)) = 0 → z ≠ b → ‖z‖ < 1) ∧
      ((n + 1 : ℕ) : ℝ) * (b - β) ^ 2 ≤ 3 := by
  obtain ⟨g1, _, g3⟩ := hg
  have hbC : aeval (b : ℂ) (Q (n + 1)) = 0 := by
    have : aeval ((algebraMap ℝ ℂ) b) (Q (n + 1)) = 0 := by
      rw [aeval_algebraMap_apply, hbQ, map_zero]
    exact this
  have nr : ∀ z : ℂ, 1 < ‖z‖ → aeval z (Q (n + 1)) = 0 →
      ((n + 1 : ℕ) : ℝ) * ‖z - β‖ ^ 2 ≤ 3 := by
    intro z hz hzQ
    rw [aeval_Q] at hzQ
    exact near β hβ h1 h2 (n + 1) z hz (sub_eq_zero.1 hzQ)
  have g1' : (300 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 300 ≤ n + 1)
  have cl : ∀ z : ℂ, 1 < ‖z‖ → aeval z (Q (n + 1)) = 0 → ‖z - β‖ ≤ 1 / 10 := by
    intro z hz hzQ
    have := nr z hz hzQ
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg ‖z - β‖]
  have hbn : 1 < ‖(b : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hb.1])]
    exact hb.1
  constructor
  · intro z hzQ hzb
    by_contra hcon
    push Not at hcon
    rcases hcon.lt_or_eq with h | h
    · apply hzb
      refine uniq β h1 h2 n g3 z b (cl z h hzQ) (cl b hbn hbC) ?_ ?_
      · rw [aeval_Q] at hzQ
        exact sub_eq_zero.1 hzQ
      · rw [aeval_Q] at hbC
        exact sub_eq_zero.1 hbC
    · rw [aeval_Q] at hzQ
      exact not_circle (n + 1) h6 z h.symm (sub_eq_zero.1 hzQ)
  · have := nr b hbn hbC
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this

/-- The counterexample sequence. -/
lemma counterexample : ∃ b : ℕ → ℝ, (∀ n, b n ∈ Set.Ioo 1 2) ∧
    (∃ L : ℝ, Tendsto b atTop (𝓝 L)) ∧
    (∀ n, IsIntegral ℤ (b n)) ∧
    (∀ n, ∀ z ∈ (minpoly ℤ (b n)).aroots ℂ, z ≠ (b n : ℂ) → ‖z‖ < 1) ∧
    Tendsto (fun n => (minpoly ℤ (b n)).natDegree) atTop atTop ∧
    ∀ n, ∃ z ∈ (minpoly ℤ (b n)).aroots ℂ, z ≠ (b n : ℂ) ∧ ‖z‖ < 0.8 := by
  obtain ⟨β, hβ, h1, h2⟩ := exists_beta
  obtain ⟨N, hN⟩ := eventually_atTop.1 good_eventually
  let e : ℕ → ℕ := fun k => 6 * (N + k) + 5
  have he : ∀ k, Good (e k) := fun k => hN _ (by simp only [e]; omega)
  have he6 : ∀ k, 6 ∣ e k + 1 := fun k => ⟨N + k + 1, by simp only [e]; ring⟩
  have hek : ∀ k, k ≤ e k := fun k => by simp only [e]; omega
  choose b hb hbQ using fun k => exists_root (e k + 1) (by simp only [e]; omega)
  have hs := fun k => single β hβ h1 h2 (e k) (he k) (he6 k) (b k) (hb k) (hbQ k)
  have hm : ∀ k, minpoly ℤ (b k) = Q (e k + 1) := fun k =>
    minpoly_eq (e k + 1) (Nat.succ_ne_zero _) (b k) (hbQ k) (hs k).1
  refine ⟨b, hb, ⟨β, ?_⟩, fun k => ⟨Q (e k + 1), monic_Q _, hbQ k⟩, ?_, ?_, ?_⟩
  · -- convergence
    have hsq : Tendsto (fun k => (b k - β) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k : ℕ => 3 / ((k : ℝ) + 1)) (fun k => sq_nonneg _) (fun k => ?_) ?_
      · rw [le_div_iff₀ (by positivity)]
        have h3 := (hs k).2
        have h4 : (k : ℝ) + 1 ≤ ((e k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (hek k)
        nlinarith [sq_nonneg (b k - β)]
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
        rw [mul_zero] at this
        exact this.congr fun k => by ring
    have h0 : Tendsto (fun k => b k - β) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h3 := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h3
      exact h3.congr fun k => Real.sqrt_sq_eq_abs _
    simpa using h0.add_const β
  · intro k z hz hzb
    rw [hm k, mem_aroots] at hz
    exact (hs k).1 z hz.2 hzb
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    rw [hm k, deg_Q]
    have := hek k
    simp only [id]
    omega
  · intro k
    obtain ⟨c, hc, hcQ⟩ := exists_small (e k + 1) ⟨3 * (N + k + 1), by simp only [e]; ring⟩ (he k).2.1
    refine ⟨(c : ℂ), ?_, ?_, ?_⟩
    · rw [hm k, mem_aroots]
      refine ⟨(monic_Q _).ne_zero, ?_⟩
      have : aeval ((algebraMap ℝ ℂ) c) (Q (e k + 1)) = 0 := by
        rw [aeval_algebraMap_apply, hcQ, map_zero]
      exact this
    · intro h
      have h' : c = b k := by exact_mod_cast h
      have := hc.2
      have := (hb k).1
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hc.1, hc.2]

end X320502

/-- The statement is false: `Q_n = X^n (X^4 - 2X^3 + X - 1) - (X^3 - X^2 + 1)`, `6 ∣ n`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320502.main) := by
  intro h
  obtain ⟨b, hb, hL, hi, hr, hd, hz⟩ := X320502.counterexample
  obtain ⟨n, hn⟩ := (h b (fun n => ⟨(hb n).1, hi n, hr n⟩) hb hL hd 0.2 (by norm_num)).exists
  obtain ⟨z, hzm, hzb, hzn⟩ := hz n
  have := hn z hzm hzb
  norm_num at this hzn
  linarith
