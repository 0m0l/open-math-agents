import OMAStatements.S_finance_cir_optimal_strong_rate

open OMA.S_finance_cir_optimal_strong_rate
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace CIR


set_option maxHeartbeats 4000000 in
/-- pointwise one-step inequality -/
lemma phi_step (h ξ y σ w z2 : ℝ) (hh : 0 < h) (hξ : 0 ≤ ξ) :
    √(((ξ - y) + σ * (√ξ - √y) * w + z2) ^ 2 + h ^ 2) ≤
      √((ξ - y) ^ 2 + h ^ 2) + (ξ - y) / √((ξ - y) ^ 2 + h ^ 2) * (σ * (√ξ - √y) * w + z2)
        + z2 ^ 2 / h + (6 * h * σ ^ 2 * w ^ 2 + 32 * σ ^ 4 * w ^ 4) / (ξ + h) := by
  set e := ξ - y with he
  set s := √ξ - √y with hs
  set z := σ * s * w with hz
  set r := √(e ^ 2 + h ^ 2) with hr
  set r1 := √((e + z) ^ 2 + h ^ 2) with hr1
  have r2 : r ^ 2 = e ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have r12 : r1 ^ 2 = (e + z) ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have rpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r1pos : 0 < r1 := Real.sqrt_pos.2 (by positivity)
  have rh : h ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg e])
  have re : |e| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg h])
  have r1h : h ≤ r1 := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (e + z)])
  have r1e : |e + z| ≤ r1 := Real.abs_le_sqrt (by nlinarith [sq_nonneg h])
  have hd : |r1 - r| ≤ |z| := by
    have h1 : (r1 - r) * (r1 + r) = z * ((e + z) + e) := by nlinarith
    have h2 : |r1 - r| * (r1 + r) = |z| * |(e + z) + e| := by
      rw [← abs_of_pos (show 0 < r1 + r by positivity), ← abs_mul, h1, abs_mul]
    have h3 : |(e + z) + e| ≤ r1 + r := (abs_add_le _ _).trans (add_le_add r1e re)
    by_contra hc
    push Not at hc
    have : |z| * |(e + z) + e| ≤ |z| * (r1 + r) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [mul_lt_mul_of_pos_right hc (show 0 < r1 + r by positivity)]
  -- first: bound with z only
  have A : r1 ≤ r + e / r * z + z ^ 2 * h ^ 2 / r ^ 3 + 16 * z ^ 4 / r ^ 3 := by
    by_cases hc : r / 2 ≤ r + e / r * z
    · set R := r + e / r * z with hR
      have Rpos : 0 < R := by linarith [half_pos rpos]
      have h1 : r1 ^ 2 - R ^ 2 = z ^ 2 * h ^ 2 / r ^ 2 := by
        rw [r12, hR]; field_simp; nlinarith
      have h2 : r1 ≤ R + z ^ 2 * h ^ 2 / r ^ 2 / (2 * R) := by
        have : 0 ≤ (r1 - R) ^ 2 := sq_nonneg _
        rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
        nlinarith
      have h3 : z ^ 2 * h ^ 2 / r ^ 2 / (2 * R) ≤ z ^ 2 * h ^ 2 / r ^ 3 := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : r ^ 2 * r ≤ r ^ 2 * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      have h4 : 0 ≤ 16 * z ^ 4 / r ^ 3 := by positivity
      linarith
    · push Not at hc
      have h0 : |e / r * z| ≤ |z| := by
        rw [abs_mul, abs_div, abs_of_pos rpos]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one rpos).2 re)
      have h1 : r / 2 ≤ |z| := by linarith [neg_abs_le (e / r * z)]
      have h2 : r1 ≤ r + |z| := by linarith [le_abs_self (r1 - r)]
      have h3 : 2 * |z| ≤ 16 * z ^ 4 / r ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have : r ^ 3 ≤ (2 * |z|) ^ 3 := pow_le_pow_left₀ rpos.le (by linarith) 3
        have h5 : z ^ 4 = |z| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
        rw [h5]
        nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg z)]
      have h4 : 0 ≤ z ^ 2 * h ^ 2 / r ^ 3 := by positivity
      linarith [neg_abs_le (e / r * z)]
  -- second: add z2
  have B : √((e + z + z2) ^ 2 + h ^ 2) ≤ r1 + (e + z) / r1 * z2 + z2 ^ 2 / (2 * h) := by
    have hnn : 0 ≤ r1 + (e + z) / r1 * z2 + z2 ^ 2 / (2 * r1) := by
      have : r1 + (e + z) / r1 * z2 + z2 ^ 2 / (2 * r1) =
          (r1 ^ 2 + (e + z + z2) ^ 2 + h ^ 2) / (2 * r1) := by
        field_simp; nlinarith
      rw [this]; positivity
    have h1 : √((e + z + z2) ^ 2 + h ^ 2) ≤ r1 + (e + z) / r1 * z2 + z2 ^ 2 / (2 * r1) := by
      rw [Real.sqrt_le_left hnn]
      have h5 : r1 + (e + z) / r1 * z2 + z2 ^ 2 / (2 * r1) =
          (r1 ^ 2 + ((e + z + z2) ^ 2 + h ^ 2)) / (2 * r1) := by
        field_simp; nlinarith
      rw [h5, div_pow, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r1 ^ 2 - ((e + z + z2) ^ 2 + h ^ 2))]
    have h2 : z2 ^ 2 / (2 * r1) ≤ z2 ^ 2 / (2 * h) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  have D : |(e + z) / r1 - e / r| ≤ 2 * |z| / r := by
    have : (e + z) / r1 - e / r = ((e + z) / r1 * (r - r1) + z) / r := by field_simp; ring
    rw [this, abs_div, abs_of_pos rpos]
    gcongr
    calc _ ≤ |(e + z) / r1 * (r - r1)| + |z| := abs_add_le _ _
      _ ≤ 1 * |z| + |z| := by
          rw [abs_mul, abs_div, abs_of_pos r1pos, abs_sub_comm r r1]
          gcongr
          exact (div_le_one r1pos).2 r1e
      _ = _ := by ring
  have E : ((e + z) / r1 - e / r) * z2 ≤ 2 * h * z ^ 2 / r ^ 2 + z2 ^ 2 / (2 * h) := by
    set d := (e + z) / r1 - e / r
    have h1 : d ^ 2 ≤ (2 * |z| / r) ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) D 2
    have h2 : (2 * |z| / r) ^ 2 = 4 * (z ^ 2 / r ^ 2) := by rw [div_pow, mul_pow, sq_abs]; ring
    have h3 : d * z2 ≤ h * d ^ 2 / 2 + z2 ^ 2 / (2 * h) := by
      have : 0 ≤ (h * d - z2) ^ 2 / (2 * h) := by positivity
      have h4 : (h * d - z2) ^ 2 / (2 * h) = h * d ^ 2 / 2 + z2 ^ 2 / (2 * h) - d * z2 := by
        field_simp; ring
      linarith
    have h5 : 2 * h * z ^ 2 / r ^ 2 = h * (4 * (z ^ 2 / r ^ 2)) / 2 := by ring
    rw [h5]
    have := mul_le_mul_of_nonneg_left (h1.trans h2.le) hh.le
    linarith
  -- weights
  have s1 : s ^ 2 ≤ |e| := by
    rcases le_total 0 y with hy | hy
    · have h1 : e = s * (√ξ + √y) := by
        rw [he, hs]; nlinarith [Real.sq_sqrt hξ, Real.sq_sqrt hy]
      rw [h1, abs_mul, abs_of_nonneg (show 0 ≤ √ξ + √y by positivity), ← sq_abs, sq]
      gcongr
      rw [hs, abs_le]; constructor <;> linarith [Real.sqrt_nonneg ξ, Real.sqrt_nonneg y]
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hy, sub_zero, Real.sq_sqrt hξ]
      exact le_trans (by linarith) (le_abs_self e)
  have s2 : ξ * s ^ 2 ≤ e ^ 2 := by
    rcases le_total 0 y with hy | hy
    · have h1 : e = s * (√ξ + √y) := by
        rw [he, hs]; nlinarith [Real.sq_sqrt hξ, Real.sq_sqrt hy]
      have h2 : ξ ≤ (√ξ + √y) ^ 2 := by
        nlinarith [Real.sq_sqrt hξ, Real.sqrt_nonneg ξ, Real.sqrt_nonneg y,
          mul_nonneg (Real.sqrt_nonneg ξ) (Real.sqrt_nonneg y)]
      rw [h1, mul_pow, mul_comm]
      gcongr
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hy, sub_zero, Real.sq_sqrt hξ]
      nlinarith
  have hζ : 0 < ξ + h := by linarith
  have K1 : (ξ + h) * s ^ 2 ≤ 2 * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left s1 hh.le, mul_le_mul rh re (abs_nonneg e) rpos.le]
  have K2 : (ξ + h) * s ^ 4 ≤ 2 * r ^ 3 := by
    have h1 : s ^ 2 ≤ r := s1.trans re
    have : (ξ + h) * s ^ 2 * s ^ 2 ≤ 2 * r ^ 2 * r :=
      mul_le_mul K1 h1 (by positivity) (by positivity)
    nlinarith
  have F1 : z ^ 2 / r ^ 2 ≤ 2 * σ ^ 2 * w ^ 2 / (ξ + h) := by
    rw [div_le_div_iff₀ (by positivity) hζ, hz]
    nlinarith [mul_le_mul_of_nonneg_left K1 (show 0 ≤ σ ^ 2 * w ^ 2 by positivity)]
  have F2 : z ^ 4 / r ^ 3 ≤ 2 * σ ^ 4 * w ^ 4 / (ξ + h) := by
    rw [div_le_div_iff₀ (by positivity) hζ, hz]
    nlinarith [mul_le_mul_of_nonneg_left K2 (show 0 ≤ σ ^ 4 * w ^ 4 by positivity)]
  have F3 : z ^ 2 * h ^ 2 / r ^ 3 ≤ h * (z ^ 2 / r ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left rh (show 0 ≤ z ^ 2 * h * r ^ 2 by positivity)]
  have G : (6 * h * σ ^ 2 * w ^ 2 + 32 * σ ^ 4 * w ^ 4) / (ξ + h) =
      3 * h * (2 * σ ^ 2 * w ^ 2 / (ξ + h)) + 16 * (2 * σ ^ 4 * w ^ 4 / (ξ + h)) := by ring
  have G1 := mul_le_mul_of_nonneg_left F1 hh.le
  have H1 : 2 * h * z ^ 2 / r ^ 2 = 2 * (h * (z ^ 2 / r ^ 2)) := by ring
  have H2 : 16 * z ^ 4 / r ^ 3 = 16 * (z ^ 4 / r ^ 3) := by ring
  have H3 : z2 ^ 2 / h = z2 ^ 2 / (2 * h) + z2 ^ 2 / (2 * h) := by field_simp; ring
  rw [G, H3]
  have H4 : ((e + z) / r1 - e / r) * z2 = (e + z) / r1 * z2 - e / r * z2 := by ring
  have H5 : e / r * (z + z2) = e / r * z + e / r * z2 := by ring
  rw [H5]
  linarith



/-- lower Taylor bound for `y ^ p`. -/
lemma rpow_lower (p κ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hκ : p * (1 - p) / 2 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y →
      1 + p * (y - 1) - κ * (y - 1) ^ 2 - C * (y - 1) ^ 4 ≤ y ^ p := by
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  -- choose r0
  have hcont : ContinuousAt (fun y : ℝ => p * (1 - p) * y ^ (p - 2)) 1 := by
    apply ContinuousAt.mul continuousAt_const
    exact Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  have hlt : (fun y : ℝ => p * (1 - p) * y ^ (p - 2)) 1 < 2 * κ := by simp; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const hlt)
  set r0 := min (r / 2) (1 / 2) with hr0
  have r0pos : 0 < r0 := by positivity
  have r0le : r0 ≤ 1 / 2 := min_le_right _ _
  have r0r : r0 < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hκ0 : 0 < κ := by linarith
  refine ⟨3 / r0 ^ 4, by positivity, fun y hy => ?_⟩
  by_cases hc : |y - 1| < r0
  · -- Taylor
    have hD : Convex ℝ (Set.Ioo (1 - r0) (1 + r0)) := convex_Ioo _ _
    set f : ℝ → ℝ := fun y => y ^ p - 1 - p * (y - 1) + κ * (y - 1) ^ 2 with hf
    set f' : ℝ → ℝ := fun y => p * y ^ (p - 1) - p + 2 * κ * (y - 1) with hf'
    have d1 : ∀ z ∈ Set.Ioo (1 - r0) (1 + r0), HasDerivAt f (f' z) z := by
      intro z hz
      have hz0 : z ≠ 0 := by have := hz.1; intro h; linarith
      have h1 := Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inl hz0)
      have h2 := ((h1.sub_const 1).fun_sub (((hasDerivAt_id' z).sub_const 1).const_mul p)).fun_add
        ((((hasDerivAt_id' z).sub_const 1).fun_pow 2).const_mul κ)
      refine h2.congr_deriv ?_
      simp only [hf', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have d2 : ∀ z ∈ Set.Ioo (1 - r0) (1 + r0),
        HasDerivAt f' (p * ((p - 1) * z ^ (p - 2)) + 2 * κ) z := by
      intro z hz
      have hz0 : z ≠ 0 := by have := hz.1; intro h; linarith
      have h1 := Real.hasDerivAt_rpow_const (x := z) (p := p - 1) (Or.inl hz0)
      have h2 := ((h1.const_mul p).sub_const p).fun_add
        (((hasDerivAt_id' z).sub_const 1).const_mul (2 * κ))
      refine h2.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    have mono : MonotoneOn f' (Set.Ioo (1 - r0) (1 + r0)) := by
      apply monotoneOn_of_deriv_nonneg hD
      · exact fun z hz => (d2 z hz).continuousAt.continuousWithinAt
      · rw [interior_Ioo]; exact fun z hz => (d2 z hz).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]; intro z hz
        rw [(d2 z hz).deriv]
        have : dist z 1 < r := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
        have := hball this
        nlinarith
    have hmem1 : (1 : ℝ) ∈ Set.Ioo (1 - r0) (1 + r0) := by constructor <;> linarith
    have f'1 : f' 1 = 0 := by simp [hf']
    have hy' : y ∈ Set.Ioo (1 - r0) (1 + r0) := by
      rw [abs_lt] at hc; constructor <;> linarith [hc.1, hc.2]
    have h1 : f 1 ≤ f y := by
      rcases lt_trichotomy y 1 with h | h | h
      · have sub : ∀ z ∈ Set.Icc y 1, z ∈ Set.Ioo (1 - r0) (1 + r0) :=
          fun z hz => ⟨lt_of_lt_of_le hy'.1 hz.1, lt_of_le_of_lt hz.2 hmem1.2⟩
        obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' h
          (fun z hz => (d1 z (sub z hz)).continuousAt.continuousWithinAt)
          (fun z hz => d1 z (sub z ⟨hz.1.le, hz.2.le⟩))
        have h3 := mono (sub c ⟨hc1.1.le, hc1.2.le⟩) hmem1 hc1.2.le
        rw [f'1, hc2, div_le_iff₀ (by linarith)] at h3
        linarith
      · rw [h]
      · have sub : ∀ z ∈ Set.Icc 1 y, z ∈ Set.Ioo (1 - r0) (1 + r0) :=
          fun z hz => ⟨lt_of_lt_of_le hmem1.1 hz.1, lt_of_le_of_lt hz.2 hy'.2⟩
        obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' h
          (fun z hz => (d1 z (sub z hz)).continuousAt.continuousWithinAt)
          (fun z hz => d1 z (sub z ⟨hz.1.le, hz.2.le⟩))
        have h3 := mono hmem1 (sub c ⟨hc1.1.le, hc1.2.le⟩) hc1.1.le
        rw [f'1, hc2, le_div_iff₀ (by linarith)] at h3
        linarith
    have h2 : 0 ≤ 3 / r0 ^ 4 * (y - 1) ^ 4 := by positivity
    simp only [hf] at h1
    simp at h1
    linarith
  · push Not at hc
    have h0 : 0 ≤ y ^ p := Real.rpow_nonneg hy _
    have h1 : r0 ^ 4 ≤ (y - 1) ^ 4 := by
      have := pow_le_pow_left₀ r0pos.le hc 4
      rwa [← abs_pow, abs_of_nonneg (show 0 ≤ (y - 1) ^ 4 by positivity)] at this
    have h2 : 1 + p * (y - 1) ≤ 3 / r0 ^ 4 * (y - 1) ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      set t := |y - 1|
      have ht : y - 1 ≤ t := le_abs_self _
      have h3 : 1 + p * (y - 1) ≤ 1 + t := by nlinarith [abs_nonneg (y - 1)]
      have h4 : (y - 1) ^ 4 = t ^ 4 := by
        rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
      rw [h4]
      have ht0 : 0 < t := lt_of_lt_of_le r0pos hc
      have h5 : r0 ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ r0pos.le hc 4
      have h6 : t * r0 ^ 4 ≤ t ^ 4 := by
        have : r0 ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ r0pos.le hc 3
        have h7 : r0 ^ 4 ≤ r0 ^ 3 := by nlinarith [pow_pos r0pos 3]
        have h8 := mul_le_mul_of_nonneg_left (h7.trans this) ht0.le
        calc t * r0 ^ 4 ≤ t * t ^ 3 := h8
          _ = t ^ 4 := by ring
      nlinarith [pow_pos r0pos 4]
    nlinarith [sq_nonneg (y - 1)]

/-- Gaussian moments -/
lemma gauss_moments (v : ℝ≥0) :
    (∫ x, x ^ 1 ∂gaussianReal 0 v = 0) ∧ (∫ x, x ^ 2 ∂gaussianReal 0 v = v) ∧
    (∫ x, x ^ 3 ∂gaussianReal 0 v = 0) ∧ (∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2) := by
  have key : ∀ n : ℕ, ∫ x, x ^ n ∂gaussianReal 0 v
      = iteratedDeriv n (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 := by
    intro n
    have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) n
    rw [mgf_id_gaussianReal] at h
    simp only [zero_mul, zero_add] at h
    rw [h]; simp
  set E : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2) with hE
  have dE : ∀ t, HasDerivAt E (v * t * E t) t := by
    intro t
    have := (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2).exp
    refine this.congr_deriv ?_
    simp [hE]; ring
  have e1 : deriv E = fun t => v * t * E t := funext fun t => (dE t).deriv
  have e2 : deriv (fun t => v * t * E t) = fun t => (v + v ^ 2 * t ^ 2) * E t := by
    funext t
    have := (((hasDerivAt_id' t).const_mul (v : ℝ)).mul (dE t)).deriv
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · ring
  have e3 : deriv (fun t => (v + v ^ 2 * t ^ 2) * E t)
      = fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * E t := by
    funext t
    have := ((((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)).mul (dE t)).deriv
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp; ring
  have e4 : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * E t)
      = fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * E t := by
    funext t
    have := ((((hasDerivAt_id' t).const_mul (3 * (v : ℝ) ^ 2)).add
      ((hasDerivAt_pow 3 t).const_mul ((v : ℝ) ^ 3))).mul (dE t)).deriv
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, iteratedDeriv_one, e1]; simp
  · rw [key, iteratedDeriv_succ, iteratedDeriv_one, e1, e2]; simp [hE]
  · rw [key, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, e3]; simp
  · rw [key, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      e1, e2, e3, e4]; simp [hE]


/-- `Y` is a.s. a Borel functional of the path of `W` up to time `u`. -/
def Past {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0)
    (Y : Ω → ℝ) : Prop :=
  ∃ g : (Set.Iic u → ℝ) → ℝ, Measurable g ∧ Y =ᵐ[P] fun ω => g fun r => W r ω

section past
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {u v : ℝ≥0}
  {Y Z : Ω → ℝ}

lemma Past.mono (h : Past P W u Y) (huv : u ≤ v) : Past P W v Y := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨fun f => g fun r => f ⟨r, le_trans r.2 huv⟩,
    hg.comp (measurable_pi_lambda _ fun r => measurable_pi_apply _), h⟩

lemma Past.const (c : ℝ) : Past P W u (fun _ => c) := ⟨fun _ => c, measurable_const, ae_eq_rfl⟩

lemma Past.path (h : v ≤ u) : Past P W u (W v) :=
  ⟨fun f => f ⟨v, h⟩, measurable_pi_apply _, ae_eq_rfl⟩

lemma Past.congr (h : Past P W u Y) (hY : Z =ᵐ[P] Y) : Past P W u Z := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, hY.trans h⟩

lemma Past.nat {Y : ℕ → Ω → ℝ} (h : ∀ n, Past P W u (Y n)) {F : (ℕ → ℝ) → ℝ}
    (hF : Measurable F) : Past P W u (fun ω => F fun n => Y n ω) := by
  choose g hg h using h
  refine ⟨fun f => F fun n => g n f, hF.comp (measurable_pi_lambda _ hg), ?_⟩
  filter_upwards [ae_all_iff.2 h] with ω hω
  congr 1; funext n; exact hω n

lemma Past.comp (h : Past P W u Y) {F : ℝ → ℝ} (hF : Measurable F) :
    Past P W u (fun ω => F (Y ω)) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun f => F (g f), hF.comp hg, ?_⟩
  filter_upwards [h] with ω hω
  rw [hω]

lemma Past.comp2 (h : Past P W u Y) (h' : Past P W u Z) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Past P W u (fun ω => F (Y ω, Z ω)) := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  refine ⟨fun f => F (g f, g' f), hF.comp (hg.prodMk hg'), ?_⟩
  filter_upwards [h, h'] with ω hω hω'
  rw [hω, hω']

lemma Past.add (h : Past P W u Y) (h' : Past P W u Z) : Past P W u (fun ω => Y ω + Z ω) :=
  h.comp2 h' (F := fun p => p.1 + p.2) (by fun_prop)
lemma Past.sub (h : Past P W u Y) (h' : Past P W u Z) : Past P W u (fun ω => Y ω - Z ω) :=
  h.comp2 h' (F := fun p => p.1 - p.2) (by fun_prop)
lemma Past.mul (h : Past P W u Y) (h' : Past P W u Z) : Past P W u (fun ω => Y ω * Z ω) :=
  h.comp2 h' (F := fun p => p.1 * p.2) (by fun_prop)
lemma Past.cmul (c : ℝ) (h : Past P W u Y) : Past P W u (fun ω => c * Y ω) :=
  (Past.const c).mul h
lemma Past.pow (h : Past P W u Y) (n : ℕ) : Past P W u (fun ω => Y ω ^ n) :=
  h.comp (F := fun x => x ^ n) (by fun_prop)

lemma Past.aesm (hWm : ∀ t, Measurable (W t)) (h : Past P W u Y) :
    AEStronglyMeasurable Y P := by
  obtain ⟨g, hg, h⟩ := h
  exact ((hg.comp (measurable_pi_lambda _ fun r => hWm r)).aestronglyMeasurable).congr h.symm

lemma Past.indep (hW : IsBrownianReal W P) (h : Past P W u Y) (huv : u ≤ v) :
    IndepFun Y (fun ω => W v ω - W u ω) P := by
  obtain ⟨g, hg, h⟩ := h
  have h1 := (hW.toIsPreBrownianReal.indepFun_shift u).symm
  have h2 := h1.comp hg (measurable_pi_apply (v - u))
  refine h2.congr h.symm ?_
  filter_upwards with ω
  simp [add_tsub_cancel_of_le huv]

lemma incr_law (hW : IsBrownianReal W P) (huv : u ≤ v) :
    HasLaw (fun ω => W v ω - W u ω) (gaussianReal 0 (v - u)) P := by
  have h := hW.toIsPreBrownianReal.hasLaw_sub v u
  have e : nndist v.1 u.1 = v - u := by
    ext
    rw [coe_nndist, NNReal.coe_sub huv, Real.dist_eq, abs_of_nonneg]
    · rfl
    · exact sub_nonneg.2 huv
  rw [e] at h
  exact h

/-- integration of a polynomial in an increment with past coefficients -/
lemma poly4 (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P) (huv : u ≤ v)
    {A0 A1 A2 A3 A4 : Ω → ℝ}
    (p1 : Past P W u A1) (p2 : Past P W u A2)
    (p3 : Past P W u A3) (p4 : Past P W u A4)
    (i0 : Integrable A0 P) (i1 : Integrable A1 P) (i2 : Integrable A2 P)
    (i3 : Integrable A3 P) (i4 : Integrable A4 P) :
    Integrable (fun ω => A0 ω + A1 ω * (W v ω - W u ω) + A2 ω * (W v ω - W u ω) ^ 2
      + A3 ω * (W v ω - W u ω) ^ 3 + A4 ω * (W v ω - W u ω) ^ 4) P ∧
    ∫ ω, (A0 ω + A1 ω * (W v ω - W u ω) + A2 ω * (W v ω - W u ω) ^ 2
      + A3 ω * (W v ω - W u ω) ^ 3 + A4 ω * (W v ω - W u ω) ^ 4) ∂P =
      ∫ ω, A0 ω ∂P + ((v : ℝ) - u) * ∫ ω, A2 ω ∂P + 3 * ((v : ℝ) - u) ^ 2 * ∫ ω, A4 ω ∂P := by
  have hl := incr_law hW huv
  have hm : Measurable (fun ω => W v ω - W u ω) := (hWm v).sub (hWm u)
  have hint : ∀ n : ℕ, Integrable (fun ω => (W v ω - W u ω) ^ n) P := by
    intro n
    have h1 : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 (v - u)) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := v - u) (n : ℝ≥0)).integrable_norm_pow' 
      refine this.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
    rw [← hl.map_eq] at h1
    have hp : Measurable fun x : ℝ => x ^ n := by fun_prop
    exact (integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable).1 h1
  have hval : ∀ n : ℕ, ∫ ω, (W v ω - W u ω) ^ n ∂P = ∫ x, x ^ n ∂gaussianReal 0 (v - u) := by
    intro n
    rw [← hl.map_eq, integral_map hm.aemeasurable (by fun_prop)]
  have hmul : ∀ (n : ℕ) (A : Ω → ℝ), Past P W u A → Integrable A P →
      Integrable (fun ω => A ω * (W v ω - W u ω) ^ n) P ∧
      ∫ ω, A ω * (W v ω - W u ω) ^ n ∂P =
        (∫ ω, A ω ∂P) * ∫ x, x ^ n ∂gaussianReal 0 (v - u) := by
    intro n A hA iA
    have hi : IndepFun A (fun ω => (W v ω - W u ω) ^ n) P :=
      (hA.indep hW huv).comp measurable_id (show Measurable fun x : ℝ => x ^ n by fun_prop)
    refine ⟨hi.integrable_mul iA (hint n), ?_⟩
    rw [← hval]
    exact hi.integral_mul_eq_mul_integral iA.1 (hint n).1
  obtain ⟨m1, m2, m3, m4⟩ := gauss_moments (v - u)
  have h1 := hmul 1 A1 p1 i1
  have h2 := hmul 2 A2 p2 i2
  have h3 := hmul 3 A3 p3 i3
  have h4 := hmul 4 A4 p4 i4
  rw [m1] at h1
  rw [m2] at h2
  rw [m3] at h3
  rw [m4] at h4
  simp only [pow_one] at h1
  have j1 := i0.add h1.1
  have j2 := j1.add h2.1
  have j3 := j2.add h3.1
  refine ⟨j3.add h4.1, ?_⟩
  have e4 := integral_add j3 h4.1
  have e3 := integral_add j2 h3.1
  have e2 := integral_add j1 h2.1
  have e1 := integral_add i0 h1.1
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [e4, e3, e2, e1, h1.2, h2.2, h3.2, h4.2, NNReal.coe_sub huv]
  ring

end past


section disc
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma int_of_le {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : Integrable g P)
    (h : ∀ ω, |f ω| ≤ g ω) : Integrable f P :=
  hg.mono' hf (ae_of_all _ h)

omit [IsProbabilityMeasure P] in
lemma int_Z {Z f : Ω → ℝ} {B : ℝ} (hZ : AEStronglyMeasurable Z P) (hB : ∀ ω, |Z ω| ≤ B)
    (hf : Integrable f P) : Integrable (fun ω => Z ω * f ω) P := by
  refine int_of_le (hZ.mul hf.1) (hf.norm.const_mul B) fun ω => ?_
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB ω) (abs_nonneg _)

lemma pow4_bound (x y : ℝ) (i j : ℕ) (h : i + j = 4) : |x ^ i * y ^ j| ≤ x ^ 4 + y ^ 4 := by
  rw [abs_mul, abs_pow, abs_pow]
  have hx : x ^ 4 = |x| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  have hy : y ^ 4 = |y| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  rw [hx, hy]
  rcases le_total |x| |y| with hc | hc
  · calc |x| ^ i * |y| ^ j ≤ |y| ^ i * |y| ^ j := by gcongr
      _ = |y| ^ 4 := by rw [← pow_add, h]
      _ ≤ _ := by linarith [pow_nonneg (abs_nonneg x) 4]
  · calc |x| ^ i * |y| ^ j ≤ |x| ^ i * |x| ^ j := by gcongr
      _ = |x| ^ 4 := by rw [← pow_add, h]
      _ ≤ _ := by linarith [pow_nonneg (abs_nonneg y) 4]

/-- discrete stochastic sums -/
def Sm (W : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (H : ℕ → Ω → ℝ) (c δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (H k ω * (W (u (k + 1)) ω - W (u k) ω) +
    c * ((W (u (k + 1)) ω - W (u k) ω) ^ 2 - δ))

variable {u : ℕ → ℝ≥0} {H : ℕ → Ω → ℝ} {c δ : ℝ}

omit [MeasurableSpace Ω] in
lemma Sm_succ (n : ℕ) (ω : Ω) : Sm W u H c δ (n + 1) ω = Sm W u H c δ n ω +
    (H n ω * (W (u (n + 1)) ω - W (u n) ω) + c * ((W (u (n + 1)) ω - W (u n) ω) ^ 2 - δ)) := by
  simp [Sm, Finset.sum_range_succ]

omit [IsProbabilityMeasure P] in
lemma Sm_past (hu : ∀ k, u k ≤ u (k + 1)) (hH : ∀ k, Past P W (u k) (H k)) (n : ℕ) :
    Past P W (u n) (Sm W u H c δ n) := by
  induction n with
  | zero => exact (Past.const 0).congr (ae_of_all _ fun ω => by simp [Sm])
  | succ n ih =>
    have hd : Past P W (u (n + 1)) (fun ω => W (u (n + 1)) ω - W (u n) ω) :=
      (Past.path le_rfl).sub (Past.path (hu n))
    have := (ih.mono (hu n)).add ((((hH n).mono (hu n)).mul hd).add
      (((hd.pow 2).sub (Past.const δ)).cmul c))
    exact this.congr (ae_of_all _ fun ω => Sm_succ n ω)

lemma Sm_two (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (hu : ∀ k, u k ≤ u (k + 1)) (hδ : ∀ k, (u (k + 1) : ℝ) - u k = δ)
    (hH : ∀ k, Past P W (u k) (H k)) (hH2 : ∀ k, Integrable (fun ω => H k ω ^ 2) P) (n : ℕ) :
    Integrable (fun ω => Sm W u H c δ n ω ^ 2) P ∧
    ∀ (Z : Ω → ℝ) (B : ℝ), Past P W (u 0) Z → (∀ ω, |Z ω| ≤ B) →
      ∫ ω, Z ω * Sm W u H c δ n ω ∂P = 0 ∧
      ∫ ω, Z ω * Sm W u H c δ n ω ^ 2 ∂P =
        ∑ k ∈ Finset.range n, (δ * ∫ ω, Z ω * H k ω ^ 2 ∂P + 2 * c ^ 2 * δ ^ 2 * ∫ ω, Z ω ∂P) := by
  induction n with
  | zero => simp [Sm]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have pS := Sm_past (c := c) (δ := δ) hu hH n
    have mS := pS.aesm hWm
    have mH := (hH n).aesm hWm
    have lS : MemLp (fun ω => Sm W u H c δ n ω - c * δ) 2 P :=
      ((memLp_two_iff_integrable_sq mS).2 ih1).sub (memLp_const _)
    have lH : MemLp (H n) 2 P := (memLp_two_iff_integrable_sq mH).2 (hH2 n)
    have pS' : Past P W (u n) (fun ω => Sm W u H c δ n ω - c * δ) := pS.sub (Past.const _)
    have iS := lS.integrable (by norm_num)
    have iS0 : Integrable (Sm W u H c δ n) P :=
      ((memLp_two_iff_integrable_sq mS).2 ih1).integrable (by norm_num)
    have iH := lH.integrable (by norm_num)
    have iSS : Integrable (fun ω => (Sm W u H c δ n ω - c * δ) ^ 2) P := lS.integrable_sq
    have iSH : Integrable (fun ω => (Sm W u H c δ n ω - c * δ) * H n ω) P := lS.integrable_mul lH
    have mono0 : u 0 ≤ u n := monotone_nat_of_le_succ hu (Nat.zero_le n)
    have main : ∀ (Z : Ω → ℝ) (B : ℝ), Past P W (u 0) Z → (∀ ω, |Z ω| ≤ B) →
        Integrable (fun ω => Z ω * Sm W u H c δ (n + 1) ω ^ 2) P ∧
        ∫ ω, Z ω * Sm W u H c δ (n + 1) ω ^ 2 ∂P = ∫ ω, Z ω * Sm W u H c δ n ω ^ 2 ∂P +
          (δ * ∫ ω, Z ω * H n ω ^ 2 ∂P + 2 * c ^ 2 * δ ^ 2 * ∫ ω, Z ω ∂P) ∧
        ∫ ω, Z ω * Sm W u H c δ (n + 1) ω ∂P = ∫ ω, Z ω * Sm W u H c δ n ω ∂P := by
      intro Z B pZ hB
      have mZ := pZ.aesm hWm
      have pZn := pZ.mono mono0
      have iZ : Integrable Z P := int_of_le mZ (integrable_const B) hB
      have j0 := int_Z mZ hB iSS
      have j1 := (int_Z mZ hB iSH).const_mul 2
      have j2 := (int_Z mZ hB (hH2 n)).add ((int_Z mZ hB iS).const_mul (2 * c))
      have j3 := (int_Z mZ hB iH).const_mul (2 * c)
      have j4 := iZ.const_mul (c ^ 2)
      have q := poly4 hWm hW (hu n)
        ((pZn.mul (pS'.mul (hH n))).cmul 2)
        ((pZn.mul ((hH n).pow 2)).add ((pZn.mul pS').cmul (2 * c)))
        ((pZn.mul (hH n)).cmul (2 * c)) (pZn.cmul (c ^ 2)) j0 j1 j2 j3 j4
      rw [hδ n] at q
      have e : ∀ ω, Z ω * Sm W u H c δ (n + 1) ω ^ 2 = Z ω * (Sm W u H c δ n ω - c * δ) ^ 2
          + 2 * (Z ω * ((Sm W u H c δ n ω - c * δ) * H n ω)) * (W (u (n + 1)) ω - W (u n) ω)
          + (Z ω * H n ω ^ 2 + 2 * c * (Z ω * (Sm W u H c δ n ω - c * δ))) *
            (W (u (n + 1)) ω - W (u n) ω) ^ 2
          + 2 * c * (Z ω * H n ω) * (W (u (n + 1)) ω - W (u n) ω) ^ 3
          + c ^ 2 * Z ω * (W (u (n + 1)) ω - W (u n) ω) ^ 4 := by
        intro ω; rw [Sm_succ]; ring
      refine ⟨q.1.congr (ae_of_all _ fun ω => (e ω).symm), ?_, ?_⟩
      · rw [integral_congr_ae (ae_of_all _ e)]
        refine q.2.trans ?_
        have r1 : ∫ ω, Z ω * (Sm W u H c δ n ω - c * δ) ^ 2 ∂P =
            ∫ ω, Z ω * Sm W u H c δ n ω ^ 2 ∂P - 2 * (c * δ) * ∫ ω, Z ω * Sm W u H c δ n ω ∂P
              + (c * δ) ^ 2 * ∫ ω, Z ω ∂P := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_sub, ← integral_add]
          · congr 1; funext ω; ring
          · exact (int_Z mZ hB ih1).sub ((int_Z mZ hB iS0).const_mul _)
          · exact iZ.const_mul _
          · exact int_Z mZ hB ih1
          · exact (int_Z mZ hB iS0).const_mul _
        have r2 : ∫ ω, (Z ω * H n ω ^ 2 + 2 * c * (Z ω * (Sm W u H c δ n ω - c * δ))) ∂P =
            ∫ ω, Z ω * H n ω ^ 2 ∂P + 2 * c * (∫ ω, Z ω * Sm W u H c δ n ω ∂P
              - c * δ * ∫ ω, Z ω ∂P) := by
          rw [integral_add (int_Z mZ hB (hH2 n)) ((int_Z mZ hB iS).const_mul (2 * c)),
            integral_const_mul]
          congr 2
          rw [← integral_const_mul, ← integral_sub (int_Z mZ hB iS0) (iZ.const_mul _)]
          congr 1; funext ω; ring
        rw [r1, r2, integral_const_mul]
        ring
      · have q := poly4 hWm hW (hu n) (pZn.mul (hH n)) (pZn.cmul c) (Past.const 0) (Past.const 0)
          (int_Z mZ hB iS) (int_Z mZ hB iH) (iZ.const_mul c) (integrable_const 0)
          (integrable_const 0)
        rw [hδ n] at q
        have e : ∀ ω, Z ω * Sm W u H c δ (n + 1) ω = Z ω * (Sm W u H c δ n ω - c * δ)
          + (Z ω * H n ω) * (W (u (n + 1)) ω - W (u n) ω)
          + (c * Z ω) * (W (u (n + 1)) ω - W (u n) ω) ^ 2
          + 0 * (W (u (n + 1)) ω - W (u n) ω) ^ 3
          + 0 * (W (u (n + 1)) ω - W (u n) ω) ^ 4 := by
          intro ω; rw [Sm_succ]; ring
        rw [integral_congr_ae (ae_of_all _ e)]
        refine q.2.trans ?_
        have r1 : ∫ ω, Z ω * (Sm W u H c δ n ω - c * δ) ∂P =
            ∫ ω, Z ω * Sm W u H c δ n ω ∂P - c * δ * ∫ ω, Z ω ∂P := by
          rw [← integral_const_mul, ← integral_sub (int_Z mZ hB iS0) (iZ.const_mul _)]
          congr 1; funext ω; ring
        rw [r1, integral_const_mul]
        simp; ring
    refine ⟨?_, fun Z B pZ hB => ?_⟩
    · have := (main (fun _ => 1) 1 (Past.const 1) (by simp)).1
      simpa using this
    · obtain ⟨_, m2, m3⟩ := main Z B pZ hB
      obtain ⟨n1, n2⟩ := ih2 Z B pZ hB
      exact ⟨by rw [m3, n1], by rw [m2, n2, Finset.sum_range_succ]⟩

lemma Sm_four (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (hu : ∀ k, u k ≤ u (k + 1)) (hδ : ∀ k, (u (k + 1) : ℝ) - u k = δ) (hδ0 : 0 < δ)
    (hH : ∀ k, Past P W (u k) (H k)) (hH4 : ∀ k, Integrable (fun ω => H k ω ^ 4) P) (n : ℕ) :
    Integrable (fun ω => Sm W u H 0 δ n ω ^ 4) P ∧
    ∀ (Z : Ω → ℝ) (B K : ℝ), Past P W (u 0) Z → (∀ ω, |Z ω| ≤ B) → (∀ ω, 0 ≤ Z ω) →
      (∀ k < n, ∫ ω, Z ω * H k ω ^ 4 ∂P ≤ K) → 0 ≤ K →
      ∫ ω, Z ω * Sm W u H 0 δ n ω ^ 4 ∂P ≤ 9 * (n * δ) ^ 2 * K := by
  induction n with
  | zero => simp [Sm]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have pS := Sm_past (c := 0) (δ := δ) hu hH n
    have mS := pS.aesm hWm
    have mH := (hH n).aesm hWm
    have iP : ∀ i j : ℕ, i + j = 4 →
        Integrable (fun ω => Sm W u H 0 δ n ω ^ i * H n ω ^ j) P := fun i j hij =>
      int_of_le ((mS.pow i).mul (mH.pow j)) (ih1.add (hH4 n)) fun ω => pow4_bound _ _ i j hij
    have mono0 : u 0 ≤ u n := monotone_nat_of_le_succ hu (Nat.zero_le n)
    have main : ∀ (Z : Ω → ℝ) (B : ℝ), Past P W (u 0) Z → (∀ ω, |Z ω| ≤ B) →
        Integrable (fun ω => Z ω * Sm W u H 0 δ (n + 1) ω ^ 4) P ∧
        ∫ ω, Z ω * Sm W u H 0 δ (n + 1) ω ^ 4 ∂P = ∫ ω, Z ω * Sm W u H 0 δ n ω ^ 4 ∂P +
          δ * (6 * ∫ ω, Z ω * (Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2) ∂P) +
          3 * δ ^ 2 * ∫ ω, Z ω * H n ω ^ 4 ∂P := by
      intro Z B pZ hB
      have mZ := pZ.aesm hWm
      have pZn := pZ.mono mono0
      have q := poly4 hWm hW (hu n)
        ((pZn.mul ((pS.pow 3).mul ((hH n).pow 1))).cmul 4)
        ((pZn.mul ((pS.pow 2).mul ((hH n).pow 2))).cmul 6)
        ((pZn.mul ((pS.pow 1).mul ((hH n).pow 3))).cmul 4)
        (pZn.mul ((hH n).pow 4))
        (int_Z mZ hB ih1) ((int_Z mZ hB (iP 3 1 rfl)).const_mul 4)
        ((int_Z mZ hB (iP 2 2 rfl)).const_mul 6) ((int_Z mZ hB (iP 1 3 rfl)).const_mul 4)
        (int_Z mZ hB (hH4 n))
      rw [hδ n] at q
      have e : ∀ ω, Z ω * Sm W u H 0 δ (n + 1) ω ^ 4 = Z ω * Sm W u H 0 δ n ω ^ 4
          + 4 * (Z ω * (Sm W u H 0 δ n ω ^ 3 * H n ω ^ 1)) * (W (u (n + 1)) ω - W (u n) ω)
          + 6 * (Z ω * (Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2)) * (W (u (n + 1)) ω - W (u n) ω) ^ 2
          + 4 * (Z ω * (Sm W u H 0 δ n ω ^ 1 * H n ω ^ 3)) * (W (u (n + 1)) ω - W (u n) ω) ^ 3
          + Z ω * H n ω ^ 4 * (W (u (n + 1)) ω - W (u n) ω) ^ 4 := by
        intro ω; rw [Sm_succ]; ring
      refine ⟨q.1.congr (ae_of_all _ fun ω => (e ω).symm), ?_⟩
      rw [integral_congr_ae (ae_of_all _ e)]
      refine q.2.trans ?_
      rw [integral_const_mul]
    refine ⟨?_, fun Z B K pZ hB hZ0 hK hK0 => ?_⟩
    · have := (main (fun _ => 1) 1 (Past.const 1) (by simp)).1
      simpa using this
    · rw [(main Z B pZ hB).2]
      have mZ := pZ.aesm hWm
      have a1 := ih2 Z B K pZ hB hZ0 (fun k hk => hK k (by omega)) hK0
      have a2 := hK n (by omega)
      have a3 : ∫ ω, Z ω * (Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2) ∂P ≤ 3 * (n * δ) * K := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Sm]
        set l : ℝ := 3 * (n * δ) with hl
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have lpos : 0 < l := by positivity
        have b1 : ∫ ω, Z ω * (Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2) ∂P ≤
            ∫ ω, (1 / (2 * l) * (Z ω * Sm W u H 0 δ n ω ^ 4) + l / 2 * (Z ω * H n ω ^ 4)) ∂P := by
          refine integral_mono (int_Z mZ hB (iP 2 2 rfl))
            (((int_Z mZ hB ih1).const_mul _).add ((int_Z mZ hB (hH4 n)).const_mul _)) fun ω => ?_
          have : Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2 ≤
              1 / (2 * l) * Sm W u H 0 δ n ω ^ 4 + l / 2 * H n ω ^ 4 := by
            have h1 : 0 ≤ (Sm W u H 0 δ n ω ^ 2 - l * H n ω ^ 2) ^ 2 / (2 * l) := by positivity
            have h2 : (Sm W u H 0 δ n ω ^ 2 - l * H n ω ^ 2) ^ 2 / (2 * l) =
              1 / (2 * l) * Sm W u H 0 δ n ω ^ 4 + l / 2 * H n ω ^ 4
                - Sm W u H 0 δ n ω ^ 2 * H n ω ^ 2 := by field_simp; ring
            linarith
          have := mul_le_mul_of_nonneg_left this (hZ0 ω)
          simp only
          linarith
        rw [integral_add ((int_Z mZ hB ih1).const_mul _) ((int_Z mZ hB (hH4 n)).const_mul _),
          integral_const_mul, integral_const_mul] at b1
        have b2 : 1 / (2 * l) * ∫ ω, Z ω * Sm W u H 0 δ n ω ^ 4 ∂P ≤
            1 / (2 * l) * (l ^ 2 * K) := by
          refine mul_le_mul_of_nonneg_left (a1.trans (le_of_eq ?_)) (by positivity)
          rw [hl]; ring
        have b3 : 1 / (2 * l) * (l ^ 2 * K) = l / 2 * K := by field_simp
        have b4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ l / 2 by positivity)
        linarith
      have c1 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ δ * 6 by positivity)
      have c2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 3 * δ ^ 2 by positivity)
      push_cast
      nlinarith [mul_nonneg (sq_nonneg δ) hK0]

end disc


section lim
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

lemma fatou {S : ℕ → Ω → ℝ} {I : Ω → ℝ} (hS : TendstoInMeasure P S atTop I)
    {F : Ω → ℝ → ℝ} (hF : ∀ ω, Continuous (F ω)) (h0 : ∀ ω x, 0 ≤ F ω x)
    (hint : ∀ n, Integrable (fun ω => F ω (S n ω)) P) {b : ℕ → ℝ} {B : ℝ}
    (hb : Tendsto b atTop (𝓝 B)) (hle : ∀ n, ∫ ω, F ω (S n ω) ∂P ≤ b n) :
    Integrable (fun ω => F ω (I ω)) P ∧ ∫ ω, F ω (I ω) ∂P ≤ B := by
  obtain ⟨ns, hns, hae⟩ := hS.exists_seq_tendsto_ae
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun i => F ω (S (ns i) ω)) atTop (𝓝 (F ω (I ω))) := by
    filter_upwards [hae] with ω hω
    exact ((hF ω).tendsto _).comp hω
  have hm : AEStronglyMeasurable (fun ω => F ω (I ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hint (ns i)).1) hae'
  have hB0 : 0 ≤ B := ge_of_tendsto' hb fun n => (integral_nonneg fun ω => h0 ω _).trans (hle n)
  have key : ∫⁻ ω, ENNReal.ofReal (F ω (I ω)) ∂P ≤ ENNReal.ofReal B := by
    calc ∫⁻ ω, ENNReal.ofReal (F ω (I ω)) ∂P
        = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (F ω (S (ns i) ω))) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae'] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (F ω (S (ns i) ω)) ∂P) atTop :=
          lintegral_liminf_le' fun i => (hint (ns i)).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun i => ENNReal.ofReal (b (ns i))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint (ns i)) (ae_of_all _ fun ω => h0 ω _)]
          exact ENNReal.ofReal_le_ofReal (hle _)
      _ = ENNReal.ofReal B :=
          ((ENNReal.continuous_ofReal.tendsto _).comp (hb.comp hns.tendsto_atTop)).liminf_eq
  have hi : Integrable (fun ω => F ω (I ω)) P := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => h0 ω _)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h0 ω _) hm]
  exact ENNReal.toReal_le_of_le_ofReal hB0 key

lemma mean_zero {S : ℕ → Ω → ℝ} {I : Ω → ℝ} (hS : TendstoInMeasure P S atTop I)
    {V : Ω → ℝ → ℝ} (hV : ∀ ω, Continuous (V ω))
    (hm : ∀ n, AEStronglyMeasurable (fun ω => V ω (S n ω)) P)
    (hint : ∀ n, Integrable (fun ω => V ω (S n ω) ^ 2) P) {K : ℝ}
    (hle : ∀ n, ∫ ω, V ω (S n ω) ^ 2 ∂P ≤ K) (h0 : ∀ n, ∫ ω, V ω (S n ω) ∂P = 0) :
    Integrable (fun ω => V ω (I ω)) P ∧ ∫ ω, V ω (I ω) ∂P = 0 := by
  obtain ⟨ns, hns, hae⟩ := hS.exists_seq_tendsto_ae
  have hmI : AEStronglyMeasurable (fun ω => V ω (I ω)) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun i => hm (ns i)) ?_
    filter_upwards [hae] with ω hω
    exact ((hV ω).tendsto _).comp hω
  have i1 : ∀ n, Integrable (fun ω => V ω (S n ω)) P := fun n =>
    ((memLp_two_iff_integrable_sq (hm n)).2 (hint n)).integrable (by norm_num)
  have h2 := (fatou hS (F := fun ω x => V ω x ^ 2) (fun ω => (hV ω).pow 2)
    (fun ω x => sq_nonneg _) hint tendsto_const_nhds hle).1
  have j1 : Integrable (fun ω => V ω (I ω)) P :=
    ((memLp_two_iff_integrable_sq hmI).2 h2).integrable (by norm_num)
  refine ⟨j1, ?_⟩
  set m := ∫ ω, V ω (I ω) ∂P with hmdef
  have key : ∀ l : ℝ, 2 * l * m ≤ l ^ 2 * K := by
    intro l
    have e : ∀ (f : Ω → ℝ), Integrable f P → Integrable (fun ω => f ω ^ 2) P →
        Integrable (fun ω => (1 + l * f ω) ^ 2) P ∧
        ∫ ω, (1 + l * f ω) ^ 2 ∂P = 1 + 2 * l * ∫ ω, f ω ∂P + l ^ 2 * ∫ ω, f ω ^ 2 ∂P := by
      intro f hf hf2
      have e1 : (fun ω => (1 + l * f ω) ^ 2) = fun ω => 1 + 2 * l * f ω + l ^ 2 * f ω ^ 2 := by
        funext ω; ring
      have a1 : Integrable (fun ω => 1 + 2 * l * f ω) P :=
        (integrable_const 1).add (hf.const_mul _)
      rw [e1]
      refine ⟨a1.add (hf2.const_mul _), ?_⟩
      rw [integral_add a1 (hf2.const_mul _), integral_add (integrable_const 1) (hf.const_mul _),
        integral_const_mul, integral_const_mul]
      simp
    have := (fatou hS (F := fun ω x => (1 + l * V ω x) ^ 2)
      (fun ω => (continuous_const.add (continuous_const.mul (hV ω))).pow 2)
      (fun ω x => sq_nonneg _) (fun n => (e _ (i1 n) (hint n)).1)
      (tendsto_const_nhds (x := 1 + l ^ 2 * K)) (fun n => by
        rw [(e _ (i1 n) (hint n)).2, h0 n]
        nlinarith [mul_le_mul_of_nonneg_left (hle n) (sq_nonneg l)])).2
    rw [(e _ j1 h2).2] at this
    have h3 : 0 ≤ l ^ 2 * ∫ ω, V ω (I ω) ^ 2 ∂P :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)
    linarith
  have hK : 0 < |K| + 1 := by positivity
  have k1 := key (m / (|K| + 1))
  have k2 : (m / (|K| + 1)) ^ 2 * K ≤ (m / (|K| + 1)) ^ 2 * (|K| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) (sq_nonneg _)
  have k3 : (m / (|K| + 1)) ^ 2 * (|K| + 1) = m / (|K| + 1) * m := by field_simp
  have k4 : m / (|K| + 1) * m ≤ 0 := by nlinarith
  have k5 : m / (|K| + 1) * m = m ^ 2 / (|K| + 1) := by ring
  rw [k5] at k4
  have k6 : m ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd k4 (not_le.2 (by positivity))
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm k6 (sq_nonneg _))

/-- uniform grid -/
noncomputable def gr (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 := s + k * ((t - s) / (n + 1))

lemma gr_facts {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    (∀ k, gr s t n k ≤ gr s t n (k + 1)) ∧
    (∀ k, (gr s t n (k + 1) : ℝ) - gr s t n k = ((t : ℝ) - s) / (n + 1)) ∧
    gr s t n 0 = s ∧ gr s t n (n + 1) = t ∧
    (∀ k, s ≤ gr s t n k) ∧ (∀ k ≤ n, gr s t n k ≤ t) := by
  have c : ∀ k, (gr s t n k : ℝ) = s + k * (((t : ℝ) - s) / (n + 1)) := by
    intro k; simp [gr, NNReal.coe_sub hst]
  have hd : 0 ≤ ((t : ℝ) - s) / (n + 1) := div_nonneg (sub_nonneg.2 hst) (by positivity)
  have hd2 : ((n : ℝ) + 1) * (((t : ℝ) - s) / (n + 1)) = t - s := by field_simp
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_, fun k => ?_, fun k hk => ?_⟩
  · rw [← NNReal.coe_le_coe, c, c]; push_cast; nlinarith
  · rw [c, c]; push_cast; ring
  · simp [gr]
  · rw [← NNReal.coe_inj, c]; push_cast; linarith
  · simp [gr]
  · rw [← NNReal.coe_le_coe, c]
    have : (k : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : k ≤ n + 1)
    nlinarith [mul_le_mul_of_nonneg_right this hd]

/-- algebraic identity for the compensated Riemann sums -/
lemma Sm_alg (u : ℕ → ℝ≥0) (δ : ℝ) (Y : ℕ → Ω → ℝ) (σ c : ℝ) (θ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    Sm W u (fun k ω => σ * Y k ω - θ ω + 2 * c * (W (u k) ω - W (u 0) ω)) c δ n ω =
      σ * (∑ k ∈ Finset.range n, Y k ω * (W (u (k + 1)) ω - W (u k) ω))
        - θ ω * (W (u n) ω - W (u 0) ω) + c * ((W (u n) ω - W (u 0) ω) ^ 2 - n * δ) := by
  induction n with
  | zero => simp [Sm]
  | succ n ih => rw [Sm_succ, ih, Finset.sum_range_succ]; push_cast; ring

end lim


/-- standing assumptions, together with bounded fourth moments -/
structure Ctx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (a b σ x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  wm : ∀ t, Measurable (W t)
  bm : IsBrownianReal W P
  sol : IsCIRSolution P W a b σ x X
  ha : 0 < a
  hb : 0 ≤ b
  hσ : 0 < σ
  mom : ∀ t : ℝ≥0, ∃ M : ℝ, ∀ r ≤ t, Integrable (fun ω => X r ω ^ 4) P ∧ ∫ ω, X r ω ^ 4 ∂P ≤ M

/-- drift part -/
noncomputable def Dr {Ω : Type*} (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (s : ℝ)..t, (a - b * X r.toNNReal ω)

/-- martingale part -/
noncomputable def Jm {Ω : Type*} (a b : ℝ) (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - X s ω - Dr a b X s t ω

lemma pow_le_one_add {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n ≤ 4) : y ^ n ≤ 1 + y ^ 4 := by
  rcases le_total y 1 with h | h
  · linarith [pow_le_one₀ hy h (n := n), pow_nonneg hy 4]
  · linarith [pow_le_pow_right₀ h hn]

section sde
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

lemma Ctx.past (C : Ctx P W a b σ x X) (r : ℝ≥0) : Past P W r (X r) := C.sol.strong r

lemma Ctx.int_pow (C : Ctx P W a b σ x X) (r : ℝ≥0) {n : ℕ} (hn : n ≤ 4) :
    Integrable (fun ω => X r ω ^ n) P := by
  obtain ⟨M, hM⟩ := C.mom r
  refine int_of_le ((C.sol.measurable r).pow_const n).aestronglyMeasurable
    ((integrable_const 1).add (hM r le_rfl).1) fun ω => ?_
  rw [abs_of_nonneg (pow_nonneg (C.sol.nonneg r ω) n)]
  exact pow_le_one_add (C.sol.nonneg r ω) hn

lemma Ctx.int1 (C : Ctx P W a b σ x X) (r : ℝ≥0) : Integrable (X r) P := by
  simpa using C.int_pow r (n := 1) (by norm_num)

lemma Ctx.bd (C : Ctx P W a b σ x X) (t : ℝ≥0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ≤ t, ∀ n ≤ 4, ∫ ω, X r ω ^ n ∂P ≤ M := by
  obtain ⟨M, hM⟩ := C.mom t
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => by positivity).trans (hM t le_rfl).2
  refine ⟨1 + M, by linarith, fun r hr n hn => ?_⟩
  calc ∫ ω, X r ω ^ n ∂P ≤ ∫ ω, (1 + X r ω ^ 4) ∂P :=
        integral_mono (C.int_pow r hn) ((integrable_const 1).add (hM r hr).1)
          fun ω => pow_le_one_add (C.sol.nonneg r ω) hn
    _ = 1 + ∫ ω, X r ω ^ 4 ∂P := by
        rw [integral_add (integrable_const 1) (hM r hr).1]; simp
    _ ≤ _ := by linarith [(hM r hr).2]

lemma Ctx.incr2 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ}
    (pZ : Past P W s Z) (iZ : Integrable Z P) :
    Integrable (fun ω => Z ω * (W t ω - W s ω) ^ 2) P ∧
    ∫ ω, Z ω * (W t ω - W s ω) ^ 2 ∂P = ((t : ℝ) - s) * ∫ ω, Z ω ∂P := by
  have q := poly4 C.wm C.bm hst (Past.const 0) pZ (Past.const 0) (Past.const 0)
    (integrable_const 0) (integrable_const 0) iZ (integrable_const 0) (integrable_const 0)
  simpa using q

/-- facts on the martingale part, from the Riemann sums -/
lemma Ctx.ito (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) {θ : Ω → ℝ}
    (pθ : Past P W s θ) (iθ : Integrable (fun ω => θ ω ^ 2) P) {Z : Ω → ℝ} {B : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) :
    (Integrable (fun ω => Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)))) P ∧
      ∫ ω, Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ∂P = 0) ∧
    ∀ K : ℝ, (∀ ω, 0 ≤ Z ω) → (∀ r, s ≤ r → r ≤ t →
        ∫ ω, Z ω * (σ * √(X r ω) - θ ω + 2 * c * (W r ω - W s ω)) ^ 2 ∂P ≤ K) →
      Integrable (fun ω => Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2) P ∧
      ∫ ω, Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2 ∂P ≤ ((t : ℝ) - s) * K := by
  obtain ⟨I, hI, hae⟩ := C.sol.equation s t hst
  have mθ := pθ.aesm C.wm
  have mZ := pZ.aesm C.wm
  have hJ : ∀ᵐ ω ∂P, Jm a b X s t ω = σ * I ω := by
    filter_upwards [hae] with ω hω
    simp only [Jm, Dr]; linarith
  -- the integrands
  set H : ℝ≥0 → Ω → ℝ := fun r ω => σ * √(X r ω) - θ ω + 2 * c * (W r ω - W s ω) with hH
  have pH : ∀ r, s ≤ r → Past P W r (H r) := fun r hr =>
    ((((C.past r).comp (F := fun y => √y) (by fun_prop)).cmul σ).sub (pθ.mono hr)).add
      (((Past.path le_rfl).sub (Past.path hr)).cmul (2 * c))
  have lX : ∀ r, MemLp (fun ω => √(X r ω)) 2 P := fun r => by
    rw [memLp_two_iff_integrable_sq (by
      exact (Real.continuous_sqrt.measurable.comp (C.sol.measurable r)).aestronglyMeasurable)]
    refine (C.int1 r).congr (ae_of_all _ fun ω => ?_)
    exact (Real.sq_sqrt (C.sol.nonneg r ω)).symm
  have lθ : MemLp θ 2 P := (memLp_two_iff_integrable_sq mθ).2 iθ
  have lW : ∀ r, s ≤ r → MemLp (fun ω => W r ω - W s ω) 2 P := fun r hr => by
    refine (memLp_two_iff_integrable_sq
      (((C.wm r).sub (C.wm s)).aestronglyMeasurable (μ := P))).2 ?_
    simpa using (C.incr2 hr (Past.const 1) (integrable_const 1)).1
  have lH : ∀ r, s ≤ r → MemLp (H r) 2 P := fun r hr =>
    (((lX r).const_mul σ).sub lθ).add ((lW r hr).const_mul (2 * c))
  have iH : ∀ r, s ≤ r → Integrable (fun ω => H r ω ^ 2) P := fun r hr => (lH r hr).integrable_sq
  obtain ⟨M, hM1, hM⟩ := C.bd t
  -- uniform bound
  have uH : ∀ r, s ≤ r → r ≤ t → ∫ ω, H r ω ^ 2 ∂P ≤
      3 * (σ ^ 2 * M + ∫ ω, θ ω ^ 2 ∂P + 4 * c ^ 2 * t) := by
    intro r hr hrt
    have w2 := C.incr2 hr (Past.const 1) (integrable_const (1 : ℝ))
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at w2
    have i1 : Integrable (fun ω => σ ^ 2 * X r ω + θ ω ^ 2) P := ((C.int1 r).const_mul _).add iθ
    have i2 : Integrable (fun ω => σ ^ 2 * X r ω + θ ω ^ 2 +
      4 * c ^ 2 * (W r ω - W s ω) ^ 2) P := i1.add (w2.1.const_mul _)
    calc ∫ ω, H r ω ^ 2 ∂P ≤ ∫ ω, 3 * (σ ^ 2 * X r ω + θ ω ^ 2 +
          4 * c ^ 2 * (W r ω - W s ω) ^ 2) ∂P := by
          refine integral_mono (iH r hr) (i2.const_mul 3) fun ω => ?_
          have := Real.sq_sqrt (C.sol.nonneg r ω)
          simp only [hH]
          nlinarith [sq_nonneg (σ * √(X r ω) + θ ω), sq_nonneg (σ * √(X r ω) -
            2 * c * (W r ω - W s ω)), sq_nonneg (θ ω + 2 * c * (W r ω - W s ω))]
      _ = 3 * (σ ^ 2 * ∫ ω, X r ω ∂P + ∫ ω, θ ω ^ 2 ∂P + 4 * c ^ 2 * ((r : ℝ) - s)) := by
          rw [integral_const_mul, integral_add i1 (w2.1.const_mul _),
            integral_add ((C.int1 r).const_mul _) iθ, integral_const_mul, integral_const_mul, w2.2]
      _ ≤ _ := by
          have h1 : ∫ ω, X r ω ∂P ≤ M := by simpa using hM r hrt 1 (by norm_num)
          have h2 : (r : ℝ) - s ≤ t := by
            have : (r : ℝ) ≤ t := hrt
            linarith [s.2]
          gcongr
  -- grid sums
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1),
      √(X (s + k * ((t - s) / (n + 1))) ω) *
        (W (s + (k + 1) * ((t - s) / (n + 1))) ω - W (s + k * ((t - s) / (n + 1))) ω) with hSdef
  have hS : TendstoInMeasure P S atTop I := hI
  have alg : ∀ n ω, σ * S n ω - θ ω * (W t ω - W s ω) + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)) =
      Sm W (gr s t n) (fun k => H (gr s t n k)) c (((t : ℝ) - s) / (n + 1)) (n + 1) ω := by
    intro n ω
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gr_facts hst n
    have := Sm_alg (W := W) (gr s t n) (((t : ℝ) - s) / (n + 1))
      (fun k ω => √(X (gr s t n k) ω)) σ c θ (n + 1) ω
    rw [g3, g4] at this
    refine Eq.trans ?_ this.symm
    have e : ((n + 1 : ℕ) : ℝ) * (((t : ℝ) - s) / (n + 1)) = t - s := by push_cast; field_simp
    rw [e]
    simp only [hSdef, gr, Nat.cast_add, Nat.cast_one]
  have sums : ∀ n, _ := fun n =>
    let g := gr_facts hst n
    Sm_two (c := c) C.wm C.bm g.1 g.2.1 (fun k => pH _ (g.2.2.2.2.1 k))
      (fun k => iH _ (g.2.2.2.2.1 k)) (n + 1)
  have hδ : ∀ n : ℕ, 0 ≤ ((t : ℝ) - s) / (n + 1) := fun n =>
    div_nonneg (sub_nonneg.2 hst) (by positivity)
  have hτ : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
  have hδτ : ∀ n : ℕ, ((t : ℝ) - s) / (n + 1) ≤ t - s := fun n =>
    div_le_self hτ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- generic second moment bound
  have gen : ∀ (Y : Ω → ℝ) (B' K : ℝ), Past P W s Y → (∀ ω, |Y ω| ≤ B') →
      (∀ r, s ≤ r → r ≤ t → ∫ ω, Y ω * H r ω ^ 2 ∂P ≤ K) → ∀ n : ℕ,
      ∫ ω, Y ω * (σ * S n ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2 ∂P ≤
      ((t : ℝ) - s) * K + ((t : ℝ) - s) / (n + 1) * (2 * c ^ 2 * (t - s) * ∫ ω, Y ω ∂P) := by
    intro Y B' K pY hY hK n
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gr_facts hst n
    have h2 := ((sums n).2 Y B' (by rw [g3]; exact pY) hY).2
    simp only [alg n]
    rw [h2]
    have e : ((n : ℝ) + 1) * (((t : ℝ) - s) / (n + 1)) = t - s := by field_simp
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), (((t : ℝ) - s) / (n + 1) * K +
          2 * c ^ 2 * (((t : ℝ) - s) / (n + 1)) ^ 2 * ∫ ω, Y ω ∂P) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hK _ (g5 k) (g6 k (by have := Finset.mem_range.1 hk; omega))
          linarith [mul_le_mul_of_nonneg_left this (hδ n)]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          linear_combination (K + 2 * c ^ 2 * (((t : ℝ) - s) / (n + 1)) * ∫ ω, Y ω ∂P) * e
  have iV : ∀ n, Integrable (fun ω => (σ * S n ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2) P := fun n => by
    simp only [alg n]; exact (sums n).1
  have mV : ∀ n, AEStronglyMeasurable (fun ω => σ * S n ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) P := fun n => by
    simp only [alg n]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gr_facts hst n
    exact (Sm_past g1 (fun k => pH _ (g5 k)) (n + 1)).aesm C.wm
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB ω)
  have cV : ∀ ω, Continuous fun y : ℝ => σ * y - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)) := fun ω => by fun_prop
  refine ⟨?_, fun K hZ0 hK => ?_⟩
  · -- mean zero
    have hZ2 : ∀ ω, |Z ω ^ 2| ≤ B ^ 2 := fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
    set K1 := B ^ 2 * (3 * (σ ^ 2 * M + ∫ ω, θ ω ^ 2 ∂P + 4 * c ^ 2 * t)) with hK1
    have b1 := gen (fun ω => Z ω ^ 2) (B ^ 2) K1 (pZ.pow 2) hZ2 (fun r hr hrt => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (uH r hr hrt) (sq_nonneg B))
      rw [← integral_const_mul]
      refine integral_mono (int_Z (mZ.pow 2) hZ2 (iH r hr)) ((iH r hr).const_mul _) fun ω => ?_
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hZ2 ω)) (sq_nonneg _))
    have hEZ2 : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have res := mean_zero hS (V := fun ω y => Z ω * (σ * y - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)))) (fun ω => continuous_const.mul (cV ω))
      (fun n => mZ.mul (mV n)) (fun n => by
        simp only [mul_pow]; exact int_Z (mZ.pow 2) hZ2 (iV n))
      (K := ((t : ℝ) - s) * K1 + ((t : ℝ) - s) * (2 * c ^ 2 * (t - s) * ∫ ω, Z ω ^ 2 ∂P))
      (fun n => by
        simp only [mul_pow]
        refine (b1 n).trans ?_
        have : 0 ≤ 2 * c ^ 2 * ((t : ℝ) - s) * ∫ ω, Z ω ^ 2 ∂P := by positivity
        linarith [mul_le_mul_of_nonneg_right (hδτ n) this])
      (fun n => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gr_facts hst n
        simp only [alg n]
        exact ((sums n).2 Z B (by rw [g3]; exact pZ) hB).1)
    have e : (fun ω => Z ω * (σ * I ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)))) =ᵐ[P]
        fun ω => Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) := by
      filter_upwards [hJ] with ω hω
      rw [hω]
    exact ⟨res.1.congr e, by rw [← integral_congr_ae e]; exact res.2⟩
  · have lim : Tendsto (fun n : ℕ => ((t : ℝ) - s) * K + ((t : ℝ) - s) / (n + 1) *
        (2 * c ^ 2 * (t - s) * ∫ ω, Z ω ∂P)) atTop (𝓝 (((t : ℝ) - s) * K)) := by
      have h1 : Tendsto (fun n : ℕ => ((t : ℝ) - s) / (n + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t : ℝ) - s)
        simpa [div_eq_mul_inv] using this
      have := (h1.mul_const (2 * c ^ 2 * ((t : ℝ) - s) * ∫ ω, Z ω ∂P)).const_add (((t : ℝ) - s) * K)
      simpa using this
    have res := fatou hS (F := fun ω y => Z ω * (σ * y - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2)
      (fun ω => continuous_const.mul ((cV ω).pow 2))
      (fun ω y => mul_nonneg (hZ0 ω) (sq_nonneg _)) (fun n => int_Z mZ hB (iV n)) lim
      (gen Z B K pZ hB hK)
    have e : (fun ω => Z ω * (σ * I ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2) =ᵐ[P]
        fun ω => Z ω * (Jm a b X s t ω - θ ω * (W t ω - W s ω)
        + c * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2 := by
      filter_upwards [hJ] with ω hω
      rw [hω]
    exact ⟨res.1.congr e, by rw [← integral_congr_ae e]; exact res.2⟩

/-- fourth moment of the martingale part -/
lemma Ctx.ito4 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B K : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω) (hK0 : 0 ≤ K)
    (hK : ∀ r, s ≤ r → r ≤ t → ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ K) :
    Integrable (fun ω => Z ω * Jm a b X s t ω ^ 4) P ∧
    ∫ ω, Z ω * Jm a b X s t ω ^ 4 ∂P ≤ 9 * σ ^ 4 * ((t : ℝ) - s) ^ 2 * K := by
  rcases hst.eq_or_lt with rfl | hlt
  · have : ∀ ω, Jm a b X s s ω = 0 := fun ω => by simp [Jm, Dr]
    simp [this]
  obtain ⟨I, hI, hae⟩ := C.sol.equation s t hst
  have mZ := pZ.aesm C.wm
  have hJ : ∀ᵐ ω ∂P, Jm a b X s t ω = σ * I ω := by
    filter_upwards [hae] with ω hω
    simp only [Jm, Dr]; linarith
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1),
      √(X (s + k * ((t - s) / (n + 1))) ω) *
        (W (s + (k + 1) * ((t - s) / (n + 1))) ω - W (s + k * ((t - s) / (n + 1))) ω) with hSdef
  have hS : TendstoInMeasure P S atTop I := hI
  have alg : ∀ n ω, S n ω =
      Sm W (gr s t n) (fun k ω => √(X (gr s t n k) ω)) 0 (((t : ℝ) - s) / (n + 1)) (n + 1) ω := by
    intro n ω
    simp only [hSdef, gr, Sm, Nat.cast_add, Nat.cast_one, zero_mul, add_zero]
  have e4 : ∀ r ω, √(X r ω) ^ 4 = X r ω ^ 2 := fun r ω => by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (C.sol.nonneg r ω)]
  have hτ : 0 < (t : ℝ) - s := sub_pos.2 hlt
  have sums : ∀ n, _ := fun n =>
    let g := gr_facts hst n
    Sm_four C.wm C.bm g.1 g.2.1 (show 0 < ((t : ℝ) - s) / (n + 1) by positivity)
      (H := fun k ω => √(X (gr s t n k) ω))
      (fun k => (C.past _).comp (F := fun y => √y) (by fun_prop))
      (fun k => by simp only [e4]; exact C.int_pow _ (by norm_num)) (n + 1)
  have res := fatou hS (F := fun ω y => Z ω * (σ * y) ^ 4)
    (fun ω => by fun_prop) (fun ω y => mul_nonneg (hZ0 ω) (by positivity))
    (fun n => by
      have := (int_Z mZ hB (sums n).1).const_mul (σ ^ 4)
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp only [alg]; ring)
    (tendsto_const_nhds (x := 9 * σ ^ 4 * ((t : ℝ) - s) ^ 2 * K)) (fun n => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gr_facts hst n
      have h2 := (sums n).2 Z B K (by rw [g3]; exact pZ) hB hZ0 (fun k hk => by
        simp only [e4]; exact hK _ (g5 k) (g6 k (by omega))) hK0
      have e : ((n + 1 : ℕ) : ℝ) * (((t : ℝ) - s) / (n + 1)) = t - s := by push_cast; field_simp
      rw [e] at h2
      have e2 : ∀ ω, Z ω * (σ * S n ω) ^ 4 = σ ^ 4 * (Z ω * Sm W (gr s t n)
        (fun k ω => √(X (gr s t n k) ω)) 0 (((t : ℝ) - s) / (n + 1)) (n + 1) ω ^ 4) := by
        intro ω; rw [alg]; ring
      simp only [e2]
      rw [integral_const_mul]
      calc _ ≤ σ ^ 4 * (9 * ((t : ℝ) - s) ^ 2 * K) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)
  have e : (fun ω => Z ω * (σ * I ω) ^ 4) =ᵐ[P] fun ω => Z ω * Jm a b X s t ω ^ 4 := by
    filter_upwards [hJ] with ω hω
    rw [hω]
  exact ⟨res.1.congr e, by rw [← integral_congr_ae e]; exact res.2⟩

end sde


section paths
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Fubini for path integrals with uniformly bounded first absolute moments -/
lemma fub {s t : ℝ} (hst : s ≤ t) {f : ℝ → Ω → ℝ} {K : ℝ}
    (hf : AEStronglyMeasurable (fun p : Ω × ℝ => f p.2 p.1)
      (P.prod (volume.restrict (Set.Ioc s t))))
    (hi : ∀ r ∈ Set.Ioc s t, Integrable (f r) P ∧ ∫ ω, |f r ω| ∂P ≤ K) :
    Integrable (fun ω => ∫ r in s..t, f r ω) P ∧
    ∫ ω, (∫ r in s..t, f r ω) ∂P = ∫ r in s..t, ∫ ω, f r ω ∂P := by
  have hI : Integrable (fun p : Ω × ℝ => f p.2 p.1) (P.prod (volume.restrict (Set.Ioc s t))) := by
    rw [integrable_prod_iff' hf]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => (hi r hr).1), ?_⟩
    have hm : AEStronglyMeasurable (fun r => ∫ ω, ‖f r ω‖ ∂P) (volume.restrict (Set.Ioc s t)) :=
      hf.norm.prod_swap.integral_prod_right'
    refine (integrable_const K).mono' hm ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    exact (hi r hr).2
  simp only [intervalIntegral.integral_of_le hst]
  exact ⟨hI.integral_prod_left, integral_integral_swap hI⟩

lemma path_sq {s t : ℝ} (hst : s ≤ t) {Y : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous fun r => Y r ω)
    (hm : ∀ r, Measurable (Y r)) {Z : Ω → ℝ} (mZ : AEStronglyMeasurable Z P)
    (hZ0 : ∀ ω, 0 ≤ Z ω) {K : ℝ}
    (hK : ∀ r ∈ Set.Icc s t, Integrable (fun ω => Z ω * Y r ω ^ 2) P ∧
      ∫ ω, Z ω * Y r ω ^ 2 ∂P ≤ K) :
    Integrable (fun ω => Z ω * (∫ r in s..t, Y r ω) ^ 2) P ∧
    ∫ ω, Z ω * (∫ r in s..t, Y r ω) ^ 2 ∂P ≤ (t - s) ^ 2 * K := by
  have hY : Measurable (Function.uncurry fun r ω => Y r ω) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have hY' : Measurable (fun p : Ω × ℝ => Y p.2 p.1) := hY.comp measurable_swap
  have hf : AEStronglyMeasurable (fun p : Ω × ℝ => Z p.1 * Y p.2 p.1 ^ 2)
      (P.prod (volume.restrict (Set.Ioc s t))) :=
    mZ.comp_fst.mul (hY'.pow_const 2).aestronglyMeasurable
  obtain ⟨f1, f2⟩ := fub hst (f := fun r ω => Z ω * Y r ω ^ 2) (K := K) hf (fun r hr => by
    have h := hK r ⟨hr.1.le, hr.2⟩
    refine ⟨h.1, le_trans (le_of_eq ?_) h.2⟩
    congr 1; funext ω; exact abs_of_nonneg (mul_nonneg (hZ0 ω) (sq_nonneg _)))
  have pt : ∀ ω, Z ω * (∫ r in s..t, Y r ω) ^ 2 ≤ (t - s) * ∫ r in s..t, Z ω * Y r ω ^ 2 := by
    intro ω
    rw [intervalIntegral.integral_const_mul]
    have cs : (∫ r in s..t, Y r ω) ^ 2 ≤ (t - s) * ∫ r in s..t, Y r ω ^ 2 := by
      rcases hst.eq_or_lt with rfl | hlt
      · simp
      set m := (∫ r in s..t, Y r ω) / (t - s) with hmd
      have hpos : 0 < t - s := sub_pos.2 hlt
      have h0 : 0 ≤ ∫ r in s..t, (Y r ω - m) ^ 2 :=
        intervalIntegral.integral_nonneg hst fun r _ => sq_nonneg _
      have h1 : ∫ r in s..t, (Y r ω - m) ^ 2 =
          (∫ r in s..t, Y r ω ^ 2) - 2 * m * (∫ r in s..t, Y r ω) + m ^ 2 * (t - s) := by
        have e : ∀ r, (Y r ω - m) ^ 2 = Y r ω ^ 2 - 2 * m * Y r ω + m ^ 2 := fun r => by ring
        simp only [e]
        have c1 : IntervalIntegrable (fun r => Y r ω ^ 2) volume s t :=
          ((hc ω).pow 2).intervalIntegrable _ _
        have c2 : IntervalIntegrable (fun r => 2 * m * Y r ω) volume s t :=
          (continuous_const.mul (hc ω)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (c1.sub c2) intervalIntegrable_const,
          intervalIntegral.integral_sub c1 c2, intervalIntegral.integral_const_mul]
        simp; ring
      have h2 : ∫ r in s..t, Y r ω = m * (t - s) := by rw [hmd]; field_simp
      rw [h1, h2] at h0
      rw [h2]
      nlinarith
    calc _ ≤ Z ω * ((t - s) * ∫ r in s..t, Y r ω ^ 2) := mul_le_mul_of_nonneg_left cs (hZ0 ω)
      _ = _ := by ring
  have mI : Measurable (fun ω => ∫ r in s..t, Y r ω) := by
    simp only [intervalIntegral.integral_of_le hst]
    exact (hY'.stronglyMeasurable.integral_prod_right').measurable
  have hi : Integrable (fun ω => Z ω * (∫ r in s..t, Y r ω) ^ 2) P :=
    int_of_le (mZ.mul (mI.pow_const 2).aestronglyMeasurable) (f1.const_mul (t - s)) fun ω => by
      rw [abs_of_nonneg (mul_nonneg (hZ0 ω) (sq_nonneg _))]; exact pt ω
  refine ⟨hi, (integral_mono hi (f1.const_mul (t - s)) pt).trans ?_⟩
  rw [integral_const_mul, f2]
  have : ∫ r in s..t, ∫ ω, Z ω * Y r ω ^ 2 ∂P ≤ ∫ r in s..t, K := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst ?_ intervalIntegrable_const
      (fun r hr => (hK r ⟨hr.1.le, hr.2.le⟩).2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine (integrable_const K).mono' ?_ ?_
    · exact hf.prod_swap.integral_prod_right'
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω =>
        mul_nonneg (hZ0 ω) (sq_nonneg _))]
      exact (hK r ⟨hr.1.le, hr.2⟩).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hst)]

lemma path_mean {s t : ℝ} (hst : s ≤ t) {Y : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous fun r => Y r ω)
    (hm : ∀ r, Measurable (Y r)) {Z : Ω → ℝ} (mZ : AEStronglyMeasurable Z P) {B : ℝ}
    (hZB : ∀ ω, |Z ω| ≤ B) {K K' : ℝ}
    (hK : ∀ r ∈ Set.Icc s t, Integrable (Y r) P ∧ ∫ ω, |Y r ω| ∂P ≤ K' ∧
      |∫ ω, Z ω * Y r ω ∂P| ≤ K) :
    Integrable (fun ω => Z ω * (∫ r in s..t, Y r ω)) P ∧
    |∫ ω, Z ω * (∫ r in s..t, Y r ω) ∂P| ≤ K * (t - s) := by
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hZB ω)
  have hY : Measurable (Function.uncurry fun r ω => Y r ω) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have hY' : Measurable (fun p : Ω × ℝ => Y p.2 p.1) := hY.comp measurable_swap
  have hf : AEStronglyMeasurable (fun p : Ω × ℝ => Z p.1 * Y p.2 p.1)
      (P.prod (volume.restrict (Set.Ioc s t))) :=
    mZ.comp_fst.mul hY'.aestronglyMeasurable
  obtain ⟨f1, f2⟩ := fub hst (f := fun r ω => Z ω * Y r ω) (K := B * K') hf (fun r hr => by
    have h := hK r ⟨hr.1.le, hr.2⟩
    refine ⟨int_Z mZ hZB h.1, ?_⟩
    calc ∫ ω, |Z ω * Y r ω| ∂P ≤ ∫ ω, B * |Y r ω| ∂P :=
          integral_mono (int_Z mZ hZB h.1).abs (h.1.abs.const_mul B) fun ω => by
            simp only [abs_mul]; exact mul_le_mul_of_nonneg_right (hZB ω) (abs_nonneg _)
      _ = B * ∫ ω, |Y r ω| ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2.1 hB0)
  simp only [intervalIntegral.integral_const_mul] at f1 f2
  refine ⟨f1, ?_⟩
  rw [f2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := K)
    (f := fun r => ∫ ω, Z ω * Y r ω ∂P) (fun r hr => by
      rw [Set.uIoc_of_le hst] at hr
      exact (hK r ⟨hr.1.le, hr.2⟩).2.2)
  rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this

end paths

section cond
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- integrated path -/
noncomputable def Qi {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (s : ℝ)..t, X r.toNNReal ω

lemma Ctx.cont (C : Ctx P W a b σ x X) (ω : Ω) : Continuous fun r : ℝ => X r.toNNReal ω :=
  (C.sol.continuous ω).comp continuous_real_toNNReal

lemma Ctx.Dr_eq (C : Ctx P W a b σ x X) (s t : ℝ≥0) (ω : Ω) :
    Dr a b X s t ω = a * ((t : ℝ) - s) - b * Qi X s t ω := by
  simp only [Dr, Qi]
  have c2 : IntervalIntegrable (fun r : ℝ => b * X r.toNNReal ω) volume s t :=
    (continuous_const.mul (C.cont ω)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const c2,
    intervalIntegral.integral_const_mul]
  simp; ring

lemma Ctx.Qi_nonneg (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    0 ≤ Qi X s t ω :=
  intervalIntegral.integral_nonneg hst fun r _ => C.sol.nonneg _ ω

lemma Ctx.Q_mean (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {K : ℝ}
    {Z : Ω → ℝ} {B : ℝ} (mZ : AEStronglyMeasurable Z P) (hB : ∀ ω, |Z ω| ≤ B)
    (hK : ∀ r, s ≤ r → r ≤ t → |∫ ω, Z ω * X r ω ∂P| ≤ K) :
    Integrable (fun ω => Z ω * Qi X s t ω) P ∧ |∫ ω, Z ω * Qi X s t ω ∂P| ≤ K * ((t : ℝ) - s) := by
  obtain ⟨M, hM1, hM⟩ := C.bd t
  refine path_mean (K' := M) (NNReal.coe_le_coe.2 hst) (C.cont)
    (fun r => C.sol.measurable _) mZ hB (fun r hr => ?_)
  have h1 : s ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.1
  have h2 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
  refine ⟨C.int1 _, ?_, hK _ h1 h2⟩
  have := hM _ h2 1 (by norm_num)
  simp only [pow_one] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; funext ω; exact abs_of_nonneg (C.sol.nonneg _ ω)

lemma Ctx.J_int (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) :
    Integrable (fun ω => Z ω * Jm a b X s t ω) P ∧ ∫ ω, Z ω * Jm a b X s t ω ∂P = 0 := by
  have h := (C.ito hst 0 (θ := fun _ => 0) (Past.const 0) (by simp) pZ hB).1
  simpa using h

/-- `E Z X_t ≤ E Z (X_s + a (t - s))` -/
lemma Ctx.M1 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Z ω * X t ω ∂P ≤ ∫ ω, Z ω * (X s ω + a * ((t : ℝ) - s)) ∂P := by
  have mZ := pZ.aesm C.wm
  obtain ⟨j1, j2⟩ := C.J_int hst pZ hB
  have i1 : Integrable (fun ω => Z ω * (X s ω + a * ((t : ℝ) - s))) P :=
    int_Z mZ hB ((C.int1 s).add (integrable_const _))
  calc ∫ ω, Z ω * X t ω ∂P ≤ ∫ ω, (Z ω * (X s ω + a * ((t : ℝ) - s)) + Z ω * Jm a b X s t ω) ∂P := by
        refine integral_mono (int_Z mZ hB (C.int1 t)) (i1.add j1) fun ω => ?_
        simp only
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hZ0 ω)
        have := C.Dr_eq s t ω
        have := mul_nonneg C.hb (C.Qi_nonneg hst ω)
        simp only [Jm]; linarith
    _ = _ := by rw [integral_add i1 j1, j2, add_zero]

lemma Ctx.M2 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω) :
    Integrable (fun ω => Z ω * Jm a b X s t ω ^ 2) P ∧
    ∫ ω, Z ω * Jm a b X s t ω ^ 2 ∂P ≤
      ((t : ℝ) - s) * (σ ^ 2 * ∫ ω, Z ω * (X s ω + a * ((t : ℝ) - s)) ∂P) := by
  have mZ := pZ.aesm C.wm
  have h := (C.ito hst 0 (θ := fun _ => 0) (Past.const 0) (by simp) pZ hB).2
    (σ ^ 2 * ∫ ω, Z ω * (X s ω + a * ((t : ℝ) - s)) ∂P) hZ0 (fun r hr hrt => by
      have e : ∀ ω, Z ω * (σ * √(X r ω) - 0 + 2 * 0 * (W r ω - W s ω)) ^ 2 =
          σ ^ 2 * (Z ω * X r ω) := fun ω => by
        have := Real.sq_sqrt (C.sol.nonneg r ω)
        linear_combination (Z ω * σ ^ 2) * this
      simp only [e]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((C.M1 hr pZ hB hZ0).trans ?_) (sq_nonneg σ)
      refine integral_mono (int_Z mZ hB ((C.int1 s).add (integrable_const _)))
        (int_Z mZ hB ((C.int1 s).add (integrable_const _))) fun ω => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hZ0 ω)
      have h1 : (r : ℝ) ≤ t := hrt
      have := C.ha
      simp only [Pi.add_apply]
      gcongr)
  simpa using h

/-- `E Z X_r² ≤ C₁ E Z (X_s + h)²` for `r ∈ [s, t]`, `h = t - s` -/
lemma Ctx.MX2 (C : Ctx P W a b σ x X) {s t r : ℝ≥0} (hr : s ≤ r) (hrt : r ≤ t)
    {Z : Ω → ℝ} {B : ℝ}
    (pZ : Past P W s Z) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ (2 * (1 + a) ^ 2 + 2 * σ ^ 2 * (1 + a)) *
      ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P := by
  have mZ := pZ.aesm C.wm
  have ha := C.ha
  have h1 : (r : ℝ) ≤ t := hrt
  have h0 : (s : ℝ) ≤ r := hr
  obtain ⟨m1, m2⟩ := C.M2 hr pZ hB hZ0
  have i2 : ∀ q : ℝ, Integrable (fun ω => (X s ω + q) ^ 2) P := fun q => by
    have e : (fun ω => (X s ω + q) ^ 2) = fun ω => X s ω ^ 2 + 2 * q * X s ω + q ^ 2 := by
      funext ω; ring
    rw [e]
    exact ((C.int_pow s (by norm_num)).add ((C.int1 s).const_mul _)).add (integrable_const _)
  have i3 := (int_Z mZ hB (i2 (a * ((r : ℝ) - s)))).const_mul 2
  calc ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ ∫ ω, (2 * (Z ω * (X s ω + a * ((r : ℝ) - s)) ^ 2) +
        2 * (Z ω * Jm a b X s r ω ^ 2)) ∂P := by
        refine integral_mono (int_Z mZ hB (C.int_pow r (by norm_num))) (i3.add (m1.const_mul 2))
          fun ω => ?_
        have h3 := C.Dr_eq s r ω
        have h4 := mul_nonneg C.hb (C.Qi_nonneg hr ω)
        have h5 := C.sol.nonneg r ω
        have h6 : X r ω ≤ (X s ω + a * ((r : ℝ) - s)) + Jm a b X s r ω := by
          simp only [Jm]; linarith
        have h7 : X r ω ^ 2 ≤ 2 * (X s ω + a * ((r : ℝ) - s)) ^ 2 + 2 * Jm a b X s r ω ^ 2 := by
          have := pow_le_pow_left₀ h5 h6 2
          nlinarith [sq_nonneg ((X s ω + a * ((r : ℝ) - s)) - Jm a b X s r ω)]
        have := mul_le_mul_of_nonneg_left h7 (hZ0 ω)
        simp only
        linarith
    _ = 2 * ∫ ω, Z ω * (X s ω + a * ((r : ℝ) - s)) ^ 2 ∂P +
        2 * ∫ ω, Z ω * Jm a b X s r ω ^ 2 ∂P := by
        rw [integral_add i3 (m1.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((1 + a) ^ 2 * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P) +
        2 * (σ ^ 2 * (1 + a) * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P) := by
        have k1 : ∫ ω, Z ω * (X s ω + a * ((r : ℝ) - s)) ^ 2 ∂P ≤
            (1 + a) ^ 2 * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P := by
          rw [← integral_const_mul]
          refine integral_mono (int_Z mZ hB (i2 _)) ((int_Z mZ hB (i2 _)).const_mul _) fun ω => ?_
          have h5 := C.sol.nonneg s ω
          have : X s ω + a * ((r : ℝ) - s) ≤ (1 + a) * (X s ω + ((t : ℝ) - s)) := by nlinarith
          have h8 := pow_le_pow_left₀ (by nlinarith) this 2
          have := mul_le_mul_of_nonneg_left h8 (hZ0 ω)
          simp only
          linarith
        have k2 : ((r : ℝ) - s) * (σ ^ 2 * ∫ ω, Z ω * (X s ω + a * ((r : ℝ) - s)) ∂P) ≤
            σ ^ 2 * (1 + a) * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P := by
          have : ((r : ℝ) - s) * ∫ ω, Z ω * (X s ω + a * ((r : ℝ) - s)) ∂P ≤
              (1 + a) * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P := by
            rw [← integral_const_mul, ← integral_const_mul]
            refine integral_mono ((int_Z mZ hB ((C.int1 s).add (integrable_const _))).const_mul _)
              ((int_Z mZ hB (i2 _)).const_mul _) fun ω => ?_
            have h5 := C.sol.nonneg s ω
            have h9 : X s ω + a * ((r : ℝ) - s) ≤ (1 + a) * (X s ω + ((t : ℝ) - s)) := by nlinarith
            have h10 : ((r : ℝ) - s) ≤ X s ω + ((t : ℝ) - s) := by linarith
            have h11 : ((r : ℝ) - s) * (X s ω + a * ((r : ℝ) - s)) ≤
                (X s ω + ((t : ℝ) - s)) * ((1 + a) * (X s ω + ((t : ℝ) - s))) :=
              mul_le_mul h10 h9 (by nlinarith) (by linarith)
            have := mul_le_mul_of_nonneg_left h11 (hZ0 ω)
            simp only [Pi.add_apply]
            linarith
          calc _ = σ ^ 2 * (((r : ℝ) - s) * ∫ ω, Z ω * (X s ω + a * ((r : ℝ) - s)) ∂P) := by ring
            _ ≤ σ ^ 2 * ((1 + a) * ∫ ω, Z ω * (X s ω + ((t : ℝ) - s)) ^ 2 ∂P) :=
                mul_le_mul_of_nonneg_left this (sq_nonneg σ)
            _ = _ := by ring
        linarith [m2.trans k2]
    _ = _ := by ring

end cond


lemma sq_sqrt_sub_le {y ξ : ℝ} (hy : 0 ≤ y) (hξ : 0 ≤ ξ) :
    (√y - √ξ) ^ 2 ≤ |y - ξ| ∧ ξ * (√y - √ξ) ^ 2 ≤ (y - ξ) ^ 2 := by
  have h1 : y - ξ = (√y - √ξ) * (√y + √ξ) := by
    nlinarith [Real.sq_sqrt hy, Real.sq_sqrt hξ]
  have p : 0 ≤ √y + √ξ := by positivity
  have h2 : |√y - √ξ| ≤ √y + √ξ := by
    rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg y, Real.sqrt_nonneg ξ]
  constructor
  · rw [h1, abs_mul, abs_of_nonneg p, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · have h3 : ξ ≤ (√y + √ξ) ^ 2 := by
      nlinarith [Real.sq_sqrt hξ, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg y)
        (Real.sqrt_nonneg ξ)]
    rw [h1, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

lemma pt1 {y ξ D J h : ℝ} (hy : 0 ≤ y) (hξ : 0 ≤ ξ) (hh : 0 < h) (e : y = ξ + D + J) :
    (√y - √ξ) ^ 4 ≤ 4 * D ^ 2 + 64 * (1 / (ξ + h) ^ 2 * J ^ 4) + 4 * h ^ 2 := by
  obtain ⟨q1, q2⟩ := sq_sqrt_sub_le hy hξ
  set q := (√y - √ξ) ^ 2 with hq
  have q0 : 0 ≤ q := sq_nonneg _
  have e4 : (√y - √ξ) ^ 4 = q ^ 2 := by rw [hq]; ring
  rw [e4]
  have q3 : q ^ 2 ≤ (y - ξ) ^ 2 := by
    rw [← sq_abs (y - ξ)]; exact pow_le_pow_left₀ q0 q1 2
  have yx : y - ξ = D + J := by linarith
  rw [yx] at q2 q3
  have hz : 0 < ξ + h := by linarith
  have T0 : 0 ≤ 1 / (ξ + h) ^ 2 * J ^ 4 := by positivity
  rcases le_total (J ^ 2) (D ^ 2) with hc | hc
  · nlinarith [sq_nonneg (D - J), sq_nonneg h]
  · have h1 : (D + J) ^ 2 ≤ 4 * J ^ 2 := by nlinarith [sq_nonneg (D - J)]
    rcases le_total h ξ with hx | hx
    · have h2 : (ξ * q) ^ 2 ≤ (4 * J ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hξ q0) (q2.trans h1) 2
      have h3 : q ^ 2 ≤ 64 * (1 / (ξ + h) ^ 2 * J ^ 4) := by
        rw [one_div, inv_mul_eq_div, mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (ξ + h) ^ 2 ≤ 4 * ξ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg q)]
      nlinarith [sq_nonneg D, sq_nonneg h]
    · have h2 : J ^ 4 / (4 * h ^ 2) ≤ 1 / (ξ + h) ^ 2 * J ^ 4 := by
        rw [one_div, inv_mul_eq_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      have h3 : 4 * J ^ 2 ≤ 4 * (J ^ 4 / (4 * h ^ 2)) + 4 * h ^ 2 := by
        have : 0 ≤ (J ^ 2 - 2 * h ^ 2) ^ 2 / h ^ 2 := by positivity
        have h4 : (J ^ 2 - 2 * h ^ 2) ^ 2 / h ^ 2 =
          4 * (J ^ 4 / (4 * h ^ 2)) + 4 * h ^ 2 - 4 * J ^ 2 := by field_simp; ring
        linarith
      nlinarith [sq_nonneg D]

lemma pt2 {y ξ D J h w σ : ℝ} (hy : 0 ≤ y) (hξ : 0 ≤ ξ) (hh : 0 < h) (hσ : 0 < σ)
    (e : y = ξ + D + J) :
    (σ * √y - σ * √ξ + 2 * (-(σ ^ 2 / 4)) * w) ^ 2 ≤
      σ ^ 2 * (2 * (1 / (ξ + h) * D ^ 2) + 2 * (1 / (ξ + h) * (J - σ * √ξ * w) ^ 2)
        + 2 * (1 / (ξ + h) * (√y - √ξ) ^ 4) + 2 * h ^ 2 * (1 / (ξ + h))
        + σ ^ 2 * h * (1 / (ξ + h) * w ^ 2)) := by
  set g := √y - √ξ - σ / 2 * w with hg
  set q := (√y - √ξ) ^ 2 with hq
  set L := J - σ * √ξ * w with hL
  have hz : 0 < ξ + h := by linarith
  have e1 : (σ * √y - σ * √ξ + 2 * (-(σ ^ 2 / 4)) * w) ^ 2 = σ ^ 2 * g ^ 2 := by rw [hg]; ring
  have e4 : (√y - √ξ) ^ 4 = q ^ 2 := by rw [hq]; ring
  have h1 : 2 * √ξ * g = D + L - q := by
    rw [hg, hL, hq]
    nlinarith [Real.sq_sqrt hy, Real.sq_sqrt hξ]
  have h2 : 4 * ξ * g ^ 2 ≤ 3 * (D ^ 2 + L ^ 2 + q ^ 2) := by
    have : 4 * ξ * g ^ 2 = (2 * √ξ * g) ^ 2 := by
      have := Real.sq_sqrt hξ
      nlinarith
    rw [this, h1]
    nlinarith [sq_nonneg (D - L), sq_nonneg (D + q), sq_nonneg (L + q)]
  have h3 : g ^ 2 ≤ 2 * q + σ ^ 2 * w ^ 2 / 2 := by
    have : g = (√y - √ξ) - σ / 2 * w := rfl
    rw [this, hq]
    nlinarith [sq_nonneg ((√y - √ξ) + σ / 2 * w)]
  have h4 : h * g ^ 2 ≤ q ^ 2 + h ^ 2 + σ ^ 2 * h * w ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hh.le, sq_nonneg (q - h),
      mul_nonneg hh.le (sq_nonneg (σ * w))]
  have h5 : (ξ + h) * g ^ 2 ≤ 2 * D ^ 2 + 2 * L ^ 2 + 2 * q ^ 2 + 2 * h ^ 2 + σ ^ 2 * h * w ^ 2 := by
    nlinarith [sq_nonneg D, sq_nonneg L, sq_nonneg q, sq_nonneg h]
  rw [e1, e4]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  clear_value g q L
  have hk1 : 1 / (ξ + h) * (ξ + h) = 1 := one_div_mul_cancel hz.ne'
  have hk0 : 0 ≤ 1 / (ξ + h) := (one_div_pos.2 hz).le
  generalize 1 / (ξ + h) = k at hk1 hk0 ⊢
  have h6 := mul_le_mul_of_nonneg_left h5 hk0
  have h7 : k * ((ξ + h) * g ^ 2) = g ^ 2 := by rw [← mul_assoc, hk1, one_mul]
  rw [h7] at h6
  linarith



/-- one-step remainder of the Milstein-type scheme -/
noncomputable def rho {Ω : Type*} (a b σ : ℝ) (W X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - X s ω - (a - b * X s ω) * ((t : ℝ) - s) - σ * √(X s ω) * (W t ω - W s ω)
    - σ ^ 2 / 4 * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))

section rem
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

lemma Ctx.Q2 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B K : ℝ}
    (mZ : AEStronglyMeasurable Z P) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hK : ∀ r, s ≤ r → r ≤ t → ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ K) :
    Integrable (fun ω => Z ω * Qi X s t ω ^ 2) P ∧
    ∫ ω, Z ω * Qi X s t ω ^ 2 ∂P ≤ ((t : ℝ) - s) ^ 2 * K :=
  path_sq (NNReal.coe_le_coe.2 hst) C.cont (fun r => C.sol.measurable _) mZ hZ0 (fun r hr =>
    ⟨int_Z mZ hB (C.int_pow _ (by norm_num)), hK _ (NNReal.le_toNNReal_of_coe_le hr.1)
      (Real.toNNReal_le_iff_le_coe.2 hr.2)⟩)

lemma Ctx.X_eq (_C : Ctx P W a b σ x X) (s t : ℝ≥0) (ω : Ω) :
    X t ω = X s ω + Dr a b X s t ω + Jm a b X s t ω := by simp only [Jm]; ring

lemma Ctx.D2 (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {B K : ℝ}
    (mZ : AEStronglyMeasurable Z P) (hB : ∀ ω, |Z ω| ≤ B) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hK : ∀ r, s ≤ r → r ≤ t → ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ K) :
    Integrable (fun ω => Z ω * Dr a b X s t ω ^ 2) P ∧
    ∫ ω, Z ω * Dr a b X s t ω ^ 2 ∂P ≤
      ((t : ℝ) - s) ^ 2 * (2 * a ^ 2 * ∫ ω, Z ω ∂P + 2 * b ^ 2 * K) := by
  obtain ⟨q1, q2⟩ := C.Q2 hst mZ hB hZ0 hK
  have iZ : Integrable Z P := int_of_le mZ (integrable_const B) hB
  have i1 := (iZ.const_mul (2 * a ^ 2 * ((t : ℝ) - s) ^ 2)).add (q1.const_mul (2 * b ^ 2))
  have mD : AEStronglyMeasurable (Dr a b X s t) P := by
    have : Dr a b X s t = fun ω => a * ((t : ℝ) - s) - b * Qi X s t ω := funext (C.Dr_eq s t)
    rw [this]
    have h1 : Integrable (Qi X s t) P := by
      obtain ⟨M, hM1, hM⟩ := C.bd t
      have := (C.Q_mean hst (Z := fun _ => 1) (B := 1) (K := M) aestronglyMeasurable_const (by simp)
        (fun r hr hrt => by
          have := hM r hrt 1 (by norm_num)
          simp only [pow_one] at this
          simp only [one_mul]
          rwa [abs_of_nonneg (integral_nonneg fun ω => C.sol.nonneg r ω)])).1
      simpa using this
    exact aestronglyMeasurable_const.sub (h1.1.const_mul b)
  have pt : ∀ ω, Z ω * Dr a b X s t ω ^ 2 ≤ 2 * a ^ 2 * ((t : ℝ) - s) ^ 2 * Z ω +
      2 * b ^ 2 * (Z ω * Qi X s t ω ^ 2) := fun ω => by
    rw [C.Dr_eq]
    have : (a * ((t : ℝ) - s) - b * Qi X s t ω) ^ 2 ≤ 2 * a ^ 2 * ((t : ℝ) - s) ^ 2 +
        2 * b ^ 2 * Qi X s t ω ^ 2 := by
      nlinarith [sq_nonneg (a * ((t : ℝ) - s) + b * Qi X s t ω)]
    have := mul_le_mul_of_nonneg_left this (hZ0 ω)
    linarith
  have i2 : Integrable (fun ω => Z ω * Dr a b X s t ω ^ 2) P :=
    int_of_le (mZ.mul (mD.pow 2)) i1 fun ω => by
      rw [abs_of_nonneg (mul_nonneg (hZ0 ω) (sq_nonneg _))]; exact pt ω
  refine ⟨i2, (integral_mono i2 i1 pt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (iZ.const_mul _) (q1.const_mul _), integral_const_mul, integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * b ^ 2 by positivity)]

set_option maxHeartbeats 3000000 in
/-- second moment of the main part of the remainder -/
lemma Ctx.R1 (C : Ctx P W a b σ x X) : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ s t : ℝ≥0, s < t →
    Integrable (fun ω => (Jm a b X s t ω - σ * √(X s ω) * (W t ω - W s ω)
        + (-(σ ^ 2 / 4)) * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2) P ∧
    ∫ ω, (Jm a b X s t ω - σ * √(X s ω) * (W t ω - W s ω)
        + (-(σ ^ 2 / 4)) * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s))) ^ 2 ∂P ≤
      C3 * ((t : ℝ) - s) ^ 3 * (∫ ω, 1 / (X s ω + ((t : ℝ) - s)) ∂P +
        ∫ ω, (X s ω + ((t : ℝ) - s)) ∂P) := by
  have ha := C.ha
  have hb := C.hb
  have hσ := C.hσ
  set C1 : ℝ := 2 * (1 + a) ^ 2 + 2 * σ ^ 2 * (1 + a) with hC1
  have C10 : 0 ≤ C1 := by positivity
  set C2 : ℝ := 8 * a ^ 2 + 576 * σ ^ 4 * C1 + 4 + 8 * b ^ 2 * C1 with hC2
  have C20 : 0 ≤ C2 := by positivity
  refine ⟨σ ^ 2 * (2 * C2 + 2 * (σ ^ 2 * (C2 + 1)) + 2 * C2 + 2 + σ ^ 2), by positivity,
    fun s t hlt => ?_⟩
  have hst := hlt.le
  set h : ℝ := (t : ℝ) - s with hh
  have hpos : 0 < h := sub_pos.2 hlt
  set Z : Ω → ℝ := fun ω => 1 / (X s ω + h) with hZ
  have ζpos : ∀ ω, 0 < X s ω + h := fun ω => by linarith [C.sol.nonneg s ω]
  have pZ : Past P W s Z := (C.past s).comp (F := fun y => 1 / (y + h)) (by fun_prop)
  have mZ := pZ.aesm C.wm
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => (one_div_pos.2 (ζpos ω)).le
  have hB : ∀ ω, |Z ω| ≤ 1 / h := fun ω => by
    rw [abs_of_nonneg (hZ0 ω)]
    exact one_div_le_one_div_of_le hpos (by linarith [C.sol.nonneg s ω])
  have iZ : Integrable Z P := int_of_le mZ (integrable_const _) hB
  set Z2 : Ω → ℝ := fun ω => Z ω * (1 / (X s ω + h) ^ 2) with hZ2
  have pZ2 : Past P W s Z2 := pZ.mul
    ((C.past s).comp (F := fun y => 1 / (y + h) ^ 2) (by fun_prop))
  have hZ20 : ∀ ω, 0 ≤ Z2 ω := fun ω => mul_nonneg (hZ0 ω) (by positivity)
  have hB2 : ∀ ω, |Z2 ω| ≤ 1 / h * (1 / h ^ 2) := fun ω => by
    rw [abs_of_nonneg (hZ20 ω)]
    have h1 : 1 / (X s ω + h) ^ 2 ≤ 1 / h ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hpos.le (by linarith [C.sol.nonneg s ω]) 2
    exact mul_le_mul ((le_abs_self _).trans (hB ω)) h1 (by positivity) (by positivity)
  set E0 := ∫ ω, Z ω ∂P with hE0
  set E1 := ∫ ω, (X s ω + h) ∂P with hE1
  have E00 : 0 ≤ E0 := integral_nonneg hZ0
  have E10 : 0 ≤ E1 := integral_nonneg fun ω => (ζpos ω).le
  have mx1 : ∀ r, s ≤ r → r ≤ t → ∫ ω, Z ω * X r ω ^ 2 ∂P ≤ C1 * E1 := fun r hr hrt => by
    refine (C.MX2 hr hrt pZ hB hZ0).trans (le_of_eq ?_)
    rw [← hC1]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := (ζpos ω).ne'
    simp only [hZ, ← hh]; field_simp
  have mx2 : ∀ r, s ≤ r → r ≤ t → ∫ ω, Z2 ω * X r ω ^ 2 ∂P ≤ C1 * E0 := fun r hr hrt => by
    refine (C.MX2 hr hrt pZ2 hB2 hZ20).trans (le_of_eq ?_)
    rw [← hC1]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := (ζpos ω).ne'
    simp only [hZ2, hZ, ← hh]; field_simp
  -- bounds at an intermediate time
  have bD : ∀ r, s ≤ r → r ≤ t → Integrable (fun ω => Z ω * Dr a b X s r ω ^ 2) P ∧
      ∫ ω, Z ω * Dr a b X s r ω ^ 2 ∂P ≤ h ^ 2 * (2 * a ^ 2 * E0 + 2 * b ^ 2 * (C1 * E1)) := by
    intro r hr hrt
    have h1 : (r : ℝ) - s ≤ h := by have : (r : ℝ) ≤ t := hrt
                                    linarith
    have h0 : 0 ≤ (r : ℝ) - s := sub_nonneg.2 hr
    obtain ⟨d1, d2⟩ := C.D2 hr mZ hB hZ0 (fun r' h1 h2 => mx1 r' h1 (h2.trans hrt))
    refine ⟨d1, d2.trans ?_⟩
    gcongr
  have bJ : ∀ r, s ≤ r → r ≤ t → Integrable (fun ω => Z2 ω * Jm a b X s r ω ^ 4) P ∧
      ∫ ω, Z2 ω * Jm a b X s r ω ^ 4 ∂P ≤ 9 * σ ^ 4 * h ^ 2 * (C1 * E0) := by
    intro r hr hrt
    have h1 : (r : ℝ) - s ≤ h := by have : (r : ℝ) ≤ t := hrt
                                    linarith
    have h0 : 0 ≤ (r : ℝ) - s := sub_nonneg.2 hr
    obtain ⟨d1, d2⟩ := C.ito4 hr pZ2 hB2 hZ20 (mul_nonneg C10 E00)
      (fun r' h1 h2 => mx2 r' h1 (h2.trans hrt))
    refine ⟨d1, d2.trans ?_⟩
    gcongr
  have msq : ∀ r, Measurable (fun ω => √(X r ω)) := fun r =>
    Real.continuous_sqrt.measurable.comp (C.sol.measurable r)
  have bq : ∀ r, s ≤ r → r ≤ t →
      Integrable (fun ω => Z ω * (√(X r ω) - √(X s ω)) ^ 4) P ∧
      ∫ ω, Z ω * (√(X r ω) - √(X s ω)) ^ 4 ∂P ≤ C2 * h ^ 2 * (E0 + E1) := by
    intro r hr hrt
    obtain ⟨d1, d2⟩ := bD r hr hrt
    obtain ⟨j1, j2⟩ := bJ r hr hrt
    have i1 := ((d1.const_mul 4).add (j1.const_mul 64)).add (iZ.const_mul (4 * h ^ 2))
    have pt : ∀ ω, Z ω * (√(X r ω) - √(X s ω)) ^ 4 ≤ 4 * (Z ω * Dr a b X s r ω ^ 2) +
        64 * (Z2 ω * Jm a b X s r ω ^ 4) + 4 * h ^ 2 * Z ω := fun ω => by
      have := mul_le_mul_of_nonneg_left (pt1 (C.sol.nonneg r ω) (C.sol.nonneg s ω) hpos
        (C.X_eq s r ω)) (hZ0 ω)
      simp only [hZ2]
      linarith
    have i2 : Integrable (fun ω => Z ω * (√(X r ω) - √(X s ω)) ^ 4) P :=
      int_of_le (mZ.mul (((msq r).sub (msq s)).pow_const 4).aestronglyMeasurable) i1 fun ω => by
        rw [abs_of_nonneg (mul_nonneg (hZ0 ω) (by positivity))]; exact pt ω
    refine ⟨i2, (integral_mono i2 i1 pt).trans ?_⟩
    have a2 := integral_add ((d1.const_mul 4).add (j1.const_mul 64)) (iZ.const_mul (4 * h ^ 2))
    have a1 := integral_add (d1.const_mul 4) (j1.const_mul 64)
    simp only [Pi.add_apply] at a1 a2 ⊢
    rw [a2, a1, integral_const_mul, integral_const_mul, integral_const_mul]
    have k1 : 0 ≤ h ^ 2 * (b ^ 2 * C1) * E0 := by positivity
    have k2 : 0 ≤ h ^ 2 * (8 * a ^ 2 + 576 * σ ^ 4 * C1 + 4) * E1 := by positivity
    rw [hC2]
    nlinarith
  have hsx : MemLp (fun ω => √(X s ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq (msq s).aestronglyMeasurable).2 ?_
    exact (C.int1 s).congr (ae_of_all _ fun ω => (Real.sq_sqrt (C.sol.nonneg s ω)).symm)
  have pθ : Past P W s (fun ω => σ * √(X s ω)) :=
    ((C.past s).comp (F := fun y => √y) (by fun_prop)).cmul σ
  have iθ : Integrable (fun ω => (σ * √(X s ω)) ^ 2) P := (hsx.const_mul σ).integrable_sq
  have bL : ∀ r, s ≤ r → r ≤ t →
      Integrable (fun ω => Z ω * (Jm a b X s r ω - σ * √(X s ω) * (W r ω - W s ω)) ^ 2) P ∧
      ∫ ω, Z ω * (Jm a b X s r ω - σ * √(X s ω) * (W r ω - W s ω)) ^ 2 ∂P ≤
        σ ^ 2 * (C2 + 1) * h ^ 2 * (E0 + E1) := by
    intro r hr hrt
    have h1 : (r : ℝ) - s ≤ h := by have : (r : ℝ) ≤ t := hrt
                                    linarith
    have h0 : 0 ≤ (r : ℝ) - s := sub_nonneg.2 hr
    have hh2 := (C.ito hr 0 pθ iθ pZ hB).2 (σ ^ 2 * (C2 + 1) * h * (E0 + E1)) hZ0
      (fun r' hr' hrt' => by
        obtain ⟨b1, b2⟩ := bq r' hr' (hrt'.trans hrt)
        have i1 := (b1.const_mul (σ ^ 2 / h)).add (iZ.const_mul (σ ^ 2 * h))
        have pt : ∀ ω, Z ω * (σ * √(X r' ω) - σ * √(X s ω) + 2 * 0 * (W r' ω - W s ω)) ^ 2 ≤
            σ ^ 2 / h * (Z ω * (√(X r' ω) - √(X s ω)) ^ 4) + σ ^ 2 * h * Z ω := fun ω => by
          set q := √(X r' ω) - √(X s ω)
          have e1 : (σ * √(X r' ω) - σ * √(X s ω) + 2 * 0 * (W r' ω - W s ω)) ^ 2 =
            σ ^ 2 * q ^ 2 := by simp only [q]; ring
          have e2 : q ^ 2 ≤ q ^ 4 / h + h := by
            have : 0 ≤ (q ^ 2 - h) ^ 2 / h := by positivity
            have e3 : (q ^ 2 - h) ^ 2 / h = q ^ 4 / h + h - 2 * q ^ 2 := by field_simp; ring
            nlinarith [sq_nonneg q]
          rw [e1]
          have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (hZ0 ω) (sq_nonneg σ))
          calc _ = Z ω * σ ^ 2 * q ^ 2 := by ring
            _ ≤ _ := this
            _ = _ := by ring
        refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (hZ0 ω) (sq_nonneg _))
          i1 (ae_of_all _ pt)).trans ?_
        simp only [Pi.add_apply]
        rw [integral_add (b1.const_mul _) (iZ.const_mul _), integral_const_mul, integral_const_mul]
        have k1 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ σ ^ 2 / h by positivity)
        have k2 : σ ^ 2 / h * (C2 * h ^ 2 * (E0 + E1)) = σ ^ 2 * C2 * h * (E0 + E1) := by
          field_simp
        have k3 : 0 ≤ σ ^ 2 * h * E1 := by positivity
        nlinarith)
    have e : ∀ ω, Jm a b X s r ω - σ * √(X s ω) * (W r ω - W s ω) + 0 * ((W r ω - W s ω) ^ 2 -
        ((r : ℝ) - s)) = Jm a b X s r ω - σ * √(X s ω) * (W r ω - W s ω) := fun ω => by ring
    simp only [e] at hh2
    refine ⟨hh2.1, hh2.2.trans ?_⟩
    calc _ ≤ h * (σ ^ 2 * (C2 + 1) * h * (E0 + E1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  -- conclusion
  have fin := (C.ito hst (-(σ ^ 2 / 4)) pθ iθ (Past.const 1) (B := 1) (by simp)).2
    (σ ^ 2 * (2 * C2 + 2 * (σ ^ 2 * (C2 + 1)) + 2 * C2 + 2 + σ ^ 2) * h ^ 2 * (E0 + E1))
    (fun _ => zero_le_one) (fun r hr hrt => by
      have h1 : (r : ℝ) - s ≤ h := by have : (r : ℝ) ≤ t := hrt
                                      linarith
      obtain ⟨d1, d2⟩ := bD r hr hrt
      obtain ⟨l1, l2⟩ := bL r hr hrt
      obtain ⟨q1, q2⟩ := bq r hr hrt
      obtain ⟨w1, w2⟩ := C.incr2 hr pZ iZ
      have i1 := (d1.const_mul 2).add (l1.const_mul 2)
      have i2 := i1.add (q1.const_mul 2)
      have i3 := i2.add (iZ.const_mul (2 * h ^ 2))
      have i4 := i3.add (w1.const_mul (σ ^ 2 * h))
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
        (i4.const_mul (σ ^ 2)) (ae_of_all _ fun ω => ?_)).trans ?_
      · simp only [one_mul, Pi.add_apply]
        exact pt2 (C.sol.nonneg r ω) (C.sol.nonneg s ω) hpos hσ (C.X_eq s r ω)
      · rw [integral_const_mul]
        simp only [Pi.add_apply]
        have a4 := integral_add i3 (w1.const_mul (σ ^ 2 * h))
        have a3 := integral_add i2 (iZ.const_mul (2 * h ^ 2))
        have a2 := integral_add i1 (q1.const_mul 2)
        have a1 := integral_add (d1.const_mul 2) (l1.const_mul 2)
        simp only [Pi.add_apply] at a1 a2 a3 a4
        rw [a4, a3, a2, a1, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, w2]
        rw [show σ ^ 2 * (2 * C2 + 2 * (σ ^ 2 * (C2 + 1)) + 2 * C2 + 2 + σ ^ 2) * h ^ 2 * (E0 + E1)
          = σ ^ 2 * ((2 * C2 + 2 * (σ ^ 2 * (C2 + 1)) + 2 * C2 + 2 + σ ^ 2) * h ^ 2 * (E0 + E1))
          by ring]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
        have k0 : h ^ 2 * (2 * a ^ 2 * E0 + 2 * b ^ 2 * (C1 * E1)) ≤ C2 * h ^ 2 * (E0 + E1) := by
          have k1 : 0 ≤ h ^ 2 * (6 * a ^ 2 + 576 * σ ^ 4 * C1 + 4 + 8 * b ^ 2 * C1) * E0 := by
            positivity
          have k2 : 0 ≤ h ^ 2 * (8 * a ^ 2 + 576 * σ ^ 4 * C1 + 4 + 6 * b ^ 2 * C1) * E1 := by
            positivity
          rw [hC2]
          nlinarith
        have k3 : σ ^ 2 * h * (((r : ℝ) - s) * E0) ≤ σ ^ 2 * h * (h * E0) := by gcongr
        have k4 : 0 ≤ σ ^ 2 * h ^ 2 * E1 := by positivity
        have k5 : 0 ≤ h ^ 2 * E1 := by positivity
        nlinarith [d2.trans k0])
  simp only [one_mul] at fin
  refine ⟨fin.1, fin.2.trans (le_of_eq ?_)⟩
  ring

end rem


section rho
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

lemma Ctx.rho_eq (C : Ctx P W a b σ x X) (s t : ℝ≥0) (ω : Ω) :
    rho a b σ W X s t ω = (Jm a b X s t ω - σ * √(X s ω) * (W t ω - W s ω)
        + (-(σ ^ 2 / 4)) * ((W t ω - W s ω) ^ 2 - ((t : ℝ) - s)))
      - b * ∫ r in (s : ℝ)..t, (X r.toNNReal ω - X s ω) := by
  rw [intervalIntegral.integral_sub ((C.cont ω).intervalIntegrable _ _) intervalIntegrable_const]
  have := C.Dr_eq s t ω
  simp only [Qi] at this
  simp only [rho, Jm, this, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- moment bounds on `[0, T]` -/
lemma Ctx.Q_bd (C : Ctx P W a b σ x X) {s t : ℝ≥0} (hst : s ≤ t) {M : ℝ}
    (hM : ∀ r ≤ t, ∀ n ≤ 4, ∫ ω, X r ω ^ n ∂P ≤ M) :
    Integrable (Qi X s t) P ∧ ∫ ω, Qi X s t ω ∂P ≤ M * ((t : ℝ) - s) := by
  have h := C.Q_mean hst (Z := fun _ => 1) (B := 1) (K := M) aestronglyMeasurable_const (by simp)
    (fun r hr hrt => by
      have := hM r hrt 1 (by norm_num)
      simp only [pow_one] at this
      simp only [one_mul]
      rwa [abs_of_nonneg (integral_nonneg fun ω => C.sol.nonneg r ω)])
  simp only [one_mul] at h
  exact ⟨h.1, (le_abs_self _).trans h.2⟩

lemma Ctx.inc_facts (C : Ctx P W a b σ x X) (T : ℝ≥0) : ∃ C4 : ℝ, 0 ≤ C4 ∧
    ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      Integrable (fun ω => (X t ω - X s ω) ^ 2) P ∧
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C4 * ((t : ℝ) - s) ∧
      ∀ (Z : Ω → ℝ) (B : ℝ), Past P W s Z → (∀ ω, |Z ω| ≤ B) →
        |∫ ω, Z ω * (X t ω - X s ω) ∂P| ≤ B * (C4 * ((t : ℝ) - s)) := by
  have ha := C.ha
  have hb := C.hb
  obtain ⟨M, hM1, hM⟩ := C.bd T
  have hT0 : (0 : ℝ) ≤ T := T.2
  refine ⟨2 * (T * (2 * a ^ 2 + 2 * b ^ 2 * M)) + 2 * (σ ^ 2 * (M + a * T)) + (a + b * M),
    by positivity, fun s t hst htT => ?_⟩
  have h0 : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
  have hT : (t : ℝ) - s ≤ T := by
    have : (t : ℝ) ≤ T := htT
    linarith [s.2]
  have hM' : ∀ r ≤ t, ∀ n ≤ 4, ∫ ω, X r ω ^ n ∂P ≤ M := fun r hr => hM r (hr.trans htT)
  obtain ⟨d1, d2⟩ := C.D2 hst (Z := fun _ => 1) (B := 1) (K := M) aestronglyMeasurable_const
    (by simp) (fun _ => zero_le_one) (fun r hr hrt => by
      simpa using hM' r hrt 2 (by norm_num))
  obtain ⟨j1, j2⟩ := C.M2 hst (Z := fun _ => 1) (B := 1) (Past.const 1) (by simp)
    (fun _ => zero_le_one)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at d1 d2 j1 j2
  rw [integral_add (C.int1 s) (integrable_const _)] at j2
  have hs1 : ∫ ω, X s ω ∂P ≤ M := by simpa using hM' s hst 1 (by norm_num)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at j2
  have i2 := (d1.const_mul 2).add (j1.const_mul 2)
  have pt : ∀ ω, (X t ω - X s ω) ^ 2 ≤ 2 * Dr a b X s t ω ^ 2 + 2 * Jm a b X s t ω ^ 2 := by
    intro ω
    rw [C.X_eq s t ω]
    nlinarith [sq_nonneg (Dr a b X s t ω - Jm a b X s t ω)]
  have i1 : Integrable (fun ω => (X t ω - X s ω) ^ 2) P :=
    int_of_le (((C.sol.measurable t).sub (C.sol.measurable s)).pow_const 2).aestronglyMeasurable
      i2 fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact pt ω
  refine ⟨i1, ?_, ?_⟩
  · refine (integral_mono i1 i2 pt).trans ?_
    have a1 := integral_add (d1.const_mul 2) (j1.const_mul 2)
    simp only [Pi.add_apply] at a1 ⊢
    rw [a1, integral_const_mul, integral_const_mul]
    have k1 : ((t : ℝ) - s) ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 * M) ≤
        ((t : ℝ) - s) * (T * (2 * a ^ 2 + 2 * b ^ 2 * M)) := by
      have : 0 ≤ 2 * a ^ 2 + 2 * b ^ 2 * M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hT (mul_nonneg h0 this)]
    have k2 : ((t : ℝ) - s) * (σ ^ 2 * (∫ ω, X s ω ∂P + a * ((t : ℝ) - s))) ≤
        ((t : ℝ) - s) * (σ ^ 2 * (M + a * T)) := by gcongr
    have k3 : 0 ≤ (a + b * M) * ((t : ℝ) - s) := by positivity
    nlinarith
  · intro Z B pZ hB
    have mZ := pZ.aesm C.wm
    have hB0 : 0 ≤ B := by
      obtain ⟨ω⟩ : Nonempty Ω := P.nonempty_of_neZero
      exact (abs_nonneg _).trans (hB ω)
    obtain ⟨z1, z2⟩ := C.J_int hst pZ hB
    obtain ⟨q1, q2⟩ := C.Q_bd hst hM'
    have iD : Integrable (Dr a b X s t) P := by
      have : Dr a b X s t = fun ω => a * ((t : ℝ) - s) - b * Qi X s t ω := funext (C.Dr_eq s t)
      rw [this]; exact (integrable_const _).sub (q1.const_mul b)
    have e : ∀ ω, Z ω * (X t ω - X s ω) = Z ω * Dr a b X s t ω + Z ω * Jm a b X s t ω := by
      intro ω; rw [C.X_eq s t ω]; ring
    simp only [e]
    rw [integral_add (int_Z mZ hB iD) z1, z2, add_zero]
    calc |∫ ω, Z ω * Dr a b X s t ω ∂P| ≤ ∫ ω, |Z ω * Dr a b X s t ω| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, B * (a * ((t : ℝ) - s) + b * Qi X s t ω) ∂P := by
          refine integral_mono (int_Z mZ hB iD).abs
            (((integrable_const _).add (q1.const_mul b)).const_mul B) fun ω => ?_
          simp only [abs_mul]
          refine mul_le_mul (hB ω) ?_ (abs_nonneg _) hB0
          rw [C.Dr_eq]
          have h1 := mul_nonneg hb (C.Qi_nonneg hst ω)
          have h2 := mul_nonneg ha.le h0
          rw [abs_le]; constructor <;> linarith
      _ = B * (a * ((t : ℝ) - s) + b * ∫ ω, Qi X s t ω ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (q1.const_mul b),
            integral_const_mul b]
          simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          have k1 : b * ∫ ω, Qi X s t ω ∂P ≤ b * (M * ((t : ℝ) - s)) :=
            mul_le_mul_of_nonneg_left q2 hb
          have k2 : 0 ≤ (2 * (T * (2 * a ^ 2 + 2 * b ^ 2 * M)) + 2 * (σ ^ 2 * (M + a * T))) *
            ((t : ℝ) - s) := by positivity
          nlinarith

lemma Ctx.rho_facts (C : Ctx P W a b σ x X) (T : ℝ≥0) : ∃ Cr : ℝ, 0 ≤ Cr ∧
    ∀ s t : ℝ≥0, s < t → t ≤ T →
      Integrable (fun ω => rho a b σ W X s t ω ^ 2) P ∧
      ∫ ω, rho a b σ W X s t ω ^ 2 ∂P ≤
        Cr * ((t : ℝ) - s) ^ 3 * (∫ ω, 1 / (X s ω + ((t : ℝ) - s)) ∂P + 1) ∧
      ∀ (Z : Ω → ℝ), Past P W s Z → (∀ ω, |Z ω| ≤ 1) →
        Integrable (fun ω => Z ω * rho a b σ W X s t ω) P ∧
        |∫ ω, Z ω * rho a b σ W X s t ω ∂P| ≤ Cr * ((t : ℝ) - s) ^ 2 := by
  have ha := C.ha
  have hb := C.hb
  have hσ := C.hσ
  obtain ⟨C3, C30, hC3⟩ := C.R1
  obtain ⟨C4, C40, hC4⟩ := C.inc_facts T
  obtain ⟨M, hM1, hM⟩ := C.bd T
  have hT0 : (0 : ℝ) ≤ T := T.2
  refine ⟨2 * C3 * (1 + M + T) + 2 * b ^ 2 * C4 + b * C4, by positivity, fun s t hlt htT => ?_⟩
  have hst := hlt.le
  set h : ℝ := (t : ℝ) - s with hh
  have hpos : 0 < h := sub_pos.2 hlt
  have hT : h ≤ T := by
    have : (t : ℝ) ≤ T := htT
    linarith [s.2]
  set N : Ω → ℝ := fun ω => ∫ r in (s : ℝ)..t, (X r.toNNReal ω - X s ω) with hN
  set R : Ω → ℝ := fun ω => Jm a b X s t ω - σ * √(X s ω) * (W t ω - W s ω)
        + (-(σ ^ 2 / 4)) * ((W t ω - W s ω) ^ 2 - h) with hR
  have eR : ∀ ω, rho a b σ W X s t ω = R ω - b * N ω := fun ω => C.rho_eq s t ω
  obtain ⟨r1, r2⟩ := hC3 s t hlt
  have cN : ∀ ω, Continuous fun r : ℝ => X r.toNNReal ω - X s ω := fun ω =>
    (C.cont ω).sub continuous_const
  have mN : ∀ r : ℝ, Measurable fun ω => X r.toNNReal ω - X s ω := fun r =>
    (C.sol.measurable _).sub (C.sol.measurable _)
  have hmem : ∀ r ∈ Set.Icc (s : ℝ) t, s ≤ r.toNNReal ∧ r.toNNReal ≤ t ∧
      ((r.toNNReal : ℝ) - s ≤ h) ∧ 0 ≤ ((r.toNNReal : ℝ) - s) := fun r hr => by
    have h1 := NNReal.le_toNNReal_of_coe_le hr.1
    have h2 := Real.toNNReal_le_iff_le_coe.2 hr.2
    have h3 : (r.toNNReal : ℝ) ≤ t := h2
    exact ⟨h1, h2, by linarith, sub_nonneg.2 h1⟩
  have n2 := path_sq (P := P) (NNReal.coe_le_coe.2 hst) cN mN (Z := fun _ => 1)
    aestronglyMeasurable_const (fun _ => zero_le_one) (K := C4 * h) (fun r hr => by
      obtain ⟨h1, h2, h3, h4⟩ := hmem r hr
      obtain ⟨c1, c2, _⟩ := hC4 s _ h1 (h2.trans htT)
      simp only [one_mul]
      exact ⟨c1, c2.trans (mul_le_mul_of_nonneg_left h3 C40)⟩)
  simp only [one_mul] at n2
  obtain ⟨n21, n22⟩ := n2
  have pt : ∀ ω, rho a b σ W X s t ω ^ 2 ≤ 2 * R ω ^ 2 + 2 * b ^ 2 * N ω ^ 2 := fun ω => by
    rw [eR]; nlinarith [sq_nonneg (R ω + b * N ω)]
  have i1 := (r1.const_mul 2).add (n21.const_mul (2 * b ^ 2))
  have mrho : Measurable (rho a b σ W X s t) := by
    have m1 := C.sol.measurable t
    have m2 := C.sol.measurable s
    have m3 := C.wm t
    have m4 := C.wm s
    have m5 : Measurable (fun ω => √(X s ω)) := Real.continuous_sqrt.measurable.comp m2
    unfold rho
    fun_prop
  have i2 : Integrable (fun ω => rho a b σ W X s t ω ^ 2) P :=
    int_of_le (mrho.pow_const 2).aestronglyMeasurable i1 fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pt ω
  have E00 : 0 ≤ ∫ ω, 1 / (X s ω + h) ∂P := integral_nonneg fun ω => by
    have := C.sol.nonneg s ω
    positivity
  refine ⟨i2, ?_, fun Z pZ hB => ?_⟩
  · refine (integral_mono i2 i1 pt).trans ?_
    have a1 := integral_add (r1.const_mul 2) (n21.const_mul (2 * b ^ 2))
    refine (le_of_eq a1).trans ?_
    rw [integral_const_mul, integral_const_mul]
    have E1 : ∫ ω, (X s ω + h) ∂P ≤ M + T := by
      rw [integral_add (C.int1 s) (integrable_const _)]
      have : ∫ ω, X s ω ∂P ≤ M := by simpa using hM s (hst.trans htT) 1 (by norm_num)
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    set E0 := ∫ ω, 1 / (X s ω + h) ∂P
    have k1 : C3 * h ^ 3 * (E0 + ∫ ω, (X s ω + h) ∂P) ≤ C3 * h ^ 3 * ((1 + M + T) * (E0 + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ (M + T) * E0 := by positivity
      nlinarith
    have k2 : 2 * b ^ 2 * (h ^ 2 * (C4 * h)) ≤ 2 * b ^ 2 * C4 * h ^ 3 * (E0 + 1) := by
      have : 0 ≤ 2 * b ^ 2 * C4 * h ^ 3 * E0 := by positivity
      nlinarith
    have k3 : 0 ≤ b * C4 * h ^ 3 * (E0 + 1) := by positivity
    have k4 := mul_le_mul_of_nonneg_left n22 (show 0 ≤ 2 * b ^ 2 by positivity)
    have k5 := r2.trans k1
    calc _ ≤ 2 * (C3 * h ^ 3 * ((1 + M + T) * (E0 + 1))) + 2 * b ^ 2 * C4 * h ^ 3 * (E0 + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left k5 (by norm_num)) (k4.trans k2)
      _ ≤ _ := by linarith
  · have mZ := pZ.aesm C.wm
    have hsx : MemLp (fun ω => √(X s ω)) 2 P := by
      refine (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.measurable.comp (C.sol.measurable s)).aestronglyMeasurable).2 ?_
      exact (C.int1 s).congr (ae_of_all _ fun ω => (Real.sq_sqrt (C.sol.nonneg s ω)).symm)
    have pθ : Past P W s (fun ω => σ * √(X s ω)) :=
      ((C.past s).comp (F := fun y => √y) (by fun_prop)).cmul σ
    obtain ⟨u1, u2⟩ := (C.ito hst (-(σ ^ 2 / 4)) pθ (hsx.const_mul σ).integrable_sq pZ hB).1
    obtain ⟨v1, v2⟩ := path_mean (P := P) (NNReal.coe_le_coe.2 hst) cN mN mZ hB
      (K := C4 * h) (K' := 2 * M) (fun r hr => by
        obtain ⟨h1, h2, h3, h4⟩ := hmem r hr
        obtain ⟨_, _, c3⟩ := hC4 s _ h1 (h2.trans htT)
        refine ⟨(C.int1 _).sub (C.int1 s), ?_, ?_⟩
        · have e1 : ∫ ω, X r.toNNReal ω ∂P ≤ M := by
            simpa using hM _ (h2.trans htT) 1 (by norm_num)
          have e2 : ∫ ω, X s ω ∂P ≤ M := by simpa using hM s (hst.trans htT) 1 (by norm_num)
          calc ∫ ω, |X r.toNNReal ω - X s ω| ∂P ≤ ∫ ω, (X r.toNNReal ω + X s ω) ∂P :=
                integral_mono ((C.int1 _).sub (C.int1 s)).abs ((C.int1 _).add (C.int1 s))
                  fun ω => by
                    have p1 := C.sol.nonneg s ω
                    have p2 := C.sol.nonneg r.toNNReal ω
                    simp only [abs_le]
                    constructor <;> linarith
            _ ≤ _ := by rw [integral_add (C.int1 _) (C.int1 s)]; linarith
        · refine (c3 Z 1 pZ hB).trans ?_
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left h3 C40)
    have e : ∀ ω, Z ω * rho a b σ W X s t ω = Z ω * R ω - b * (Z ω * N ω) := fun ω => by
      rw [eR]; ring
    simp only [e]
    refine ⟨u1.sub (v1.const_mul b), ?_⟩
    have a1 : ∫ ω, (Z ω * R ω - b * (Z ω * N ω)) ∂P = 0 - b * ∫ ω, Z ω * N ω ∂P := by
      rw [← integral_const_mul, ← u2]; exact integral_sub u1 (v1.const_mul b)
    rw [a1, zero_sub, abs_neg, abs_mul, abs_of_nonneg hb]
    calc b * |∫ ω, Z ω * N ω ∂P| ≤ b * (C4 * h * h) := mul_le_mul_of_nonneg_left v2 hb
      _ ≤ _ := by
        have : 0 ≤ (2 * C3 * (1 + M + T) + 2 * b ^ 2 * C4) * h ^ 2 := by positivity
        nlinarith

end rho


/-- one step of the scheme -/
noncomputable def stp (a b σ h y w : ℝ) : ℝ :=
  y + (a - b * y) * h + σ * √y * w + σ ^ 2 / 4 * (w ^ 2 - h)

section step
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

lemma Ctx.step (C : Ctx P W a b σ x X) (T : ℝ≥0) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ s t : ℝ≥0, s < t → t ≤ T → ∀ Y : Ω → ℝ, Past P W s Y → Integrable Y P →
      Past P W t (fun ω => stp a b σ ((t : ℝ) - s) (Y ω) (W t ω - W s ω)) ∧
      Integrable (fun ω => stp a b σ ((t : ℝ) - s) (Y ω) (W t ω - W s ω)) P ∧
      ∫ ω, √((X t ω - stp a b σ ((t : ℝ) - s) (Y ω) (W t ω - W s ω)) ^ 2 + ((t : ℝ) - s) ^ 2) ∂P ≤
        (1 + b * ((t : ℝ) - s)) * ∫ ω, √((X s ω - Y ω) ^ 2 + ((t : ℝ) - s) ^ 2) ∂P +
        Cs * ((t : ℝ) - s) ^ 2 * (∫ ω, 1 / (X s ω + ((t : ℝ) - s)) ∂P + 1) := by
  have hb := C.hb
  have hσ := C.hσ
  obtain ⟨Cr, Cr0, hCr⟩ := C.rho_facts T
  refine ⟨2 * Cr + 6 * σ ^ 2 + 96 * σ ^ 4, by positivity, fun s t hlt htT Y pY iY => ?_⟩
  have hst := hlt.le
  set h : ℝ := (t : ℝ) - s with hh
  have hpos : 0 < h := sub_pos.2 hlt
  have mY := pY.aesm C.wm
  have psY : Past P W s (fun ω => √(Y ω)) := pY.comp (F := fun y => √y) (by fun_prop)
  have psX : Past P W s (fun ω => √(X s ω)) := (C.past s).comp (F := fun y => √y) (by fun_prop)
  have sqb : ∀ y : ℝ, |√y| ≤ 1 + |y| := fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.sqrt_le_left (by positivity)]
    nlinarith [le_abs_self y, abs_nonneg y]
  have isY : Integrable (fun ω => √(Y ω)) P :=
    int_of_le (psY.aesm C.wm) ((integrable_const 1).add iY.abs) fun ω => sqb _
  have isX : Integrable (fun ω => √(X s ω)) P :=
    int_of_le (psX.aesm C.wm) ((integrable_const 1).add (C.int1 s).abs) fun ω => sqb _
  have pw : Past P W t (fun ω => W t ω - W s ω) := (Past.path le_rfl).sub (Past.path hst)
  have pY' : Past P W t (fun ω => stp a b σ h (Y ω) (W t ω - W s ω)) :=
    (pY.mono hst).comp2 pw (F := fun p => stp a b σ h p.1 p.2) (by unfold stp; fun_prop)
  have iY' : Integrable (fun ω => stp a b σ h (Y ω) (W t ω - W s ω)) P := by
    have q := (poly4 C.wm C.bm hst (psY.cmul σ) (Past.const (σ ^ 2 / 4)) (Past.const 0)
      (Past.const 0) (((iY.const_mul (1 - b * h)).add (integrable_const (a * h - σ ^ 2 / 4 * h))))
      (isY.const_mul σ) (integrable_const _) (integrable_const 0) (integrable_const 0)).1
    refine q.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, stp]; ring
  refine ⟨pY', iY', ?_⟩
  obtain ⟨r1, r2, r3⟩ := hCr s t hlt htT
  set φ : Ω → ℝ := fun ω => √((X s ω - Y ω) ^ 2 + h ^ 2) with hφ
  have φpos : ∀ ω, 0 < φ ω := fun ω => Real.sqrt_pos.2 (by positivity)
  have φb : ∀ u : ℝ, √(u ^ 2 + h ^ 2) ≤ |u| + h := fun u => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs u, mul_nonneg (abs_nonneg u) hpos.le]
  have φe : ∀ ω, |X s ω - Y ω| ≤ φ ω := fun ω =>
    Real.abs_le_sqrt (by nlinarith [sq_nonneg h])
  have pφ : Past P W s φ :=
    (C.past s).comp2 pY (F := fun p => √((p.1 - p.2) ^ 2 + h ^ 2)) (by fun_prop)
  have iφ : Integrable φ P :=
    int_of_le (pφ.aesm C.wm) (((C.int1 s).sub iY).abs.add (integrable_const h)) fun ω => by
      rw [abs_of_nonneg (φpos ω).le]; exact φb _
  set V : Ω → ℝ := fun ω => (X s ω - Y ω) / φ ω with hV
  have pV : Past P W s V := ((C.past s).sub pY).comp2 pφ (F := fun p => p.1 / p.2) (by fun_prop)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by
    rw [hV]; simp only [abs_div, abs_of_pos (φpos ω)]
    exact (div_le_one (φpos ω)).2 (φe ω)
  obtain ⟨u1, u2⟩ := r3 V pV hV1
  set G : Ω → ℝ := fun ω => 1 / (X s ω + h) with hG
  have pG : Past P W s G := (C.past s).comp (F := fun y => 1 / (y + h)) (by fun_prop)
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by
    have := C.sol.nonneg s ω
    simp only [hG]; positivity
  have iG : Integrable G P := int_of_le (pG.aesm C.wm) (integrable_const (1 / h)) fun ω => by
    rw [abs_of_nonneg (hG0 ω)]
    exact one_div_le_one_div_of_le hpos (by linarith [C.sol.nonneg s ω])
  have i0a := (iφ.const_mul (1 + b * h)).add u1
  have i0 := i0a.add (r1.const_mul (1 / h))
  have q := poly4 C.wm C.bm hst (pV.mul ((psX.sub psY).cmul σ)) (pG.cmul (6 * h * σ ^ 2))
    (Past.const 0) (pG.cmul (32 * σ ^ 4)) i0
    (int_Z (pV.aesm C.wm) hV1 ((isX.sub isY).const_mul σ)) (iG.const_mul (6 * h * σ ^ 2))
    (integrable_const 0) (iG.const_mul (32 * σ ^ 4))
  have mX' : AEStronglyMeasurable
      (fun ω => √((X t ω - stp a b σ h (Y ω) (W t ω - W s ω)) ^ 2 + h ^ 2)) P :=
    ((C.past t).comp2 pY' (F := fun p => √((p.1 - p.2) ^ 2 + h ^ 2)) (by fun_prop)).aesm C.wm
  have iL : Integrable
      (fun ω => √((X t ω - stp a b σ h (Y ω) (W t ω - W s ω)) ^ 2 + h ^ 2)) P :=
    int_of_le mX' (((C.int1 t).sub iY').abs.add (integrable_const h)) fun ω => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact φb _
  refine (integral_mono iL q.1 fun ω => ?_).trans ?_
  · have key := phi_step h (X s ω) (Y ω) σ (W t ω - W s ω) (rho a b σ W X s t ω) hpos
      (C.sol.nonneg s ω)
    -- Lipschitz step for the linear drift
    have lip : ∀ u v : ℝ, √((u - v) ^ 2 + h ^ 2) ≤ √(u ^ 2 + h ^ 2) + |v| := fun u v => by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : |u| ≤ √(u ^ 2 + h ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg h])
      have h2 := Real.sq_sqrt (show 0 ≤ u ^ 2 + h ^ 2 by positivity)
      have h3 : -(u * v) ≤ √(u ^ 2 + h ^ 2) * |v| := by
        calc -(u * v) ≤ |u * v| := neg_le_abs _
          _ = |u| * |v| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
      nlinarith [sq_abs v]
    have e1 : X t ω - stp a b σ h (Y ω) (W t ω - W s ω) =
        ((X s ω - Y ω) + σ * (√(X s ω) - √(Y ω)) * (W t ω - W s ω) + rho a b σ W X s t ω)
          - b * h * (X s ω - Y ω) := by
      simp only [stp, rho, ← hh]; ring
    have e2 := lip ((X s ω - Y ω) + σ * (√(X s ω) - √(Y ω)) * (W t ω - W s ω) +
      rho a b σ W X s t ω) (b * h * (X s ω - Y ω))
    have e3 : |b * h * (X s ω - Y ω)| ≤ b * h * φ ω := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (φe ω) (by positivity)
    simp only
    rw [e1]
    refine (e2.trans (add_le_add key e3)).trans (le_of_eq ?_)
    simp only [Pi.add_apply, hV, hG, hφ]
    ring
  · refine (le_of_eq q.2).trans ?_
    have a2 := integral_add i0a (r1.const_mul (1 / h))
    have a1 := integral_add (iφ.const_mul (1 + b * h)) u1
    simp only [Pi.add_apply] at a1 a2 ⊢
    rw [← hh, a2, a1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    set E0 := ∫ ω, G ω ∂P
    have E00 : 0 ≤ E0 := integral_nonneg hG0
    have k1 : 1 / h * ∫ ω, rho a b σ W X s t ω ^ 2 ∂P ≤ Cr * h ^ 2 * (E0 + 1) := by
      have r2' : ∫ ω, rho a b σ W X s t ω ^ 2 ∂P ≤ Cr * h ^ 3 * (E0 + 1) := r2
      refine (mul_le_mul_of_nonneg_left r2' (by positivity)).trans (le_of_eq ?_)
      field_simp
    have k2 := (le_abs_self _).trans u2
    have k3 : Cr * h ^ 2 ≤ Cr * h ^ 2 * (E0 + 1) := by
      have : 0 ≤ Cr * h ^ 2 * E0 := by positivity
      linarith
    have k4 : 0 ≤ (6 * σ ^ 2 + 96 * σ ^ 4) * h ^ 2 := by positivity
    linarith

end step


/-- lower Taylor bound with a split increment -/
lemma rpow_lower2 (p κ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hκ : p * (1 - p) / 2 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r1 r2 : ℝ, 0 ≤ 1 + r1 + r2 →
      1 + p * (r1 + r2) - κ * r1 ^ 2 - C * r1 ^ 4 - C * r2 ^ 2 ≤ (1 + r1 + r2) ^ p := by
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set k := (p * (1 - p) / 2 + κ) / 2 with hk
  have k1 : p * (1 - p) / 2 < k := by rw [hk]; linarith
  have k2 : k < κ := by rw [hk]; linarith
  have k0 : 0 < k := by linarith
  obtain ⟨C0, C00, hC0⟩ := rpow_lower p k hp0 hp1 k1
  set d := κ - k with hd
  have d0 : 0 < d := by rw [hd]; linarith
  refine ⟨16 * C0 + 4 * (k + C0) + 8 + k + k ^ 2 / d, by positivity, fun r1 r2 h0 => ?_⟩
  have main := hC0 (1 + r1 + r2) h0
  have e : 1 + r1 + r2 - 1 = r1 + r2 := by ring
  rw [e] at main
  have pos : 0 ≤ (1 + r1 + r2) ^ p := Real.rpow_nonneg h0 _
  have t0 : 0 ≤ k ^ 2 / d := by positivity
  have s1 : 0 ≤ r1 ^ 2 := sq_nonneg _
  have s2 : 0 ≤ r2 ^ 2 := sq_nonneg _
  have s4 : 0 ≤ r1 ^ 4 := by positivity
  rcases le_total (r2 ^ 2) (r1 ^ 2) with hc | hc
  · have h1 : (r1 + r2) ^ 4 ≤ 16 * r1 ^ 4 := by
      have : (r1 + r2) ^ 2 ≤ 4 * r1 ^ 2 := by nlinarith [sq_nonneg (r1 - r2)]
      have := pow_le_pow_left₀ (sq_nonneg _) this 2
      nlinarith
    have h2 : k * (r1 + r2) ^ 2 ≤ κ * r1 ^ 2 + (k + k ^ 2 / d) * r2 ^ 2 := by
      have h3 : 0 ≤ (d * r1 - k * r2) ^ 2 / d := by positivity
      have h4 : (d * r1 - k * r2) ^ 2 / d = d * r1 ^ 2 - 2 * k * (r1 * r2) + k ^ 2 / d * r2 ^ 2 := by
        field_simp; ring
      have h5 : κ = k + d := by rw [hd]; ring
      rw [h5]; nlinarith
    have h6 := mul_le_mul_of_nonneg_left h1 C00.le
    have h7 : 0 ≤ (4 * (k + C0) + 8 + k + k ^ 2 / d) * r1 ^ 4 := by positivity
    have h8 : 0 ≤ (16 * C0 + 4 * (k + C0) + 8) * r2 ^ 2 := by positivity
    linarith
  · have h1 : (r1 + r2) ^ 2 ≤ 4 * r2 ^ 2 := by nlinarith [sq_nonneg (r1 - r2)]
    have h9 : 0 ≤ (16 * C0 + 4 * (k + C0) + 8 + k + k ^ 2 / d) * r1 ^ 4 := by positivity
    have h10 : 0 ≤ κ * r1 ^ 2 := by have : 0 < κ := by linarith
                                    positivity
    rcases le_total ((r1 + r2) ^ 2) 1 with h | h
    · have h2 : (r1 + r2) ^ 4 ≤ (r1 + r2) ^ 2 := by nlinarith [sq_nonneg (r1 + r2)]
      have h3 : k * (r1 + r2) ^ 2 + C0 * (r1 + r2) ^ 4 ≤ (k + C0) * (4 * r2 ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 C00.le,
          mul_le_mul_of_nonneg_left h1 (show 0 ≤ k + C0 by positivity)]
      have h8 : 0 ≤ (16 * C0 + 8 + k + k ^ 2 / d) * r2 ^ 2 := by positivity
      linarith
    · have h2 : p * (r1 + r2) ≤ (r1 + r2) ^ 2 := by
        rcases le_total 0 (r1 + r2) with hr | hr
        · nlinarith
        · nlinarith
      have h8 : 0 ≤ (16 * C0 + 4 * (k + C0) + k + k ^ 2 / d) * r2 ^ 2 := by positivity
      linarith

/-- version for increments `J + D` of a positive base point `L` -/
lemma rpow_lower3 (p κ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hκ : p * (1 - p) / 2 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L J D : ℝ, 0 < L → 0 ≤ L + D + J →
      L ^ p + p * (L ^ (p - 1) * J + L ^ (p - 1) * D) - κ * (L ^ (p - 1) / L * J ^ 2)
        - C * (L ^ (p - 1) / L ^ 3 * J ^ 4) - C * (L ^ (p - 1) / L * D ^ 2) ≤ (L + D + J) ^ p := by
  obtain ⟨C, C0, hC⟩ := rpow_lower2 p κ hp0 hp1 hκ
  refine ⟨C, C0, fun L J D hL h0 => ?_⟩
  have e0 : 1 + J / L + D / L = (L + D + J) / L := by field_simp; ring
  have h := hC (J / L) (D / L) (by rw [e0]; positivity)
  rw [e0, Real.div_rpow h0 hL.le] at h
  have hLp : 0 < L ^ p := Real.rpow_pos_of_pos hL p
  rw [le_div_iff₀ hLp] at h
  refine le_trans (le_of_eq ?_) h
  have e1 : L ^ (p - 1) = L ^ p / L := by rw [Real.rpow_sub hL, Real.rpow_one]
  rw [e1]
  field_simp


section occ
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 1600000 in
/-- one-step occupation estimate near the origin -/
lemma Ctx.occ (C : Ctx P W a b σ x X) (T : ℝ≥0) {q : ℝ} (q0 : 0 < q) (q1 : q < 1)
    (hq : q < 2 * a / σ ^ 2) : ∃ K c M5 : ℝ, 1 ≤ K ∧ 0 < c ∧ 0 ≤ M5 ∧
    ∀ s t : ℝ≥0, s < t → t ≤ T →
      0 ≤ ∫ ω, (X s ω + K * ((t : ℝ) - s)) ^ (1 - q) ∂P ∧
      ∫ ω, (X s ω + K * ((t : ℝ) - s)) ^ (1 - q) ∂P ≤ M5 ∧
      ∫ ω, (X t ω + K * ((t : ℝ) - s)) ^ (1 - q) ∂P ≤ M5 ∧
      c * (((t : ℝ) - s) * ∫ ω, (X s ω + K * ((t : ℝ) - s)) ^ (-q) ∂P) ≤
        ∫ ω, (X t ω + K * ((t : ℝ) - s)) ^ (1 - q) ∂P
          - ∫ ω, (X s ω + K * ((t : ℝ) - s)) ^ (1 - q) ∂P + M5 * ((t : ℝ) - s) := by
  have ha := C.ha
  have hb := C.hb
  have hσ := C.hσ
  have hσ2 : 0 < σ ^ 2 := by positivity
  set p := 1 - q with hp
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hq' : q * σ ^ 2 < 2 * a := (lt_div_iff₀ hσ2).1 hq
  set κ := p * (q + 2 * a / σ ^ 2) / 4 with hκ
  have κ1 : p * (1 - p) / 2 < κ := by rw [hκ, show 1 - p = q by rw [hp]; ring]; nlinarith
  have κ2 : 0 < p * a - κ * σ ^ 2 := by
    have : κ * σ ^ 2 = p * (q * σ ^ 2 + 2 * a) / 4 := by rw [hκ]; field_simp
    rw [this]; nlinarith
  have κ0 : 0 < κ := by nlinarith
  obtain ⟨Cp, Cp0, hCp⟩ := rpow_lower3 p κ p0 p1 κ1
  set c0 := p * a - κ * σ ^ 2 with hc0
  set C1 : ℝ := 2 * (1 + a) ^ 2 + 2 * σ ^ 2 * (1 + a) with hC1
  have C10 : 0 < C1 := by positivity
  set A : ℝ := Cp * (9 * σ ^ 4 * C1 + 2 * a ^ 2) with hA
  have A0 : 0 < A := by positivity
  set K : ℝ := 1 + a + 2 * A / c0 with hK
  have Kq : 0 < 2 * A / c0 := by positivity
  have K1 : 1 ≤ K := by linarith
  have Ka : a ≤ K := by linarith
  have K0 : 0 < K := by linarith
  have AK : A / K ≤ c0 / 2 := by
    rw [div_le_iff₀ K0, hK]
    have : c0 / 2 * (1 + a + 2 * A / c0) = c0 / 2 * (1 + a) + A := by field_simp
    rw [this]; nlinarith [mul_pos κ2 (show 0 < 1 + a by linarith)]
  obtain ⟨M, hM1, hM⟩ := C.bd T
  have hT0 : (0 : ℝ) ≤ T := T.2
  set M4 : ℝ := 1 + M + K * T with hM4
  have M40 : 0 < M4 := by positivity
  set B5 : ℝ := p * b + 2 * Cp * b ^ 2 * C1 * T with hB5
  have B50 : 0 ≤ B5 := by positivity
  refine ⟨K, c0 / 2, M4 + B5 * M4, K1, by positivity, by positivity, fun s t hlt htT => ?_⟩
  have hst := hlt.le
  set h : ℝ := (t : ℝ) - s with hh
  have hpos : 0 < h := sub_pos.2 hlt
  have hT : h ≤ T := by
    have : (t : ℝ) ≤ T := htT
    linarith [s.2]
  -- the powers
  have ypow : ∀ y : ℝ, 0 ≤ y → y ^ p ≤ 1 + y := fun y hy => by
    rcases le_total y 1 with h1 | h1
    · linarith [Real.rpow_le_one hy h1 p0.le]
    · have := Real.rpow_le_rpow_of_exponent_le h1 p1.le
      rw [Real.rpow_one] at this; linarith
  have Lpos : ∀ r ω, 0 < X r ω + K * h := fun r ω => by
    have := C.sol.nonneg r ω
    positivity
  have pLp : ∀ r, Past P W r (fun ω => (X r ω + K * h) ^ p) := fun r =>
    (C.past r).comp (F := fun y => (y + K * h) ^ p) (by fun_prop)
  have iLp : ∀ r, Integrable (fun ω => (X r ω + K * h) ^ p) P := fun r =>
    int_of_le ((pLp r).aesm C.wm) ((integrable_const 1).add ((C.int1 r).add (integrable_const (K * h))))
      fun ω => by
        rw [abs_of_nonneg (Real.rpow_nonneg (Lpos r ω).le _)]; exact ypow _ (Lpos r ω).le
  have bLp : ∀ r ≤ T, ∫ ω, (X r ω + K * h) ^ p ∂P ≤ M4 := fun r hr => by
    refine (integral_mono (iLp r) ((integrable_const 1).add
      ((C.int1 r).add (integrable_const (K * h)))) fun ω => ypow _ (Lpos r ω).le).trans ?_
    have a2 := integral_add (integrable_const (μ := P) (1 : ℝ))
      ((C.int1 r).add (integrable_const (K * h)))
    have a1 := integral_add (C.int1 r) (integrable_const (μ := P) (K * h))
    refine (le_of_eq a2).trans ?_
    simp only [Pi.add_apply] at a1 ⊢
    rw [a1]
    have : ∫ ω, X r ω ∂P ≤ M := by simpa using hM r hr 1 (by norm_num)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have : K * h ≤ K * T := mul_le_mul_of_nonneg_left hT K0.le
    linarith
  -- weights
  set L : Ω → ℝ := fun ω => X s ω + K * h with hL
  have L0 : ∀ ω, 0 < L ω := Lpos s
  have LK : ∀ ω, K * h ≤ L ω := fun ω => by simp only [hL]; linarith [C.sol.nonneg s ω]
  have Lh : ∀ ω, h ≤ L ω := fun ω => by nlinarith [LK ω]
  set Λ : Ω → ℝ := fun ω => L ω ^ (p - 1) with hΛ
  have Λ0 : ∀ ω, 0 < Λ ω := fun ω => Real.rpow_pos_of_pos (L0 ω) _
  have Λb : ∀ ω, Λ ω ≤ h ^ (p - 1) := fun ω =>
    Real.rpow_le_rpow_of_nonpos hpos (Lh ω) (by linarith)
  have eΛ : ∀ ω, Λ ω * L ω = L ω ^ p := fun ω => by
    simp only [hΛ]
    rw [Real.rpow_sub (L0 ω), Real.rpow_one, div_mul_cancel₀ _ (L0 ω).ne']
  have pΛ : Past P W s Λ := (C.past s).comp (F := fun y => (y + K * h) ^ (p - 1)) (by fun_prop)
  have pΛ1 : Past P W s (fun ω => Λ ω / L ω) :=
    (C.past s).comp (F := fun y => (y + K * h) ^ (p - 1) / (y + K * h)) (by fun_prop)
  have pΛ3 : Past P W s (fun ω => Λ ω / L ω ^ 3) :=
    (C.past s).comp (F := fun y => (y + K * h) ^ (p - 1) / (y + K * h) ^ 3) (by fun_prop)
  have hBΛ : ∀ ω, |Λ ω| ≤ h ^ (p - 1) := fun ω => by rw [abs_of_pos (Λ0 ω)]; exact Λb ω
  have Λ10 : ∀ ω, 0 ≤ Λ ω / L ω := fun ω => (div_pos (Λ0 ω) (L0 ω)).le
  have Λ30 : ∀ ω, 0 ≤ Λ ω / L ω ^ 3 := fun ω => (div_pos (Λ0 ω) (pow_pos (L0 ω) 3)).le
  have hB1 : ∀ ω, |Λ ω / L ω| ≤ h ^ (p - 1) / h := fun ω => by
    rw [abs_of_nonneg (Λ10 ω)]
    exact div_le_div₀ (Real.rpow_nonneg hpos.le _) (Λb ω) hpos (Lh ω)
  have hB3 : ∀ ω, |Λ ω / L ω ^ 3| ≤ h ^ (p - 1) / h ^ 3 := fun ω => by
    rw [abs_of_nonneg (Λ30 ω)]
    exact div_le_div₀ (Real.rpow_nonneg hpos.le _) (Λb ω) (by positivity)
      (pow_le_pow_left₀ hpos.le (Lh ω) 3)
  have iΛ : Integrable Λ P := int_of_le (pΛ.aesm C.wm) (integrable_const _) hBΛ
  have iΛL : Integrable (fun ω => Λ ω * L ω) P := by simp only [eΛ]; exact iLp s
  set I0 := ∫ ω, Λ ω ∂P with hI0
  set IL := ∫ ω, Λ ω * L ω ∂P with hIL
  have I00 : 0 ≤ I0 := integral_nonneg fun ω => (Λ0 ω).le
  have IL0 : 0 ≤ IL := integral_nonneg fun ω => (mul_pos (Λ0 ω) (L0 ω)).le
  have eIL : IL = ∫ ω, (X s ω + K * h) ^ p ∂P := by simp only [hIL, eΛ]; rfl
  have hrh : ∀ r : ℝ≥0, s ≤ r → r ≤ t → 0 ≤ (r : ℝ) - s ∧ (r : ℝ) - s ≤ h := fun r h1 h2 => by
    have h3 : (r : ℝ) ≤ t := h2
    exact ⟨sub_nonneg.2 h1, by linarith⟩
  -- moments
  obtain ⟨j1, j2⟩ := C.J_int hst pΛ hBΛ
  obtain ⟨jj1, jj2⟩ := C.M2 hst pΛ1 hB1 Λ10
  have jj3 : ∫ ω, Λ ω / L ω * Jm a b X s t ω ^ 2 ∂P ≤ h * (σ ^ 2 * I0) := by
    refine jj2.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hσ2.le) hpos.le
    refine integral_mono (int_Z (pΛ1.aesm C.wm) hB1 ((C.int1 s).add (integrable_const _))) iΛ
      fun ω => ?_
    have h1 : X s ω + a * h ≤ L ω := by
      simp only [hL]; linarith [mul_le_mul_of_nonneg_right Ka hpos.le]
    calc Λ ω / L ω * (X s ω + a * h) ≤ Λ ω / L ω * L ω := mul_le_mul_of_nonneg_left h1 (Λ10 ω)
      _ = Λ ω := div_mul_cancel₀ _ (L0 ω).ne'
  have i2 : Integrable (fun ω => (X s ω + h) ^ 2) P := by
    have e : (fun ω => (X s ω + h) ^ 2) = fun ω => X s ω ^ 2 + 2 * h * X s ω + h ^ 2 := by
      funext ω; ring
    rw [e]
    exact ((C.int_pow s (by norm_num)).add ((C.int1 s).const_mul _)).add (integrable_const _)
  have hsL : ∀ ω, (X s ω + h) ^ 2 ≤ L ω ^ 2 := fun ω => by
    have := C.sol.nonneg s ω
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    simp only [hL]; nlinarith
  have x3 : ∀ r, s ≤ r → r ≤ t → ∫ ω, Λ ω / L ω ^ 3 * X r ω ^ 2 ∂P ≤ C1 * (I0 / (K * h)) := by
    intro r hr hrt
    refine (C.MX2 hr hrt pΛ3 hB3 Λ30).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ C10.le
    rw [div_eq_mul_one_div, mul_comm, hI0, ← integral_const_mul]
    refine integral_mono (int_Z (pΛ3.aesm C.wm) hB3 i2) (iΛ.const_mul _) fun ω => ?_
    calc Λ ω / L ω ^ 3 * (X s ω + h) ^ 2 ≤ Λ ω / L ω ^ 3 * L ω ^ 2 :=
          mul_le_mul_of_nonneg_left (hsL ω) (Λ30 ω)
      _ = 1 / L ω * Λ ω := by have := (L0 ω).ne'; field_simp
      _ ≤ 1 / (K * h) * Λ ω := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (LK ω)) (Λ0 ω).le
  obtain ⟨f1, f2⟩ := C.ito4 hst pΛ3 hB3 Λ30 (by positivity) x3
  have x1 : ∀ r, s ≤ r → r ≤ t → ∫ ω, Λ ω / L ω * X r ω ^ 2 ∂P ≤ C1 * IL := by
    intro r hr hrt
    refine (C.MX2 hr hrt pΛ1 hB1 Λ10).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ C10.le
    refine integral_mono (int_Z (pΛ1.aesm C.wm) hB1 i2) iΛL fun ω => ?_
    calc Λ ω / L ω * (X s ω + h) ^ 2 ≤ Λ ω / L ω * L ω ^ 2 :=
          mul_le_mul_of_nonneg_left (hsL ω) (Λ10 ω)
      _ = Λ ω * L ω := by have := (L0 ω).ne'; field_simp
  obtain ⟨d1, d2⟩ := C.D2 hst (pΛ1.aesm C.wm) hB1 Λ10 x1
  have d3 : ∫ ω, Λ ω / L ω ∂P ≤ I0 / (K * h) := by
    rw [div_eq_mul_one_div I0, mul_comm, hI0, ← integral_const_mul]
    refine integral_mono (int_of_le (pΛ1.aesm C.wm) (integrable_const _) hB1) (iΛ.const_mul _)
      fun ω => ?_
    calc Λ ω / L ω = 1 / L ω * Λ ω := by ring
      _ ≤ 1 / (K * h) * Λ ω := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (LK ω)) (Λ0 ω).le
  -- drift, first moment
  have xL : ∀ r, s ≤ r → r ≤ t → |∫ ω, Λ ω * X r ω ∂P| ≤ IL := by
    intro r hr hrt
    obtain ⟨h1, h2⟩ := hrh r hr hrt
    rw [abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (Λ0 ω).le (C.sol.nonneg r ω))]
    refine (C.M1 hr pΛ hBΛ (fun ω => (Λ0 ω).le)).trans ?_
    refine integral_mono (int_Z (pΛ.aesm C.wm) hBΛ ((C.int1 s).add (integrable_const _))) iΛL
      fun ω => mul_le_mul_of_nonneg_left ?_ (Λ0 ω).le
    simp only [hL]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.le, mul_le_mul_of_nonneg_right Ka hpos.le]
  obtain ⟨g1, g2⟩ := C.Q_mean hst (pΛ.aesm C.wm) hBΛ xL
  have eD : ∀ ω, Λ ω * Dr a b X s t ω = a * h * Λ ω - b * (Λ ω * Qi X s t ω) := fun ω => by
    rw [C.Dr_eq]; ring
  have iD : Integrable (fun ω => Λ ω * Dr a b X s t ω) P := by
    simp only [eD]; exact (iΛ.const_mul _).sub (g1.const_mul b)
  have dD : a * h * I0 - b * (IL * h) ≤ ∫ ω, Λ ω * Dr a b X s t ω ∂P := by
    simp only [eD]
    rw [integral_sub (iΛ.const_mul _) (g1.const_mul b), integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans g2) hb
    linarith
  -- integrate the pointwise bound
  have b1 := (j1.add iD).const_mul p
  have b2 := (iLp s).add b1
  have b3 := b2.sub (jj1.const_mul κ)
  have b4 := b3.sub (f1.const_mul Cp)
  have b5 := b4.sub (d1.const_mul Cp)
  have fin := integral_mono b5 (iLp t) fun ω => by
    have := hCp (L ω) (Jm a b X s t ω) (Dr a b X s t ω) (L0 ω) (by
      have e : L ω + Dr a b X s t ω + Jm a b X s t ω = X t ω + K * h := by
        rw [C.X_eq s t ω]; simp only [hL]; ring
      rw [e]; exact (Lpos t ω).le)
    have e : L ω + Dr a b X s t ω + Jm a b X s t ω = X t ω + K * h := by
      rw [C.X_eq s t ω]; simp only [hL]; ring
    rw [e] at this
    exact this
  have a5 := integral_sub b4 (d1.const_mul Cp)
  have a4 := integral_sub b3 (f1.const_mul Cp)
  have a3 := integral_sub b2 (jj1.const_mul κ)
  have a2 := integral_add (iLp s) b1
  have a1 := integral_add j1 iD
  have fin2 : IL + p * ∫ ω, Λ ω * Dr a b X s t ω ∂P
      - κ * ∫ ω, Λ ω / L ω * Jm a b X s t ω ^ 2 ∂P
      - Cp * ∫ ω, Λ ω / L ω ^ 3 * Jm a b X s t ω ^ 4 ∂P
      - Cp * ∫ ω, Λ ω / L ω * Dr a b X s t ω ^ 2 ∂P ≤ ∫ ω, (X t ω + K * h) ^ p ∂P := by
    refine le_trans (le_of_eq ?_) fin
    refine Eq.trans ?_ a5.symm
    refine congrArg₂ (· - ·) ?_ (integral_const_mul _ _).symm
    refine Eq.trans ?_ a4.symm
    refine congrArg₂ (· - ·) ?_ (integral_const_mul _ _).symm
    refine Eq.trans ?_ a3.symm
    refine congrArg₂ (· - ·) ?_ (integral_const_mul _ _).symm
    refine Eq.trans ?_ a2.symm
    refine congrArg₂ (· + ·) eIL ?_
    refine Eq.trans ?_ (integral_const_mul _ _).symm
    refine congrArg (p * ·) ?_
    refine Eq.trans ?_ a1.symm
    rw [j2, zero_add]
  have eneg : ∫ ω, (X s ω + K * h) ^ (-q) ∂P = I0 := by
    rw [hI0, show -q = p - 1 by rw [hp]; ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← eIL]; exact IL0
  · refine (bLp s (hst.trans htT)).trans ?_
    linarith only [mul_nonneg B50 M40.le]
  · refine (bLp t htT).trans ?_
    linarith only [mul_nonneg B50 M40.le]
  · rw [eneg, ← eIL]
    have ILb : IL ≤ M4 := by rw [eIL]; exact bLp s (hst.trans htT)
    have e1 := mul_le_mul_of_nonneg_left dD p0.le
    have e2 := mul_le_mul_of_nonneg_left jj3 κ0.le
    have e3 := mul_le_mul_of_nonneg_left f2 Cp0.le
    have e4 : ∫ ω, Λ ω / L ω * Dr a b X s t ω ^ 2 ∂P ≤
        h ^ 2 * (2 * a ^ 2 * (I0 / (K * h)) + 2 * b ^ 2 * (C1 * IL)) := by
      refine d2.trans ?_
      gcongr
    have e5 := mul_le_mul_of_nonneg_left e4 Cp0.le
    have e6 : Cp * (9 * σ ^ 4 * h ^ 2 * (C1 * (I0 / (K * h)))) +
        Cp * (h ^ 2 * (2 * a ^ 2 * (I0 / (K * h)) + 2 * b ^ 2 * (C1 * IL))) =
        A / K * (h * I0) + 2 * Cp * b ^ 2 * C1 * h * (h * IL) := by
      rw [hA]; field_simp; ring
    have e7 : A / K * (h * I0) ≤ c0 / 2 * (h * I0) :=
      mul_le_mul_of_nonneg_right AK (by positivity)
    have e8 : 2 * Cp * b ^ 2 * C1 * h * (h * IL) ≤ 2 * Cp * b ^ 2 * C1 * T * (h * IL) := by
      gcongr
    have e9 : B5 * (h * IL) ≤ B5 * (h * M4) := by gcongr
    have e10 : 0 ≤ M4 * h := by positivity
    have e11 : c0 * (h * I0) = p * (a * h * I0) - κ * (h * (σ ^ 2 * I0)) := by rw [hc0]; ring
    have e12 : B5 * (h * IL) = p * (b * (IL * h)) + 2 * Cp * b ^ 2 * C1 * T * (h * IL) := by
      rw [hB5]; ring
    have e13 : p * (a * h * I0 - b * (IL * h)) = p * (a * h * I0) - p * (b * (IL * h)) := by ring
    have e14 : (M4 + B5 * M4) * h = M4 * h + B5 * (h * M4) := by ring
    rw [e13] at e1
    rw [e14]
    have e3' : Cp * ∫ ω, Λ ω / L ω ^ 3 * Jm a b X s t ω ^ 4 ∂P ≤
      Cp * (9 * σ ^ 4 * h ^ 2 * (C1 * (I0 / (K * h)))) := e3
    have e15 : c0 / 2 * (h * I0) + c0 / 2 * (h * I0) = c0 * (h * I0) := by ring
    linarith only [fin2, e1, e2, e3', e5, e6, e7, e8, e9, e10, e11, e12, e15]

end occ


section apriori
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

open Classical in
/-- indicator that the path has stayed below `m` up to time `r` -/
noncomputable def gam {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (m : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  if ∀ r' ≤ r, X r' ω ≤ m then 1 else 0

omit [IsProbabilityMeasure P] in
lemma gam_past (hX : IsCIRSolution P W a b σ x X) (m : ℝ) (r : ℝ≥0) :
    Past P W r (gam X m r) := by
  classical
  have h1 : ∀ n, Past P W r (X (min (TopologicalSpace.denseSeq ℝ≥0 n) r)) := fun n =>
    Past.mono (hX.strong _) (min_le_right _ _)
  have hF : Measurable (fun f : ℕ → ℝ => if ∀ n, f n ≤ m then (1 : ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [show {f : ℕ → ℝ | ∀ n, f n ≤ m} = ⋂ n, {f : ℕ → ℝ | f n ≤ m} by ext; simp]
    exact MeasurableSet.iInter fun n => measurableSet_le (measurable_pi_apply n) measurable_const
  refine (Past.nat h1 hF).congr (ae_of_all _ fun ω => ?_)
  have hiff : (∀ r' ≤ r, X r' ω ≤ m) ↔
      ∀ n, X (min (TopologicalSpace.denseSeq ℝ≥0 n) r) ω ≤ m := by
    refine ⟨fun h n => h _ (min_le_right _ _), fun h r' hr' => ?_⟩
    have hc : IsClosed {s : ℝ≥0 | X (min s r) ω ≤ m} :=
      isClosed_le ((hX.continuous ω).comp (continuous_id.min continuous_const)) continuous_const
    have hd := (TopologicalSpace.denseRange_denseSeq ℝ≥0)
    have : closure (Set.range (TopologicalSpace.denseSeq ℝ≥0)) ⊆
        {s : ℝ≥0 | X (min s r) ω ≤ m} := by
      refine closure_minimal ?_ hc
      rintro _ ⟨n, rfl⟩
      exact h n
    have h2 := this (hd r')
    simpa [min_eq_left hr'] using h2
  simp only [gam, hiff]

omit [MeasurableSpace Ω] in
lemma gam_01 (m : ℝ) (r : ℝ≥0) (ω : Ω) : gam X m r ω = 0 ∨ gam X m r ω = 1 := by
  unfold gam; split_ifs <;> simp

omit [MeasurableSpace Ω] in
lemma gam_one {m : ℝ} {r : ℝ≥0} {ω : Ω} (h : gam X m r ω = 1) {r' : ℝ≥0} (hr : r' ≤ r) :
    X r' ω ≤ m ∧ gam X m r' ω = 1 := by
  unfold gam at h ⊢
  split_ifs at h with h1
  · exact ⟨h1 r' hr, if_pos fun r'' h2 => h1 r'' (h2.trans hr)⟩
  · simp at h

lemma gam_bd (hX : IsCIRSolution P W a b σ x X) {m : ℝ} (hm : 0 ≤ m) (r : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ gam X m r ω * X r ω ^ n ∧ gam X m r ω * X r ω ^ n ≤ m ^ n := by
  have h0 := hX.nonneg r ω
  rcases gam_01 (X := X) m r ω with h | h
  · rw [h]; simp; positivity
  · rw [h, one_mul]
    exact ⟨by positivity, pow_le_pow_left₀ h0 (gam_one h le_rfl).1 n⟩

lemma apriori_step (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (hX : IsCIRSolution P W a b σ x X) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx : 0 < x)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ≥0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r ≤ t, ∫ ω, gam X m r ω * X r ω ^ 2 ∂P ≤ K) (r : ℝ≥0) (hr : r ≤ t) :
    ∫ ω, gam X m r ω * X r ω ^ 4 ∂P ≤ 8 * (x + a * t) ^ 4 + 72 * σ ^ 4 * (t : ℝ) ^ 2 * K := by
  have mg : ∀ r, AEStronglyMeasurable (gam X m r) P := fun r => (gam_past hX m r).aesm hWm
  have ig : ∀ r n, Integrable (fun ω => gam X m r ω * X r ω ^ n) P := fun r n =>
    int_of_le ((mg r).mul ((hX.measurable r).pow_const n).aestronglyMeasurable)
      (integrable_const (m ^ n)) fun ω => by
        rw [abs_of_nonneg (gam_bd hX hm r n ω).1]; exact (gam_bd hX hm r n ω).2
  have hrt : (r : ℝ) ≤ t := hr
  have hr0 : (0 : ℝ) ≤ r := r.2
  rcases eq_or_ne r 0 with rfl | hrne
  · have e : ∫ ω, gam X m 0 ω * X 0 ω ^ 4 ∂P ≤ ∫ ω, x ^ 4 ∂P := by
      refine integral_mono_ae (ig 0 4) (integrable_const _) ?_
      filter_upwards [hX.initial] with ω hω
      rw [hω]
      rcases gam_01 (X := X) m 0 ω with h | h <;> rw [h] <;> simp
      positivity
    refine e.trans ?_
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 : x ^ 4 ≤ (x + a * t) ^ 4 := by gcongr; nlinarith
    have h2 : 0 ≤ 72 * σ ^ 4 * (t : ℝ) ^ 2 * K := by positivity
    have h3 : 0 ≤ (x + a * t) ^ 4 := by positivity
    linarith
  have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne hr0 (fun h => hrne (NNReal.coe_eq_zero.1 h.symm))
  obtain ⟨I, hI, hae⟩ := hX.equation 0 r zero_le
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1),
      √(X (0 + k * ((r - 0) / (n + 1))) ω) *
        (W (0 + (k + 1) * ((r - 0) / (n + 1))) ω - W (0 + k * ((r - 0) / (n + 1))) ω) with hSdef
  have hS : TendstoInMeasure P S atTop I := hI
  set H : ℕ → ℕ → Ω → ℝ := fun n k ω => √(X (gr 0 r n k) ω) * gam X m (gr 0 r n k) ω with hH
  have e4 : ∀ n k ω, H n k ω ^ 4 = gam X m (gr 0 r n k) ω * X (gr 0 r n k) ω ^ 2 := by
    intro n k ω
    simp only [hH, mul_pow]
    rw [show √(X (gr 0 r n k) ω) ^ 4 = (√(X (gr 0 r n k) ω) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (hX.nonneg _ ω)]
    rcases gam_01 (X := X) m (gr 0 r n k) ω with h | h <;> rw [h] <;> simp
  have pH : ∀ n k, Past P W (gr 0 r n k) (H n k) := fun n k =>
    (Past.comp (hX.strong _) (F := fun y => √y) (by fun_prop)).mul (gam_past hX m _)
  have sums : ∀ n, _ := fun n =>
    let g := gr_facts (zero_le (a := r)) n
    Sm_four hWm hW g.1 g.2.1
      (show 0 < ((r : ℝ) - ((0 : ℝ≥0) : ℝ)) / (n + 1) by simp only [NNReal.coe_zero]; positivity)
      (pH n) (fun k => by simp only [e4]; exact ig _ 2) (n + 1)
  have agree : ∀ n ω, gam X m r ω = 1 → S n ω =
      Sm W (gr 0 r n) (H n) 0 (((r : ℝ) - ((0 : ℝ≥0) : ℝ)) / (n + 1)) (n + 1) ω := by
    intro n ω hg
    simp only [hSdef, Sm, zero_mul, add_zero, hH]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 := (gr_facts (zero_le (a := r)) n).2.2.2.2.2 k (by have := Finset.mem_range.1 hk; omega)
    rw [(gam_one hg h1).2, mul_one]
    simp only [gr, Nat.cast_add, Nat.cast_one]
  have bdS : ∀ n ω, gam X m r ω * S n ω ^ 4 ≤
      Sm W (gr 0 r n) (H n) 0 (((r : ℝ) - ((0 : ℝ≥0) : ℝ)) / (n + 1)) (n + 1) ω ^ 4 := by
    intro n ω
    rcases gam_01 (X := X) m r ω with h | h
    · rw [h, zero_mul]; positivity
    · rw [agree n ω h, h, one_mul]
  have nnS : ∀ n ω, 0 ≤ gam X m r ω * S n ω ^ 4 := by
    intro n ω
    rcases gam_01 (X := X) m r ω with h | h <;> rw [h] <;> simp
    positivity
  have mS : ∀ n, Measurable (S n) := fun n => by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (Real.continuous_sqrt.measurable.comp (hX.measurable _)).mul ((hWm _).sub (hWm _))
  have iS : ∀ n, Integrable (fun ω => gam X m r ω * S n ω ^ 4) P := fun n =>
    int_of_le ((mg r).mul ((mS n).pow_const 4).aestronglyMeasurable) (sums n).1 fun ω => by
      rw [abs_of_nonneg (nnS n ω)]; exact bdS n ω
  obtain ⟨f1, f2⟩ := fatou hS (F := fun ω y => gam X m r ω * y ^ 4) (fun ω => by fun_prop)
    (fun ω y => by
      rcases gam_01 (X := X) m r ω with h | h <;> rw [h] <;> simp
      positivity)
    iS (tendsto_const_nhds (x := 9 * (r : ℝ) ^ 2 * K)) (fun n => by
      refine (integral_mono (iS n) (sums n).1 (bdS n)).trans ?_
      have := (sums n).2 (fun _ => 1) 1 K (Past.const 1) (by simp) (fun _ => zero_le_one)
        (fun k hk => by
          simp only [e4, one_mul]
          exact hK _ (((gr_facts (zero_le (a := r)) n).2.2.2.2.2 k (by omega)).trans hr)) hK0
      simp only [one_mul] at this
      refine this.trans (le_of_eq ?_)
      simp only [NNReal.coe_zero, sub_zero]
      push_cast; field_simp)
  have pt : ∀ᵐ ω ∂P, gam X m r ω * X r ω ^ 4 ≤ 8 * (x + a * t) ^ 4 +
      8 * σ ^ 4 * (gam X m r ω * I ω ^ 4) := by
    filter_upwards [hae, hX.initial] with ω h1 h2
    rcases gam_01 (X := X) m r ω with h | h
    · rw [h]; simp; positivity
    · rw [h, one_mul, one_mul]
      have c1 : Continuous fun r : ℝ => X r.toNNReal ω :=
        (hX.continuous ω).comp continuous_real_toNNReal
      have h3 : (∫ q in ((0 : ℝ≥0) : ℝ)..r, (a - b * X q.toNNReal ω)) ≤ a * r := by
        have : (∫ q in ((0 : ℝ≥0) : ℝ)..r, (a - b * X q.toNNReal ω)) ≤
            ∫ q in ((0 : ℝ≥0) : ℝ)..r, a := by
          refine intervalIntegral.integral_mono_on (by simpa using hr0)
            ((continuous_const.sub (continuous_const.mul c1)).intervalIntegrable _ _)
            intervalIntegrable_const fun q _ => ?_
          linarith [mul_nonneg hb (hX.nonneg q.toNNReal ω)]
        simpa [mul_comm] using this
      rw [h2] at h1
      have h4 : X r ω ≤ (x + a * t) + σ * I ω := by nlinarith
      have h5 := pow_le_pow_left₀ (hX.nonneg r ω) h4 4
      have h6 : ((x + a * t) + σ * I ω) ^ 4 ≤ 8 * (x + a * t) ^ 4 + 8 * (σ * I ω) ^ 4 := by
        generalize x + a * (t : ℝ) = u
        generalize σ * I ω = v
        have q1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        have q2 := pow_le_pow_left₀ (sq_nonneg _) q1 2
        nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
      calc X r ω ^ 4 ≤ _ := h5
        _ ≤ _ := h6
        _ = _ := by ring
  refine (integral_mono_ae (ig r 4) ((integrable_const _).add (f1.const_mul (8 * σ ^ 4)))
    pt).trans ?_
  have a1 := integral_add (integrable_const (μ := P) (8 * (x + a * t) ^ 4))
    (f1.const_mul (8 * σ ^ 4))
  refine (le_of_eq a1).trans ?_
  rw [integral_const_mul (8 * σ ^ 4)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h7 : 8 * σ ^ 4 * ∫ ω, gam X m r ω * I ω ^ 4 ∂P ≤ 8 * σ ^ 4 * (9 * (t : ℝ) ^ 2 * K) := by
    refine mul_le_mul_of_nonneg_left (f2.trans ?_) (by positivity)
    gcongr
  linarith

lemma mk_ctx (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (hX : IsCIRSolution P W a b σ x X) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx : 0 < x) :
    Ctx P W a b σ x X := by
  refine ⟨hWm, hW, hX, ha, hb, hσ, fun t => ?_⟩
  set A : ℝ := 8 * (x + a * t) ^ 4 with hA
  set B : ℝ := 72 * σ ^ 4 * (t : ℝ) ^ 2 with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  set D : ℝ := A + (B + 1) with hD
  have D0 : 0 ≤ D := by positivity
  have ig : ∀ (m : ℕ) r n, Integrable (fun ω => gam X m r ω * X r ω ^ n) P := fun m r n =>
    int_of_le (((gam_past hX m r).aesm hWm).mul
      ((hX.measurable r).pow_const n).aestronglyMeasurable)
      (integrable_const ((m : ℝ) ^ n)) fun ω => by
        rw [abs_of_nonneg (gam_bd hX m.cast_nonneg r n ω).1]
        exact (gam_bd hX m.cast_nonneg r n ω).2
  -- second moments of the localised process
  have key : ∀ m : ℕ, ∀ r ≤ t, ∫ ω, gam X m r ω * X r ω ^ 2 ∂P ≤ 2 * D := by
    intro m
    set f : Set.Iic t → ℝ := fun r => ∫ ω, gam X m r ω * X r ω ^ 2 ∂P with hf
    have bdd : BddAbove (Set.range f) := by
      refine ⟨(m : ℝ) ^ 2, ?_⟩
      rintro _ ⟨r, rfl⟩
      calc f r ≤ ∫ ω, (m : ℝ) ^ 2 ∂P := integral_mono (ig m r 2) (integrable_const _)
            fun ω => (gam_bd hX m.cast_nonneg r 2 ω).2
        _ = _ := by simp
    have ne : Nonempty (Set.Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
    set K := ⨆ r, f r with hK
    have hfK : ∀ r ≤ t, ∫ ω, gam X m r ω * X r ω ^ 2 ∂P ≤ K := fun r hr =>
      le_ciSup bdd (⟨r, hr⟩ : Set.Iic t)
    have K0 : 0 ≤ K := (integral_nonneg fun ω => (gam_bd hX m.cast_nonneg t 2 ω).1).trans
      (hfK t le_rfl)
    have step : ∀ r : Set.Iic t, f r ≤ K / 2 + D := fun r => by
      have h4 := apriori_step hWm hW hX ha hb hσ hx m.cast_nonneg t K0 hfK r r.2
      rw [← hA, ← hB] at h4
      have h5 : f r ≤ ∫ ω, (1 / (2 * (B + 1)) * (gam X m r ω * X r ω ^ 4) + (B + 1) / 2) ∂P := by
        refine integral_mono (ig m r 2) (((ig m r 4).const_mul _).add (integrable_const _))
          fun ω => ?_
        have h6 : X r ω ^ 2 ≤ 1 / (2 * (B + 1)) * X r ω ^ 4 + (B + 1) / 2 := by
          have h7 : 0 ≤ (X r ω ^ 2 - (B + 1)) ^ 2 / (2 * (B + 1)) := by positivity
          have h8 : (X r ω ^ 2 - (B + 1)) ^ 2 / (2 * (B + 1)) =
            1 / (2 * (B + 1)) * X r ω ^ 4 + (B + 1) / 2 - X r ω ^ 2 := by field_simp; ring
          linarith
        rcases gam_01 (X := X) (m : ℝ) r ω with h | h
        · simp only [h]; simp; positivity
        · simp only [h, one_mul]; exact h6
      rw [integral_add ((ig m r 4).const_mul _) (integrable_const _), integral_const_mul] at h5
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h5
      have h9 : 1 / (2 * (B + 1)) * ∫ ω, gam X m r ω * X r ω ^ 4 ∂P ≤
          1 / (2 * (B + 1)) * (A + B * K) := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h10 : 1 / (2 * (B + 1)) * (A + B * K) ≤ A + K / 2 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg A0 B0]
      rw [hD]; linarith
    have hKle : K ≤ K / 2 + D := ciSup_le step
    intro r hr
    exact (hfK r hr).trans (by linarith)
  refine ⟨A + B * (2 * D), fun r hr => ?_⟩
  have h4 : ∀ m : ℕ, ∫ ω, gam X m r ω * X r ω ^ 4 ∂P ≤ A + B * (2 * D) := fun m =>
    apriori_step hWm hW hX ha hb hσ hx m.cast_nonneg t (by positivity) (key m) r hr
  have lim : ∀ ω, Tendsto (fun m : ℕ => gam X m r ω * X r ω) atTop (𝓝 (X r ω)) := by
    intro ω
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).bddAbove_image
      (hX.continuous ω).continuousOn
    obtain ⟨m0, hm0⟩ := exists_nat_ge c
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m0] with m hm
    have : gam X (m : ℝ) r ω = 1 := by
      unfold gam
      refine if_pos fun r' hr' => (hc ⟨r', ⟨zero_le, hr'⟩, rfl⟩).trans (hm0.trans ?_)
      exact_mod_cast hm
    rw [this, one_mul]
  have hS : TendstoInMeasure P (fun (m : ℕ) ω => gam X m r ω * X r ω) atTop (X r) :=
    tendstoInMeasure_of_tendsto_ae (fun m => by simpa using (ig m r 1).1) (ae_of_all _ lim)
  have e : ∀ (m : ℕ) ω, (gam X m r ω * X r ω) ^ 4 = gam X m r ω * X r ω ^ 4 := fun m ω => by
    rcases gam_01 (X := X) (m : ℝ) r ω with h | h <;> rw [h] <;> simp
  exact fatou hS (F := fun _ y => y ^ 4) (fun _ => by fun_prop) (fun _ y => by positivity)
    (fun m => by simp only [e]; exact ig m r 4) tendsto_const_nhds
    (fun m => by simp only [e]; exact h4 m)

end apriori


lemma recur {u E F : ℕ → ℝ} {β Cs κ M h : ℝ} (hβ : 0 ≤ β) (hCs : 0 ≤ Cs) (hκ : 0 ≤ κ)
    (hh : 0 ≤ h) (hE : ∀ i, 0 ≤ E i) (u0 : u 0 ≤ h) (F0 : 0 ≤ F 0) {N : ℕ}
    (h1 : ∀ i < N, u (i + 1) ≤ (1 + β) * u i + Cs * h ^ 2 * (E i + 1))
    (h2 : ∀ i < N, h ^ 2 * E i ≤ κ * (F (i + 1) - F i + M * h)) :
    ∀ i ≤ N, u i ≤ (1 + β) ^ i * (h + Cs * (κ * (F i + M * h * i) + h ^ 2 * i)) ∧
      0 ≤ h + Cs * (κ * (F i + M * h * i) + h ^ 2 * i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have : 0 ≤ Cs * (κ * F 0) := by positivity
    simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, one_mul]
    exact ⟨by linarith, by linarith⟩
  | succ i ih =>
    intro hi
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have s1 := h1 i (by omega)
    have s2 := h2 i (by omega)
    set G := h + Cs * (κ * (F i + M * h * i) + h ^ 2 * i) with hG
    have eG : h + Cs * (κ * (F (i + 1) + M * h * ((i + 1 : ℕ) : ℝ)) + h ^ 2 * ((i + 1 : ℕ) : ℝ)) =
        G + Cs * (κ * (F (i + 1) - F i + M * h)) + Cs * h ^ 2 := by
      rw [hG]; push_cast; ring
    rw [eG]
    have p0 : 0 ≤ Cs * h ^ 2 * (E i + 1) := by have := hE i
                                               positivity
    have p1 : Cs * h ^ 2 * (E i + 1) ≤ Cs * (κ * (F (i + 1) - F i + M * h)) + Cs * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left s2 hCs
      linarith
    have pw : 1 ≤ (1 + β) ^ (i + 1) := one_le_pow₀ (by linarith)
    refine ⟨?_, by linarith⟩
    have p2 : (1 + β) * u i ≤ (1 + β) ^ (i + 1) * G := by
      rw [pow_succ, mul_comm ((1 + β) ^ i), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih1 (by linarith)
    have p3 : Cs * (κ * (F (i + 1) - F i + M * h)) + Cs * h ^ 2 ≤
        (1 + β) ^ (i + 1) * (Cs * (κ * (F (i + 1) - F i + M * h)) + Cs * h ^ 2) :=
      le_mul_of_one_le_left (p0.trans p1) pw
    calc u (i + 1) ≤ (1 + β) ^ (i + 1) * G +
          (1 + β) ^ (i + 1) * (Cs * (κ * (F (i + 1) - F i + M * h)) + Cs * h ^ 2) := by linarith
      _ = _ := by ring

/-- the scheme as a function of the sampled path -/
noncomputable def sc (a b σ x h : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => stp a b σ h (sc a b σ x h v i) (v (i + 1) - v i)

lemma sc_congr (a b σ x h : ℝ) {v v' : ℕ → ℝ} (i : ℕ) (hv : ∀ j ≤ i, v j = v' j) :
    sc a b σ x h v i = sc a b σ x h v' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [sc]
    rw [ih fun j hj => hv j (by omega), hv _ le_rfl, hv i (by omega)]

section final
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a b σ x : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- sampling times -/
noncomputable def tau (T : ℝ≥0) (N i : ℕ) : ℝ≥0 := (i : ℝ≥0) * T / N

set_option maxHeartbeats 1600000 in
lemma Ctx.rate (C : Ctx P W a b σ x X) (T : ℝ≥0) (hT : 0 < T) {q : ℝ} (q0 : 0 < q) (q1 : q < 1)
    (hq : q < 2 * a / σ ^ 2) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 1 ≤ N →
      Integrable (fun ω => X T ω - sc a b σ x (T / N) (fun j => W (tau T N j) ω) N) P ∧
      ∫ ω, |X T ω - sc a b σ x (T / N) (fun j => W (tau T N j) ω) N| ∂P ≤
        C' * (N : ℝ) ^ (-q) := by
  have hb := C.hb
  obtain ⟨Cs, Cs0, hCs⟩ := C.step T
  obtain ⟨K, c, M5, K1, c0, M50, hocc⟩ := C.occ T q0 q1 hq
  have hT0 : 0 < (T : ℝ) := hT
  set C'' : ℝ := Real.exp (b * T) * ((T : ℝ) ^ (1 - q) + Cs * (K / c * (M5 + M5 * T) +
    (T : ℝ) ^ (1 - q) * T)) with hC''
  have C''0 : 0 ≤ C'' := by positivity
  refine ⟨C'' * (T : ℝ) ^ q, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  set h : ℝ := T / N with hh
  have hpos : 0 < h := by positivity
  have hNh : (N : ℝ) * h = T := by rw [hh]; field_simp
  have cτ : ∀ i, (tau T N i : ℝ) = i * h := fun i => by
    simp only [tau, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, hh]; ring
  have dτ : ∀ i, (tau T N (i + 1) : ℝ) - tau T N i = h := fun i => by
    rw [cτ, cτ]; push_cast; ring
  have lτ : ∀ i, tau T N i < tau T N (i + 1) := fun i => by
    rw [← NNReal.coe_lt_coe]; linarith [dτ i]
  have Tτ : ∀ i ≤ N, tau T N i ≤ T := fun i hi => by
    rw [← NNReal.coe_le_coe, cτ, ← hNh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hpos.le
  have τ0 : tau T N 0 = 0 := by simp [tau]
  have τN : tau T N N = T := by
    rw [← NNReal.coe_inj, cτ, hNh]
  have hhT : h ≤ T := by
    rw [← hNh]; exact le_mul_of_one_le_left hpos.le (by exact_mod_cast hN)
  set Y : ℕ → Ω → ℝ := fun i ω => sc a b σ x h (fun j => W (tau T N j) ω) i with hY
  have Y0 : Y 0 = fun _ => x := rfl
  have YS : ∀ i, Y (i + 1) = fun ω => stp a b σ h (Y i ω)
      (W (tau T N (i + 1)) ω - W (tau T N i) ω) := fun i => rfl
  have pY : ∀ i ≤ N, Past P W (tau T N i) (Y i) ∧ Integrable (Y i) P := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨Past.const x, integrable_const x⟩
    | succ i ih =>
      intro hi
      obtain ⟨p1, p2⟩ := ih (by omega)
      obtain ⟨r1, r2, _⟩ := hCs _ _ (lτ i) (Tτ _ hi) (Y i) p1 p2
      rw [dτ i] at r1 r2
      exact ⟨r1, r2⟩
  set u : ℕ → ℝ := fun i => ∫ ω, √((X (tau T N i) ω - Y i ω) ^ 2 + h ^ 2) ∂P with hu
  set E : ℕ → ℝ := fun i => ∫ ω, 1 / (X (tau T N i) ω + h) ∂P with hE
  set F : ℕ → ℝ := fun i => ∫ ω, (X (tau T N i) ω + K * h) ^ (1 - q) ∂P with hF
  have E0 : ∀ i, 0 ≤ E i := fun i => integral_nonneg fun ω => by
    have := C.sol.nonneg (tau T N i) ω
    positivity
  have u0 : u 0 ≤ h := by
    have : u 0 = ∫ ω, h ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [C.sol.initial] with ω hω
      simp only [τ0, Y0, hω, sub_self]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hpos.le]
    rw [this]; simp
  have st1 : ∀ i < N, u (i + 1) ≤ (1 + b * h) * u i + Cs * h ^ 2 * (E i + 1) := fun i hi => by
    obtain ⟨p1, p2⟩ := pY i hi.le
    have := (hCs _ _ (lτ i) (Tτ _ hi) (Y i) p1 p2).2.2
    rw [dτ i] at this
    exact this
  have occ' : ∀ i < N, _ := fun i hi => hocc _ _ (lτ i) (Tτ (i + 1) hi)
  simp only [dτ] at occ'
  have st2 : ∀ i < N, h ^ 2 * E i ≤ K * h ^ q / c * (F (i + 1) - F i + M5 * h) := fun i hi => by
    obtain ⟨_, _, _, o4⟩ := occ' i hi
    have o5 : h * ∫ ω, (X (tau T N i) ω + K * h) ^ (-q) ∂P ≤ (F (i + 1) - F i + M5 * h) / c := by
      rw [le_div_iff₀ c0, mul_comm]; exact o4
    have K0 : 0 < K := by linarith
    have iq : Integrable (fun ω => (X (tau T N i) ω + K * h) ^ (-q)) P := by
      refine int_of_le (((C.past _).comp (F := fun y => (y + K * h) ^ (-q)) (by fun_prop)).aesm C.wm)
        (integrable_const ((K * h) ^ (-q))) fun ω => ?_
      have := C.sol.nonneg (tau T N i) ω
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have o6 : h ^ 2 * E i ≤ K * h ^ q * (h * ∫ ω, (X (tau T N i) ω + K * h) ^ (-q) ∂P) := by
      rw [← mul_assoc, hE]
      simp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (iq.const_mul _)
        (ae_of_all _ fun ω => ?_)
      · have := C.sol.nonneg (tau T N i) ω
        simp only [Pi.zero_apply]; positivity
      · have x0 := C.sol.nonneg (tau T N i) ω
        simp only
        set y := X (tau T N i) ω
        have z0 : 0 < y + K * h := by positivity
        have h1 : h / (y + K * h) ≤ (h / (y + K * h)) ^ q := by
          have r0 : 0 < h / (y + K * h) := by positivity
          have r1 : h / (y + K * h) ≤ 1 := by
            rw [div_le_one z0]; nlinarith
          calc h / (y + K * h) = (h / (y + K * h)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge r0 r1 q1.le
        have h2 : (h / (y + K * h)) ^ q = h ^ q * (y + K * h) ^ (-q) := by
          rw [Real.div_rpow hpos.le z0.le, Real.rpow_neg z0.le, div_eq_mul_inv]
        have h3 : h / (y + h) ≤ K * (h / (y + K * h)) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) z0]
          nlinarith [mul_nonneg (mul_nonneg hpos.le x0) (sub_nonneg.2 K1)]
        calc h ^ 2 * (1 / (y + h)) = h * (h / (y + h)) := by ring
          _ ≤ h * (K * (h ^ q * (y + K * h) ^ (-q))) := by
              refine mul_le_mul_of_nonneg_left (h3.trans ?_) hpos.le
              rw [← h2]; exact mul_le_mul_of_nonneg_left h1 K0.le
          _ = _ := by ring
    refine o6.trans ?_
    calc _ ≤ K * h ^ q * ((F (i + 1) - F i + M5 * h) / c) :=
          mul_le_mul_of_nonneg_left o5 (by positivity)
      _ = _ := by ring
  have F0 : 0 ≤ F 0 := (occ' 0 (by omega)).1
  have FN : F N ≤ M5 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact (occ' n (by omega)).2.2.1
  have K0 : 0 < K := by linarith
  have res := (recur (β := b * h) (M := M5) (by positivity) Cs0
    (show 0 ≤ K * h ^ q / c by positivity) hpos.le E0 u0 F0 st1 st2 N le_rfl)
  have hq0 : 0 < h ^ q := Real.rpow_pos_of_pos hpos q
  have hhq : h ≤ (T : ℝ) ^ (1 - q) * h ^ q := by
    calc h = h ^ (1 - q) * h ^ q := by rw [← Real.rpow_add hpos]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le hhT (by linarith)) hq0.le
  have ex : (1 + b * h) ^ N ≤ Real.exp (b * T) := by
    calc (1 + b * h) ^ N ≤ (Real.exp (b * h)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * h)]) N
      _ = Real.exp (b * T) := by rw [← Real.exp_nat_mul, ← hNh]; ring_nf
  have uN : u N ≤ C'' * h ^ q := by
    refine res.1.trans ?_
    have g1 : h + Cs * (K * h ^ q / c * (F N + M5 * h * N) + h ^ 2 * N) ≤
        ((T : ℝ) ^ (1 - q) + Cs * (K / c * (M5 + M5 * T) + (T : ℝ) ^ (1 - q) * T)) * h ^ q := by
      have k1 : K * h ^ q / c * (F N + M5 * h * N) ≤ K / c * (M5 + M5 * T) * h ^ q := by
        have : F N + M5 * h * N ≤ M5 + M5 * T := by rw [← hNh]; linarith
        calc _ ≤ K * h ^ q / c * (M5 + M5 * T) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have k2 : h ^ 2 * N ≤ (T : ℝ) ^ (1 - q) * T * h ^ q := by
        calc h ^ 2 * N = h * T := by rw [← hNh]; ring
          _ ≤ ((T : ℝ) ^ (1 - q) * h ^ q) * T := mul_le_mul_of_nonneg_right hhq hT0.le
          _ = _ := by ring
      have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) Cs0
      linarith
    calc _ ≤ Real.exp (b * T) * (((T : ℝ) ^ (1 - q) + Cs * (K / c * (M5 + M5 * T) +
          (T : ℝ) ^ (1 - q) * T)) * h ^ q) := mul_le_mul ex g1 res.2 (Real.exp_pos _).le
      _ = _ := by rw [hC'']; ring
  obtain ⟨pN1, pN2⟩ := pY N le_rfl
  have iD : Integrable (fun ω => X T ω - Y N ω) P := (C.int1 T).sub pN2
  refine ⟨iD, ?_⟩
  have fin : ∫ ω, |X T ω - Y N ω| ∂P ≤ u N := by
    simp only [hu, τN]
    refine integral_mono iD.abs ?_ fun ω => Real.abs_le_sqrt (by nlinarith [sq_nonneg h])
    refine int_of_le ?_ (iD.abs.add (integrable_const h)) fun ω => ?_
    · exact (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
        |>.comp_aestronglyMeasurable iD.1)
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [Pi.add_apply]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs (X T ω - Y N ω), mul_nonneg (abs_nonneg (X T ω - Y N ω)) hpos.le]
  refine (fin.trans uN).trans (le_of_eq ?_)
  rw [hh, Real.div_rpow hT0.le hN0.le, Real.rpow_neg hN0.le]
  ring

lemma upper (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianReal W P)
    (T : ℝ≥0) (hT : 0 < T) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) (hx : 0 < x)
    (hX : IsCIRSolution P W a b σ x X) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      minimalError P W X T N ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-min (2 * a / σ ^ 2) 1 + ε)) := by
  have C := mk_ctx hWm hW hX ha hb hσ hx
  set μ := min (2 * a / σ ^ 2) 1 with hμ
  have μ0 : 0 < μ := lt_min (by positivity) one_pos
  set q := max (μ - ε) (μ / 2) with hq
  have q0 : 0 < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have qμ : q < μ := max_lt (by linarith) (by linarith)
  obtain ⟨C', C'0, hC'⟩ := C.rate T hT q0 (qμ.trans_le (min_le_right _ _))
    (qμ.trans_le (min_le_left _ _))
  refine ⟨C', fun N hN => ?_⟩
  obtain ⟨i1, i2⟩ := hC' N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- the Borel function of the samples
  set ext : (Fin N → ℝ) → ℕ → ℝ := fun z j =>
    if hj : 1 ≤ j ∧ j ≤ N then z ⟨j - 1, by omega⟩ else 0 with hext
  have mext : ∀ j, Measurable fun z => ext z j := fun j => by
    simp only [hext]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have mφ : ∀ i, Measurable fun z => sc a b σ x (T / N) (ext z) i := fun i => by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      have m1 := mext i
      have m2 := mext (i + 1)
      have m3 : Measurable fun z => √(sc a b σ x (T / N) (ext z) i) :=
        Real.continuous_sqrt.measurable.comp ih
      simp only [sc, stp]
      fun_prop
  refine (iInf_le _ ⟨fun z => sc a b σ x (T / N) (ext z) N, mφ N⟩).trans ?_
  have e : ∀ᵐ ω ∂P, ENNReal.ofReal |X T ω - sc a b σ x (T / N)
      (ext fun i => W (((i : ℕ) + 1) * T / N) ω) N| =
      ENNReal.ofReal |X T ω - sc a b σ x (T / N) (fun j => W (tau T N j) ω) N| := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    have hs := sc_congr a b σ x (T / N) (v := ext fun i => W (((i : ℕ) + 1) * T / N) ω)
      (v' := fun j => W (tau T N j) ω) N fun j hj => ?_
    · rw [hs]
    show (if hj : 1 ≤ j ∧ j ≤ N then (fun i : Fin N => W (((i : ℕ) + 1) * T / N) ω)
      ⟨j - 1, by omega⟩ else 0) = W (tau T N j) ω
    split_ifs with h1
    · simp only [tau]
      have : ((j - 1 : ℕ) : ℝ≥0) + 1 = j := by
        have h2 : j - 1 + 1 = j := by omega
        exact_mod_cast h2
      rw [this]
    · have : j = 0 := by omega
      subst this
      simp [tau, hω]
  refine (lintegral_congr_ae e).le.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i1.abs (ae_of_all _ fun ω => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (i2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ C'0
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  linarith [le_max_left (μ - ε) (μ / 2)]

end final

end CIR

theorem OMA.solution : type_of% @OMA.S_finance_cir_optimal_strong_rate.main := by
  intro Ω _ P _ W hWm hW T a b σ x hT ha hb hσ hx _ _ X hX ε hε
  exact CIR.upper hWm hW T hT ha hb hσ hx hX ε hε
