import OMAStatements.S_mo_206740
import Mathlib
-- Credit: @pankajarm

namespace OMA.X206740
open MeasureTheory Filter Set
open scoped Topology
open OMA.S_mo_206740

lemma taylor_sum_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ p ∈ Finset.range (n + 1), (Complex.I * y) ^ p / (p.factorial : ℂ))
      (Complex.I * ∑ p ∈ Finset.range n, (Complex.I * y) ^ p / (p.factorial : ℂ)) y := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have e : (fun y : ℝ => ∑ p ∈ Finset.range (n + 1 + 1), (Complex.I * y) ^ p / (p.factorial : ℂ))
        = fun y : ℝ => (∑ p ∈ Finset.range (n + 1), (Complex.I * y) ^ p / (p.factorial : ℂ)) +
          (Complex.I * y) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      ext y; rw [Finset.sum_range_succ]
    have h2 : HasDerivAt (fun y : ℝ => (Complex.I * y) ^ (n + 1) / ((n + 1).factorial : ℂ))
        (Complex.I * ((Complex.I * y) ^ n / (n.factorial : ℂ))) y := by
      have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      have := ((h0.const_mul Complex.I).pow (n + 1)).div_const ((n + 1).factorial : ℂ)
      refine this.congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      field_simp
    rw [e]
    refine (ih.add h2).congr_deriv ?_
    rw [Finset.sum_range_succ]; ring

lemma exp_taylor_nonneg (n : ℕ) : ∀ y : ℝ, 0 ≤ y →
    ‖Complex.exp (Complex.I * y) - ∑ p ∈ Finset.range n, (Complex.I * y) ^ p / (p.factorial : ℂ)‖
      ≤ y ^ n / n.factorial := by
  induction n with
  | zero =>
    intro y _
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    intro y hy
    set f : ℝ → ℂ := fun y => Complex.exp (Complex.I * y) -
      ∑ p ∈ Finset.range (n + 1), (Complex.I * y) ^ p / (p.factorial : ℂ) with hf
    set f' : ℝ → ℂ := fun y => Complex.I * (Complex.exp (Complex.I * y) -
      ∑ p ∈ Finset.range n, (Complex.I * y) ^ p / (p.factorial : ℂ)) with hf'
    have hd : ∀ s, HasDerivAt f (f' s) s := by
      intro s
      have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
      have h1 := (h0.const_mul Complex.I).cexp
      refine (h1.sub (taylor_sum_deriv n s)).congr_deriv ?_
      simp only [hf', mul_one]; ring
    have hcont : Continuous f' := by
      simp only [hf']; fun_prop
    have h0 : f 0 = 0 := by
      simp only [hf, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [Finset.sum_range_succ']
      simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
      (fun s _ => hd s) (hcont.intervalIntegrable _ _)
    rw [h0, sub_zero] at hftc
    change ‖f y‖ ≤ _
    rw [← hftc]
    have hb : ∫ s in (0:ℝ)..y, s ^ n / (n.factorial : ℝ) = y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      field_simp
      ring
    rw [← hb]
    apply intervalIntegral.norm_integral_le_of_norm_le hy
    · refine Filter.Eventually.of_forall (fun s hs => ?_)
      simp only [hf', norm_mul, Complex.norm_I, one_mul]
      exact ih s (le_of_lt hs.1)
    · exact (by fun_prop : Continuous fun s : ℝ => s ^ n / (n.factorial : ℝ)).intervalIntegrable _ _

lemma exp_taylor (n : ℕ) (y : ℝ) :
    ‖Complex.exp (Complex.I * y) - ∑ p ∈ Finset.range n, (Complex.I * y) ^ p / (p.factorial : ℂ)‖
      ≤ |y| ^ n / n.factorial := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact exp_taylor_nonneg n y hy
  · have := exp_taylor_nonneg n (-y) (by linarith)
    rw [abs_of_neg hy]
    have e : Complex.exp (Complex.I * y) - ∑ p ∈ Finset.range n, (Complex.I * y) ^ p / (p.factorial : ℂ)
        = (starRingEnd ℂ) (Complex.exp (Complex.I * ((-y : ℝ) : ℂ)) -
          ∑ p ∈ Finset.range n, (Complex.I * ((-y : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) := by
      rw [map_sub, map_sum, ← Complex.exp_conj]
      simp [map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I]
    rw [e, Complex.norm_conj]
    exact this


section moments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ → ℝ}

lemma int_abs_pow (hL : ∀ j : ℕ, MemLp id j μ) (j : ℕ) :
    Integrable (fun x : ℝ => |x| ^ j) μ := by
  have := (hL j).integrable_norm_pow'
  simpa using this

lemma int_pow (hL : ∀ j : ℕ, MemLp id j μ) (j : ℕ) : Integrable (fun x : ℝ => x ^ j) μ :=
  (int_abs_pow hL j).mono' (continuous_pow j).aestronglyMeasurable
    (ae_of_all _ (fun x => by simp))

lemma cs_aux {u v : ℝ → ℝ} (hu : Integrable (fun x => u x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) (hv : Integrable (fun x => v x ^ 2) μ)
    (hA : 0 < ∫ x, u x ^ 2 ∂μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  set c := -B / A
  have h0 : 0 ≤ ∫ x, (c * u x + v x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have he : ∫ x, (c * u x + v x) ^ 2 ∂μ = c ^ 2 * A + 2 * c * B + C := by
    have e : (fun x => (c * u x + v x) ^ 2) =
        fun x => (c ^ 2 * u x ^ 2 + 2 * c * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    rw [e]
    have h1 : Integrable (fun x => c ^ 2 * u x ^ 2 + 2 * c * (u x * v x)) μ :=
      (hu.const_mul _).add (huv.const_mul _)
    rw [integral_add h1 hv, integral_add (hu.const_mul _) (huv.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [he] at h0
  have : c ^ 2 * A + 2 * c * B + C = C - B ^ 2 / A := by
    simp only [c]; field_simp; ring
  rw [this] at h0
  have := (div_le_iff₀ hA).mp (by linarith : B ^ 2 / A ≤ C)
  linarith

lemma m_zero (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) : m 0 = 1 := by
  rw [hm 0]; simp

lemma abs_moment_le (hL : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) (j : ℕ) :
    ∫ x, |x| ^ j ∂μ ≤ M m j := by
  have h := cs_aux (μ := μ) (u := fun _ => (1:ℝ)) (v := fun x => |x| ^ j)
    (by simp) (by simpa using int_abs_pow hL j)
    ((int_abs_pow hL (2 * j)).congr (ae_of_all _ (fun x => by simp only; ring)))
    (by simp)
  simp only [one_pow, integral_const, one_mul, probReal_univ, smul_eq_mul] at h
  have e : ∫ x, (|x| ^ j) ^ 2 ∂μ = m (2 * j) := by
    rw [hm]; congr 1; ext x; rw [show (|x| ^ j) ^ 2 = (|x| ^ 2) ^ j by ring, sq_abs]; ring
  rw [e] at h
  unfold M
  exact Real.le_sqrt_of_sq_le h

lemma log_convex (hL : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) (i : ℕ)
    (hpos : 0 < m (2 * i)) : m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2)) := by
  have h := cs_aux (μ := μ) (u := fun x => x ^ i) (v := fun x => x ^ (i + 2))
    (by simpa [← pow_mul, mul_comm] using int_pow hL (2 * i))
    (by simpa [← pow_add] using int_pow hL (i + (i + 2)))
    (by simpa [← pow_mul, mul_comm] using int_pow hL (2 * (i + 2)))
    (by
      have := hpos; rw [hm] at this
      refine lt_of_lt_of_eq this ?_
      congr 1; ext x; ring)
  have e1 : ∫ x, x ^ i * x ^ (i + 2) ∂μ = m (2 * (i + 1)) := by
    rw [hm]; congr 1; ext x; rw [← pow_add]; ring_nf
  have e2 : ∫ x, (x ^ i) ^ 2 ∂μ = m (2 * i) := by
    rw [hm]; congr 1; ext x; rw [← pow_mul, mul_comm]
  have e3 : ∫ x, (x ^ (i + 2)) ^ 2 ∂μ = m (2 * (i + 2)) := by
    rw [hm]; congr 1; ext x; rw [← pow_mul, mul_comm]
  rw [e1, e2, e3] at h
  exact h

end moments

section Mfacts
variable {m : ℕ → ℝ}

lemma M_pos (hpos : ∀ j, 0 < m (2 * j)) (i : ℕ) : 0 < M m i := Real.sqrt_pos.mpr (hpos i)

lemma M_zero (h0 : m 0 = 1) : M m 0 = 1 := by simp [M, h0]

lemma M_lc (hpos : ∀ j, 0 < m (2 * j))
    (hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2))) (i : ℕ) :
    M m (i + 1) ^ 2 ≤ M m i * M m (i + 2) := by
  unfold M
  rw [Real.sq_sqrt (hpos _).le, ← Real.sqrt_mul (hpos _).le]
  calc m (2 * (i + 1)) = Real.sqrt (m (2 * (i + 1)) ^ 2) := by
        rw [Real.sqrt_sq (hpos _).le]
    _ ≤ _ := Real.sqrt_le_sqrt (hlc i)

lemma rad_pos (hpos : ∀ j, 0 < m (2 * j)) (i : ℕ) : 0 < radius m i := by
  unfold radius; have := M_pos hpos i; have := M_pos hpos (i + 1); positivity

lemma rad_anti (hpos : ∀ j, 0 < m (2 * j))
    (hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2))) (i : ℕ) :
    radius m (i + 1) ≤ radius m i := by
  unfold radius
  have h0 := M_pos hpos i; have h1 := M_pos hpos (i + 1); have h2 := M_pos hpos (i + 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := M_lc hpos hlc i
  nlinarith

lemma M_rad (hpos : ∀ j, 0 < m (2 * j)) (i : ℕ) : M m (i + 1) * radius m i = M m i / 4 := by
  unfold radius; have := M_pos hpos (i + 1); field_simp

lemma lyap (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1)
    (hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2))) (k : ℕ) :
    M m k ^ (k + 1) ≤ M m (k + 1) ^ k := by
  induction k with
  | zero => simp [M_zero h0]
  | succ k ih =>
    have hk := M_pos hpos (k + 1)
    have hlck := M_lc hpos hlc k
    have h1 : M m (k + 1) ^ (2 * (k + 1)) ≤ M m k ^ (k + 1) * M m (k + 2) ^ (k + 1) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlck _
    have h2 : M m (k + 1) ^ (2 * (k + 1)) ≤ M m (k + 1) ^ k * M m (k + 2) ^ (k + 1) :=
      h1.trans (mul_le_mul_of_nonneg_right ih (by have := M_pos hpos (k + 2); positivity))
    have h3 : M m (k + 1) ^ (2 * (k + 1)) = M m (k + 1) ^ k * M m (k + 1) ^ (k + 1 + 1) := by
      rw [← pow_add]; ring_nf
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)

lemma final_small (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1)
    (hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2))) (k : ℕ) :
    M m k * radius m k ^ k ≤ (1 / 4 : ℝ) ^ k := by
  have hk := M_pos hpos k; have hk1 := M_pos hpos (k + 1)
  have e : M m k * radius m k ^ k = M m k ^ (k + 1) / (4 ^ k * M m (k + 1) ^ k) := by
    unfold radius; rw [div_pow, mul_pow]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have := lyap hpos h0 hlc k
  calc M m k ^ (k + 1) ≤ M m (k + 1) ^ k := this
    _ = (1 / 4) ^ k * (4 ^ k * M m (k + 1) ^ k) := by
      rw [← mul_assoc, ← mul_pow]; norm_num

end Mfacts

section walkerr
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ → ℝ}

/-- `φ^{(j)}(s)`. -/
noncomputable def Ej (μ : Measure ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  ∫ x, (Complex.I * x) ^ j * Complex.exp (s * x * Complex.I) ∂μ

lemma norm_exp_mul_I (s x : ℝ) : ‖Complex.exp (s * x * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

lemma Ej_int (hL : ∀ j : ℕ, MemLp id j μ) (j : ℕ) (s : ℝ) :
    Integrable (fun x : ℝ => (Complex.I * x) ^ j * Complex.exp (s * x * Complex.I)) μ :=
  (int_abs_pow hL j).mono' (by fun_prop : Continuous fun x : ℝ =>
      (Complex.I * x) ^ j * Complex.exp (s * x * Complex.I)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [norm_mul, norm_exp_mul_I, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_one])

lemma Ej_zero (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) (j : ℕ) :
    Ej μ j 0 = Complex.I ^ j * m j := by
  unfold Ej
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow]
  rw [integral_const_mul, hm j, ← integral_complex_ofReal]
  push_cast; rfl

lemma Ej_charFun (t : ℝ) : Ej μ 0 t = charFun μ t := by
  unfold Ej; rw [charFun_apply_real]; simp

lemma Ej_shift (hL : ∀ j : ℕ, MemLp id j μ) (j n : ℕ) (t h : ℝ) :
    Ej μ j t - ∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) * Ej μ (j + p) (t - h) =
      ∫ x, (Complex.I * x) ^ j * Complex.exp ((t - h : ℝ) * x * Complex.I) *
        (Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) -
          ∑ p ∈ Finset.range n, (Complex.I * ((h * x : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) ∂μ := by
  have hpt : ∀ x : ℝ, (Complex.I * x) ^ j * Complex.exp ((t - h : ℝ) * x * Complex.I) *
        (Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) -
          ∑ p ∈ Finset.range n, (Complex.I * ((h * x : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) =
      (Complex.I * x) ^ j * Complex.exp (t * x * Complex.I) -
        ∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) *
          ((Complex.I * x) ^ (j + p) * Complex.exp ((t - h : ℝ) * x * Complex.I)) := by
    intro x
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      push_cast; ring
  simp_rw [hpt]
  rw [integral_sub (Ej_int hL j t) (integrable_finsetSum _ (fun p _ =>
    (Ej_int hL (j + p) (t - h)).const_mul _)), integral_finsetSum _ (fun p _ =>
    (Ej_int hL (j + p) (t - h)).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_const_mul]; rfl

lemma Ej_shift_bound (hL : ∀ j : ℕ, MemLp id j μ) (j n : ℕ) (t h : ℝ) :
    ‖∫ x, (Complex.I * x) ^ j * Complex.exp ((t - h : ℝ) * x * Complex.I) *
        (Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) -
          ∑ p ∈ Finset.range n, (Complex.I * ((h * x : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)) ∂μ‖
      ≤ |h| ^ n * ∫ x, |x| ^ (j + n) ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((int_abs_pow hL (j + n)).const_mul _)
    (ae_of_all _ (fun x => ?_))
  rw [norm_mul, norm_mul, norm_exp_mul_I, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hb := exp_taylor n (h * x)
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : |h * x| ^ n / n.factorial ≤ |h * x| ^ n :=
    div_le_self (by positivity) hf
  calc |x| ^ j * ‖Complex.exp (Complex.I * ((h * x : ℝ) : ℂ)) -
          ∑ p ∈ Finset.range n, (Complex.I * ((h * x : ℝ) : ℂ)) ^ p / (p.factorial : ℂ)‖
      ≤ |x| ^ j * |h * x| ^ n := by gcongr; exact hb.trans h2
    _ = |h| ^ n * |x| ^ (j + n) := by rw [abs_mul, mul_pow, pow_add]; ring

lemma clamp_facts (r R t : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (ht : |t| ≤ r + R) :
    |max (-r) (min r t)| ≤ r ∧ |t - max (-r) (min r t)| ≤ R := by
  rw [abs_le] at ht
  rcases le_total t r with h1 | h1 <;> rcases le_total (-r) t with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]; exact ⟨abs_le.mpr ⟨h2, h1⟩, by simp [hR]⟩
  · rw [min_eq_right h1, max_eq_left (by linarith)]
    constructor
    · rw [abs_neg, abs_of_pos hr]
    · rw [abs_le]; constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    constructor
    · rw [abs_of_pos hr]
    · rw [abs_le]; constructor <;> linarith
  · linarith

lemma reach_succ (k l : ℕ) : reach m k (l + 1) = radius m k + reach m (k + 1) l := by
  unfold reach
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1; ring

lemma reach_nonneg (hpos : ∀ j, 0 < m (2 * j)) (k l : ℕ) : 0 ≤ reach m k l :=
  Finset.sum_nonneg (fun i _ => (rad_pos hpos _).le)

theorem walk_err (hL : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ)
    (hpos : ∀ j, 0 < m (2 * j))
    (hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2))) :
    ∀ l k (t : ℝ), |t| ≤ reach m k l → ∀ j ≤ k,
      ‖walk m k t l j - Ej μ j t‖ ≤ (4 - Real.exp 1)⁻¹ * M m k * radius m k ^ (k - j) := by
  have he4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
  have hc : 0 < (4 - Real.exp 1)⁻¹ := inv_pos.mpr (by linarith)
  intro l
  induction l with
  | zero =>
    intro k t ht j _
    have : t = 0 := by
      simp only [reach, Finset.range_zero, Finset.sum_empty] at ht
      exact abs_nonpos_iff.mp ht
    subst this
    have : walk m k 0 0 j = Complex.I ^ j * m j := rfl
    rw [this, Ej_zero hm, sub_self, norm_zero]
    have := M_pos hpos k; have := rad_pos hpos k
    positivity
  | succ l ih =>
    intro k t ht j hj
    set r := radius m k with hr_def
    have hr := rad_pos hpos k
    set h := max (-r) (min r t) with hh
    rw [reach_succ] at ht
    obtain ⟨hh1, hh2⟩ := clamp_facts r (reach m (k + 1) l) t hr (reach_nonneg hpos _ _) ht
    set W := walk m (k + 1) (t - h) l with hW
    have hwalk : walk m k t (l + 1) j = shiftJet (k + 1) h W j := rfl
    rw [hwalk]
    unfold shiftJet
    set n := k + 1 - j with hn
    set c := (4 - Real.exp 1)⁻¹ with hc_def
    have hsplit : (∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) * W (j + p)) - Ej μ j t =
        (∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) * (W (j + p) - Ej μ (j + p) (t - h))) -
        (Ej μ j t - ∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) * Ej μ (j + p) (t - h)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsplit, Ej_shift hL]
    refine (norm_sub_le _ _).trans ?_
    have hjn : j + n = k + 1 := by omega
    have hb2 := Ej_shift_bound (μ := μ) hL j n t h
    rw [hjn] at hb2
    have habs := abs_moment_le hL hm (k + 1)
    have hMk1 := M_pos hpos (k + 1)
    have hb2' : |h| ^ n * ∫ x, |x| ^ (k + 1) ∂μ ≤ r ^ n * M m (k + 1) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh1 n) habs
        (integral_nonneg (fun x => by positivity)) (by positivity)
    have hanti := rad_anti hpos hlc k
    have hrk1 := rad_pos hpos (k + 1)
    have hb1 : ‖∑ p ∈ Finset.range n, (h : ℂ) ^ p / (p.factorial : ℂ) *
        (W (j + p) - Ej μ (j + p) (t - h))‖ ≤
        ∑ p ∈ Finset.range n, (1 : ℝ) ^ p / (p.factorial : ℝ) * (c * M m (k + 1) * r ^ n) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
      rw [Finset.mem_range] at hp
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      have hih := ih (k + 1) (t - h) hh2 (j + p) (by omega)
      have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
      have hpow : radius m (k + 1) ^ (k + 1 - (j + p)) ≤ r ^ (k + 1 - (j + p)) :=
        pow_le_pow_left₀ hrk1.le hanti _
      have hrn : r ^ p * r ^ (k + 1 - (j + p)) = r ^ n := by rw [← pow_add]; congr 1; omega
      calc |h| ^ p / (p.factorial : ℝ) * ‖W (j + p) - Ej μ (j + p) (t - h)‖
          ≤ r ^ p / (p.factorial : ℝ) * (c * M m (k + 1) * r ^ (k + 1 - (j + p))) := by
            gcongr
            exact hih.trans (by gcongr)
        _ = (1 : ℝ) ^ p / (p.factorial : ℝ) * (c * M m (k + 1) * r ^ n) := by
            rw [← hrn, one_pow]; field_simp
    have hsum : ∑ p ∈ Finset.range n, (1 : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg zero_le_one n
    rw [← Finset.sum_mul] at hb1
    have hX : 0 ≤ c * M m (k + 1) * r ^ n := by positivity
    have hMr := M_rad hpos k
    have hn' : n = (k - j) + 1 := by omega
    calc _ ≤ Real.exp 1 * (c * M m (k + 1) * r ^ n) + r ^ n * M m (k + 1) :=
          add_le_add (hb1.trans (mul_le_mul_of_nonneg_right hsum hX)) (hb2.trans hb2')
      _ = (c * Real.exp 1 + 1) * (M m (k + 1) * r) * r ^ (k - j) := by
          rw [hn', pow_succ]; ring
      _ = c * M m k * r ^ (k - j) := by
          rw [hMr]
          have h1 : c * (4 - Real.exp 1) = 1 := by
            rw [hc_def]; exact inv_mul_cancel₀ (by linarith)
          have : c * Real.exp 1 + 1 = 4 * c := by linear_combination -h1
          rw [this]; ring
end walkerr

section carleman
variable {m : ℕ → ℝ}

lemma prod_rad (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, radius m i = (4 ^ n * M m n)⁻¹ := by
  induction n with
  | zero => simp [M_zero h0]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold radius
    have := M_pos hpos n; have := M_pos hpos (n + 1)
    field_simp; ring

lemma amgm_pow (N : ℕ) (hN : N ≠ 0) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i ∈ Finset.range N, z i ≤ ((∑ i ∈ Finset.range N, z i) / N) ^ N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range N) (fun _ => (N : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp [Finset.card_range]; field_simp) (fun i _ => hz i)
  have h2 : (∏ i ∈ Finset.range N, z i ^ ((N : ℝ)⁻¹)) ^ N = ∏ i ∈ Finset.range N, z i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => Real.rpow_inv_natCast_pow (hz i) hN)
  rw [← h2]
  refine pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => by have := hz i; positivity)) ?_ N
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; field_simp

lemma g_bound (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1) (n : ℕ) :
    (M m (n + 1))⁻¹ ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤
      4 * Real.exp 1 / ((n : ℝ) + 1) ^ 2 * ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * radius m i := by
  set N := n + 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNr' : ((n : ℝ) + 1) = N := by simp [hN]
  rw [hNr']
  set A := ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * radius m i with hA
  have hrp := rad_pos hpos
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => by have := hrp i; positivity)
  set Y := 4 * Real.exp 1 / (N : ℝ) ^ 2 * A with hY
  have hY0 : 0 ≤ Y := by positivity
  have hMN := M_pos hpos N
  suffices hs : (M m N)⁻¹ ≤ Y ^ N by
    calc (M m N)⁻¹ ^ ((N : ℝ)⁻¹) ≤ (Y ^ N) ^ ((N : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hs (by positivity)
      _ = Y := Real.pow_rpow_inv_natCast hY0 hN0
  have hP : (M m N)⁻¹ = 4 ^ N * ∏ i ∈ Finset.range N, radius m i := by
    rw [prod_rad hpos h0]; field_simp
  have hfac : ∏ i ∈ Finset.range N, radius m i =
      (∏ i ∈ Finset.range N, (((i : ℝ) + 1) * radius m i)) / (N.factorial : ℝ) := by
    rw [Finset.prod_mul_distrib]
    have : ∏ i ∈ Finset.range N, ((i : ℝ) + 1) = (N.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [this]
    have : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    field_simp
  have hamgm := amgm_pow N hN0 (fun i => ((i : ℝ) + 1) * radius m i)
    (fun i => by have := hrp i; positivity)
  have hstir : (N : ℝ) ^ N / N.factorial ≤ Real.exp N := Real.pow_div_factorial_le_exp _ hNr.le N
  have hfp : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hinvfac : (N.factorial : ℝ)⁻¹ ≤ Real.exp 1 ^ N / (N : ℝ) ^ N := by
    rw [← Real.exp_nat_mul, mul_one, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hfp] at hstir
    rw [inv_mul_le_iff₀ hfp]; linarith
  rw [hP, hfac, div_eq_mul_inv]
  calc 4 ^ N * ((∏ i ∈ Finset.range N, (((i : ℝ) + 1) * radius m i)) * (N.factorial : ℝ)⁻¹)
      ≤ 4 ^ N * ((A / N) ^ N * (Real.exp 1 ^ N / (N : ℝ) ^ N)) := by
        gcongr
    _ = Y ^ N := by
        rw [hY]; simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring

lemma tri_sum (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * r i) / ((n : ℝ) + 1) ^ 2
      + 2 * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * r i) / ((N : ℝ) + 1)
      ≤ 2 * ∑ i ∈ Finset.range N, r i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => r i)]
    set A := ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * r i with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => by have := hr i; positivity)
    have hAs : ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * r i = A + ((N : ℝ) + 1) * r N := by
      rw [Finset.sum_range_succ]
    rw [hAs]
    push_cast
    have hrN := hr N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have key : (A + ((N : ℝ) + 1) * r N) / ((N : ℝ) + 1) ^ 2 +
        2 * (A + ((N : ℝ) + 1) * r N) / ((N : ℝ) + 1 + 1) ≤
        2 * A / ((N : ℝ) + 1) + 2 * r N := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_add' _ _ _ (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hA0 hN, mul_nonneg hrN hN, mul_nonneg (mul_nonneg hA0 hN) hN,
        mul_nonneg (mul_nonneg hrN hN) hN, mul_nonneg (mul_nonneg (mul_nonneg hrN hN) hN) hN,
        mul_nonneg (mul_nonneg (mul_nonneg hA0 hN) hN) hN]
    linarith

lemma rad_not_summable (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1)
    (hns : ¬ Summable fun j : ℕ => (M m (j + 1))⁻¹ ^ (((j + 1 : ℕ) : ℝ)⁻¹)) :
    ¬ Summable (radius m) := by
  intro hs
  apply hns
  have hrp := rad_pos hpos
  refine summable_of_sum_range_le (c := 8 * Real.exp 1 * ∑' i, radius m i)
    (fun n => by have := M_pos hpos (n + 1); positivity) (fun N => ?_)
  calc ∑ n ∈ Finset.range N, (M m (n + 1))⁻¹ ^ (((n + 1 : ℕ) : ℝ)⁻¹)
      ≤ ∑ n ∈ Finset.range N, 4 * Real.exp 1 *
          ((∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * radius m i) / ((n : ℝ) + 1) ^ 2) := by
        refine Finset.sum_le_sum (fun n _ => (g_bound hpos h0 n).trans (le_of_eq ?_))
        ring
    _ = 4 * Real.exp 1 * ∑ n ∈ Finset.range N,
          (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * radius m i) / ((n : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * Real.exp 1 * (2 * ∑ i ∈ Finset.range N, radius m i) := by
        have := tri_sum (radius m) (fun i => (hrp i).le) N
        have h2 : 0 ≤ 2 * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * radius m i) / ((N : ℝ) + 1) := by
          have : 0 ≤ ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * radius m i :=
            Finset.sum_nonneg (fun i _ => by have := hrp i; positivity)
          positivity
        gcongr
        linarith
    _ ≤ 8 * Real.exp 1 * ∑' i, radius m i := by
        have := hs.sum_le_tsum (Finset.range N) (fun i _ => (hrp i).le)
        nlinarith [Real.exp_pos 1]

lemma exists_ready (hpos : ∀ j, 0 < m (2 * j)) (h0 : m 0 = 1)
    (hns : ¬ Summable fun j : ℕ => (M m (j + 1))⁻¹ ^ (((j + 1 : ℕ) : ℝ)⁻¹)) (t : ℝ) (k : ℕ) :
    ∃ l, |t| ≤ reach m k l := by
  have hns' := rad_not_summable hpos h0 hns
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (rad_pos hpos i).le)] at hns'
  obtain ⟨L, hL⟩ := (tendsto_atTop.mp hns') (|t| + ∑ i ∈ Finset.range k, radius m i) |>.exists_forall_of_atTop
  refine ⟨L, ?_⟩
  have := hL (k + L) (by omega)
  rw [Finset.sum_range_add] at this
  unfold reach
  linarith

end carleman

section assemble
variable {m : ℕ → ℝ}

lemma charFun_deg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hL : ∀ j : ℕ, MemLp id j μ)
    (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) (h2 : m 2 = 0) (t : ℝ) : charFun μ t = 1 := by
  rw [hm 2] at h2
  have hae : (fun x : ℝ => x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) (int_pow hL 2)).mp h2
  rw [charFun_apply_real]
  have : (fun x : ℝ => Complex.exp (t * x * Complex.I)) =ᵐ[μ] fun _ => (1 : ℂ) := by
    filter_upwards [hae] with x hx
    have : x = 0 := by simpa using hx
    simp [this]
  rw [integral_congr_ae this]
  simp

theorem key_part (hC : Carleman m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hL : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ) :
    (∀ t k, ∃ l, ready m t k l) ∧
      (∀ t k l, ready m t k l → ‖approx m t k l - charFun μ t‖ ≤ (1 / 2 : ℝ) ^ k) ∧
      recovered m = charFun μ := by
  have h12 : (∀ t k, ∃ l, ready m t k l) ∧
      (∀ t k l, ready m t k l → ‖approx m t k l - charFun μ t‖ ≤ (1 / 2 : ℝ) ^ k) := by
    by_cases h2 : m 2 = 0
    · refine ⟨fun t k => ⟨0, Or.inl h2⟩, fun t k l _ => ?_⟩
      simp only [approx, if_pos h2, charFun_deg hL hm h2, sub_self, norm_zero]
      positivity
    · rcases hC with hC | ⟨hpos, hns⟩
      · exact absurd hC h2
      have h0 := m_zero hm
      have hlc : ∀ i, m (2 * (i + 1)) ^ 2 ≤ m (2 * i) * m (2 * (i + 2)) :=
        fun i => log_convex hL hm i (hpos i)
      refine ⟨fun t k => ?_, fun t k l hr => ?_⟩
      · obtain ⟨l, hl⟩ := exists_ready hpos h0 hns t k
        exact ⟨l, Or.inr hl⟩
      · rcases hr with hr | hr
        · exact absurd hr h2
        simp only [approx, if_neg h2]
        have := walk_err hL hm hpos hlc l k t hr 0 (Nat.zero_le _)
        rw [Ej_charFun, Nat.sub_zero, mul_assoc] at this
        have hfs := final_small hpos h0 hlc k
        have he4 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
        have hc1 : (4 - Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hMr : 0 ≤ M m k * radius m k ^ k := by
          have := M_pos hpos k; have := rad_pos hpos k; positivity
        calc _ ≤ (4 - Real.exp 1)⁻¹ * (M m k * radius m k ^ k) := this
          _ ≤ 1 * (1 / 4 : ℝ) ^ k := mul_le_mul hc1 hfs hMr zero_le_one
          _ ≤ (1 / 2 : ℝ) ^ k := by
            rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  refine ⟨h12.1, h12.2, ?_⟩
  funext t
  unfold recovered
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => h12.2 t k _ (Nat.sInf_mem (h12.1 t k)))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end assemble

section inversion
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma exp_neg_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi 0 (b := 1) one_pos

lemma norm_kern (y R t x : ℝ) :
    ‖Complex.exp ((-1 - (y : ℂ) * Complex.I) * (t : ℂ)) * Complex.exp (((R * t : ℝ) : ℂ) * x * Complex.I)‖
      = Real.exp (-t) := by
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp [Complex.mul_re]

lemma inner_eq (R y : ℝ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp ((-1 - (y : ℂ) * Complex.I) * (t : ℂ)) * charFun μ (R * t)).re
      = ∫ x, (1 + (y - R * x) ^ 2)⁻¹ ∂μ := by
  set f : ℝ → ℝ → ℂ := fun t x => Complex.exp ((-1 - (y : ℂ) * Complex.I) * (t : ℂ)) *
    Complex.exp (((R * t : ℝ) : ℂ) * x * Complex.I) with hf
  have hcont : Continuous (Function.uncurry f) := by
    simp only [hf]; fun_prop
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ (fun x => ?_)
      refine Integrable.mono' exp_neg_int
        (by simp only [Function.uncurry_apply_pair]; exact (by fun_prop : Continuous fun t : ℝ =>
          f t x).aestronglyMeasurable) (ae_of_all _ (fun t => ?_))
      simp only [Function.uncurry_apply_pair, hf]; rw [norm_kern]
    · simp only [Function.uncurry_apply_pair, hf, norm_kern]
      exact integrable_const _
  have h1 : ∫ t in Ioi (0 : ℝ), Complex.exp ((-1 - (y : ℂ) * Complex.I) * (t : ℂ)) * charFun μ (R * t)
      = ∫ t in Ioi (0 : ℝ), ∫ x, f t x ∂μ := by
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    simp only [hf]
    rw [charFun_apply_real, ← integral_const_mul]
  rw [h1, integral_integral_swap hint]
  have h2 : ∀ x : ℝ, ∫ t in Ioi (0 : ℝ), f t x =
      -1 / (-1 + ((R * x - y : ℝ) : ℂ) * Complex.I) := by
    intro x
    have ha : (-1 + ((R * x - y : ℝ) : ℂ) * Complex.I).re < 0 := by simp
    have := integral_exp_mul_complex_Ioi ha 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ (fun t => ?_))
    simp only [hf]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h2]
  have hint2 : Integrable (fun x : ℝ => -1 / (-1 + ((R * x - y : ℝ) : ℂ) * Complex.I)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ (fun x => ?_))
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.div (by fun_prop) (fun x => ?_)
      intro h0
      have := congrArg Complex.re h0
      simp at this
    · rw [norm_div, norm_neg, norm_one]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      calc (1 : ℝ) = |(-1 + ((R * x - y : ℝ) : ℂ) * Complex.I).re| := by simp
        _ ≤ _ := Complex.abs_re_le_norm _
  have h3 := integral_re hint2
  refine Eq.trans h3.symm ?_
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  simp only [RCLike.re_to_complex]
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  have : (1 + (y - R * x) ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma arctan_int (Y c : ℝ) : ∫ y in Iic Y, (1 + (y - c) ^ 2)⁻¹ = Real.arctan (Y - c) + Real.pi / 2 := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun y => Real.arctan (y - c))
    (f' := fun y => (1 + (y - c) ^ 2)⁻¹) (a := Y) (m := -(Real.pi / 2))
    (by fun_prop) (fun y _ => by
      have := ((hasDerivAt_id y).sub_const c).arctan
      simp only [id, mul_one] at this
      refine this.congr_deriv ?_
      rw [one_div])
    ((integrable_inv_one_add_sq.comp_sub_right c).integrableOn)
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atBot_add_const_right _ (-c) tendsto_id))
  rw [this]; ring

lemma outer_eq (R Y : ℝ) :
    ∫ y in Iic Y, (∫ x, (1 + (y - R * x) ^ 2)⁻¹ ∂μ) = ∫ x, (Real.arctan (Y - R * x) + Real.pi / 2) ∂μ := by
  set k : ℝ → ℝ → ℝ := fun y x => (1 + (y - R * x) ^ 2)⁻¹ with hk
  have hcont : Continuous (Function.uncurry k) := by
    simp only [hk]
    refine Continuous.inv₀ (by fun_prop) (fun p => by positivity)
  have hint : Integrable (Function.uncurry k) ((volume.restrict (Iic Y)).prod μ) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ (fun x => (integrable_inv_one_add_sq.comp_sub_right (R * x)).integrableOn)
    · simp only [Function.uncurry_apply_pair, hk]
      have : ∀ x, ∫ y in Iic Y, ‖(1 + (y - R * x) ^ 2)⁻¹‖ = Real.arctan (Y - R * x) + Real.pi / 2 := by
        intro x
        rw [← arctan_int]
        refine integral_congr_ae (ae_of_all _ (fun y => ?_))
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
      simp_rw [this]
      refine Integrable.mono' (integrable_const (Real.pi)) (by fun_prop) (ae_of_all _ (fun x => ?_))
      rw [Real.norm_of_nonneg (by linarith [Real.neg_pi_div_two_lt_arctan (Y - R * x)])]
      linarith [Real.arctan_lt_pi_div_two (Y - R * x)]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  exact arctan_int Y (R * x)

lemma lim_pt (a x : ℝ) : Tendsto (fun n : ℕ => (Real.arctan (((n : ℝ) + 1) ^ 2 * a + n -
    ((n : ℝ) + 1) ^ 2 * x) + Real.pi / 2) / Real.pi) atTop
      (𝓝 ((Iic a).indicator (fun _ => (1 : ℝ)) x)) := by
  have hpi := Real.pi_pos
  rcases le_or_gt x a with hx | hx
  · rw [indicator_of_mem (by simpa using hx)]
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a + n - ((n : ℝ) + 1) ^ 2 * x) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have : 0 ≤ ((n : ℝ) + 1) ^ 2 * (a - x) := mul_nonneg (by positivity) (by linarith)
      linarith
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht).add_const
      (Real.pi / 2) |>.div_const Real.pi
    have e : (Real.pi / 2 + Real.pi / 2) / Real.pi = 1 := by field_simp; ring
    rw [e] at this; exact this
  · rw [indicator_of_notMem (by simpa using hx)]
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a + n - ((n : ℝ) + 1) ^ 2 * x) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (a - x) + 1) atTop atBot :=
        tendsto_atBot_add_const_right _ 1
          (h1.atTop_mul_const_of_neg (by linarith))
      have := (h1.atTop_mul_atBot₀ h2)
      have := tendsto_atBot_add_const_right _ (-1) this
      refine this.congr (fun n => ?_)
      ring
    have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht).add_const
      (Real.pi / 2) |>.div_const Real.pi
    have e : (-(Real.pi / 2) + Real.pi / 2) / Real.pi = 0 := by simp
    rw [e] at this; exact this

theorem cumulative_tendsto {m : ℕ → ℝ} (hrec : recovered m = charFun μ) (a : ℝ) :
    Tendsto (cumulative m a) atTop (𝓝 (μ.real (Iic a))) := by
  have hc : ∀ n : ℕ, cumulative m a n = ∫ x, (Real.arctan (((n : ℝ) + 1) ^ 2 * a + n -
      ((n : ℝ) + 1) ^ 2 * x) + Real.pi / 2) / Real.pi ∂μ := by
    intro n
    simp only [cumulative, hrec]
    simp_rw [inner_eq]
    rw [outer_eq, integral_div]
  refine Tendsto.congr (fun n => (hc n).symm) ?_
  have hlim : μ.real (Iic a) = ∫ x, (Iic a).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Iic]; simp
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ (fun x => ?_)) (ae_of_all _ (fun x => lim_pt a x))
  · exact (by fun_prop : Continuous fun x : ℝ => (Real.arctan (((n : ℝ) + 1) ^ 2 * a + n -
      ((n : ℝ) + 1) ^ 2 * x) + Real.pi / 2) / Real.pi).aestronglyMeasurable
  · have hpi := Real.pi_pos
    set z := ((n : ℝ) + 1) ^ 2 * a + n - ((n : ℝ) + 1) ^ 2 * x
    have h1 := Real.neg_pi_div_two_lt_arctan z
    have h2 := Real.arctan_lt_pi_div_two z
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hpi.le), div_le_one hpi]
    linarith

end inversion

end OMA.X206740

open OMA.X206740 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206740.main := by
  intro m hC μ _ hL hm
  obtain ⟨h1, h2, h3⟩ := key_part hC μ hL hm
  refine ⟨h1, h2, h3, fun a => cumulative_tendsto h3 a, fun ν _ hLν hmν => ?_⟩
  have := (key_part hC ν hLν hmν).2.2
  exact Measure.ext_of_charFun (h3.symm.trans this)
