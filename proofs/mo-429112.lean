import OMAStatements.S_mo_429112
import Mathlib

namespace OMA.Aux429112
open OMA.S_mo_429112

lemma sum_sq_pos (a b c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hcs : c ^ 2 + s ^ 2 = 1) :
    0 < (a * c) ^ 2 + (b * s) ^ 2 := by
  by_contra h
  have h' := not_lt.mp h
  have h1 : (a * c) ^ 2 = 0 := by nlinarith [sq_nonneg (a * c), sq_nonneg (b * s)]
  have h2 : (b * s) ^ 2 = 0 := by nlinarith [sq_nonneg (a * c), sq_nonneg (b * s)]
  have hc : c = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hs : s = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  rw [hc, hs] at hcs; norm_num at hcs

/-- Gradient inequality for the integrand, in the reciprocal axes. -/
lemma grad_pt (a b x y c s : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    Real.sqrt ((a * c) ^ 2 + (b * s) ^ 2)
      - a ^ 2 * (1 / x - 1 / a) * (a * c ^ 2 / Real.sqrt ((a * c) ^ 2 + (b * s) ^ 2))
      - b ^ 2 * (1 / y - 1 / b) * (b * s ^ 2 / Real.sqrt ((a * c) ^ 2 + (b * s) ^ 2))
      ≤ Real.sqrt ((x * c) ^ 2 + (y * s) ^ 2) := by
  set n := Real.sqrt ((a * c) ^ 2 + (b * s) ^ 2) with hn
  set m := Real.sqrt ((x * c) ^ 2 + (y * s) ^ 2) with hm
  have hpos := sum_sq_pos a b c s ha hb hcs
  have hn0 : 0 < n := Real.sqrt_pos.mpr hpos
  have hnn : n * n = (a * c) ^ 2 + (b * s) ^ 2 := Real.mul_self_sqrt hpos.le
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = (x * c) ^ 2 + (y * s) ^ 2 := Real.mul_self_sqrt (by positivity)
  have hCS : a * x * c ^ 2 + b * y * s ^ 2 ≤ m * n := by
    have hsq : (m * n) ^ 2 = ((x * c) ^ 2 + (y * s) ^ 2) * ((a * c) ^ 2 + (b * s) ^ 2) := by
      rw [mul_pow, sq m, sq n, hmm, hnn]
    have h1 : (a * x * c ^ 2 + b * y * s ^ 2) ^ 2 ≤ (m * n) ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (a * c * (y * s) - b * s * (x * c))]
    have : 0 ≤ m * n := by positivity
    nlinarith [sq_nonneg (a * x * c ^ 2 + b * y * s ^ 2 - m * n)]
  have ta : 2 * a ^ 2 - a ^ 3 / x ≤ a * x := by
    have : 2 * a ^ 2 - a * x ≤ a ^ 3 / x := by
      rw [le_div_iff₀ hx]; nlinarith [mul_nonneg ha.le (sq_nonneg (a - x))]
    linarith
  have tb : 2 * b ^ 2 - b ^ 3 / y ≤ b * y := by
    have : 2 * b ^ 2 - b * y ≤ b ^ 3 / y := by
      rw [le_div_iff₀ hy]; nlinarith [mul_nonneg hb.le (sq_nonneg (b - y))]
    linarith
  have key : 2 * (n * n) - a ^ 3 * c ^ 2 / x - b ^ 3 * s ^ 2 / y ≤ m * n := by
    have e1 : a ^ 3 * c ^ 2 / x = (a ^ 3 / x) * c ^ 2 := by ring
    have e2 : b ^ 3 * s ^ 2 / y = (b ^ 3 / y) * s ^ 2 := by ring
    rw [e1, e2, hnn]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_le_mul_of_nonneg_right ta hc2, mul_le_mul_of_nonneg_right tb hs2]
  have hdiv : ∀ k : ℝ, k / n * n = k := fun k => div_mul_cancel₀ k hn0.ne'
  have lhs : (n - a ^ 2 * (1 / x - 1 / a) * (a * c ^ 2 / n) - b ^ 2 * (1 / y - 1 / b) * (b * s ^ 2 / n)) * n
      = 2 * (n * n) - a ^ 3 * c ^ 2 / x - b ^ 3 * s ^ 2 / y := by
    calc (n - a ^ 2 * (1 / x - 1 / a) * (a * c ^ 2 / n) - b ^ 2 * (1 / y - 1 / b) * (b * s ^ 2 / n)) * n
        = n * n - a ^ 2 * (1 / x - 1 / a) * (a * c ^ 2 / n * n)
            - b ^ 2 * (1 / y - 1 / b) * (b * s ^ 2 / n * n) := by ring
      _ = n * n - a ^ 2 * (1 / x - 1 / a) * (a * c ^ 2) - b ^ 2 * (1 / y - 1 / b) * (b * s ^ 2) := by
          rw [hdiv, hdiv]
      _ = 2 * (n * n) - a ^ 3 * c ^ 2 / x - b ^ 3 * s ^ 2 / y := by
          rw [hnn]; field_simp; ring
  have := lhs ▸ key
  exact le_of_mul_le_mul_right this hn0

/-- Pointwise Schur-type inequality: replacing the axes by the diagonal entries of a rotated
shape matrix does not increase the summed integrand. -/
lemma schur_pt (a' b' C S c s : ℝ) (ha : 0 < a') (hb : 0 < b') (hCS : C ^ 2 + S ^ 2 = 1) :
    Real.sqrt ((1 / (C ^ 2 / a' + S ^ 2 / b') * c) ^ 2 + (1 / (S ^ 2 / a' + C ^ 2 / b') * s) ^ 2) +
    Real.sqrt ((1 / (S ^ 2 / a' + C ^ 2 / b') * c) ^ 2 + (1 / (C ^ 2 / a' + S ^ 2 / b') * s) ^ 2) ≤
    Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  -- harmonic mean below arithmetic mean
  have hm : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      1 / (p / a' + q / b') ≤ p * a' + q * b' := by
    intro p q hp hq hpq
    have hpos : 0 < p / a' + q / b' := by
      rcases eq_or_lt_of_le hp with h | h
      · rw [← h] at hpq; rw [← h]; simp; rw [zero_add] at hpq; rw [hpq]; positivity
      · have : 0 < p / a' := div_pos h ha
        have : 0 ≤ q / b' := div_nonneg hq hb.le
        linarith
    rw [div_le_iff₀ hpos]
    have e : (p * a' + q * b') * (p / a' + q / b') = p ^ 2 + q ^ 2 + p * q * (a' / b' + b' / a') := by
      field_simp; ring
    rw [e]
    have : 2 ≤ a' / b' + b' / a' := by
      rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (a' - b')]
    have : 1 = (p + q) ^ 2 := by rw [hpq]; norm_num
    nlinarith [mul_nonneg hp hq]
  have h1 := hm (C ^ 2) (S ^ 2) hC2 hS2 hCS
  have h2 := hm (S ^ 2) (C ^ 2) hS2 hC2 (by linarith)
  have hp1 : 0 ≤ 1 / (C ^ 2 / a' + S ^ 2 / b') := by positivity
  have hp2 : 0 ≤ 1 / (S ^ 2 / a' + C ^ 2 / b') := by positivity
  -- Minkowski in the plane
  have mink : ∀ p1 p2 q1 q2 : ℝ, Real.sqrt ((p1 + q1) ^ 2 + (p2 + q2) ^ 2) ≤
      Real.sqrt (p1 ^ 2 + p2 ^ 2) + Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
    intro p1 p2 q1 q2
    rw [Real.sqrt_le_left (by positivity)]
    have hA := Real.sq_sqrt (show 0 ≤ p1 ^ 2 + p2 ^ 2 by positivity)
    have hB := Real.sq_sqrt (show 0 ≤ q1 ^ 2 + q2 ^ 2 by positivity)
    have hAB : p1 * q1 + p2 * q2 ≤ Real.sqrt (p1 ^ 2 + p2 ^ 2) * Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (p1 * q2 - p2 * q1)]
    nlinarith
  have mono : ∀ u1 u2 w1 w2 : ℝ, |u1| ≤ |w1| → |u2| ≤ |w2| →
      Real.sqrt (u1 ^ 2 + u2 ^ 2) ≤ Real.sqrt (w1 ^ 2 + w2 ^ 2) := by
    intro u1 u2 w1 w2 h1 h2
    apply Real.sqrt_le_sqrt
    have := sq_le_sq.mpr h1
    have := sq_le_sq.mpr h2
    linarith
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have A1 : Real.sqrt ((1 / (C ^ 2 / a' + S ^ 2 / b') * c) ^ 2 + (1 / (S ^ 2 / a' + C ^ 2 / b') * s) ^ 2)
      ≤ C ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + S ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
    refine (mono _ _ ((C ^ 2 * a' + S ^ 2 * b') * c) ((S ^ 2 * a' + C ^ 2 * b') * s) ?_ ?_).trans ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg (add_nonneg (mul_nonneg hC2 ha.le) (mul_nonneg hS2 hb.le))]
      exact mul_le_mul_of_nonneg_right h1 hc0
    · rw [abs_mul, abs_mul, abs_of_nonneg hp2, abs_of_nonneg (add_nonneg (mul_nonneg hS2 ha.le) (mul_nonneg hC2 hb.le))]
      exact mul_le_mul_of_nonneg_right h2 hs0
    · have := mink (C ^ 2 * (a' * c)) (C ^ 2 * (b' * s)) (S ^ 2 * (b' * c)) (S ^ 2 * (a' * s))
      have e1 : Real.sqrt ((C ^ 2 * (a' * c)) ^ 2 + (C ^ 2 * (b' * s)) ^ 2) =
          C ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) := by
        rw [show (C ^ 2 * (a' * c)) ^ 2 + (C ^ 2 * (b' * s)) ^ 2 =
          (C ^ 2) ^ 2 * ((a' * c) ^ 2 + (b' * s) ^ 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hC2]
      have e2 : Real.sqrt ((S ^ 2 * (b' * c)) ^ 2 + (S ^ 2 * (a' * s)) ^ 2) =
          S ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
        rw [show (S ^ 2 * (b' * c)) ^ 2 + (S ^ 2 * (a' * s)) ^ 2 =
          (S ^ 2) ^ 2 * ((b' * c) ^ 2 + (a' * s) ^ 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hS2]
      rw [e1, e2] at this
      refine le_of_eq_of_le ?_ this
      congr 1; ring
  have A2 : Real.sqrt ((1 / (S ^ 2 / a' + C ^ 2 / b') * c) ^ 2 + (1 / (C ^ 2 / a' + S ^ 2 / b') * s) ^ 2)
      ≤ S ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + C ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
    refine (mono _ _ ((S ^ 2 * a' + C ^ 2 * b') * c) ((C ^ 2 * a' + S ^ 2 * b') * s) ?_ ?_).trans ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg hp2, abs_of_nonneg (add_nonneg (mul_nonneg hS2 ha.le) (mul_nonneg hC2 hb.le))]
      exact mul_le_mul_of_nonneg_right h2 hc0
    · rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg (add_nonneg (mul_nonneg hC2 ha.le) (mul_nonneg hS2 hb.le))]
      exact mul_le_mul_of_nonneg_right h1 hs0
    · have := mink (S ^ 2 * (a' * c)) (S ^ 2 * (b' * s)) (C ^ 2 * (b' * c)) (C ^ 2 * (a' * s))
      have e1 : Real.sqrt ((S ^ 2 * (a' * c)) ^ 2 + (S ^ 2 * (b' * s)) ^ 2) =
          S ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) := by
        rw [show (S ^ 2 * (a' * c)) ^ 2 + (S ^ 2 * (b' * s)) ^ 2 =
          (S ^ 2) ^ 2 * ((a' * c) ^ 2 + (b' * s) ^ 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hS2]
      have e2 : Real.sqrt ((C ^ 2 * (b' * c)) ^ 2 + (C ^ 2 * (a' * s)) ^ 2) =
          C ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
        rw [show (C ^ 2 * (b' * c)) ^ 2 + (C ^ 2 * (a' * s)) ^ 2 =
          (C ^ 2) ^ 2 * ((b' * c) ^ 2 + (a' * s) ^ 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hC2]
      rw [e1, e2] at this
      refine le_of_eq_of_le ?_ this
      congr 1; ring
  have hsum : C ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + S ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2)
      + (S ^ 2 * Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + C ^ 2 * Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2))
      = Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) + Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2) := by
    linear_combination (Real.sqrt ((a' * c) ^ 2 + (b' * s) ^ 2) +
      Real.sqrt ((b' * c) ^ 2 + (a' * s) ^ 2)) * hCS
  linarith [A1, A2]

lemma moment_ineq (μ y1 y2 : Fin 3 → ℝ) (a b p r C S e1 e2 Aa Ab : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hcs : ∀ i, μ i * ((y1 i) ^ 2 + (y2 i) ^ 2 - 1) = 0)
    (h1 : ∑ i, μ i * y1 i = 0) (h2 : ∑ i, μ i * y2 i = 0) (h12 : ∑ i, μ i * y1 i * y2 i = 0)
    (h11 : ∑ i, μ i * y1 i ^ 2 = a * Aa) (h22 : ∑ i, μ i * y2 i ^ 2 = b * Ab)
    (hz : ∀ i, ((C * (a * y1 i) + S * (b * y2 i)) * p + e1) ^ 2 +
      ((-S * (a * y1 i) + C * (b * y2 i)) * r + e2) ^ 2 ≤ 1) :
    a ^ 2 * Aa * (C ^ 2 * p + S ^ 2 * r) + b ^ 2 * Ab * (S ^ 2 * p + C ^ 2 * r) ≤ a * Aa + b * Ab := by
  simp only [Fin.sum_univ_three] at h1 h2 h12 h11 h22
  have c0 := hcs 0; have c1 := hcs 1; have c2 := hcs 2
  set U1 : Fin 3 → ℝ := fun i => (C * (a * y1 i) + S * (b * y2 i)) * p
  set U2 : Fin 3 → ℝ := fun i => (-S * (a * y1 i) + C * (b * y2 i)) * r
  set q1 : Fin 3 → ℝ := fun i => C * y1 i + S * y2 i
  set q2 : Fin 3 → ℝ := fun i => -S * y1 i + C * y2 i
  set T : ℝ := ∑ i, μ i * (1 - ((U1 i + e1) ^ 2 + (U2 i + e2) ^ 2)) +
    ∑ i, μ i * ((U1 i - q1 i) ^ 2 + (U2 i - q2 i) ^ 2) + (e1 ^ 2 + e2 ^ 2) * ∑ i, μ i with hT
  have hTnn : 0 ≤ T := by
    have t1 : 0 ≤ ∑ i, μ i * (1 - ((U1 i + e1) ^ 2 + (U2 i + e2) ^ 2)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by have := hz i; simp only [U1, U2]; linarith)
    have t2 : 0 ≤ ∑ i, μ i * ((U1 i - q1 i) ^ 2 + (U2 i - q2 i) ^ 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by positivity)
    have t3 : 0 ≤ (e1 ^ 2 + e2 ^ 2) * ∑ i, μ i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hμ i)
    linarith
  have key : 2 * (a * Aa + b * Ab - (a ^ 2 * Aa * (C ^ 2 * p + S ^ 2 * r) +
      b ^ 2 * Ab * (S ^ 2 * p + C ^ 2 * r))) = T := by
    rw [hT]
    simp only [Fin.sum_univ_three, U1, U2, q1, q2]
    linear_combination (2 * (e1 * p * C * a - e2 * r * S * a)) * h1 +
      (2 * (e1 * p * S * b + e2 * r * C * b)) * h2 +
      (2 * (p * C * S * (a + b) - r * S * C * (a + b))) * h12 +
      (2 * (p * C ^ 2 * a + r * S ^ 2 * a) - 2) * h11 +
      (2 * (p * S ^ 2 * b + r * C ^ 2 * b) - 2) * h22 + c0 + c1 + c2 -
      (μ 0 * (y1 0 ^ 2 + y2 0 ^ 2) + μ 1 * (y1 1 ^ 2 + y2 1 ^ 2) + μ 2 * (y1 2 ^ 2 + y2 2 ^ 2)) * hCS
  linarith

lemma speed_eq (a b t : ℝ) : speed a b t = Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2) := rfl

lemma speed_pos (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < speed a b t :=
  Real.sqrt_pos.mpr (sum_sq_pos a b _ _ ha hb (Real.cos_sq_add_sin_sq t))

lemma speed_cont (a b : ℝ) : Continuous (speed a b) := by
  unfold speed; fun_prop

lemma per_ineq (a b a' b' C S : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hCS : C ^ 2 + S ^ 2 = 1) :
    perimeter a b - a ^ 2 * ((C ^ 2 / a' + S ^ 2 / b') - 1 / a) * axisSlope a b
      - b ^ 2 * ((S ^ 2 / a' + C ^ 2 / b') - 1 / b) * axisSlope b a ≤ perimeter a' b' := by
  set M1 := C ^ 2 / a' + S ^ 2 / b' with hM1
  set M2 := S ^ 2 / a' + C ^ 2 / b' with hM2
  have hM1p : 0 < M1 := by
    rcases eq_or_ne C 0 with h | h
    · have : S ^ 2 = 1 := by rw [h] at hCS; linarith
      rw [hM1, h, this]; simp; positivity
    · have : 0 < C ^ 2 / a' := div_pos (by positivity) ha'
      have : 0 ≤ S ^ 2 / b' := div_nonneg (sq_nonneg S) hb'.le
      linarith
  have hM2p : 0 < M2 := by
    rcases eq_or_ne C 0 with h | h
    · have : S ^ 2 = 1 := by rw [h] at hCS; linarith
      rw [hM2, h, this]; simp; positivity
    · have : 0 < C ^ 2 / b' := div_pos (by positivity) hb'
      have : 0 ≤ S ^ 2 / a' := div_nonneg (sq_nonneg S) ha'.le
      linarith
  set K1 := a ^ 2 * (M1 - 1 / a) with hK1
  set K2 := b ^ 2 * (M2 - 1 / b) with hK2
  have hsa := speed_cont a b
  have hsb := speed_cont b a
  have hpa := fun t => (speed_pos a b t ha hb).ne'
  have hpb := fun t => (speed_pos b a t hb ha).ne'
  have c1 : Continuous (fun t => a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) :=
    ((by fun_prop : Continuous fun t => a * Real.cos t ^ 2).div hsa hpa).add
      ((by fun_prop : Continuous fun t => a * Real.sin t ^ 2).div hsb hpb)
  have c2 : Continuous (fun t => b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) :=
    ((by fun_prop : Continuous fun t => b * Real.cos t ^ 2).div hsb hpb).add
      ((by fun_prop : Continuous fun t => b * Real.sin t ^ 2).div hsa hpa)
  have c0 : Continuous (fun t => speed a b t + speed b a t) := hsa.add hsb
  have c0' : Continuous (fun t => speed a' b' t + speed b' a' t) := (speed_cont a' b').add (speed_cont b' a')
  have hpt : ∀ t, (speed a b t + speed b a t) -
      K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) -
      K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) ≤
      speed a' b' t + speed b' a' t := by
    intro t
    have hcs := Real.cos_sq_add_sin_sq t
    have g1 := grad_pt a b (1 / M1) (1 / M2) (Real.cos t) (Real.sin t) ha hb
      (by positivity) (by positivity) hcs
    have g2 := grad_pt b a (1 / M2) (1 / M1) (Real.cos t) (Real.sin t) hb ha
      (by positivity) (by positivity) hcs
    have sc := schur_pt a' b' C S (Real.cos t) (Real.sin t) ha' hb' hCS
    rw [one_div_one_div, one_div_one_div] at g1 g2
    simp only [speed_eq] at *
    rw [← hM1, ← hM2] at sc
    have : (a ^ 2 * (M1 - 1 / a) * (a * Real.cos t ^ 2 / Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2))
      + a ^ 2 * (M1 - 1 / a) * (a * Real.sin t ^ 2 / Real.sqrt ((b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2)))
      = K1 * (a * Real.cos t ^ 2 / Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2) +
          a * Real.sin t ^ 2 / Real.sqrt ((b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2)) := by
      rw [hK1]; ring
    have : (b ^ 2 * (M2 - 1 / b) * (b * Real.sin t ^ 2 / Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2))
      + b ^ 2 * (M2 - 1 / b) * (b * Real.cos t ^ 2 / Real.sqrt ((b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2)))
      = K2 * (b * Real.cos t ^ 2 / Real.sqrt ((b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2) +
          b * Real.sin t ^ 2 / Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2)) := by
      rw [hK2]; ring
    linarith
  have i0 : IntervalIntegrable (fun t => speed a b t + speed b a t) MeasureTheory.volume 0 (Real.pi / 2) :=
    c0.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t => K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t))
      MeasureTheory.volume 0 (Real.pi / 2) := (continuous_const.mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t))
      MeasureTheory.volume 0 (Real.pi / 2) := (continuous_const.mul c2).intervalIntegrable _ _
  have i01 : IntervalIntegrable (fun t => (speed a b t + speed b a t) -
      K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t))
      MeasureTheory.volume 0 (Real.pi / 2) := i0.sub i1
  have hmono : ∫ t in (0 : ℝ)..(Real.pi / 2), ((speed a b t + speed b a t) -
      K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) -
      K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t)) ≤
      ∫ t in (0 : ℝ)..(Real.pi / 2), (speed a' b' t + speed b' a' t) :=
    intervalIntegral.integral_mono_on (by positivity) (i01.sub i2) (c0'.intervalIntegrable _ _)
      (fun t _ => hpt t)
  rw [intervalIntegral.integral_sub i01 i2, intervalIntegral.integral_sub i0 i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  unfold perimeter axisSlope
  linarith

lemma coord_rel (E F : Ellipse) (p : Point) :
    (coord F p).1 = (Real.cos (F.angle - E.angle) * (E.a * (coord E p).1) +
        Real.sin (F.angle - E.angle) * (E.b * (coord E p).2)) * (1 / F.a) + (coord F E.center).1 ∧
    (coord F p).2 = (-Real.sin (F.angle - E.angle) * (E.a * (coord E p).1) +
        Real.cos (F.angle - E.angle) * (E.b * (coord E p).2)) * (1 / F.b) + (coord F E.center).2 := by
  have hc : Real.cos F.angle = Real.cos E.angle * Real.cos (F.angle - E.angle) -
      Real.sin E.angle * Real.sin (F.angle - E.angle) := by
    rw [← Real.cos_add]; congr 1; ring
  have hs : Real.sin F.angle = Real.sin E.angle * Real.cos (F.angle - E.angle) +
      Real.cos E.angle * Real.sin (F.angle - E.angle) := by
    rw [← Real.sin_add]; congr 1; ring
  have ha := E.a_pos.ne'
  have hb := E.b_pos.ne'
  have ha' := F.a_pos.ne'
  have hb' := F.b_pos.ne'
  simp only [coord]
  rw [hc, hs]
  constructor
  · field_simp; ring
  · field_simp; ring

theorem suff (v : Triangle) (E : Ellipse) (hE : Encloses v E) (hC : Certificate v E) : Least v E := by
  refine ⟨hE, fun F hF => ?_⟩
  obtain ⟨μ, hμ, hcs, h1, h2, h12, h11, h22⟩ := hC
  set φ := F.angle - E.angle with hφ
  have hCS : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hz : ∀ i, ((Real.cos φ * (E.a * (coord E (v i)).1) + Real.sin φ * (E.b * (coord E (v i)).2)) *
      (1 / F.a) + (coord F E.center).1) ^ 2 +
      ((-Real.sin φ * (E.a * (coord E (v i)).1) + Real.cos φ * (E.b * (coord E (v i)).2)) *
      (1 / F.b) + (coord F E.center).2) ^ 2 ≤ 1 := by
    intro i
    have h := hF i
    simp only [Encloses, region, radiusSq, Set.mem_setOf_eq] at h
    obtain ⟨r1, r2⟩ := coord_rel E F (v i)
    rw [r1, r2] at h
    exact h
  have hmom := moment_ineq μ (fun i => (coord E (v i)).1) (fun i => (coord E (v i)).2) E.a E.b
    (1 / F.a) (1 / F.b) (Real.cos φ) (Real.sin φ) (coord F E.center).1 (coord F E.center).2
    (axisSlope E.a E.b) (axisSlope E.b E.a) hCS hμ
    (fun i => by have := hcs i; simp only [radiusSq] at this; exact this) h1 h2 h12 h11 h22 hz
  have hper := per_ineq E.a E.b F.a F.b (Real.cos φ) (Real.sin φ) E.a_pos E.b_pos F.a_pos F.b_pos hCS
  have ea : E.a ^ 2 * ((Real.cos φ ^ 2 / F.a + Real.sin φ ^ 2 / F.b) - 1 / E.a) * axisSlope E.a E.b =
      E.a ^ 2 * axisSlope E.a E.b * (Real.cos φ ^ 2 * (1 / F.a) + Real.sin φ ^ 2 * (1 / F.b)) -
        E.a * axisSlope E.a E.b := by
    have := E.a_pos.ne'
    field_simp
  have eb : E.b ^ 2 * ((Real.sin φ ^ 2 / F.a + Real.cos φ ^ 2 / F.b) - 1 / E.b) * axisSlope E.b E.a =
      E.b ^ 2 * axisSlope E.b E.a * (Real.sin φ ^ 2 * (1 / F.a) + Real.cos φ ^ 2 * (1 / F.b)) -
        E.b * axisSlope E.b E.a := by
    have := E.b_pos.ne'
    field_simp
  rw [ea, eb] at hper
  linarith

lemma axisSlope_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < axisSlope a b := by
  unfold axisSlope
  have hpa := fun t => (speed_pos a b t ha hb).ne'
  have hpb := fun t => (speed_pos b a t hb ha).ne'
  have c1 : Continuous (fun t => a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) :=
    ((by fun_prop : Continuous fun t => a * Real.cos t ^ 2).div (speed_cont a b) hpa).add
      ((by fun_prop : Continuous fun t => a * Real.sin t ^ 2).div (speed_cont b a) hpb)
  refine mul_pos two_pos (intervalIntegral.intervalIntegral_pos_of_pos_on (c1.intervalIntegrable _ _)
    (fun t ht => ?_) (by positivity))
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h1 : 0 < a * Real.cos t ^ 2 / speed a b t := div_pos (by positivity) (speed_pos a b t ha hb)
  have h2 : 0 ≤ a * Real.sin t ^ 2 / speed b a t := div_nonneg (by positivity) (speed_pos b a t hb ha).le
  linarith

lemma moment_id (μ y1 y2 : Fin 3 → ℝ) (a b p r C S e1 e2 Aa Ab : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (hcs : ∀ i, μ i * ((y1 i) ^ 2 + (y2 i) ^ 2 - 1) = 0)
    (h1 : ∑ i, μ i * y1 i = 0) (h2 : ∑ i, μ i * y2 i = 0) (h12 : ∑ i, μ i * y1 i * y2 i = 0)
    (h11 : ∑ i, μ i * y1 i ^ 2 = a * Aa) (h22 : ∑ i, μ i * y2 i ^ 2 = b * Ab) :
    2 * (a * Aa + b * Ab - (a ^ 2 * Aa * (C ^ 2 * p + S ^ 2 * r) + b ^ 2 * Ab * (S ^ 2 * p + C ^ 2 * r))) =
      ∑ i, μ i * (1 - (((C * (a * y1 i) + S * (b * y2 i)) * p + e1) ^ 2 +
        ((-S * (a * y1 i) + C * (b * y2 i)) * r + e2) ^ 2)) +
      ∑ i, μ i * (((C * (a * y1 i) + S * (b * y2 i)) * p - (C * y1 i + S * y2 i)) ^ 2 +
        ((-S * (a * y1 i) + C * (b * y2 i)) * r - (-S * y1 i + C * y2 i)) ^ 2) +
      (e1 ^ 2 + e2 ^ 2) * ∑ i, μ i := by
  simp only [Fin.sum_univ_three] at h1 h2 h12 h11 h22 ⊢
  have c0 := hcs 0; have c1 := hcs 1; have c2 := hcs 2
  linear_combination (2 * (e1 * p * C * a - e2 * r * S * a)) * h1 +
      (2 * (e1 * p * S * b + e2 * r * C * b)) * h2 +
      (2 * (p * C * S * (a + b) - r * S * C * (a + b))) * h12 +
      (2 * (p * C ^ 2 * a + r * S ^ 2 * a) - 2) * h11 +
      (2 * (p * S ^ 2 * b + r * C ^ 2 * b) - 2) * h22 + c0 + c1 + c2 -
      (μ 0 * (y1 0 ^ 2 + y2 0 ^ 2) + μ 1 * (y1 1 ^ 2 + y2 1 ^ 2) + μ 2 * (y1 2 ^ 2 + y2 2 ^ 2)) * hCS

lemma sq_split (m u w : ℝ) (hm : 0 ≤ m) (h : m * (u ^ 2 + w ^ 2) = 0) : m * u = 0 ∧ m * w = 0 := by
  have a1 := mul_nonneg hm (sq_nonneg u)
  have a2 := mul_nonneg hm (sq_nonneg w)
  have hs : m * u ^ 2 + m * w ^ 2 = 0 := by rw [← mul_add]; exact h
  have hu : m * u ^ 2 = 0 := by linarith
  have hw : m * w ^ 2 = 0 := by linarith
  constructor
  · have : (m * u) ^ 2 = 0 := by rw [mul_pow, sq m, mul_assoc, hu, mul_zero]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  · have : (m * w) ^ 2 = 0 := by rw [mul_pow, sq m, mul_assoc, hw, mul_zero]
    exact pow_eq_zero_iff two_ne_zero |>.mp this

lemma tight (μ y1 y2 : Fin 3 → ℝ) (a b p r C S e1 e2 Aa Ab : ℝ) (hCS : C ^ 2 + S ^ 2 = 1)
    (hμ : ∀ i, 0 ≤ μ i) (hcs : ∀ i, μ i * ((y1 i) ^ 2 + (y2 i) ^ 2 - 1) = 0)
    (h1 : ∑ i, μ i * y1 i = 0) (h2 : ∑ i, μ i * y2 i = 0) (h12 : ∑ i, μ i * y1 i * y2 i = 0)
    (h11 : ∑ i, μ i * y1 i ^ 2 = a * Aa) (h22 : ∑ i, μ i * y2 i ^ 2 = b * Ab)
    (hP : 0 < a * Aa) (hQ : 0 < b * Ab)
    (hz : ∀ i, ((C * (a * y1 i) + S * (b * y2 i)) * p + e1) ^ 2 +
      ((-S * (a * y1 i) + C * (b * y2 i)) * r + e2) ^ 2 ≤ 1)
    (heq : a * Aa + b * Ab ≤ a ^ 2 * Aa * (C ^ 2 * p + S ^ 2 * r) + b ^ 2 * Ab * (S ^ 2 * p + C ^ 2 * r)) :
    e1 = 0 ∧ e2 = 0 ∧ C * (a * p - 1) = 0 ∧ S * (b * p - 1) = 0 ∧
      S * (a * r - 1) = 0 ∧ C * (b * r - 1) = 0 := by
  have hid := moment_id μ y1 y2 a b p r C S e1 e2 Aa Ab hCS hcs h1 h2 h12 h11 h22
  have t1 : 0 ≤ ∑ i, μ i * (1 - (((C * (a * y1 i) + S * (b * y2 i)) * p + e1) ^ 2 +
        ((-S * (a * y1 i) + C * (b * y2 i)) * r + e2) ^ 2)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by linarith [hz i])
  have t2 : 0 ≤ ∑ i, μ i * (((C * (a * y1 i) + S * (b * y2 i)) * p - (C * y1 i + S * y2 i)) ^ 2 +
        ((-S * (a * y1 i) + C * (b * y2 i)) * r - (-S * y1 i + C * y2 i)) ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by positivity)
  have hsum : ∑ i, μ i = a * Aa + b * Ab := by
    have : ∀ i, μ i = μ i * y1 i ^ 2 + μ i * y2 i ^ 2 := fun i => by linear_combination -(hcs i)
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, h11, h22]
  have t3 : 0 ≤ (e1 ^ 2 + e2 ^ 2) * ∑ i, μ i := by
    rw [hsum]; exact mul_nonneg (by positivity) (by linarith)
  have T2 : ∑ i, μ i * (((C * (a * y1 i) + S * (b * y2 i)) * p - (C * y1 i + S * y2 i)) ^ 2 +
        ((-S * (a * y1 i) + C * (b * y2 i)) * r - (-S * y1 i + C * y2 i)) ^ 2) = 0 := by linarith
  have T3 : (e1 ^ 2 + e2 ^ 2) * ∑ i, μ i = 0 := by linarith
  rw [hsum] at T3
  have he : e1 ^ 2 + e2 ^ 2 = 0 := by
    rcases mul_eq_zero.mp T3 with h | h
    · exact h
    · linarith
  have he1 : e1 = 0 := by nlinarith [sq_nonneg e1, sq_nonneg e2]
  have he2 : e2 = 0 := by nlinarith [sq_nonneg e1, sq_nonneg e2]
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hμ i) (by positivity))).mp T2
  have lin : ∀ i, μ i * (C * (a * p - 1) * y1 i + S * (b * p - 1) * y2 i) = 0 ∧
      μ i * (-(S * (a * r - 1)) * y1 i + C * (b * r - 1) * y2 i) = 0 := by
    intro i
    have hi := each i (Finset.mem_univ i)
    have ex1 : (C * (a * y1 i) + S * (b * y2 i)) * p - (C * y1 i + S * y2 i) =
        C * (a * p - 1) * y1 i + S * (b * p - 1) * y2 i := by ring
    have ex2 : (-S * (a * y1 i) + C * (b * y2 i)) * r - (-S * y1 i + C * y2 i) =
        -(S * (a * r - 1)) * y1 i + C * (b * r - 1) * y2 i := by ring
    rw [ex1, ex2] at hi
    exact sq_split (μ i) _ _ (hμ i) hi
  simp only [Fin.sum_univ_three] at h12 h11 h22
  obtain ⟨l0, m0⟩ := lin 0
  obtain ⟨l1, m1⟩ := lin 1
  obtain ⟨l2, m2⟩ := lin 2
  have kα : C * (a * p - 1) * (a * Aa) = 0 := by
    rw [← h11]
    linear_combination y1 0 * l0 + y1 1 * l1 + y1 2 * l2 - S * (b * p - 1) * h12
  have kβ : S * (b * p - 1) * (b * Ab) = 0 := by
    rw [← h22]
    linear_combination y2 0 * l0 + y2 1 * l1 + y2 2 * l2 - C * (a * p - 1) * h12
  have kγ : S * (a * r - 1) * (a * Aa) = 0 := by
    rw [← h11]
    linear_combination -(y1 0 * m0 + y1 1 * m1 + y1 2 * m2) + C * (b * r - 1) * h12
  have kδ : C * (b * r - 1) * (b * Ab) = 0 := by
    rw [← h22]
    linear_combination y2 0 * m0 + y2 1 * m1 + y2 2 * m2 + S * (a * r - 1) * h12
  refine ⟨he1, he2, ?_, ?_, ?_, ?_⟩
  · rcases mul_eq_zero.mp kα with h | h
    · exact h
    · exact absurd h hP.ne'
  · rcases mul_eq_zero.mp kβ with h | h
    · exact h
    · exact absurd h hQ.ne'
  · rcases mul_eq_zero.mp kγ with h | h
    · exact h
    · exact absurd h hP.ne'
  · rcases mul_eq_zero.mp kδ with h | h
    · exact h
    · exact absurd h hQ.ne'

lemma tight_ellipse (v : Triangle) (E F : Ellipse) (hC : Certificate v E) (hF : Encloses v F)
    (hle : perimeter F.a F.b ≤ perimeter E.a E.b) :
    (coord F E.center).1 = 0 ∧ (coord F E.center).2 = 0 ∧
    Real.cos (F.angle - E.angle) * (E.a * (1 / F.a) - 1) = 0 ∧
    Real.sin (F.angle - E.angle) * (E.b * (1 / F.a) - 1) = 0 ∧
    Real.sin (F.angle - E.angle) * (E.a * (1 / F.b) - 1) = 0 ∧
    Real.cos (F.angle - E.angle) * (E.b * (1 / F.b) - 1) = 0 := by
  obtain ⟨μ, hμ, hcs, h1, h2, h12, h11, h22⟩ := hC
  set φ := F.angle - E.angle with hφ
  have hCS : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hz : ∀ i, ((Real.cos φ * (E.a * (coord E (v i)).1) + Real.sin φ * (E.b * (coord E (v i)).2)) *
      (1 / F.a) + (coord F E.center).1) ^ 2 +
      ((-Real.sin φ * (E.a * (coord E (v i)).1) + Real.cos φ * (E.b * (coord E (v i)).2)) *
      (1 / F.b) + (coord F E.center).2) ^ 2 ≤ 1 := by
    intro i
    have h := hF i
    simp only [region, radiusSq, Set.mem_setOf_eq] at h
    obtain ⟨r1, r2⟩ := coord_rel E F (v i)
    rw [r1, r2] at h
    exact h
  have hper := per_ineq E.a E.b F.a F.b (Real.cos φ) (Real.sin φ) E.a_pos E.b_pos F.a_pos F.b_pos hCS
  have ea : E.a ^ 2 * ((Real.cos φ ^ 2 / F.a + Real.sin φ ^ 2 / F.b) - 1 / E.a) * axisSlope E.a E.b =
      E.a ^ 2 * axisSlope E.a E.b * (Real.cos φ ^ 2 * (1 / F.a) + Real.sin φ ^ 2 * (1 / F.b)) -
        E.a * axisSlope E.a E.b := by
    have := E.a_pos.ne'
    field_simp
  have eb : E.b ^ 2 * ((Real.sin φ ^ 2 / F.a + Real.cos φ ^ 2 / F.b) - 1 / E.b) * axisSlope E.b E.a =
      E.b ^ 2 * axisSlope E.b E.a * (Real.sin φ ^ 2 * (1 / F.a) + Real.cos φ ^ 2 * (1 / F.b)) -
        E.b * axisSlope E.b E.a := by
    have := E.b_pos.ne'
    field_simp
  rw [ea, eb] at hper
  exact tight μ (fun i => (coord E (v i)).1) (fun i => (coord E (v i)).2) E.a E.b
    (1 / F.a) (1 / F.b) (Real.cos φ) (Real.sin φ) (coord F E.center).1 (coord F E.center).2
    (axisSlope E.a E.b) (axisSlope E.b E.a) hCS hμ
    (fun i => by have := hcs i; simp only [radiusSq] at this; exact this) h1 h2 h12 h11 h22
    (mul_pos E.a_pos (axisSlope_pos _ _ E.a_pos E.b_pos))
    (mul_pos E.b_pos (axisSlope_pos _ _ E.b_pos E.a_pos)) hz (by linarith)

lemma coordF_eq (E F : Ellipse) (he1 : (coord F E.center).1 = 0) (he2 : (coord F E.center).2 = 0)
    (r1 : Real.cos (F.angle - E.angle) * (E.a * (1 / F.a) - 1) = 0)
    (r2 : Real.sin (F.angle - E.angle) * (E.b * (1 / F.a) - 1) = 0)
    (r3 : Real.sin (F.angle - E.angle) * (E.a * (1 / F.b) - 1) = 0)
    (r4 : Real.cos (F.angle - E.angle) * (E.b * (1 / F.b) - 1) = 0) (p : Point) :
    coord F p = (Real.cos (F.angle - E.angle) * (coord E p).1 + Real.sin (F.angle - E.angle) * (coord E p).2,
      -Real.sin (F.angle - E.angle) * (coord E p).1 + Real.cos (F.angle - E.angle) * (coord E p).2) := by
  obtain ⟨c1, c2⟩ := coord_rel E F p
  refine Prod.ext ?_ ?_
  · rw [c1, he1]
    linear_combination (coord E p).1 * r1 + (coord E p).2 * r2
  · rw [c2, he2]
    linear_combination -(coord E p).1 * r3 + (coord E p).2 * r4

lemma rot_sq (C S y1 y2 : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    (C * y1 + S * y2) ^ 2 + (-S * y1 + C * y2) ^ 2 = y1 ^ 2 + y2 ^ 2 := by
  linear_combination (y1 ^ 2 + y2 ^ 2) * hCS

lemma region_eq_of (E F : Ellipse)
    (h : ∀ p, coord F p = (Real.cos (F.angle - E.angle) * (coord E p).1 +
      Real.sin (F.angle - E.angle) * (coord E p).2,
      -Real.sin (F.angle - E.angle) * (coord E p).1 + Real.cos (F.angle - E.angle) * (coord E p).2)) :
    region F = region E := by
  ext p
  simp only [region, Set.mem_setOf_eq, radiusSq]
  rw [h p]
  dsimp only
  rw [rot_sq _ _ _ _ (Real.cos_sq_add_sin_sq _)]

lemma pair_contra (m1 m2 a1 a2 b1 b2 : ℝ) (h1 : m1 * a1 + m2 * b1 = 0) (h2 : m1 * a2 + m2 * b2 = 0)
    (h12 : m1 * a1 * a2 + m2 * b1 * b2 = 0) (hP : 0 < m1 * a1 ^ 2 + m2 * b1 ^ 2)
    (hQ : 0 < m1 * a2 ^ 2 + m2 * b2 ^ 2) : False := by
  have hD : m1 * (a1 * b2 - a2 * b1) = 0 := by linear_combination b2 * h1 - b1 * h2
  have key : (m1 * a1 ^ 2 + m2 * b1 ^ 2) * (m1 * a2 ^ 2 + m2 * b2 ^ 2) =
      (m1 * a1 * a2 + m2 * b1 * b2) ^ 2 + m2 * (a1 * b2 - a2 * b1) * (m1 * (a1 * b2 - a2 * b1)) := by
    ring
  rw [h12, hD] at key
  have := mul_pos hP hQ
  nlinarith

lemma boundary (v : Triangle) (E : Ellipse) (hC : Certificate v E) :
    ∀ i, radiusSq (coord E (v i)) = 1 := by
  obtain ⟨μ, hμ, hcs, h1, h2, h12, h11, h22⟩ := hC
  have hP := mul_pos E.a_pos (axisSlope_pos _ _ E.a_pos E.b_pos)
  have hQ := mul_pos E.b_pos (axisSlope_pos _ _ E.b_pos E.a_pos)
  dsimp only at h1 h2 h12 h11 h22 hcs
  simp only [Fin.sum_univ_three] at h1 h2 h12 h11 h22
  have n0 : μ 0 ≠ 0 := by
    intro h0
    rw [h0] at h1 h2 h12 h11 h22
    exact pair_contra (μ 1) (μ 2) (coord E (v 1)).1 (coord E (v 1)).2 (coord E (v 2)).1 (coord E (v 2)).2
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have n1 : μ 1 ≠ 0 := by
    intro h0
    rw [h0] at h1 h2 h12 h11 h22
    exact pair_contra (μ 0) (μ 2) (coord E (v 0)).1 (coord E (v 0)).2 (coord E (v 2)).1 (coord E (v 2)).2
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have n2 : μ 2 ≠ 0 := by
    intro h0
    rw [h0] at h1 h2 h12 h11 h22
    exact pair_contra (μ 0) (μ 1) (coord E (v 0)).1 (coord E (v 0)).2 (coord E (v 1)).1 (coord E (v 1)).2
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have fin : ∀ i, μ i ≠ 0 := by
    intro i; fin_cases i
    · exact n0
    · exact n1
    · exact n2
  intro i
  have := hcs i
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (fin i)
  · linarith

lemma rel_mul (C x y : ℝ) (hy : 0 < y) (r : C * (x * (1 / y) - 1) = 0) : C * (x - y) = 0 := by
  have hy0 := hy.ne'
  have e : C * (x - y) = C * (x * (1 / y) - 1) * y := by field_simp
  rw [e, r, zero_mul]

lemma cert_transfer (v : Triangle) (E F : Ellipse) (hC : Certificate v E)
    (h : ∀ p, coord F p = (Real.cos (F.angle - E.angle) * (coord E p).1 +
      Real.sin (F.angle - E.angle) * (coord E p).2,
      -Real.sin (F.angle - E.angle) * (coord E p).1 + Real.cos (F.angle - E.angle) * (coord E p).2))
    (r1 : Real.cos (F.angle - E.angle) * (E.a * (1 / F.a) - 1) = 0)
    (r2 : Real.sin (F.angle - E.angle) * (E.b * (1 / F.a) - 1) = 0)
    (r3 : Real.sin (F.angle - E.angle) * (E.a * (1 / F.b) - 1) = 0)
    (r4 : Real.cos (F.angle - E.angle) * (E.b * (1 / F.b) - 1) = 0) : Certificate v F := by
  set C := Real.cos (F.angle - E.angle) with hCdef
  set S := Real.sin (F.angle - E.angle) with hSdef
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have q1 := rel_mul C E.a F.a F.a_pos r1
  have q2 := rel_mul S E.b F.a F.a_pos r2
  have q3 := rel_mul S E.a F.b F.b_pos r3
  have q4 := rel_mul C E.b F.b F.b_pos r4
  have k12 : C * S * (E.b * axisSlope E.b E.a - E.a * axisSlope E.a E.b) = 0 := by
    by_cases hC0 : C = 0
    · rw [hC0]; ring
    by_cases hS0 : S = 0
    · rw [hS0]; ring
    have ea : E.a = F.a := by have := (mul_eq_zero.mp q1).resolve_left hC0; linarith
    have eb : E.b = F.a := by have := (mul_eq_zero.mp q2).resolve_left hS0; linarith
    have hab : E.b = E.a := by rw [ea, eb]
    rw [hab]; ring
  have k11 : C ^ 2 * (E.a * axisSlope E.a E.b) + S ^ 2 * (E.b * axisSlope E.b E.a) =
      F.a * axisSlope F.a F.b := by
    by_cases hS0 : S = 0
    · have hC2 : C ^ 2 = 1 := by rw [hS0] at hCS; linarith
      have hC0 : C ≠ 0 := by intro h; rw [h] at hC2; norm_num at hC2
      have ea : F.a = E.a := by have := (mul_eq_zero.mp q1).resolve_left hC0; linarith
      have eb : F.b = E.b := by have := (mul_eq_zero.mp q4).resolve_left hC0; linarith
      rw [ea, eb, hS0, hC2]; ring
    by_cases hC0 : C = 0
    · have hS2 : S ^ 2 = 1 := by rw [hC0] at hCS; linarith
      have ea : F.a = E.b := by have := (mul_eq_zero.mp q2).resolve_left hS0; linarith
      have eb : F.b = E.a := by have := (mul_eq_zero.mp q3).resolve_left hS0; linarith
      rw [ea, eb, hC0, hS2]; ring
    · have ea : F.a = E.a := by have := (mul_eq_zero.mp q1).resolve_left hC0; linarith
      have eb : E.b = F.a := by have := (mul_eq_zero.mp q2).resolve_left hS0; linarith
      have fb : F.b = E.a := by have := (mul_eq_zero.mp q3).resolve_left hS0; linarith
      have hab : E.b = E.a := by rw [eb, ea]
      rw [ea, fb, hab]
      linear_combination (E.a * axisSlope E.a E.a) * hCS
  have k22 : S ^ 2 * (E.a * axisSlope E.a E.b) + C ^ 2 * (E.b * axisSlope E.b E.a) =
      F.b * axisSlope F.b F.a := by
    by_cases hS0 : S = 0
    · have hC2 : C ^ 2 = 1 := by rw [hS0] at hCS; linarith
      have hC0 : C ≠ 0 := by intro h; rw [h] at hC2; norm_num at hC2
      have ea : F.a = E.a := by have := (mul_eq_zero.mp q1).resolve_left hC0; linarith
      have eb : F.b = E.b := by have := (mul_eq_zero.mp q4).resolve_left hC0; linarith
      rw [ea, eb, hS0, hC2]; ring
    by_cases hC0 : C = 0
    · have hS2 : S ^ 2 = 1 := by rw [hC0] at hCS; linarith
      have ea : F.a = E.b := by have := (mul_eq_zero.mp q2).resolve_left hS0; linarith
      have eb : F.b = E.a := by have := (mul_eq_zero.mp q3).resolve_left hS0; linarith
      rw [ea, eb, hC0, hS2]; ring
    · have ea : F.a = E.a := by have := (mul_eq_zero.mp q1).resolve_left hC0; linarith
      have eb : E.b = F.a := by have := (mul_eq_zero.mp q2).resolve_left hS0; linarith
      have fb : F.b = E.a := by have := (mul_eq_zero.mp q3).resolve_left hS0; linarith
      have hab : E.b = E.a := by rw [eb, ea]
      rw [ea, fb, hab]
      linear_combination (E.a * axisSlope E.a E.a) * hCS
  obtain ⟨μ, hμ, hcs, h1, h2, h12, h11, h22⟩ := hC
  dsimp only at h1 h2 h12 h11 h22 hcs
  refine ⟨μ, hμ, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> simp only [h]
  · have := hcs i
    simp only [radiusSq] at this ⊢
    rw [rot_sq _ _ _ _ hCS]
    exact this
  · simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination C * h1 + S * h2
  · simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination -S * h1 + C * h2
  · simp only [Fin.sum_univ_three] at h11 h12 h22 ⊢
    linear_combination (-C * S) * h11 + (C ^ 2 - S ^ 2) * h12 + (C * S) * h22 + k12
  · simp only [Fin.sum_univ_three] at h11 h12 h22 ⊢
    linear_combination C ^ 2 * h11 + 2 * C * S * h12 + S ^ 2 * h22 + k11
  · simp only [Fin.sum_univ_three] at h11 h12 h22 ⊢
    linear_combination S ^ 2 * h11 - 2 * C * S * h12 + C ^ 2 * h22 + k22

/-- Everything in the statement except the existence of one certified enclosing ellipse. -/
theorem reduction (v : Triangle) (hD : ∃ E, Encloses v E ∧ Certificate v E) :
    (∃ E : Ellipse, Least v E ∧ ∀ F : Ellipse, Least v F → region F = region E) ∧
    (∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E) ∧
    (∀ E : Ellipse, Least v E → ∀ i, radiusSq (coord E (v i)) = 1) := by
  obtain ⟨E0, hE0, hC0⟩ := hD
  have hL0 := suff v E0 hE0 hC0
  have iff : ∀ E, Least v E ↔ Encloses v E ∧ Certificate v E := by
    intro E
    constructor
    · intro hL
      refine ⟨hL.1, ?_⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tight_ellipse v E0 E hC0 hL.1 (hL.2 E0 hE0)
      exact cert_transfer v E0 E hC0 (coordF_eq E0 E r1 r2 r3 r4 r5 r6) r3 r4 r5 r6
    · rintro ⟨h1, h2⟩
      exact suff v E h1 h2
  refine ⟨⟨E0, hL0, fun F hF => ?_⟩, iff, fun E hL => boundary v E ((iff E).mp hL).2⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tight_ellipse v E0 F hC0 hF.1 (hF.2 E0 hE0)
  exact region_eq_of E0 F (coordF_eq E0 F r1 r2 r3 r4 r5 r6)

lemma sqrt_upper (u n : ℝ) (hn : 0 < n) (hu : 0 ≤ u) : Real.sqrt u ≤ n + (u - n ^ 2) / (2 * n) := by
  set r := Real.sqrt u with hr
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu
  have key : n + (u - n ^ 2) / (2 * n) - r = (r - n) ^ 2 / (2 * n) := by
    rw [← hr2]; field_simp; ring
  have : 0 ≤ (r - n) ^ 2 / (2 * n) := by positivity
  linarith

lemma per_upper (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b) :
    perimeter a' b' ≤ perimeter a b + (a' ^ 2 - a ^ 2) / (2 * a) * axisSlope a b
      + (b' ^ 2 - b ^ 2) / (2 * b) * axisSlope b a := by
  set K1 := (a' ^ 2 - a ^ 2) / (2 * a) with hK1
  set K2 := (b' ^ 2 - b ^ 2) / (2 * b) with hK2
  have hsa := speed_cont a b
  have hsb := speed_cont b a
  have hpa := fun t => (speed_pos a b t ha hb).ne'
  have hpb := fun t => (speed_pos b a t hb ha).ne'
  have c1 : Continuous (fun t => a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) :=
    ((by fun_prop : Continuous fun t => a * Real.cos t ^ 2).div hsa hpa).add
      ((by fun_prop : Continuous fun t => a * Real.sin t ^ 2).div hsb hpb)
  have c2 : Continuous (fun t => b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) :=
    ((by fun_prop : Continuous fun t => b * Real.cos t ^ 2).div hsb hpb).add
      ((by fun_prop : Continuous fun t => b * Real.sin t ^ 2).div hsa hpa)
  have c0 : Continuous (fun t => speed a b t + speed b a t) := hsa.add hsb
  have c0' : Continuous (fun t => speed a' b' t + speed b' a' t) := (speed_cont a' b').add (speed_cont b' a')
  have hpt : ∀ t, speed a' b' t + speed b' a' t ≤ (speed a b t + speed b a t) +
      K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) +
      K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) := by
    intro t
    have sa := speed_pos a b t ha hb
    have sb := speed_pos b a t hb ha
    have e1 := sqrt_upper ((a' * Real.cos t) ^ 2 + (b' * Real.sin t) ^ 2) (speed a b t) sa (by positivity)
    have e2 := sqrt_upper ((b' * Real.cos t) ^ 2 + (a' * Real.sin t) ^ 2) (speed b a t) sb (by positivity)
    have n1 : speed a b t ^ 2 = (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2 := Real.sq_sqrt (by positivity)
    have n2 : speed b a t ^ 2 = (b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2 := Real.sq_sqrt (by positivity)
    have k1 : K1 * (a * Real.cos t ^ 2 / speed a b t) + K2 * (b * Real.sin t ^ 2 / speed a b t) =
        (((a' * Real.cos t) ^ 2 + (b' * Real.sin t) ^ 2) - speed a b t ^ 2) / (2 * speed a b t) := by
      rw [n1, hK1, hK2]; field_simp; ring
    have k2 : K1 * (a * Real.sin t ^ 2 / speed b a t) + K2 * (b * Real.cos t ^ 2 / speed b a t) =
        (((b' * Real.cos t) ^ 2 + (a' * Real.sin t) ^ 2) - speed b a t ^ 2) / (2 * speed b a t) := by
      rw [n2, hK1, hK2]; field_simp; ring
    have q1 : speed a' b' t = Real.sqrt ((a' * Real.cos t) ^ 2 + (b' * Real.sin t) ^ 2) := rfl
    have q2 : speed b' a' t = Real.sqrt ((b' * Real.cos t) ^ 2 + (a' * Real.sin t) ^ 2) := rfl
    rw [q1, q2]
    have : K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) +
      K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) =
      (K1 * (a * Real.cos t ^ 2 / speed a b t) + K2 * (b * Real.sin t ^ 2 / speed a b t)) +
      (K1 * (a * Real.sin t ^ 2 / speed b a t) + K2 * (b * Real.cos t ^ 2 / speed b a t)) := by ring
    linarith
  have i0 : IntervalIntegrable (fun t => speed a b t + speed b a t) MeasureTheory.volume 0 (Real.pi / 2) :=
    c0.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t => K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t))
      MeasureTheory.volume 0 (Real.pi / 2) := (continuous_const.mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t))
      MeasureTheory.volume 0 (Real.pi / 2) := (continuous_const.mul c2).intervalIntegrable _ _
  have hmono : ∫ t in (0 : ℝ)..(Real.pi / 2), (speed a' b' t + speed b' a' t) ≤
      ∫ t in (0 : ℝ)..(Real.pi / 2), ((speed a b t + speed b a t) +
      K1 * (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) +
      K2 * (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t)) :=
    intervalIntegral.integral_mono_on (by positivity) (c0'.intervalIntegrable _ _) ((i0.add i1).add i2)
      (fun t _ => hpt t)
  rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  unfold perimeter axisSlope
  linarith

/-- The perturbed ellipse: center moved along the frame by (a e1, b e2), angle turned by s ω,
axes scaled by exp (s α), exp (s β). -/
noncomputable def pert (E : Ellipse) (e1 e2 α β ω s : ℝ) : Ellipse where
  center := (E.center.1 + s * (Real.cos E.angle * (E.a * e1) - Real.sin E.angle * (E.b * e2)),
             E.center.2 + s * (Real.sin E.angle * (E.a * e1) + Real.cos E.angle * (E.b * e2)))
  angle := E.angle + s * ω
  a := E.a * Real.exp (s * α)
  b := E.b * Real.exp (s * β)
  a_pos := mul_pos E.a_pos (Real.exp_pos _)
  b_pos := mul_pos E.b_pos (Real.exp_pos _)

noncomputable def gfun (E : Ellipse) (p : Point) (e1 e2 α β ω : ℝ) : ℝ :=
  2 * ω * (E.b / E.a - E.a / E.b) * (coord E p).1 * (coord E p).2
  - 2 * ((coord E p).1 * e1 + (coord E p).2 * e2)
  - 2 * α * (coord E p).1 ^ 2 - 2 * β * (coord E p).2 ^ 2

lemma pert_zero (E : Ellipse) (e1 e2 α β ω : ℝ) (p : Point) :
    coord (pert E e1 e2 α β ω 0) p = coord E p := by
  simp [coord, pert]

lemma deriv_aux (θ a b c1 c2 p1 p2 e1 e2 α β ω D1 D2 : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hD1 : D1 = Real.cos θ * (a * e1) - Real.sin θ * (b * e2))
    (hD2 : D2 = Real.sin θ * (a * e1) + Real.cos θ * (b * e2)) :
    HasDerivAt (fun s : ℝ =>
      ((Real.cos (θ + s * ω) * (p1 - (c1 + s * D1)) + Real.sin (θ + s * ω) * (p2 - (c2 + s * D2))) /
        (a * Real.exp (s * α))) ^ 2 +
      ((-Real.sin (θ + s * ω) * (p1 - (c1 + s * D1)) + Real.cos (θ + s * ω) * (p2 - (c2 + s * D2))) /
        (b * Real.exp (s * β))) ^ 2)
    (2 * ω * (b / a - a / b) * ((Real.cos θ * (p1 - c1) + Real.sin θ * (p2 - c2)) / a) *
        ((-Real.sin θ * (p1 - c1) + Real.cos θ * (p2 - c2)) / b)
      - 2 * (((Real.cos θ * (p1 - c1) + Real.sin θ * (p2 - c2)) / a) * e1 +
        ((-Real.sin θ * (p1 - c1) + Real.cos θ * (p2 - c2)) / b) * e2)
      - 2 * α * ((Real.cos θ * (p1 - c1) + Real.sin θ * (p2 - c2)) / a) ^ 2
      - 2 * β * ((-Real.sin θ * (p1 - c1) + Real.cos θ * (p2 - c2)) / b) ^ 2) 0 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hA : HasDerivAt (fun s : ℝ => θ + s * ω) ω 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const ω).const_add θ
  have hx : HasDerivAt (fun s : ℝ => p1 - (c1 + s * D1)) (-D1) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const D1).const_add c1).const_sub p1
  have hz : HasDerivAt (fun s : ℝ => p2 - (c2 + s * D2)) (-D2) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const D2).const_add c2).const_sub p2
  have hX : HasDerivAt (fun s : ℝ => Real.cos (θ + s * ω) * (p1 - (c1 + s * D1)) +
      Real.sin (θ + s * ω) * (p2 - (c2 + s * D2)))
      (ω * (-Real.sin θ * (p1 - c1) + Real.cos θ * (p2 - c2)) - a * e1) 0 := by
    refine (((hA.cos).fun_mul hx).fun_add ((hA.sin).fun_mul hz)).congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [hD1, hD2]
    linear_combination (-(a * e1)) * hcs
  have hY : HasDerivAt (fun s : ℝ => -Real.sin (θ + s * ω) * (p1 - (c1 + s * D1)) +
      Real.cos (θ + s * ω) * (p2 - (c2 + s * D2)))
      (-(ω * (Real.cos θ * (p1 - c1) + Real.sin θ * (p2 - c2))) - b * e2) 0 := by
    refine ((((hA.sin).fun_neg).fun_mul hx).fun_add ((hA.cos).fun_mul hz)).congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [hD1, hD2]
    linear_combination (-(b * e2)) * hcs
  have hDa : HasDerivAt (fun s : ℝ => a * Real.exp (s * α)) (a * α) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const α).exp).const_mul a
    simpa using this
  have hDb : HasDerivAt (fun s : ℝ => b * Real.exp (s * β)) (b * β) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const β).exp).const_mul b
    simpa using this
  have h1 := (hX.fun_div hDa (by simp; exact ha.ne')).fun_pow 2
  have h2 := (hY.fun_div hDb (by simp; exact hb.ne')).fun_pow 2
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [zero_mul, add_zero, Real.exp_zero, mul_one, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

lemma pert_deriv (E : Ellipse) (p : Point) (e1 e2 α β ω : ℝ) :
    HasDerivAt (fun s => radiusSq (coord (pert E e1 e2 α β ω s) p)) (gfun E p e1 e2 α β ω) 0 := by
  have h := deriv_aux E.angle E.a E.b E.center.1 E.center.2 p.1 p.2 e1 e2 α β ω
    (Real.cos E.angle * (E.a * e1) - Real.sin E.angle * (E.b * e2))
    (Real.sin E.angle * (E.a * e1) + Real.cos E.angle * (E.b * e2)) E.a_pos E.b_pos rfl rfl
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [radiusSq, coord, pert]
  · simp only [gfun, coord]

open Filter Topology in
lemma ev_lt_of_deriv {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hneg : f' < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s < f 0 := by
  have h1 := hf.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (f (0 + t) - f 0) < 0 := h1.eventually (eventually_lt_nhds hneg)
  filter_upwards [h2, self_mem_nhdsWithin] with t ht1 ht2
  simp only [zero_add, smul_eq_mul] at ht1
  have ht2' : (0:ℝ) < t := ht2
  by_contra hc
  push Not at hc
  have : 0 ≤ t⁻¹ * (f t - f 0) := mul_nonneg (inv_nonneg.mpr ht2'.le) (by linarith)
  linarith

lemma obj_deriv (a b A B α β : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s : ℝ => ((a * Real.exp (s * α)) ^ 2 - a ^ 2) / (2 * a) * A +
      ((b * Real.exp (s * β)) ^ 2 - b ^ 2) / (2 * b) * B) (α * (a * A) + β * (b * B)) 0 := by
  have hDa : HasDerivAt (fun s : ℝ => a * Real.exp (s * α)) (a * α) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const α).exp).const_mul a
    simpa using this
  have hDb : HasDerivAt (fun s : ℝ => b * Real.exp (s * β)) (b * β) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).mul_const β).exp).const_mul b
    simpa using this
  have h1 := (((hDa.fun_pow 2).sub_const (a ^ 2)).div_const (2 * a)).mul_const A
  have h2 := (((hDb.fun_pow 2).sub_const (b ^ 2)).div_const (2 * b)).mul_const B
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [zero_mul, Real.exp_zero, mul_one, Nat.cast_ofNat]
  field_simp
  ring

open Filter Topology in
theorem no_descent (v : Triangle) (E : Ellipse) (hL : Least v E) (e1 e2 α β ω : ℝ)
    (hobj : α * (E.a * axisSlope E.a E.b) + β * (E.b * axisSlope E.b E.a) < 0)
    (hcon : ∀ i, radiusSq (coord E (v i)) = 1 → gfun E (v i) e1 e2 α β ω < 0) : False := by
  have hcons : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), radiusSq (coord (pert E e1 e2 α β ω s) (v i)) ≤ 1 := by
    intro i
    have hd := pert_deriv E (v i) e1 e2 α β ω
    have h0 : radiusSq (coord (pert E e1 e2 α β ω 0) (v i)) = radiusSq (coord E (v i)) := by
      rw [pert_zero]
    have hin : radiusSq (coord E (v i)) ≤ 1 := hL.1 i
    rcases hin.lt_or_eq with hlt | heq
    · have hc := hd.continuousAt
      have h0' : radiusSq (coord (pert E e1 e2 α β ω 0) (v i)) < 1 := by rw [h0]; exact hlt
      have : ∀ᶠ s in 𝓝 (0:ℝ), radiusSq (coord (pert E e1 e2 α β ω s) (v i)) < 1 :=
        hc.tendsto.eventually (eventually_lt_nhds h0')
      exact (this.filter_mono nhdsWithin_le_nhds).mono (fun s hs => hs.le)
    · have := ev_lt_of_deriv hd (hcon i heq)
      filter_upwards [this] with s hs
      rw [h0, heq] at hs
      exact hs.le
  have hH := obj_deriv E.a E.b (axisSlope E.a E.b) (axisSlope E.b E.a) α β E.a_pos E.b_pos
  have hobjev := ev_lt_of_deriv hH hobj
  have hall := (Filter.eventually_all.mpr hcons).and hobjev
  obtain ⟨s, hs1, hs2⟩ := hall.exists
  have henc : Encloses v (pert E e1 e2 α β ω s) := fun i => hs1 i
  have hle := hL.2 _ henc
  have hup := per_upper E.a E.b (E.a * Real.exp (s * α)) (E.b * Real.exp (s * β)) E.a_pos E.b_pos
  have e0 : ((E.a * Real.exp (0 * α)) ^ 2 - E.a ^ 2) / (2 * E.a) * axisSlope E.a E.b +
      ((E.b * Real.exp (0 * β)) ^ 2 - E.b ^ 2) / (2 * E.b) * axisSlope E.b E.a = 0 := by simp
  rw [e0] at hs2
  have ea : (pert E e1 e2 α β ω s).a = E.a * Real.exp (s * α) := rfl
  have eb : (pert E e1 e2 α β ω s).b = E.b * Real.exp (s * β) := rfl
  rw [ea, eb] at hle
  linarith

theorem gordan {ι : Type} [Fintype ι] {n : ℕ} (w : ι → Fin n → ℝ) :
    (∃ d : Fin n → ℝ, ∀ j, ∑ k, w j k * d k < 0) ∨
    (∃ l : ι → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ ∀ k, ∑ j, l j * w j k = 0) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun l => ∑ j, l j • w j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul] }
  let K : Set (Fin n → ℝ) := L '' stdSimplex ℝ ι
  by_cases h0 : (0 : Fin n → ℝ) ∈ K
  · right
    obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := h0
    refine ⟨l, hl0, hl1, fun k => ?_⟩
    have := congrFun hl k
    simpa [L, Finset.sum_apply] using this
  · left
    have hKc : IsCompact K := (isCompact_stdSimplex ℝ ι).image L.continuous_of_finiteDimensional
    have hKv : Convex ℝ K := (convex_stdSimplex ℝ ι).linear_image L
    obtain ⟨f, u, hfK, hu⟩ := geometric_hahn_banach_closed_point hKv hKc.isClosed h0
    refine ⟨fun k => f (fun j => if k = j then 1 else 0), fun j => ?_⟩
    have hwj : w j ∈ K := by
      refine ⟨fun i => if i = j then 1 else 0, ⟨fun x => by positivity, by simp⟩, ?_⟩
      simp [L]
    have h1 := hfK _ hwj
    rw [map_zero] at hu
    have e := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (w j)
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at e
    rw [e] at h1
    linarith

theorem fj (v : Triangle) (E : Ellipse) (hL : Least v E) :
    ∃ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * (radiusSq (coord E (v i)) - 1) = 0) ∧
      (∑ i, μ i * (coord E (v i)).1) = 0 ∧
      (∑ i, μ i * (coord E (v i)).2) = 0 ∧
      (E.b / E.a - E.a / E.b) * (∑ i, μ i * (coord E (v i)).1 * (coord E (v i)).2) = 0 ∧
      (∑ i, μ i * (coord E (v i)).1 ^ 2) = E.a * axisSlope E.a E.b ∧
      (∑ i, μ i * (coord E (v i)).2 ^ 2) = E.b * axisSlope E.b E.a := by
  classical
  set P := E.a * axisSlope E.a E.b with hP
  set Q := E.b * axisSlope E.b E.a with hQ
  set κ := E.b / E.a - E.a / E.b with hκ
  have hPpos : 0 < P := mul_pos E.a_pos (axisSlope_pos _ _ E.a_pos E.b_pos)
  have hQpos : 0 < Q := mul_pos E.b_pos (axisSlope_pos _ _ E.b_pos E.a_pos)
  let y : Fin 3 → Point := fun i => coord E (v i)
  let χ : Fin 3 → ℝ := fun i => if radiusSq (y i) = 1 then 1 else 0
  have hχ01 : ∀ i, (χ i = 1 ∧ radiusSq (y i) = 1) ∨ χ i = 0 := by
    intro i
    by_cases h : radiusSq (y i) = 1
    · left; exact ⟨by simp [χ, h], h⟩
    · right; simp [χ, h]
  have hχr : ∀ i, χ i * (radiusSq (y i) - 1) = 0 := by
    intro i
    rcases hχ01 i with ⟨h1, h2⟩ | h
    · rw [h2]; ring
    · rw [h]; ring
  have hχ0 : ∀ i, 0 ≤ χ i := by
    intro i; rcases hχ01 i with ⟨h1, _⟩ | h1 <;> rw [h1] <;> norm_num
  have hχ1 : ∀ i, χ i ≤ 1 := by
    intro i; rcases hχ01 i with ⟨h1, _⟩ | h1 <;> rw [h1] <;> norm_num
  let w0 : Fin 5 → ℝ := ![0, 0, P, Q, 0]
  let u : Fin 3 → Fin 5 → ℝ := fun i =>
    ![-2 * (y i).1, -2 * (y i).2, -2 * (y i).1 ^ 2, -2 * (y i).2 ^ 2, 2 * κ * (y i).1 * (y i).2]
  let w : Option (Fin 3) → Fin 5 → ℝ := fun j => match j with
    | none => w0
    | some i => fun k => χ i * u i k + (1 - χ i) * w0 k
  rcases gordan w with ⟨d, hd⟩ | ⟨l, hl0, hl1, hlk⟩
  · exfalso
    apply no_descent v E hL (d 0) (d 1) (d 2) (d 3) (d 4)
    · have := hd none
      simp only [w, w0, Fin.sum_univ_five] at this
      simp at this
      linarith
    · intro i hi
      have := hd (some i)
      have hχ : χ i = 1 := by simp [χ, y, hi]
      simp only [w, hχ, u, w0, Fin.sum_univ_five] at this
      simp at this
      have e : gfun E (v i) (d 0) (d 1) (d 2) (d 3) (d 4) =
          -2 * (y i).1 * d 0 + -2 * (y i).2 * d 1 + -2 * (y i).1 ^ 2 * d 2 + -2 * (y i).2 ^ 2 * d 3 +
          2 * κ * (y i).1 * (y i).2 * d 4 := by
        simp only [gfun, y, hκ]; ring
      rw [e]
      linarith
  · have ek : ∀ k, l none * w0 k + ∑ i, l (some i) * (χ i * u i k + (1 - χ i) * w0 k) = 0 := by
      intro k
      have := hlk k
      rw [Fintype.sum_option] at this
      exact this
    have e0 := ek 0
    have e1 := ek 1
    have e2 := ek 2
    have e3 := ek 3
    have e4 := ek 4
    have hs := hl1
    rw [Fintype.sum_option] at hs
    simp only [w0, u, Fin.sum_univ_three] at e0 e1 e2 e3 e4 hs
    simp at e0 e1 e2 e3 e4
    set Λ := l none + ∑ i, (1 - χ i) * l (some i) with hΛ
    have hΛ0 : 0 ≤ Λ := by
      rw [hΛ, Fin.sum_univ_three]
      have := hl0 none
      have h0 := mul_nonneg (sub_nonneg.mpr (hχ1 0)) (hl0 (some 0))
      have h1 := mul_nonneg (sub_nonneg.mpr (hχ1 1)) (hl0 (some 1))
      have h2 := mul_nonneg (sub_nonneg.mpr (hχ1 2)) (hl0 (some 2))
      linarith
    have r0 := hχr 0
    have r1 := hχr 1
    have r2 := hχr 2
    simp only [radiusSq] at r0 r1 r2
    have hΛpos : 0 < Λ := by
      rcases hΛ0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [hΛ, Fin.sum_univ_three] at h
        have key : χ 0 * l (some 0) + χ 1 * l (some 1) + χ 2 * l (some 2) = 0 := by
          linear_combination (-(l (some 0))) * r0 - l (some 1) * r1 - l (some 2) * r2 -
            (1/2) * e2 - (1/2) * e3 - (P / 2 + Q / 2) * h
        linarith
    have hΛe : Λ = l none + ((1 - χ 0) * l (some 0) + (1 - χ 1) * l (some 1) + (1 - χ 2) * l (some 2)) := by
      rw [hΛ, Fin.sum_univ_three]
    refine ⟨fun i => 2 * χ i * l (some i) / Λ, fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (hχ0 i)) (hl0 _)) hΛpos.le
    · have := hχr i
      simp only [y] at this
      field_simp
      linear_combination (2 * l (some i)) * this
    · simp only [Fin.sum_univ_three]
      field_simp
      linear_combination (-1 : ℝ) * e0
    · simp only [Fin.sum_univ_three]
      field_simp
      linear_combination (-1 : ℝ) * e1
    · simp only [Fin.sum_univ_three]
      field_simp
      linear_combination e4
    · simp only [Fin.sum_univ_three]
      have hΛne : Λ ≠ 0 := hΛpos.ne'
      field_simp
      rw [hΛe]
      linarith
    · simp only [Fin.sum_univ_three]
      have hΛne : Λ ≠ 0 := hΛpos.ne'
      field_simp
      rw [hΛe]
      linarith

lemma det_coord (E : Ellipse) (v : Triangle) :
    (E.a * E.b) * (((coord E (v 1)).1 - (coord E (v 0)).1) * ((coord E (v 2)).2 - (coord E (v 0)).2) -
      ((coord E (v 2)).1 - (coord E (v 0)).1) * ((coord E (v 1)).2 - (coord E (v 0)).2)) =
    ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) := by
  have ha := E.a_pos.ne'
  have hb := E.b_pos.ne'
  have hcs := Real.cos_sq_add_sin_sq E.angle
  simp only [coord]
  field_simp
  linear_combination (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) * hcs

lemma uniq3 (ν y1 y2 : Fin 3 → ℝ)
    (hdet : (y1 1 - y1 0) * (y2 2 - y2 0) - (y1 2 - y1 0) * (y2 1 - y2 0) ≠ 0)
    (hs : ∑ i, ν i = 0) (h1 : ∑ i, ν i * y1 i = 0) (h2 : ∑ i, ν i * y2 i = 0) : ∀ i, ν i = 0 := by
  simp only [Fin.sum_univ_three] at hs h1 h2
  have k1 : ν 1 * ((y1 1 - y1 0) * (y2 2 - y2 0) - (y1 2 - y1 0) * (y2 1 - y2 0)) = 0 := by
    linear_combination (y2 2 - y2 0) * h1 - (y2 2 - y2 0) * y1 0 * hs - (y1 2 - y1 0) * h2 +
      (y1 2 - y1 0) * y2 0 * hs
  have k2 : ν 2 * ((y1 1 - y1 0) * (y2 2 - y2 0) - (y1 2 - y1 0) * (y2 1 - y2 0)) = 0 := by
    linear_combination -(y2 1 - y2 0) * h1 + (y2 1 - y2 0) * y1 0 * hs + (y1 1 - y1 0) * h2 -
      (y1 1 - y1 0) * y2 0 * hs
  have n1 := (mul_eq_zero.mp k1).resolve_right hdet
  have n2 := (mul_eq_zero.mp k2).resolve_right hdet
  have n0 : ν 0 = 0 := by linarith
  intro i; fin_cases i
  · exact n0
  · exact n1
  · exact n2

theorem least_cert (v : Triangle) (hv : Noncollinear v) (E : Ellipse) (hL : Least v E) :
    Certificate v E := by
  obtain ⟨μ, hμ0, hcs, h1, h2, h12, h11, h22⟩ := fj v E hL
  by_cases hab : E.a = E.b
  · have hφ := Real.cos_sq_add_sin_sq (Real.pi / 4)
    have hC : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hS : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    set C := Real.cos (Real.pi / 4) with hCdef
    set S := Real.sin (Real.pi / 4) with hSdef
    let E' : Ellipse := ⟨E.center, E.angle + Real.pi / 4, E.a, E.b, E.a_pos, E.b_pos⟩
    have hco : ∀ p, coord E' p = (C * (coord E p).1 + S * (coord E p).2,
        -S * (coord E p).1 + C * (coord E p).2) := by
      intro p
      have hb := E.b_pos.ne'
      simp only [coord, E', Real.cos_add, Real.sin_add, ← hCdef, ← hSdef]
      rw [hab]
      ext
      · simp only; field_simp; ring
      · simp only; field_simp; ring
    have hr : ∀ p, radiusSq (coord E' p) = radiusSq (coord E p) := by
      intro p
      rw [hco]
      simp only [radiusSq]
      linear_combination ((coord E p).1 ^ 2 + (coord E p).2 ^ 2) * hφ
    have hL' : Least v E' := by
      refine ⟨fun i => ?_, fun F hF => hL.2 F hF⟩
      have := hL.1 i
      simp only [region, Set.mem_setOf_eq] at this ⊢
      rw [hr]
      exact this
    obtain ⟨μ', hμ0', hcs', h1', h2', h12', h11', h22'⟩ := fj v E' hL'
    have ea : E'.a = E.a := rfl
    have eb : E'.b = E.b := rfl
    rw [ea, eb] at h11' h22'
    simp only [hr] at hcs'
    simp only [hco] at h1' h2' h11' h22'
    have hPQ : E.a * axisSlope E.a E.b = E.b * axisSlope E.b E.a := by rw [hab]
    simp only [radiusSq] at hcs hcs'
    simp only [Fin.sum_univ_three] at h1 h2 h12 h11 h22 h1' h2' h11' h22'
    have c0 := hcs 0
    have c1 := hcs 1
    have c2 := hcs 2
    have c0' := hcs' 0
    have c1' := hcs' 1
    have c2' := hcs' 2
    -- sums of the weights
    have s1 : μ 0 + μ 1 + μ 2 = E.a * axisSlope E.a E.b + E.b * axisSlope E.b E.a := by
      linear_combination -c0 - c1 - c2 + h11 + h22
    have s2 : μ' 0 + μ' 1 + μ' 2 = E.a * axisSlope E.a E.b + E.b * axisSlope E.b E.a := by
      linear_combination -c0' - c1' - c2' + h11' + h22' -
        (μ' 0 * ((coord E (v 0)).1 ^ 2 + (coord E (v 0)).2 ^ 2) +
         μ' 1 * ((coord E (v 1)).1 ^ 2 + (coord E (v 1)).2 ^ 2) +
         μ' 2 * ((coord E (v 2)).1 ^ 2 + (coord E (v 2)).2 ^ 2)) * hφ
    have m1 : μ' 0 * (coord E (v 0)).1 + μ' 1 * (coord E (v 1)).1 + μ' 2 * (coord E (v 2)).1 = 0 := by
      linear_combination C * h1' - S * h2' -
        (μ' 0 * (coord E (v 0)).1 + μ' 1 * (coord E (v 1)).1 + μ' 2 * (coord E (v 2)).1) * hφ
    have m2 : μ' 0 * (coord E (v 0)).2 + μ' 1 * (coord E (v 1)).2 + μ' 2 * (coord E (v 2)).2 = 0 := by
      linear_combination S * h1' + C * h2' -
        (μ' 0 * (coord E (v 0)).2 + μ' 1 * (coord E (v 1)).2 + μ' 2 * (coord E (v 2)).2) * hφ
    have hdetv : ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) ≠ 0 :=
      sub_ne_zero.mpr hv
    have hdet : ((coord E (v 1)).1 - (coord E (v 0)).1) * ((coord E (v 2)).2 - (coord E (v 0)).2) -
        ((coord E (v 2)).1 - (coord E (v 0)).1) * ((coord E (v 1)).2 - (coord E (v 0)).2) ≠ 0 := by
      intro h0
      apply hdetv
      rw [← det_coord E v, h0, mul_zero]
    have hu := uniq3 (fun i => μ i - μ' i) (fun i => (coord E (v i)).1) (fun i => (coord E (v i)).2) hdet
      (by simp only [Fin.sum_univ_three]; linarith)
      (by simp only [Fin.sum_univ_three]; linear_combination h1 - m1)
      (by simp only [Fin.sum_univ_three]; linear_combination h2 - m2)
    have q0 : μ' 0 = μ 0 := by have := hu 0; linarith
    have q1 : μ' 1 = μ 1 := by have := hu 1; linarith
    have q2 : μ' 2 = μ 2 := by have := hu 2; linarith
    rw [q0, q1, q2] at h11'
    have hm : 2 * C * S * (μ 0 * (coord E (v 0)).1 * (coord E (v 0)).2 + μ 1 * (coord E (v 1)).1 * (coord E (v 1)).2 +
        μ 2 * (coord E (v 2)).1 * (coord E (v 2)).2) = 0 := by
      linear_combination h11' - C ^ 2 * h11 - S ^ 2 * h22 - (E.a * axisSlope E.a E.b) * hφ + S ^ 2 * hPQ
    have hCS0 : 2 * C * S ≠ 0 := by positivity
    have h12'' := (mul_eq_zero.mp hm).resolve_left hCS0
    refine ⟨μ, hμ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; have := hcs i; simp only [radiusSq]; exact this
    · simp only [Fin.sum_univ_three]; exact h1
    · simp only [Fin.sum_univ_three]; exact h2
    · simp only [Fin.sum_univ_three]; exact h12''
    · simp only [Fin.sum_univ_three]; exact h11
    · simp only [Fin.sum_univ_three]; exact h22
  · have hκ : E.b / E.a - E.a / E.b ≠ 0 := by
      intro h0
      have ha := E.a_pos
      have hb := E.b_pos
      field_simp at h0
      have : (E.b - E.a) * (E.b + E.a) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h | h
      · exact hab (by linarith)
      · linarith
    exact ⟨μ, hμ0, hcs, h1, h2, (mul_eq_zero.mp h12).resolve_left hκ, h11, h22⟩

lemma per_ge (a b : ℝ) : 4 * a ≤ perimeter a b ∧ 4 * b ≤ perimeter a b := by
  have hc : Continuous (fun t => speed a b t + speed b a t) := (speed_cont a b).add (speed_cont b a)
  have key : ∀ c : ℝ, (∀ t, c * Real.cos t + c * Real.sin t ≤ speed a b t + speed b a t) →
      4 * c ≤ perimeter a b := by
    intro c hpt
    have hcs : Continuous (fun t => c * Real.cos t + c * Real.sin t) := by fun_prop
    have hm : ∫ t in (0:ℝ)..(Real.pi / 2), (c * Real.cos t + c * Real.sin t) ≤
        ∫ t in (0:ℝ)..(Real.pi / 2), (speed a b t + speed b a t) :=
      intervalIntegral.integral_mono_on (by positivity) (hcs.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun t _ => hpt t)
    have hI : ∫ t in (0:ℝ)..(Real.pi / 2), (c * Real.cos t + c * Real.sin t) = 2 * c := by
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t => c * Real.cos t).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => c * Real.sin t).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin]
      simp
      ring
    unfold perimeter
    linarith
  constructor
  · apply key a
    intro t
    have h1 : a * Real.cos t ≤ speed a b t :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (b * Real.sin t)]))
    have h2 : a * Real.sin t ≤ speed b a t :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (b * Real.cos t)]))
    linarith
  · apply key b
    intro t
    have h1 : b * Real.cos t ≤ speed b a t :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * Real.sin t)]))
    have h2 : b * Real.sin t ≤ speed a b t :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * Real.cos t)]))
    linarith

lemma per_cont : Continuous (fun x : ℝ × ℝ => perimeter x.1 x.2) := by
  unfold perimeter
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : ℝ × ℝ) (t : ℝ) => speed x.1 x.2 t + speed x.2 x.1 t) ?_ 0 (Real.pi / 2)
  show Continuous (fun p : (ℝ × ℝ) × ℝ => Real.sqrt ((p.1.1 * Real.cos p.2) ^ 2 + (p.1.2 * Real.sin p.2) ^ 2) +
    Real.sqrt ((p.1.2 * Real.cos p.2) ^ 2 + (p.1.1 * Real.sin p.2) ^ 2))
  fun_prop

lemma rs_iff (C S a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((C * x + S * z) / a) ^ 2 + ((-S * x + C * z) / b) ^ 2 ≤ 1 ↔
      (b * (C * x + S * z)) ^ 2 + (a * (-S * x + C * z)) ^ 2 - (a * b) ^ 2 ≤ 0 := by
  have e : ((C * x + S * z) / a) ^ 2 + ((-S * x + C * z) / b) ^ 2 =
      ((b * (C * x + S * z)) ^ 2 + (a * (-S * x + C * z)) ^ 2) / (a * b) ^ 2 := by
    field_simp
  rw [e, div_le_one (by positivity), sub_nonpos]

lemma bounds (v : Triangle) (L : ℝ) (F : Ellipse) (hF : Encloses v F) (hP : perimeter F.a F.b ≤ L) :
    F.a ≤ L / 4 ∧ F.b ≤ L / 4 ∧
    |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)| ≤
      4 * (F.a * F.b) ∧
    |F.center.1 - (v 0).1| ≤ L / 4 ∧ |F.center.2 - (v 0).2| ≤ L / 4 := by
  obtain ⟨ha4, hb4⟩ := per_ge F.a F.b
  have ha := F.a_pos
  have hb := F.b_pos
  have haM : F.a ≤ L / 4 := by linarith
  have hbM : F.b ≤ L / 4 := by linarith
  have hM : 0 < L / 4 := by linarith
  refine ⟨haM, hbM, ?_, ?_⟩
  · have hdc := det_coord F v
    have hy : ∀ i, (coord F (v i)).1 ^ 2 + (coord F (v i)).2 ^ 2 ≤ 1 := fun i => hF i
    have y0 := hy 0
    have y1 := hy 1
    have y2 := hy 2
    set u1 := (coord F (v 1)).1 - (coord F (v 0)).1
    set u2 := (coord F (v 1)).2 - (coord F (v 0)).2
    set w1 := (coord F (v 2)).1 - (coord F (v 0)).1
    set w2 := (coord F (v 2)).2 - (coord F (v 0)).2
    have l1 : (u1 * w2 - w1 * u2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by
      nlinarith [sq_nonneg (u1 * w1 + u2 * w2)]
    have l2 : u1 ^ 2 + u2 ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg ((coord F (v 1)).1 + (coord F (v 0)).1),
        sq_nonneg ((coord F (v 1)).2 + (coord F (v 0)).2)]
    have l3 : w1 ^ 2 + w2 ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg ((coord F (v 2)).1 + (coord F (v 0)).1),
        sq_nonneg ((coord F (v 2)).2 + (coord F (v 0)).2)]
    have l4 : (u1 * w2 - w1 * u2) ^ 2 ≤ 16 := by
      have := mul_le_mul l2 l3 (by positivity) (by norm_num)
      linarith
    rw [← hdc]
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hab : 0 ≤ (F.a * F.b) ^ 2 := by positivity
    have : ((F.a * F.b) * (u1 * w2 - w1 * u2)) ^ 2 = (F.a * F.b) ^ 2 * (u1 * w2 - w1 * u2) ^ 2 := by ring
    rw [this]
    calc (F.a * F.b) ^ 2 * (u1 * w2 - w1 * u2) ^ 2 ≤ (F.a * F.b) ^ 2 * 16 := mul_le_mul_of_nonneg_left l4 hab
      _ = (4 * (F.a * F.b)) ^ 2 := by ring
  · have h0 : radiusSq (coord F (v 0)) ≤ 1 := hF 0
    simp only [radiusSq, coord] at h0
    set x := (v 0).1 - F.center.1 with hx
    set z := (v 0).2 - F.center.2 with hz
    have hcs := Real.cos_sq_add_sin_sq F.angle
    set C := Real.cos F.angle
    set S := Real.sin F.angle
    have e1 : (C * x + S * z) ^ 2 = F.a ^ 2 * ((C * x + S * z) / F.a) ^ 2 := by field_simp
    have e2 : (-S * x + C * z) ^ 2 = F.b ^ 2 * ((-S * x + C * z) / F.b) ^ 2 := by field_simp
    have hrot : x ^ 2 + z ^ 2 = (C * x + S * z) ^ 2 + (-S * x + C * z) ^ 2 := by
      linear_combination (-(x ^ 2 + z ^ 2)) * hcs
    have q1 : F.a ^ 2 ≤ (L / 4) ^ 2 := pow_le_pow_left₀ ha.le haM 2
    have q2 : F.b ^ 2 ≤ (L / 4) ^ 2 := pow_le_pow_left₀ hb.le hbM 2
    have hxz : x ^ 2 + z ^ 2 ≤ (L / 4) ^ 2 := by
      rw [hrot, e1, e2]
      have p1 := sq_nonneg ((C * x + S * z) / F.a)
      have p2 := sq_nonneg ((-S * x + C * z) / F.b)
      have k1 := mul_le_mul_of_nonneg_right q1 p1
      have k2 := mul_le_mul_of_nonneg_right q2 p2
      have k3 := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ (L / 4) ^ 2)
      linarith
    have hx2 : x ^ 2 ≤ (L / 4) ^ 2 := by linarith [sq_nonneg z]
    have hz2 : z ^ 2 ≤ (L / 4) ^ 2 := by linarith [sq_nonneg x]
    refine ⟨?_, ?_⟩
    · rw [abs_sub_comm]
      exact abs_le_of_sq_le_sq hx2 hM.le
    · rw [abs_sub_comm]
      exact abs_le_of_sq_le_sq hz2 hM.le

theorem exists_least (v : Triangle) (hv : Noncollinear v) : ∃ E, Least v E := by
  set D := ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) with hD
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hv
  have hS0 : 0 ≤ ∑ i, (((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  set r0 : ℝ := 1 + ∑ i, (((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2) with hr0
  have hr0pos : 0 < r0 := by linarith
  let E0 : Ellipse := ⟨v 0, 0, r0, r0, hr0pos, hr0pos⟩
  have hE0 : Encloses v E0 := by
    intro i
    show radiusSq (coord E0 (v i)) ≤ 1
    simp only [radiusSq, coord, E0, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, zero_add,
      neg_zero]
    have h1 : ((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2 ≤
        ∑ j, (((v j).1 - (v 0).1) ^ 2 + ((v j).2 - (v 0).2) ^ 2) :=
      Finset.single_le_sum (f := fun j => ((v j).1 - (v 0).1) ^ 2 + ((v j).2 - (v 0).2) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hle : ((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2 ≤ r0 ^ 2 := by nlinarith
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
    exact hle
  set L0 := perimeter r0 r0 with hL0
  have hb0 := bounds v L0 E0 hE0 le_rfl
  set M := L0 / 4 with hM
  have hMpos : 0 < M := lt_of_lt_of_le hr0pos hb0.1
  set m := |D| / (4 * M) with hm
  have hmpos : 0 < m := div_pos (abs_pos.mpr hD0) (by positivity)
  have lowa : ∀ F : Ellipse, Encloses v F → perimeter F.a F.b ≤ L0 → m ≤ F.a ∧ m ≤ F.b := by
    intro F hF hP
    obtain ⟨haM, hbM, hdet, -, -⟩ := bounds v L0 F hF hP
    have ha := F.a_pos
    have hb := F.b_pos
    constructor
    · rw [hm, div_le_iff₀ (by positivity)]
      calc |D| ≤ 4 * (F.a * F.b) := hdet
        _ ≤ F.a * (4 * M) := by nlinarith
    · rw [hm, div_le_iff₀ (by positivity)]
      calc |D| ≤ 4 * (F.a * F.b) := hdet
        _ ≤ F.b * (4 * M) := by nlinarith
  let gp : Fin 3 → ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun i x =>
    (x.2.2.2.2 * (Real.cos x.2.2.1 * ((v i).1 - x.1) + Real.sin x.2.2.1 * ((v i).2 - x.2.1))) ^ 2 +
    (x.2.2.2.1 * (-Real.sin x.2.2.1 * ((v i).1 - x.1) + Real.cos x.2.2.1 * ((v i).2 - x.2.1))) ^ 2 -
    (x.2.2.2.1 * x.2.2.2.2) ^ 2
  have hgc : ∀ i, Continuous (gp i) := fun i => by simp only [gp]; fun_prop
  have encl_iff : ∀ F : Ellipse, ∀ i, radiusSq (coord F (v i)) ≤ 1 ↔
      gp i (F.center.1, F.center.2, F.angle, F.a, F.b) ≤ 0 := by
    intro F i
    simp only [radiusSq, coord, gp]
    exact rs_iff _ _ _ _ _ _ F.a_pos F.b_pos
  let K0 : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Set.Icc ((v 0).1 - M) ((v 0).1 + M) ×ˢ
    (Set.Icc ((v 0).2 - M) ((v 0).2 + M) ×ˢ (Set.Icc 0 (2 * Real.pi) ×ˢ (Set.Icc m M ×ˢ Set.Icc m M)))
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := K0 ∩ {x | ∀ i, gp i x ≤ 0}
  have hK0 : IsCompact K0 :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKcl : IsClosed {x : ℝ × ℝ × ℝ × ℝ × ℝ | ∀ i, gp i x ≤ 0} := by
    have e : {x : ℝ × ℝ × ℝ × ℝ × ℝ | ∀ i, gp i x ≤ 0} = ⋂ i, {x | gp i x ≤ 0} := by
      ext x; simp
    rw [e]
    exact isClosed_iInter (fun i => isClosed_le (hgc i) continuous_const)
  have hK : IsCompact K := hK0.inter_right hKcl
  have memK : ∀ F : Ellipse, Encloses v F → perimeter F.a F.b ≤ L0 →
      (F.center.1, F.center.2, F.angle - ⌊F.angle / (2 * Real.pi)⌋ * (2 * Real.pi), F.a, F.b) ∈ K := by
    intro F hF hP
    obtain ⟨haM, hbM, -, hc1, hc2⟩ := bounds v L0 F hF hP
    obtain ⟨hma, hmb⟩ := lowa F hF hP
    have hpi := Real.pi_pos
    have ht1 := Int.floor_le (F.angle / (2 * Real.pi))
    have ht2 := Int.lt_floor_add_one (F.angle / (2 * Real.pi))
    have hθ : F.angle = F.angle / (2 * Real.pi) * (2 * Real.pi) := by field_simp
    have u1 := mul_le_mul_of_nonneg_right ht1 (by positivity : (0:ℝ) ≤ 2 * Real.pi)
    have u2 := mul_lt_mul_of_pos_right ht2 (by positivity : (0:ℝ) < 2 * Real.pi)
    refine ⟨?_, ?_⟩
    · simp only [K0, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hma, haM⟩, ⟨hmb, hbM⟩⟩
      · linarith [(abs_le.mp hc1).1]
      · linarith [(abs_le.mp hc1).2]
      · linarith [(abs_le.mp hc2).1]
      · linarith [(abs_le.mp hc2).2]
      · linarith
      · linarith
    · intro i
      have h := (encl_iff F i).mp (hF i)
      simp only [gp] at h ⊢
      rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      exact h
  have hx0 := memK E0 hE0 le_rfl
  have hpc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => perimeter x.2.2.2.1 x.2.2.2.2) :=
    per_cont.comp (by fun_prop)
  obtain ⟨xs, hxsK, hmin⟩ := hK.exists_isMinOn ⟨_, hx0⟩ hpc.continuousOn
  have hxs0 := hxsK.1
  simp only [K0, Set.mem_prod, Set.mem_Icc] at hxs0
  have has : 0 < xs.2.2.2.1 := lt_of_lt_of_le hmpos hxs0.2.2.2.1.1
  have hbs : 0 < xs.2.2.2.2 := lt_of_lt_of_le hmpos hxs0.2.2.2.2.1
  let Es : Ellipse := ⟨(xs.1, xs.2.1), xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2, has, hbs⟩
  have hEs : Encloses v Es := by
    intro i
    show radiusSq (coord Es (v i)) ≤ 1
    rw [encl_iff Es i]
    exact hxsK.2 i
  have hmin' := isMinOn_iff.mp hmin
  refine ⟨Es, hEs, fun F hF => ?_⟩
  by_cases hP : perimeter F.a F.b ≤ L0
  · exact hmin' _ (memK F hF hP)
  · have h1 := hmin' _ hx0
    have h2 : perimeter Es.a Es.b ≤ L0 := h1
    linarith

end OMA.Aux429112

theorem OMA.solution : type_of% @OMA.S_mo_429112.main := by
  intro v hv
  obtain ⟨E, hE⟩ := OMA.Aux429112.exists_least v hv
  exact OMA.Aux429112.reduction v ⟨E, hE.1, OMA.Aux429112.least_cert v hv E hE⟩
