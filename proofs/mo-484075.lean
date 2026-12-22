import OMAStatements.S_mo_484075
import Mathlib

-- Proof of mo-484075: Euler-integral form of the Kummer factors, two integration-by-parts identities for the tilted beta moments, and explicit geometric-series bounds.
namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma betaNat (b : ℕ) : ∀ a : ℕ, ∫ t in (0:ℝ)..1, t ^ a * (1 - t) ^ b =
    (a.factorial * b.factorial : ℝ) / (a + b + 1).factorial := by
  induction b with
  | zero =>
    intro a
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
    field_simp
    simp
  | succ b ih =>
    intro a
    have h1 : (fun t : ℝ => t ^ a * (1 - t) ^ (b + 1)) =
        fun t => t ^ a * (1 - t) ^ b - t ^ (a + 1) * (1 - t) ^ b := by
      funext t; ring
    rw [h1, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ih a, ih (a + 1)]
    rw [show a + 1 + b + 1 = (a + b + 1) + 1 by ring, show a + (b + 1) + 1 = (a + b + 1) + 1 by ring,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have h2 : (0:ℝ) < (a + b + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have h3 : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos _
    have h4 : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring

noncomputable def F (p q : ℕ) (z : ℝ) : ℝ := ∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * Real.exp (z * t)

lemma exp_hasSum (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma momentFactor_eq (p q k : ℕ) :
    momentFactor p q k = normalizer p q * ((p + k).factorial * q.factorial : ℝ) /
      (p + k + q + 1).factorial := by
  rw [momentFactor, normalizer, show p + k + q + 1 = p + q + k + 1 by ring]
  have h3 : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0:ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos _
  have h5 : (0:ℝ) < (p + q + k + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

theorem K1 (p q : ℕ) (z : ℝ) (hz : 0 ≤ z) : kummer p q z = normalizer p q * F p q z := by
  have hterm : ∀ k : ℕ, ∫ t in (0:ℝ)..1, t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ)) =
      z ^ k / (k.factorial : ℝ) * (((p + k).factorial * q.factorial : ℝ) / (p + k + q + 1).factorial) := by
    intro k
    rw [← betaNat q (p + k), ← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  have hF : F p q z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) *
      (((p + k).factorial * q.factorial : ℝ) / (p + k + q + 1).factorial) := by
    simp_rw [← hterm]
    rw [F, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_tsum_of_summable_integral_norm]
    · congr 1; funext t
      rw [tsum_mul_left, (exp_hasSum (z * t)).tsum_eq]
    · intro k
      exact (Continuous.integrableOn_Ioc (by fun_prop))
    · have hb : ∀ k : ℕ, ∫ t in Ioc (0:ℝ) 1, ‖t ^ p * (1 - t) ^ q * ((z * t) ^ k / (k.factorial : ℝ))‖ =
          z ^ k / (k.factorial : ℝ) * (((p + k).factorial * q.factorial : ℝ) / (p + k + q + 1).factorial) := by
        intro k
        rw [← hterm k, intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [Real.norm_of_nonneg]
        have := ht.1.le; have := ht.2
        have : 0 ≤ 1 - t := by linarith
        positivity
      simp_rw [hb]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (exp_hasSum z).summable
      have h5 : (0:ℝ) < (p + k + q + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have hle : ((p + k).factorial * q.factorial : ℝ) / (p + k + q + 1).factorial ≤ 1 := by
        rw [div_le_one h5]
        exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans (Nat.factorial_le (by omega))
      calc z ^ k / (k.factorial : ℝ) * (((p + k).factorial * q.factorial : ℝ) /
            (p + k + q + 1).factorial) ≤ z ^ k / (k.factorial : ℝ) * 1 := by
            gcongr
        _ = _ := mul_one _
  rw [kummer, hF, ← tsum_mul_left]
  congr 1; funext k
  rw [momentFactor_eq]
  ring

end OMA.P484075

namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma expT (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ 2 / 9 * x ^ 3 := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hx0] at h
  norm_num at h
  have e : (1 + -x + x ^ 2 / 2) = 1 - x + x ^ 2 / 2 := by ring
  rw [e] at h
  linarith

noncomputable def W (p q : ℕ) (t : ℝ) : ℝ := t ^ p * (1 - t) ^ q * Real.exp t

noncomputable def m (p q k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, W p q t * t ^ k

lemma W_cont (p q : ℕ) : Continuous (W p q) := by unfold W; fun_prop

lemma W_nonneg (p q : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ W p q t := by
  have : 0 ≤ 1 - t := by linarith [ht.2]
  have := ht.1
  unfold W; positivity

lemma ii (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable 0 1

lemma m_pos (p q : ℕ) : 0 < m p q 0 := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (ii _ (by unfold W; fun_prop))
  · intro t ht
    have : 0 < 1 - t := by linarith [ht.2]
    have := ht.1
    unfold W; positivity
  · norm_num

lemma m_nonneg (p q k : ℕ) : 0 ≤ m p q k := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have := W_nonneg p q ht
  have := ht.1
  positivity

lemma m_succ_le (p q k : ℕ) : m p q (k + 1) ≤ m p q k := by
  apply intervalIntegral.integral_mono_on zero_le_one (ii _ (by unfold W; fun_prop))
    (ii _ (by unfold W; fun_prop))
  intro t ht
  have h1 := W_nonneg p q ht
  have h2 : t ^ (k + 1) ≤ t ^ k := pow_le_pow_of_le_one ht.1 ht.2 (by omega)
  exact mul_le_mul_of_nonneg_left h2 h1

lemma ibp_gen (p q j : ℕ) :
    ((p + j + 1 : ℕ) : ℝ) * m p q j - ((p + q + j + 1 : ℕ) : ℝ) * m p q (j + 1) - m p q (j + 2) = 0 := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (p + j + 1) * (1 - t) ^ (q + 1) * Real.exp t)
      (((p + j + 1 : ℕ) : ℝ) * (W p q x * x ^ j) - ((p + q + j + 1 : ℕ) : ℝ) * (W p q x * x ^ (j + 1))
        - W p q x * x ^ (j + 2)) x := by
    intro x _
    have h1 := hasDerivAt_pow (p + j + 1) x
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (q + 1)) (-(((q:ℝ) + 1) * (1 - x) ^ q)) x := by
      simpa using ((hasDerivAt_id' x).const_sub 1).fun_pow (q + 1)
    have h3 := ((h1.fun_mul h2).fun_mul (Real.hasDerivAt_exp x))
    refine h3.congr_deriv ?_
    simp only [W, Nat.add_sub_cancel]
    push_cast
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ii _ (by unfold W; fun_prop))
  rw [intervalIntegral.integral_sub (ii _ (by unfold W; fun_prop)) (ii _ (by unfold W; fun_prop)),
    intervalIntegral.integral_sub (ii _ (by unfold W; fun_prop)) (ii _ (by unfold W; fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  simp at hI
  rw [m, m, m]
  push_cast at hI ⊢
  linarith

lemma F_one (p q : ℕ) : F p q 1 = m p q 0 := by
  unfold F m W; congr 1; funext t; simp

lemma F_bound (p q : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    |F p q (1 - δ) - (m p q 0 - δ * m p q 1 + δ ^ 2 / 2 * m p q 2)| ≤ 2 / 9 * δ ^ 3 * m p q 3 := by
  have hF : F p q (1 - δ) = ∫ t in (0:ℝ)..1, W p q t * Real.exp (-(δ * t)) := by
    unfold F W; congr 1; funext t
    rw [show (1 - δ) * t = t + (-(δ * t)) by ring, Real.exp_add]; ring
  have hlin : m p q 0 - δ * m p q 1 + δ ^ 2 / 2 * m p q 2 =
      ∫ t in (0:ℝ)..1, W p q t * (1 - δ * t + (δ * t) ^ 2 / 2) := by
    unfold m
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (ii _ (by unfold W; fun_prop)) (ii _ (by unfold W; fun_prop)),
      ← intervalIntegral.integral_add (ii _ (by unfold W; fun_prop)) (ii _ (by unfold W; fun_prop))]
    congr 1; funext t; ring
  rw [hF, hlin, ← intervalIntegral.integral_sub (ii _ (by unfold W; fun_prop))
    (ii _ (by unfold W; fun_prop)), m, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one (ii _ (by unfold W; fun_prop))
    (ii _ (by unfold W; fun_prop))
  intro t ht
  have hW := W_nonneg p q ht
  have hx0 : 0 ≤ δ * t := mul_nonneg h0 ht.1
  have hx1 : δ * t ≤ 1 := by nlinarith [ht.1, ht.2]
  have := expT (δ * t) hx0 hx1
  rw [← mul_sub, abs_mul, abs_of_nonneg hW]
  calc W p q t * |Real.exp (-(δ * t)) - (1 - δ * t + (δ * t) ^ 2 / 2)|
      ≤ W p q t * (2 / 9 * (δ * t) ^ 3) := mul_le_mul_of_nonneg_left this hW
    _ = 2 / 9 * δ ^ 3 * (W p q t * t ^ 3) := by ring

end OMA.P484075

namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma perp_alg (n p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ n) (δ R a b c : ℝ) (hδ0 : 0 ≤ δ)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb1 : b ≤ 1)
    (I1 : (p + 1) - (n + 1) * a - b = 0) (I2 : (p + 2) * a - (n + 2) * b - c = 0)
    (hR : |R - (1 - δ * a + δ ^ 2 / 2 * b)| ≤ 2 / 9 * δ ^ 3) :
    |(n + 1) * R - ((n + 1) - δ * (p + 1) + (δ + δ ^ 2 * (n + 1) / 2) *
        ((p + 1) * (p + 2) / ((n + 1) * (n + 2))))| ≤
      (δ + δ ^ 2 * (n + 1) / 2) * (2 / (n + 1)) + (n + 1) * (2 / 9 * δ ^ 3) := by
  have hn1 : 0 < n + 1 := by linarith
  have hn2 : 0 < n + 2 := by linarith
  set t := (p + 1) * (p + 2) / ((n + 1) * (n + 2)) with ht
  have hN : (n + 1) * (n + 2) * b = (p + 1) * (p + 2) - (p + 2) * b - (n + 1) * c := by
    linear_combination (-(p + 2)) * I1 - (n + 1) * I2
  have hbt : b ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    nlinarith
  have hbt2 : t - 2 / (n + 1) ≤ b := by
    have e1 : t - b = ((p + 2) * b + (n + 1) * c) / ((n + 1) * (n + 2)) := by
      rw [ht, eq_div_iff (by positivity)]
      field_simp
      linear_combination (-1:ℝ) * hN
    have e2 : ((p + 2) * b + (n + 1) * c) / ((n + 1) * (n + 2)) ≤ 2 / (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) hn1]
      nlinarith [mul_le_mul_of_nonneg_left hb1 (by linarith : (0:ℝ) ≤ p + 2),
        mul_le_mul_of_nonneg_left (hcb.trans hb1) hn1.le]
    linarith
  have hdiff : (n + 1) * (1 - δ * a + δ ^ 2 / 2 * b) - ((n + 1) - δ * (p + 1) +
      (δ + δ ^ 2 * (n + 1) / 2) * t) = (δ + δ ^ 2 * (n + 1) / 2) * (b - t) := by
    linear_combination δ * I1
  have hk : 0 ≤ δ + δ ^ 2 * (n + 1) / 2 := by positivity
  have e : (n + 1) * R - ((n + 1) - δ * (p + 1) + (δ + δ ^ 2 * (n + 1) / 2) * t) =
      (n + 1) * (R - (1 - δ * a + δ ^ 2 / 2 * b)) + (δ + δ ^ 2 * (n + 1) / 2) * (b - t) := by
    rw [← hdiff]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hn1, abs_of_nonneg hk]
  have h1 : |b - t| ≤ 2 / (n + 1) := by
    rw [abs_le]; constructor <;> linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  have h3 := mul_le_mul_of_nonneg_left hR hn1.le
  linarith

theorem perp (n p : ℕ) (hp : p ≤ n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    |((n:ℝ) + 1) * (F p (n - p) (1 - δ) / F p (n - p) 1) - (((n:ℝ) + 1) - δ * ((p:ℝ) + 1) +
        (δ + δ ^ 2 * ((n:ℝ) + 1) / 2) * (((p:ℝ) + 1) * ((p:ℝ) + 2) / (((n:ℝ) + 1) * ((n:ℝ) + 2))))| ≤
      (δ + δ ^ 2 * ((n:ℝ) + 1) / 2) * (2 / ((n:ℝ) + 1)) + ((n:ℝ) + 1) * (2 / 9 * δ ^ 3) := by
  set q := n - p with hq
  have hn : n = p + q := by omega
  have hm0 := m_pos p q
  have I1 := ibp_gen p q 0
  have I2 := ibp_gen p q 1
  have h10 := m_succ_le p q 0
  have h21 := m_succ_le p q 1
  have h32 := m_succ_le p q 2
  have hm3 := m_nonneg p q 3
  have hFb := F_bound p q δ hδ0 hδ1
  rw [F_one]
  have hpn : (p:ℝ) ≤ n := by exact_mod_cast hp
  apply perp_alg n p (Nat.cast_nonneg p) hpn δ _ (m p q 1 / m p q 0) (m p q 2 / m p q 0)
    (m p q 3 / m p q 0) hδ0 (div_nonneg (by linarith) hm0.le) (div_nonneg hm3 hm0.le)
    (div_le_div_of_nonneg_right h32 hm0.le) ((div_le_one hm0).mpr (by linarith))
  · rw [hn]; push_cast at I1 ⊢
    field_simp
    linarith
  · rw [hn]; push_cast at I2 ⊢
    field_simp
    linarith
  · have e : F p q (1 - δ) / m p q 0 - (1 - δ * (m p q 1 / m p q 0) + δ ^ 2 / 2 * (m p q 2 / m p q 0)) =
        (F p q (1 - δ) - (m p q 0 - δ * m p q 1 + δ ^ 2 / 2 * m p q 2)) / m p q 0 := by
      field_simp
    rw [e, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
    have : 2 / 9 * δ ^ 3 * m p q 3 ≤ 2 / 9 * δ ^ 3 * m p q 0 := by
      have : 0 ≤ 2 / 9 * δ ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) this
    linarith

end OMA.P484075

namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma normalizer_pos (p q : ℕ) : 0 < normalizer p q := by
  unfold normalizer
  have := Nat.factorial_pos (p + q + 1)
  have := Nat.factorial_pos p
  have := Nat.factorial_pos q
  positivity

lemma ratio_eq (p q : ℕ) (r : ℝ) :
    kummer p q (r ^ 2) / kummer p q 1 = F p q (1 - (1 - r ^ 2)) / F p q 1 := by
  rw [K1 p q _ (sq_nonneg r), K1 p q 1 zero_le_one, sub_sub_cancel,
    mul_div_mul_left _ _ (normalizer_pos p q).ne']

lemma F_nonneg (p q : ℕ) (z : ℝ) : 0 ≤ F p q z := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have : 0 ≤ 1 - t := by linarith [ht.2]
  have := ht.1
  positivity

lemma F_le (p q : ℕ) (z : ℝ) (hz : z ≤ 1) : F p q z ≤ F p q 1 := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun t : ℝ => t ^ p * (1 - t) ^ q * Real.exp (z * t)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => t ^ p * (1 - t) ^ q * Real.exp (1 * t)).intervalIntegrable 0 1)
  intro t ht
  have : 0 ≤ 1 - t := by linarith [ht.2]
  have := ht.1
  have h1 : 0 ≤ t ^ p * (1 - t) ^ q := by positivity
  apply mul_le_mul_of_nonneg_left _ h1
  apply Real.exp_le_exp.mpr
  nlinarith

lemma ratio_mem (p q : ℕ) (r : ℝ) (hr1 : r < 1) (hr0 : 0 ≤ r) :
    0 ≤ kummer p q (r ^ 2) / kummer p q 1 ∧ kummer p q (r ^ 2) / kummer p q 1 ≤ 1 := by
  rw [ratio_eq, sub_sub_cancel]
  have h1 : 0 < F p q 1 := by rw [F_one]; exact m_pos p q
  refine ⟨div_nonneg (F_nonneg _ _ _) h1.le, (div_le_one h1).mpr (F_le _ _ _ ?_)⟩
  nlinarith

lemma sum_lin (n : ℕ) : ∑ p ∈ Finset.range (n + 1), ((p:ℝ) + 1) = ((n:ℝ) + 1) * ((n:ℝ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_quad (n : ℕ) : ∑ p ∈ Finset.range (n + 1), ((p:ℝ) + 1) * ((p:ℝ) + 2) =
    ((n:ℝ) + 1) * ((n:ℝ) + 2) * ((n:ℝ) + 3) / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

noncomputable def Y (n : ℕ) (δ : ℝ) : ℝ :=
  ((n:ℝ) + 1) ^ 2 - δ * ((n:ℝ) + 1) * ((n:ℝ) + 2) / 2 +
    (δ + δ ^ 2 * ((n:ℝ) + 1) / 2) * (((n:ℝ) + 3) / 3)

noncomputable def Z (n : ℕ) (δ : ℝ) : ℝ :=
  2 * (δ + δ ^ 2 * ((n:ℝ) + 1) / 2) + ((n:ℝ) + 1) ^ 2 * (2 / 9 * δ ^ 3)

theorem block_bound (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |((n:ℝ) + 1) * block n r - Y n (1 - r ^ 2)| ≤ Z n (1 - r ^ 2) := by
  set δ := 1 - r ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by nlinarith
  have hδ1 : δ ≤ 1 := by nlinarith
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hn2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  set K := δ + δ ^ 2 * ((n:ℝ) + 1) / 2 with hK
  have hY : Y n δ = ∑ p ∈ Finset.range (n + 1), (((n:ℝ) + 1) - δ * ((p:ℝ) + 1) +
      K * (((p:ℝ) + 1) * ((p:ℝ) + 2) / (((n:ℝ) + 1) * ((n:ℝ) + 2)))) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, sum_lin, sum_quad, Y]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hB : ((n:ℝ) + 1) * block n r = ∑ p ∈ Finset.range (n + 1),
      ((n:ℝ) + 1) * (F p (n - p) (1 - δ) / F p (n - p) 1) := by
    rw [block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ratio_eq]
  rw [hB, hY, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Finset.range (n + 1), |((n:ℝ) + 1) * (F p (n - p) (1 - δ) / F p (n - p) 1) -
        (((n:ℝ) + 1) - δ * ((p:ℝ) + 1) +
          K * (((p:ℝ) + 1) * ((p:ℝ) + 2) / (((n:ℝ) + 1) * ((n:ℝ) + 2))))|
      ≤ ∑ p ∈ Finset.range (n + 1), (K * (2 / ((n:ℝ) + 1)) + ((n:ℝ) + 1) * (2 / 9 * δ ^ 3)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact perp n p (by simpa [Nat.lt_succ_iff] using hp) δ hδ0 hδ1
    _ = Z n δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Z]
        push_cast
        field_simp
        ring

lemma layer_eq (n : ℕ) (r : ℝ) : layer n r = r ^ n * (((n:ℝ) + 1) * block n r) := by
  rw [layer, geomWeight]; ring

lemma block_nonneg (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ block n r :=
  Finset.sum_nonneg fun p _ => (ratio_mem p (n - p) r hr1 hr0).1

lemma block_le (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : block n r ≤ (n:ℝ) + 1 := by
  calc block n r ≤ ∑ p ∈ Finset.range (n + 1), (1:ℝ) :=
        Finset.sum_le_sum fun p _ => (ratio_mem p (n - p) r hr1 hr0).2
    _ = (n:ℝ) + 1 := by simp

lemma hs0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : HasSum (fun n : ℕ => r ^ n) (1 / (1 - r)) := by
  rw [one_div]; exact hasSum_geometric_of_lt_one hr0 hr1

lemma hs1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
  have := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  simpa using this

lemma hs2 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n:ℝ) + 1) * ((n:ℝ) + 2) * r ^ n) (2 / (1 - r) ^ 3) := by
  have := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).mul_left 2
  have e : (fun n : ℕ => ((n:ℝ) + 1) * ((n:ℝ) + 2) * r ^ n) =
      fun i : ℕ => 2 * (((i + 2).choose 2 : ℕ) * r ^ i) := by
    funext i
    rw [Nat.cast_choose_two]
    push_cast; ring
  have h2 : (2:ℝ) / (1 - r) ^ 3 = 2 * (1 / (1 - r) ^ (2 + 1)) := by
    rw [mul_one_div]
  rw [e, h2]
  exact this

end OMA.P484075

namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma EM_eq (z : ℝ) (k : ℕ) : elementaryMoment z k = ∫ t in (0:ℝ)..1, t ^ k * Real.exp (z * t) := by
  rcases eq_or_ne z 0 with hz | hz
  · subst hz
    cases k with
    | zero => simp [elementaryMoment]
    | succ k =>
      simp only [elementaryMoment, if_true, zero_mul, Real.exp_zero, mul_one, integral_pow]
      push_cast; ring
  · induction k with
    | zero =>
      simp only [elementaryMoment, if_neg hz, pow_zero, one_mul]
      have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => Real.exp (z * t) / z) (Real.exp (z * x)) x := by
        intro x _
        have h2 : HasDerivAt (fun t => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
          simpa using ((hasDerivAt_id x).const_mul z).exp
        exact (h2.div_const z).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      simp; ring
    | succ k ih =>
      simp only [elementaryMoment, if_neg hz]
      rw [ih]
      have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (k + 1) * Real.exp (z * t))
          ((k + 1 : ℝ) * (x ^ k * Real.exp (z * x)) + z * (x ^ (k + 1) * Real.exp (z * x))) x := by
        intro x _
        have h2 : HasDerivAt (fun t => Real.exp (z * t)) (Real.exp (z * x) * z) x := by
          simpa using ((hasDerivAt_id x).const_mul z).exp
        exact ((hasDerivAt_pow (k + 1) x).fun_mul h2).congr_deriv (by push_cast; ring)
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hI
      simp only [one_pow, one_mul, mul_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, zero_mul, sub_zero] at hI
      field_simp
      linarith

theorem part5 : ∀ (p q : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → kummer p q z = elementaryKummer p q z := by
  intro p q z hz _
  rw [K1 p q z hz, elementaryKummer, F]
  congr 1
  simp_rw [EM_eq, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; funext t
  have : (1 - t) ^ q = ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * (-1) ^ j * t ^ j := by
    rw [show (1 - t) = (-t) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, one_pow, mul_one]; ring
  rw [this, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

end OMA.P484075

namespace OMA.P484075
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval
open OMA.S_mo_484075

lemma hasSum_congr' {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ n, g n = f n)
    (hab : b = a) : HasSum g b := by
  rw [show g = f from funext hf, hab]; exact h

lemma term_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p q : ℕ) : 0 ≤ originalTerm r p q := by
  rw [originalTerm, geomWeight]
  have := (ratio_mem p q r hr1 hr0).1
  positivity

lemma term_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p q : ℕ) :
    originalTerm r p q ≤ (((p:ℝ) + 1) * r ^ p) * (((q:ℝ) + 1) * r ^ q) := by
  rw [originalTerm, geomWeight]
  have h := ratio_mem p q r hr1 hr0
  have h1 : 0 ≤ ((p + q : ℕ) + 1 : ℝ) * r ^ (p + q) := by positivity
  calc (((p + q : ℕ) : ℝ) + 1) * r ^ (p + q) * (kummer p q (r ^ 2) / kummer p q 1)
      ≤ (((p + q : ℕ) : ℝ) + 1) * r ^ (p + q) * 1 := mul_le_mul_of_nonneg_left h.2 h1
    _ ≤ _ := by
      rw [mul_one, pow_add]
      have hp : (0:ℝ) ≤ r ^ p := by positivity
      have hq : (0:ℝ) ≤ r ^ q := by positivity
      have : (((p + q : ℕ) : ℝ) + 1) ≤ ((p:ℝ) + 1) * ((q:ℝ) + 1) := by
        push_cast; nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p), (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
      calc (((p + q : ℕ) : ℝ) + 1) * (r ^ p * r ^ q) ≤ ((p:ℝ) + 1) * ((q:ℝ) + 1) * (r ^ p * r ^ q) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring

lemma summ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2) := by
  have h1 := (hs1 r hr0 hr1).summable
  refine Summable.of_nonneg_of_le (fun pq => term_nonneg r hr0 hr1 _ _)
    (fun pq => term_le r hr0 hr1 _ _) (Summable.mul_of_nonneg h1 h1 ?_ ?_)
  · intro n; simp only [Pi.zero_apply]; positivity
  · intro n; simp only [Pi.zero_apply]; positivity

lemma layer_as_sum (r : ℝ) (n : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, originalTerm r kl.1 kl.2 = layer n r := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, layer, block, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [originalTerm]
  rw [Nat.add_sub_cancel' hk']

theorem orig_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : originalValue r = value r := by
  have hs := summ r hr0 hr1
  rw [originalValue, value]
  rw [← hs.tsum_prod' (fun b => hs.prod_factor b)]
  simp_rw [← layer_as_sum]
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

lemma layer_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : 0 ≤ layer n r := by
  rw [layer_eq]; have := block_nonneg n r hr0 hr1; positivity

lemma layer_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    layer n r ≤ ((n:ℝ) + 1) * ((n:ℝ) + 2) * r ^ n := by
  rw [layer_eq]
  have := block_le n r hr0 hr1
  have hrn : 0 ≤ r ^ n := by positivity
  have : ((n:ℝ) + 1) * block n r ≤ ((n:ℝ) + 1) * ((n:ℝ) + 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

lemma layer_le' (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    layer n r ≤ ((n:ℝ) + 1) ^ 2 * r ^ n := by
  rw [layer_eq]
  have := block_le n r hr0 hr1
  have hrn : 0 ≤ r ^ n := by positivity
  have : ((n:ℝ) + 1) * block n r ≤ ((n:ℝ) + 1) ^ 2 := by
    rw [sq]; apply mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith

lemma value_summable (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun n => layer n r) :=
  Summable.of_nonneg_of_le (layer_nonneg r hr0 hr1) (layer_le r hr0 hr1) (hs2 r hr0 hr1).summable

theorem part3 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : |value r - singularPart r| ≤ 24 := by
  set s := 1 - r with hsdef
  have hspos : 0 < s := by linarith
  have hs1' : s ≤ 1 := by linarith
  set δ := 1 - r ^ 2 with hδ
  have hδs : δ = s * (2 - s) := by rw [hδ, hsdef]; ring
  have H0 := hs0 r hr0 hr1
  have H1 := hs1 r hr0 hr1
  have H2 := hs2 r hr0 hr1
  have hX : HasSum (fun n => layer n r) (value r) := (value_summable r hr0 hr1).hasSum
  -- singular part
  have hSing : HasSum (fun n : ℕ => ((n:ℝ) ^ 2 + 2) * r ^ n) (singularPart r) := by
    refine hasSum_congr' ((H2.add ((H1.mul_left (-3)))).add (H0.mul_left 3)) (fun n => by ring) ?_
    rw [singularPart]; ring
  -- main part
  set A := -δ / 2 + δ ^ 2 / 6
  set B := 2 + δ / 3 + δ ^ 2 / 6
  set C := -3 + 2 * δ / 3
  have hMain : HasSum (fun n : ℕ => r ^ n * (Y n δ - ((n:ℝ) ^ 2 + 2)))
      (A * (2 / (1 - r) ^ 3) + B * (1 / (1 - r) ^ 2) + C * (1 / (1 - r))) := by
    refine hasSum_congr' (((H2.mul_left A).add (H1.mul_left B)).add (H0.mul_left C))
      (fun n => by rw [Y]; ring) rfl
  -- error part
  set SZ := 2 * δ * (1 / (1 - r)) + δ ^ 2 * (1 / (1 - r) ^ 2) +
    2 / 9 * δ ^ 3 * (2 / (1 - r) ^ 3 - 1 / (1 - r) ^ 2)
  have hZ : HasSum (fun n : ℕ => r ^ n * Z n δ) SZ := by
    refine hasSum_congr' (((H0.mul_left (2 * δ)).add (H1.mul_left (δ ^ 2))).add
      ((H2.sub H1).mul_left (2 / 9 * δ ^ 3))) (fun n => by rw [Z]; ring) rfl
  have hE : HasSum (fun n : ℕ => layer n r - ((n:ℝ) ^ 2 + 2) * r ^ n - r ^ n * (Y n δ - ((n:ℝ) ^ 2 + 2)))
      (value r - singularPart r - (A * (2 / (1 - r) ^ 3) + B * (1 / (1 - r) ^ 2) + C * (1 / (1 - r)))) :=
    (hX.sub hSing).sub hMain
  have hbd : ∀ n : ℕ, |layer n r - ((n:ℝ) ^ 2 + 2) * r ^ n - r ^ n * (Y n δ - ((n:ℝ) ^ 2 + 2))| ≤
      r ^ n * Z n δ := by
    intro n
    have e : layer n r - ((n:ℝ) ^ 2 + 2) * r ^ n - r ^ n * (Y n δ - ((n:ℝ) ^ 2 + 2)) =
        r ^ n * (((n:ℝ) + 1) * block n r - Y n δ) := by rw [layer_eq]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (block_bound n r hr0 hr1) (by positivity)
  have hup := hasSum_le (fun n => (abs_le.mp (hbd n)).2) hE hZ
  have hlo := hasSum_le (fun n => (abs_le.mp (hbd n)).1) hZ.neg hE
  have hmainv : A * (2 / (1 - r) ^ 3) + B * (1 / (1 - r) ^ 2) + C * (1 / (1 - r)) =
      1 / 3 - s + s ^ 2 / 6 := by
    simp only [A, B, C]
    rw [← hsdef, hδs]
    field_simp
    ring
  have hSZv : SZ = 2 * (2 - s) + (2 - s) ^ 2 + 2 / 9 * (2 - s) ^ 4 := by
    simp only [SZ]
    rw [← hsdef, hδs]
    field_simp
  rw [hmainv] at hup hlo
  rw [hSZv] at hup hlo
  have hq : (2 - s) ^ 4 ≤ 16 := by
    have : 2 - s ≤ 2 := by linarith
    have h0 : 0 ≤ 2 - s := by linarith
    calc (2 - s) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0 this 4
      _ = 16 := by norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem part4 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    0 ≤ value r - truncation r N ∧ value r - truncation r N ≤ tailBound r N := by
  have hv := value_summable r hr0 hr1
  have e : value r - truncation r N = ∑' i : ℕ, layer (i + N) r := by
    rw [value, truncation, ← hv.sum_add_tsum_nat_add N]; ring
  rw [e]
  refine ⟨tsum_nonneg fun i => layer_nonneg r hr0 hr1 _, ?_⟩
  have H0 := hs0 r hr0 hr1
  have H1 := hs1 r hr0 hr1
  have H2 := hs2 r hr0 hr1
  have hT : HasSum (fun i : ℕ => (((i + N : ℕ) : ℝ) + 1) ^ 2 * r ^ (i + N)) (tailBound r N) := by
    refine hasSum_congr' ((((H2.sub H1).add (H1.mul_left (2 * (N:ℝ)))).add
      (H0.mul_left ((N:ℝ) ^ 2))).mul_left (r ^ N)) (fun i => by push_cast; rw [pow_add]; ring) ?_
    rw [tailBound]
    have : (1:ℝ) - r ≠ 0 := by linarith
    field_simp
    ring
  exact hasSum_le (fun i => layer_le' r hr0 hr1 (i + N))
    ((summable_nat_add_iff N).mpr hv).hasSum hT

end OMA.P484075

theorem OMA.solution : type_of% @OMA.S_mo_484075.main := by
  intro r hr0 hr1
  refine ⟨OMA.P484075.summ r hr0 hr1, OMA.P484075.orig_eq r hr0 hr1, ?_,
    fun N => ?_, OMA.P484075.part5⟩
  · rw [OMA.P484075.orig_eq r hr0 hr1]; exact OMA.P484075.part3 r hr0 hr1
  · rw [OMA.P484075.orig_eq r hr0 hr1]; exact OMA.P484075.part4 r hr0 hr1 N

