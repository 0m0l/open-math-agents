import OMAStatements.S_mse_5120935

-- Problem: mse-5120935, Behavior of polynomial roots when removing a single term.
-- Credit: @Andyi955
--
-- Disproof of OMA.S_mse_5120935.main using an explicit counterexample family in P_n(1).
-- Fix r = 1/4 and the Blaschke factor B(z) = (z - 1/4) / (1 - z/4) = sum c_1(k) z^k.
-- For n >= 2400 and m = n / 16, let B(z)^m = sum c(m, k) z^k and let sigma(m, k) be the
-- (k+1)-th Cesaro mean of the partial sums of c(m, .). Set C_m = sum_{k>=1} sigma(m, k-1) r^k,
-- and define P^(n)(z) = z^n - C_m + sum_{k=1}^{n-1} sigma(m, k-1) z^k.
-- Then:
--   1. |sigma(m, k)| <= 1 (by Fejer averaging over N-th roots of unity) and |C_m| <= 1/3,
--      so P^(n) is monic of degree n with all lower coefficients bounded by 1.
--   2. On the open unit disk, H_m(z) := -C_m + sum_{k>=1} sigma(m, k-1) z^k satisfies
--      H_m(z) = (5/3) * sum_{j>=0} ((j+1)/(m+j+1)) * B(z)^(m+j+1), giving tight upper and
--      lower bounds via (1 - v)^2 J_m(v).
--   3. Every root w of P^(n) lies either inside |w - 1/4| < 10^(-5) or outside |w| > 0.95.
--   4. For every k in [4m, 5m), sigma(m, k-1) >= 1/2, so P_k = P^(n) - a_k z^k has no roots
--      in |z - 1/4| <= 4 * 10^(-4). Thus no root of P_k is within eps = 2 * 10^(-4) of any
--      inner root of P^(n), so every non-far root of P_k has |B(zeta)| >= 9/10.
--   5. The algebraic identity prod_{zeta in Z(P_k)} |B(zeta)| = |P_k(1/4)| / |(1/4)^n P_k(4)|
--      <= 6 * (1/4)^k forces at least n / 50 far roots for each k in [4m, 5m), yielding
--      farProportion (P^(n)) (1/5000) >= 1/2000 for all n >= 2400.

-- Note on this shortened version: the construction and the argument outlined in steps 1-5 above are
-- kept, except that the identity in step 5 is now used in the equivalent form
-- prod_{zeta in Z(P_k)} |B(zeta)| * |P_k(4)| = 4^n * |P_k(1/4)|.
--   Removed declarations: denom_ne_zero_of_norm_lt_four, normSq_denom_sub_num, norm_B_le_of_norm_le,
--     summable_cauchy_nonneg, summable_norm_c_mul_pow, summable_c, summable_nat_mul_abs_c,
--     summable_nat_mul_c, summable_abs_c1, summable_nat_mul_abs_c1, hasSum_quarter_succ,
--     sigma_eq_main_add_tail, norm_H_le, norm_H_ge, norm_multiset_prod_eq, multiset_pow_card_le_prod.
--   Added declarations: q4, dle, dpos, dnz, nB, norm_B_le, sn, sw, hasDerivAt_ps, norm_Jt, Qk, prodB,
--     mpc.
--   Rewritten declarations (statement or proof changed): B, c1, sigma, Cm, polyP (no longer split
--     on n < 2400), J (real coefficient, exponent j + m + 1), norm_B_eq_one_of_norm_eq_one,
--     norm_B_lt_one_of_norm_lt_one, one_le_norm_B_of_one_le_norm, norm_B_ge_of_norm_lt_one,
--     hasSum_c1_abs_two_pow, c_weighted_l1, abs_c_le, hasSum_c1_pow, tsum_c_pow, tsum_c_eq_one,
--     tsum_nat_mul_c1, tsum_c1_eq_one, tsum_nat_mul_c, sum_root_of_unity, abs_sigma_le_one,
--     abs_Cm_le, abs_aCoeff_le_one, sigma_ge_half, tsum_succ_mul_pow, hasDerivAt_H, hasDerivAt_J,
--     hasDerivAt_B, H_eq_J_B, norm_J_le, norm_J_ge, polyP_coeff_eq, polyP_boundedMonic,
--     polyP_eval_sub_H, polyP_root_loc, polyPk_no_root_near, polyPk_far_roots_ge, farProportion_ge.
--   Unchanged declarations: c, aCoeff, H, three_halves_pow_gt, OMA.disproof.

namespace OMA.P_mse_5120935

open Polynomial Filter Topology Complex
open scoped BigOperators

noncomputable section

-- ============================================================================
-- Section 1: Blaschke factor, Cauchy-product coefficients, and weighted l1 bound
-- ============================================================================

def B (z : ℂ) : ℂ := (z - 1 / 4) / (1 - 1 / 4 * z)

def c1 : ℕ → ℝ
  | 0 => -(1 / 4)
  | k + 1 => 15 / 16 * (1 / 4) ^ k

def c : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k => ∑ j ∈ Finset.range (k + 1), c m j * c1 (k - j)

def sigma (m k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), (1 - (i : ℝ) / (k + 1)) * c m i

def Cm (m : ℕ) : ℝ := ∑' k : ℕ, sigma m k * (1 / 4) ^ (k + 1)

def aCoeff (m : ℕ) : ℕ → ℝ
  | 0 => -Cm m
  | k + 1 => sigma m k

def polyP (n : ℕ) : ℂ[X] := X ^ n + ∑ j ∈ Finset.range n, C (aCoeff (n / 16) j : ℂ) * X ^ j

lemma q4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num

lemma dle (z : ℂ) : 1 - ‖z‖ / 4 ≤ ‖(1 : ℂ) - 1 / 4 * z‖ ∧ ‖(1 : ℂ) - 1 / 4 * z‖ ≤ 1 + ‖z‖ / 4 := by
  have h1 := norm_sub_norm_le (1 : ℂ) (1 / 4 * z)
  have h2 := norm_sub_le (1 : ℂ) (1 / 4 * z)
  rw [norm_one, norm_mul, q4] at h1 h2
  constructor <;> linarith

lemma dpos {z : ℂ} (hz : ‖z‖ < 4) : 0 < ‖(1 : ℂ) - 1 / 4 * z‖ := by linarith [(dle z).1]

lemma dnz {z : ℂ} (hz : ‖z‖ < 4) : (1 : ℂ) - 1 / 4 * z ≠ 0 := norm_pos_iff.1 (dpos hz)

lemma nB (z : ℂ) : ‖z - 1 / 4‖ ^ 2 = ‖z‖ ^ 2 - z.re / 2 + 1 / 16 ∧
    ‖1 - 1 / 4 * z‖ ^ 2 = 1 - z.re / 2 + ‖z‖ ^ 2 / 16 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im,
    div_ofNat_re, div_ofNat_im]
  constructor <;> ring

lemma norm_B_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖B z‖ = 1 := by
  rw [B, norm_div, div_eq_one_iff_eq (dpos (by linarith)).ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), (nB z).1, (nB z).2, hz]
  ring

lemma norm_B_lt_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖B z‖ < 1 := by
  rw [B, norm_div, div_lt_one (dpos (by linarith)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), (nB z).1, (nB z).2]
  nlinarith [norm_nonneg z]

lemma one_le_norm_B_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) (hz4 : z ≠ 4) : 1 ≤ ‖B z‖ := by
  rw [B, norm_div, one_le_div (norm_pos_iff.2 fun h => hz4 (by linear_combination -4 * h)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), (nB z).1, (nB z).2]
  nlinarith

lemma norm_B_ge_of_norm_lt_one {z : ℂ} (hz1 : ‖z‖ < 1) (hzr : 1 / 4 ≤ ‖z‖) :
    (‖z‖ - 1 / 4) / (1 - ‖z‖ / 4) ≤ ‖B z‖ := by
  rw [B, norm_div, div_le_div_iff₀ (by linarith) (dpos (by linarith)),
    ← sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (by linarith)),
    mul_pow, mul_pow, (nB z).1, (nB z).2]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 hz1.le) (by linarith : (0 : ℝ) ≤ 1 + ‖z‖))
    (sub_nonneg.2 (Complex.re_le_norm z))
  linarith

lemma norm_B_le {z : ℂ} (hz : ‖z‖ ≤ 95 / 100) : ‖B z‖ ≤ 32 / 33 := by
  rw [B, norm_div, div_le_iff₀ (dpos (by linarith)),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, (nB z).1, (nB z).2]
  linarith [mul_nonneg (sub_nonneg.2 hz) (norm_nonneg z), neg_le_of_abs_le (Complex.abs_re_le_norm z)]

-- Weighted l1 bound for c1 and c m at rho = 2

lemma hasSum_c1_abs_two_pow : HasSum (fun k : ℕ => |c1 k| * (2 : ℝ) ^ k) 4 := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [show (4 : ℝ) - ∑ i ∈ Finset.range 1, |c1 i| * 2 ^ i = 15 / 8 * 2 by norm_num [c1]]
  exact (hasSum_geometric_two.mul_left (15 / 8)).congr_fun fun k => by
    simp only [c1]
    rw [abs_of_pos (show (0 : ℝ) < 15 / 16 * (1 / 4) ^ k by positivity), pow_succ,
      show ((1 : ℝ) / 2) ^ k = (1 / 4) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    ring

lemma c_weighted_l1 (m : ℕ) :
    Summable (fun k => |c m k| * (2 : ℝ) ^ k) ∧ ∑' k, |c m k| * (2 : ℝ) ^ k ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero =>
    have h0 : ∀ k, |c 0 k| * (2 : ℝ) ^ k = if k = 0 then 1 else 0 := fun k => by
      cases k <;> simp [c]
    simp_rw [h0]
    exact ⟨(hasSum_ite_eq 0 1).summable, by rw [tsum_ite_eq]; norm_num⟩
  | succ m ih =>
    have hc := hasSum_c1_abs_two_pow
    have hs := hasSum_sum_range_mul_of_summable_norm (f := fun k => |c m k| * (2 : ℝ) ^ k)
      (g := fun k => |c1 k| * (2 : ℝ) ^ k) ih.1.abs hc.summable.abs
    have hd : ∀ k, |c (m + 1) k| * (2 : ℝ) ^ k ≤
        ∑ j ∈ Finset.range (k + 1), |c m j| * 2 ^ j * (|c1 (k - j)| * 2 ^ (k - j)) := fun k => by
      calc |c (m + 1) k| * (2 : ℝ) ^ k ≤ (∑ j ∈ Finset.range (k + 1), |c m j * c1 (k - j)|) * 2 ^ k :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj => ?_
          rw [abs_mul, ← pow_mul_pow_sub 2 (Finset.mem_range_succ_iff.1 hj)]; ring
    refine ⟨hs.summable.of_nonneg_of_le (fun k => by positivity) hd,
      (Summable.tsum_le_tsum hd (hs.summable.of_nonneg_of_le (fun k => by positivity) hd)
        hs.summable).trans ?_⟩
    rw [hs.tsum_eq, hc.tsum_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right ih.2 (by norm_num)

lemma abs_c_le (m k : ℕ) : |c m k| ≤ (4 : ℝ) ^ m / 2 ^ k := by
  rw [le_div_iff₀ (by positivity)]
  exact ((c_weighted_l1 m).1.le_tsum k fun j _ => by positivity).trans (c_weighted_l1 m).2

lemma sn {f : ℕ → ℝ} (h : Summable fun k => |f k| * (2 : ℝ) ^ k) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Summable (fun k => ‖(f k : ℂ) * z ^ k‖) :=
  h.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow]; gcongr

lemma sw {f : ℕ → ℝ} (h : Summable fun k => |f k| * (2 : ℝ) ^ k) :
    Summable (fun k : ℕ => ‖(k : ℝ) * f k‖) ∧ Summable fun k => ‖f k‖ :=
  ⟨h.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) (abs_nonneg _),
  h.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))⟩

lemma hasSum_c1_pow {z : ℂ} (hz : ‖z‖ ≤ 2) :
    HasSum (fun k : ℕ => (c1 k : ℂ) * z ^ k) (B z) := by
  have hd := dnz (z := z) (by linarith)
  have h4 : (4 : ℂ) - z ≠ 0 := fun h => hd (by linear_combination h / 4)
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [show B z - ∑ i ∈ Finset.range 1, (c1 i : ℂ) * z ^ i = 15 / 16 * z * (1 - 1 / 4 * z)⁻¹ by
    simp only [Finset.sum_range_one, c1, B, pow_zero, mul_one]; push_cast; field_simp; ring]
  exact ((hasSum_geometric_of_norm_lt_one (show ‖1 / 4 * z‖ < 1 by
    rw [norm_mul, q4]; linarith)).mul_left (15 / 16 * z)).congr_fun fun k => by
      simp only [c1]; push_cast; ring

lemma tsum_c_pow (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ∑' k : ℕ, (c m k : ℂ) * z ^ k = B z ^ m := by
  induction m with
  | zero => rw [tsum_eq_single 0 fun k hk => by cases k <;> simp_all [c]]; simp [c]
  | succ m ih =>
    rw [pow_succ, ← ih, ← (hasSum_c1_pow hz).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (sn (c_weighted_l1 m).1 hz)
        (sn hasSum_c1_abs_two_pow.summable hz)]
    congr 1; ext k
    simp only [c, ofReal_sum, ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← pow_mul_pow_sub z (Finset.mem_range_succ_iff.1 hj)]; ring

lemma tsum_c_eq_one (m : ℕ) : ∑' k : ℕ, c m k = 1 := by
  have h := tsum_c_pow m (z := 1) (by norm_num)
  simp only [one_pow, mul_one, show B 1 = 1 by norm_num [B]] at h
  exact_mod_cast h

lemma tsum_nat_mul_c1 : ∑' k : ℕ, (k : ℝ) * c1 k = 5 / 3 := by
  refine ((hasSum_nat_add_iff' 1).1 ?_).tsum_eq
  rw [show (5 / 3 : ℝ) - ∑ i ∈ Finset.range 1, (i : ℝ) * c1 i =
    15 / 16 * ((1 / 4) / (1 - 1 / 4) ^ 2 + (1 - 1 / 4)⁻¹) by norm_num [c1]]
  exact ((hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)).add
    (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))).mul_left (15 / 16)
    |>.congr_fun fun k => by simp only [c1]; push_cast; ring

lemma tsum_c1_eq_one : ∑' k : ℕ, c1 k = 1 := by
  have h := (hasSum_c1_pow (z := 1) (by norm_num)).tsum_eq
  simp only [one_pow, mul_one, show B 1 = 1 by norm_num [B]] at h
  exact_mod_cast h

lemma tsum_nat_mul_c (m : ℕ) : ∑' k : ℕ, (k : ℝ) * c m k = 5 / 3 * m := by
  induction m with
  | zero => simp [show ∀ k : ℕ, (k : ℝ) * c 0 k = 0 from fun k => by cases k <;> simp [c]]
  | succ m ih =>
    have hc := sw hasSum_c1_abs_two_pow.summable
    have hm := sw (c_weighted_l1 m).1
    have h := (hasSum_sum_range_mul_of_summable_norm hm.1 hc.2).add
      (hasSum_sum_range_mul_of_summable_norm hm.2 hc.1)
    rw [ih, tsum_c_eq_one, tsum_c1_eq_one, tsum_nat_mul_c1] at h
    convert h.tsum_eq using 1
    · congr 1; ext k
      rw [c, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Finset.mem_range_succ_iff.1 hj)]; ring
    · push_cast; ring

-- ============================================================================
-- Section 2: Fejer bound |sigma m k| <= 1, |Cm m| <= 1/3, and sigma m k >= 1/2
-- ============================================================================

lemma sum_root_of_unity {ω : ℂ} {N : ℕ} (hp : IsPrimitiveRoot ω N) (d : ℤ) :
    ∑ t ∈ Finset.range N, (ω ^ t) ^ d = if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have e : ∀ t : ℕ, (ω ^ t) ^ d = (ω ^ d) ^ t := fun t => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp_rw [e]
  split_ifs with h
  · simp [(hp.zpow_eq_one_iff_dvd d).2 h]
  · rw [geom_sum_eq (mt (hp.zpow_eq_one_iff_dvd d).1 h), ← e, hp.pow_eq_one, one_zpow, sub_self, zero_div]

lemma abs_sigma_le_one (m k : ℕ) : |sigma m k| ≤ 1 := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * 4 ^ m) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set N := n + 2 * k + 2 with hN'
  have hN : 0 < N := by omega
  obtain ⟨ω, hp⟩ : ∃ ω, IsPrimitiveRoot ω N := ⟨_, isPrimitiveRoot_exp N hN.ne'⟩
  have hω1 : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hp.pow_eq_one hN.ne'
  have hω : ∀ t, ‖ω ^ t‖ = 1 := fun t => by rw [norm_pow, hω1, one_pow]
  have hx : ∀ t, ω ^ t ≠ 0 := fun t => pow_ne_zero _ (hp.ne_zero hN.ne')
  let w : ℕ → ℝ := fun t => ‖∑ u ∈ Finset.range (k + 1), (ω ^ t) ^ u‖ ^ 2 / (N * (k + 1))
  let M : ℕ → ℂ := fun i => ∑ t ∈ Finset.range N, (ω ^ t) ^ i * w t
  have hd : ∀ i u v : ℕ, i < N - k → u < k + 1 → v < k + 1 → ((N : ℤ) ∣ i + u - v ↔ v = i + u) :=
    fun i u v hi hu hv => ⟨fun h => by
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩); omega,
      fun h => ⟨0, by omega⟩⟩
  have hMi : ∀ i, i < N - k → M i = ((k + 1 - i : ℕ) : ℂ) / (k + 1) := fun i hi => by
    have e : ∀ t, (ω ^ t) ^ i * (w t : ℂ) = (∑ u ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (k + 1),
        (ω ^ t) ^ ((i : ℤ) + u - v)) / (N * (k + 1)) := fun t => by
      simp only [w]; push_cast
      rw [← mul_conj', map_sum, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_pow, ← inv_eq_conj (hω t), zpow_sub₀ (hx t), zpow_add₀ (hx t)]
      simp only [zpow_natCast, inv_pow]; ring
    have e2 : ∀ u ∈ Finset.range (k + 1), ∑ t ∈ Finset.range N, ∑ v ∈ Finset.range (k + 1),
        (ω ^ t) ^ ((i : ℤ) + u - v) = if i + u ∈ Finset.range (k + 1) then (N : ℂ) else 0 :=
      fun u hu => by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun v hv => (sum_root_of_unity hp _).trans
          (if_congr (hd i u v hi (Finset.mem_range.1 hu) (Finset.mem_range.1 hv)) rfl rfl),
          Finset.sum_ite_eq']
    simp only [M, e, ← Finset.sum_div]
    rw [Finset.sum_comm, Finset.sum_congr rfl e2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, show (Finset.range (k + 1)).filter
        (fun u => i + u ∈ Finset.range (k + 1)) = Finset.range (k + 1 - i) by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range,
      mul_comm (N : ℂ), mul_div_mul_right _ _ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]
  have hw0 : ∀ t, 0 ≤ w t := fun t => by positivity
  have hw1 : ∑ t ∈ Finset.range N, w t = 1 := by
    have h := hMi 0 (by omega)
    simp only [M, pow_zero, one_mul, Nat.sub_zero, Nat.cast_succ] at h
    rw [div_self (by exact_mod_cast k.succ_ne_zero)] at h
    exact_mod_cast h
  have key : ∀ a : ℕ → ℂ, (∀ t, ‖a t‖ ≤ 1) → ‖∑ t ∈ Finset.range N, a t * w t‖ ≤ 1 := fun a ha =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hw0 t)]
      exact mul_le_of_le_one_left (hw0 t) (ha t)).trans_eq hw1)
  have hb : ∀ i, ‖(c m i : ℂ) * M i‖ ≤ 4 ^ m * (1 / 2) ^ i := fun i => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, one_div_pow, ← div_eq_mul_one_div]
    exact (mul_le_of_le_one_right (abs_nonneg _) (key _ fun t => by rw [norm_pow, hω, one_pow])).trans
      (abs_c_le m i)
  have hcs : Summable fun i => (c m i : ℂ) * M i := (summable_geometric_two.mul_left _).of_norm_bounded hb
  have hSN : ∑ t ∈ Finset.range N, B (ω ^ t) ^ m * w t = ∑' i, (c m i : ℂ) * M i := by
    have h2 : ∀ t, ‖ω ^ t‖ ≤ 2 := fun t => by rw [hω]; norm_num
    simp_rw [← tsum_c_pow m (h2 _), ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun t _ => ((sn (c_weighted_l1 m).1 (h2 t)).of_norm).mul_right _]
    congr 1; ext i
    simp only [M, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hhead : ∑ i ∈ Finset.range (N - k), (c m i : ℂ) * M i = sigma m k := by
    rw [← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ N - k by omega))]
    · simp only [sigma, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_one, ofReal_div, ofReal_add,
        ofReal_natCast]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hMi i (by omega), Nat.cast_sub hi.le]
      have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      push_cast; field_simp
    · intro i hi hi'
      rw [Finset.mem_range] at hi hi'
      rw [hMi i hi, Nat.sub_eq_zero_of_le (by omega)]; simp
  have h1 : ‖∑ t ∈ Finset.range N, B (ω ^ t) ^ m * w t‖ ≤ 1 := key _ fun t => by
    rw [norm_pow, norm_B_eq_one_of_norm_eq_one (hω t), one_pow]
  rw [hSN, ← hcs.sum_add_tsum_nat_add (N - k), hhead] at h1
  have h2 := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (4 ^ m * (1 / 2) ^ (N - k)))
    fun j => (hb (j + (N - k))).trans_eq (by ring)
  have h3 := norm_sub_le ((sigma m k : ℂ) + ∑' j, (c m (j + (N - k)) : ℂ) * M (j + (N - k)))
    (∑' j, (c m (j + (N - k)) : ℂ) * M (j + (N - k)))
  rw [add_sub_cancel_right, norm_real] at h3
  have h4 := (lt_div_iff₀ (by positivity)).1 hn
  have h5 : (1 / 2 : ℝ) ^ (N - k) ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * 4 ^ m)
  exact h3.trans_lt (by linarith)

lemma abs_Cm_le (m : ℕ) : |Cm m| ≤ 1 / 3 := by
  have := tsum_of_norm_bounded (f := fun k => sigma m k * (1 / 4 : ℝ) ^ (k + 1))
    ((hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4))
    fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 4) ^ (k + 1) by positivity), pow_succ']
      exact mul_le_of_le_one_left (by positivity) (abs_sigma_le_one m k)
  exact this.trans_eq (by norm_num)

lemma abs_aCoeff_le_one (m j : ℕ) : |aCoeff m j| ≤ 1 := by
  rcases j with _ | k
  · simp only [aCoeff, abs_neg]; linarith [abs_Cm_le m]
  · exact abs_sigma_le_one m k

lemma sigma_ge_half (m k : ℕ) (hm : 4 ≤ m) (hk : 4 * m ≤ k + 1) :
    (1 / 2 : ℝ) ≤ sigma m k := by
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have hk1 := hk0.ne'
  have h1 := (sw (c_weighted_l1 m).1).2.of_norm.hasSum
  have h2 := (sw (c_weighted_l1 m).1).1.of_norm.hasSum
  rw [tsum_c_eq_one] at h1
  rw [tsum_nat_mul_c] at h2
  have hg := h1.sub (h2.div_const (k + 1))
  have hsplit := hg.summable.sum_add_tsum_nat_add (k + 1)
  rw [hg.tsum_eq] at hsplit
  have hT := tsum_of_norm_bounded ((hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_left ((1 / 4) ^ m))
    (f := fun j => c m (j + (k + 1)) - ((j + (k + 1) : ℕ) : ℝ) * c m (j + (k + 1)) / (k + 1))
    fun j => by
      have e : c m (j + (k + 1)) - ((j + (k + 1) : ℕ) : ℝ) * c m (j + (k + 1)) / (k + 1) =
          -(j / (k + 1) * c m (j + (k + 1))) := by push_cast; field_simp; ring
      have h2 : (4 : ℝ) ^ m / 2 ^ (j + (k + 1)) ≤ (1 / 4) ^ m * (1 / 2) ^ j := by
        rw [div_le_iff₀ (by positivity), show (4 : ℝ) ^ m = (1 / 4) ^ m * (1 / 2) ^ j * (16 ^ m * 2 ^ j) by
          rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]; norm_num]
        gcongr
        calc (16 : ℝ) ^ m * 2 ^ j = 2 ^ (4 * m + j) := by rw [pow_add, pow_mul]; norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [e, norm_neg, norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ j / (k + 1) by positivity),
        Real.norm_eq_abs]
      calc (j : ℝ) / (k + 1) * |c m (j + (k + 1))| ≤ j * ((1 / 4) ^ m * (1 / 2) ^ j) :=
            mul_le_mul (div_le_self (Nat.cast_nonneg j) (by linarith)) ((abs_c_le m _).trans h2)
              (abs_nonneg _) (Nat.cast_nonneg j)
        _ = _ := by ring
  have e : sigma m k + ∑' j, (c m (j + (k + 1)) - ((j + (k + 1) : ℕ) : ℝ) * c m (j + (k + 1)) / (k + 1))
      = 1 - 5 / 3 * m / (k + 1) := by
    rw [← hsplit, sigma]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num, Real.norm_eq_abs] at hT
  have h4 : (1 / 4 : ℝ) ^ m ≤ (1 / 4) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h5 : 5 / 3 * (m : ℝ) / (k + 1) ≤ 5 / 12 := by
    have : (4 : ℝ) * m ≤ k + 1 := by exact_mod_cast hk
    rw [div_le_iff₀ hk0]; linarith
  linarith [(abs_le.1 hT).2]

-- ============================================================================
-- Section 3: Exact identity H m z = (5/3) * J m (B z) and upper/lower bounds
-- ============================================================================

def H (m : ℕ) (z : ℂ) : ℂ := -(Cm m : ℂ) + ∑' k : ℕ, (sigma m k : ℂ) * z ^ (k + 1)

def J (m : ℕ) (v : ℂ) : ℂ := ∑' j : ℕ, (((j + 1) / (j + m + 1) : ℝ) : ℂ) * v ^ (j + m + 1)

lemma tsum_succ_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' j : ℕ, ((j : ℂ) + 1) * z ^ j = 1 / (1 - z) ^ 2 := by
  have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hz
  convert ((hasSum_coe_mul_geometric_of_norm_lt_one hz).add (hasSum_geometric_of_norm_lt_one hz)).tsum_eq
    using 1
  · congr 1; ext j; ring
  · field_simp; ring

lemma hasDerivAt_ps (p : ℕ) (b : ℕ → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => ∑' k, b k * w ^ (k + p + 1))
      (∑' k, b k * ((k + p + 1 : ℕ) * z ^ (k + p))) z := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  have h0 : 0 < ρ := (norm_nonneg z).trans_lt h1
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k w => b k * w ^ (k + p + 1))
    (g' := fun k w => b k * ((k + p + 1 : ℕ) * w ^ (k + p)))
    (t := Metric.ball 0 ρ) (y₀ := 0) ((summable_nat_add_iff p).2
      ((hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg h0.le])).summable.add
        (summable_geometric_of_lt_one h0.le h2))) Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
    (fun k y _ => ?_) (fun k y hy => ?_) (Metric.mem_ball_self h0) (by simp) (mem_ball_zero_iff.2 h1)
  · simpa using (hasDerivAt_pow (k + p + 1) y).const_mul (b k)
  · have hy' : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 hy).le
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    push_cast
    calc _ ≤ 1 * (((k : ℝ) + p + 1) * ρ ^ (k + p)) := by gcongr; exact hb k
      _ = _ := by ring

lemma hasDerivAt_H (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (H m) (B z ^ m / (1 - z) ^ 2) z := by
  have h := hasDerivAt_ps 0 (fun k => (sigma m k : ℂ))
    (fun k => (norm_real _).trans_le (abs_sigma_le_one m k)) hz
  simp only [add_zero, Nat.cast_add, Nat.cast_one] at h
  have h2 : Summable fun j : ℕ => ‖((j : ℂ) + 1) * z ^ j‖ :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖z‖) (by rwa [norm_norm])).summable.add
      (summable_geometric_of_lt_one (norm_nonneg _) hz)).congr fun j => by
        rw [norm_mul, norm_pow, show ‖(j : ℂ) + 1‖ = j + 1 by exact_mod_cast Complex.norm_natCast (j + 1)]
        ring
  refine (h.const_add (-(Cm m : ℂ))).congr_deriv ?_
  rw [div_eq_mul_one_div (B z ^ m), ← tsum_succ_mul_pow hz, ← tsum_c_pow m (by linarith),
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (sn (c_weighted_l1 m).1 (by linarith)) h2]
  congr 1; ext k
  simp only [sigma, ofReal_sum, ofReal_mul, ofReal_sub, ofReal_one, ofReal_div, ofReal_add,
    ofReal_natCast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range_succ_iff.1 hi
  have hk0 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [← pow_mul_pow_sub z hi', Nat.cast_sub hi']
  field_simp; ring

lemma hasDerivAt_J (m : ℕ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasDerivAt (J m) (v ^ m / (1 - v) ^ 2) v := by
  refine (hasDerivAt_ps m (fun j => (((j + 1) / (j + m + 1) : ℝ) : ℂ)) (fun j => ?_) hv).congr_deriv ?_
  · show ‖((((j : ℝ) + 1) / (j + m + 1) : ℝ) : ℂ)‖ ≤ 1
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by positivity)
  · rw [div_eq_mul_one_div (v ^ m), ← tsum_succ_mul_pow hv, ← tsum_mul_left]
    congr 1; ext j
    have : (j : ℂ) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + m)
    rw [pow_add]; push_cast; field_simp

lemma hasDerivAt_B {z : ℂ} (hz : ‖z‖ < 4) :
    HasDerivAt B (15 / 16 / (1 - 1 / 4 * z) ^ 2) z :=
  (((hasDerivAt_id z).sub_const (1 / 4 : ℂ)).div (((hasDerivAt_id z).const_mul (1 / 4 : ℂ)).const_sub 1)
    (dnz hz)).congr_deriv (by simp only [id]; ring)

lemma H_eq_J_B (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    H m z = 5 / 3 * J m (B z) := by
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun w => H m w - 5 / 3 * J m (B w)) 0 w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 := dnz (z := w) (by linarith)
    have h4 : (4 : ℂ) - w ≠ 0 := fun h => h1 (by linear_combination h / 4)
    have h2 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hw
    exact ((hasDerivAt_H m hw).sub (((hasDerivAt_J m (norm_B_lt_one_of_norm_lt_one hw)).comp w
      (hasDerivAt_B (by linarith))).const_mul (5 / 3))).congr_deriv (by
        rw [show (1 : ℂ) - B w = 5 / 4 * (1 - w) / (1 - 1 / 4 * w) by rw [B]; field_simp; ring]
        field_simp; ring)
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv)
    (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 (by norm_num : ‖(1 / 4 : ℂ)‖ < 1))
  rw [show H m (1 / 4) = 0 by rw [H, Cm, ofReal_tsum]; push_cast; ring,
    show B (1 / 4) = 0 by simp [B], show J m 0 = 0 by simp [J]] at this
  exact sub_eq_zero.1 (this.trans (by ring))

lemma norm_Jt (m j : ℕ) (v : ℂ) :
    ‖(((j + 1) / (j + m + 1) : ℝ) : ℂ) * v ^ (j + m + 1)‖ ≤ ‖v‖ ^ (m + 1) * ‖v‖ ^ j := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
    show j + m + 1 = (m + 1) + j by ring, pow_add ‖v‖ (m + 1) j]
  exact mul_le_of_le_one_left (by positivity)
    (div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by positivity))

lemma norm_J_le (m : ℕ) {v : ℂ} (hv : ‖v‖ < 1) :
    ‖J m v‖ ≤ ‖v‖ ^ (m + 1) * (1 - ‖v‖)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg v) hv).mul_left _) (norm_Jt m · v)

lemma norm_J_ge (m : ℕ) (hm : 150 ≤ m) {v : ℂ} (hv : ‖v‖ ≤ 32 / 33) :
    ‖v‖ ^ (m + 1) / (m + 1) ≤ 8 * ‖J m v‖ := by
  have hv1 : ‖v‖ < 1 := by linarith
  have hm' : (150 : ℝ) ≤ m := by exact_mod_cast hm
  set A := ‖v‖ ^ (m + 1) / (m + 1) with hAdef
  have hA : 0 ≤ A := by positivity
  set a : ℕ → ℝ := fun j => (j + 1) / (j + m + 1) with ha
  set f : ℕ → ℂ := fun j => (a j : ℂ) * v ^ (j + m + 1) with hf'
  have hf : HasSum f (J m v) :=
    (((summable_geometric_of_lt_one (norm_nonneg v) hv1).mul_left _).of_norm_bounded
      (norm_Jt m · v)).hasSum
  have hS := ((((hasSum_nat_add_iff' 2).2 hf).sub (((hasSum_nat_add_iff' 1).2 hf).mul_left (2 * v))).add
    (hf.mul_left (v ^ 2)))
  have hT := tsum_of_norm_bounded (f := fun j => f (j + 2) - 2 * v * f (j + 1) + v ^ 2 * f j)
    ((hasSum_geometric_of_lt_one (norm_nonneg v) hv1).mul_left (A / 76 * ‖v‖ ^ 2)) fun j => by
      have e1 : a (j + 2) - 2 * a (j + 1) + a j =
          -(2 * m / ((j + m + 1) * (j + m + 2) * (j + m + 3))) := by
        have h1 : (j : ℝ) + m + 1 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 1 + m + 1 ≠ 0 := by positivity
        have h3 : (j : ℝ) + 2 + m + 1 ≠ 0 := by positivity
        have h4 : (j : ℝ) + m + 2 ≠ 0 := by positivity
        have h5 : (j : ℝ) + m + 3 ≠ 0 := by positivity
        simp only [ha]; push_cast; field_simp; ring
      have e : f (j + 2) - 2 * v * f (j + 1) + v ^ 2 * f j =
          ((a (j + 2) - 2 * a (j + 1) + a j : ℝ) : ℂ) * v ^ (j + m + 3) := by
        simp only [hf']; push_cast; ring
      have hn : 2 * m * (76 * (m + 1)) ≤ (j + m + 1) * (j + m + 2) * (j + m + 3) :=
        calc 2 * m * (76 * (m + 1)) ≤ (m + 1) * (m + 2) * (m + 3) := by
              nlinarith [Nat.mul_le_mul_right (m * m) hm, Nat.mul_le_mul_right m hm]
          _ ≤ _ := by gcongr <;> omega
      have hc : 2 * (m : ℝ) / ((j + m + 1) * (j + m + 2) * (j + m + 3)) ≤ 1 / (76 * (m + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 * m * (76 * (m + 1)) : ℝ) ≤ (j + m + 1) * (j + m + 2) * (j + m + 3) := by
          exact_mod_cast hn
        linarith
      rw [e, e1, norm_mul, norm_real, norm_neg, Real.norm_of_nonneg (by positivity), norm_pow,
        show ‖v‖ ^ (j + m + 3) = ‖v‖ ^ (m + 1) * ‖v‖ ^ 2 * ‖v‖ ^ j by ring]
      calc _ ≤ 1 / (76 * (m + 1)) * (‖v‖ ^ (m + 1) * ‖v‖ ^ 2 * ‖v‖ ^ j) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by rw [hAdef, one_div, mul_inv]; ring
  rw [hS.tsum_eq] at hT
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hT
  have h0 : ‖f 0‖ = A := by
    simp only [hf', ha, Nat.cast_zero, zero_add]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_pow, hAdef]; ring
  have h1 : ‖f 1 - 2 * v * f 0‖ ≤ A / 76 := by
    have e : f 1 - 2 * v * f 0 = ((-(2 / ((m + 1) * (m + 2))) : ℝ) : ℂ) * v ^ (m + 2) := by
      have : a 1 - 2 * a 0 = -(2 / ((m + 1) * (m + 2))) := by
        have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (1 : ℝ) + m + 1 ≠ 0 := by positivity
        simp only [ha]; push_cast; field_simp; ring
      rw [← this]; simp only [hf']; push_cast; ring
    rw [e, norm_mul, norm_real, norm_neg, Real.norm_of_nonneg (by positivity), norm_pow]
    have : 2 * ‖v‖ / (m + 2) ≤ 1 / 76 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    calc _ = A * (2 * ‖v‖ / (m + 2)) := by rw [hAdef, pow_succ]; field_simp
      _ ≤ A * (1 / 76) := mul_le_mul_of_nonneg_left this hA
      _ = A / 76 := by ring
  have hq : ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ ≤ 33 :=
    (mul_le_mul (pow_le_one₀ (norm_nonneg v) hv1.le)
      (by rw [inv_le_comm₀ (by linarith) (by norm_num), show (33 : ℝ)⁻¹ = 1 / 33 by norm_num]; linarith)
      (inv_nonneg.2 (by linarith)) zero_le_one).trans_eq (one_mul 33)
  have h4 : ‖(1 - v) ^ 2 * J m v‖ ≤ 4 * ‖J m v‖ := by
    rw [norm_mul, norm_pow]
    have : ‖1 - v‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (by norm_num))
      (norm_nonneg _)
  have key : f 0 = (1 - v) ^ 2 * J m v -
      (J m v - (f 0 + f 1) - 2 * v * (J m v - f 0) + v ^ 2 * J m v) - (f 1 - 2 * v * f 0) := by ring
  have hs1 := norm_sub_le ((1 - v) ^ 2 * J m v -
    (J m v - (f 0 + f 1) - 2 * v * (J m v - f 0) + v ^ 2 * J m v)) (f 1 - 2 * v * f 0)
  have hs2 := norm_sub_le ((1 - v) ^ 2 * J m v)
    (J m v - (f 0 + f 1) - 2 * v * (J m v - f 0) + v ^ 2 * J m v)
  rw [← key, h0] at hs1
  linarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ A / 76), norm_nonneg (J m v)]

-- ============================================================================
-- Section 4: Polynomial properties, root localization, and algebraic disproof
-- ============================================================================

lemma polyP_coeff_eq {n j : ℕ} (hj : j < n) : (polyP n).coeff j = (aCoeff (n / 16) j : ℂ) := by
  simp [polyP, coeff_X_pow, finsetSum_coeff, hj.ne, hj]

lemma polyP_boundedMonic (n : ℕ) : OMA.S_mse_5120935.BoundedMonic n 1 (polyP n) := by
  have hd : (∑ j ∈ Finset.range n, C (aCoeff (n / 16) j : ℂ) * X ^ j).degree < (X ^ n : ℂ[X]).degree := by
    rw [degree_X_pow]
    exact (degree_lt_iff_coeff_zero _ _).2 fun k hk => by
      simp [finsetSum_coeff, not_lt.2 hk]
  exact ⟨(monic_X_pow n).add_of_left hd, by rw [polyP, natDegree_add_eq_left_of_degree_lt hd,
    natDegree_X_pow], fun j hj => by rw [polyP_coeff_eq hj, norm_real]; exact abs_aCoeff_le_one _ _⟩

lemma Qk {n k : ℕ} (hk : k < n) : (polyP n - C ((polyP n).coeff k) * X ^ k).Monic ∧
    (polyP n - C ((polyP n).coeff k) * X ^ k).natDegree = n := by
  have h := polyP_boundedMonic n
  have hd : (C ((polyP n).coeff k) * X ^ k).degree < (polyP n).degree := by
    rw [degree_eq_natDegree h.1.ne_zero, h.2.1]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hk)
  exact ⟨h.1.sub_of_left hd, (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hd)).trans h.2.1⟩

lemma polyP_eval_sub_H {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(polyP n).eval z - H (n / 16) z‖ ≤ 2 * (‖z‖ ^ n * (1 - ‖z‖)⁻¹) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hs : Summable fun k => (sigma ((n + 1) / 16) k : ℂ) * z ^ (k + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded fun k => by
      rw [norm_mul, norm_real, norm_pow, pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (abs_sigma_le_one _ k)).trans
        (mul_le_of_le_one_right (by positivity) hz.le)
  have e : (polyP (n + 1)).eval z - H ((n + 1) / 16) z =
      z ^ (n + 1) - ∑' j, (sigma ((n + 1) / 16) (j + n) : ℂ) * z ^ (j + n + 1) := by
    rw [polyP, H, ← hs.sum_add_tsum_nat_add n, eval_add, eval_finsetSum, Finset.sum_range_succ']
    simp only [eval_pow, eval_X, eval_mul, eval_C, aCoeff, pow_zero, mul_one, ofReal_neg]
    ring
  have ht := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (n + 1)))
    fun j => show ‖(sigma ((n + 1) / 16) (j + n) : ℂ) * z ^ (j + n + 1)‖ ≤ ‖z‖ ^ (n + 1) * ‖z‖ ^ j by
      rw [norm_mul, norm_real, norm_pow, show j + n + 1 = n + 1 + j by ring, pow_add]
      exact mul_le_of_le_one_left (by positivity) (abs_sigma_le_one _ _)
  have h1 : ‖z‖ ^ (n + 1) ≤ ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ :=
    le_mul_of_one_le_right (by positivity) ((one_le_inv₀ (by linarith)).2 (by linarith [norm_nonneg z]))
  rw [e]
  exact (norm_sub_le _ _).trans (by rw [norm_pow]; linarith)

lemma three_halves_pow_gt (m : ℕ) (hm : 150 ≤ m) :
    (100000000 : ℝ) * ((m : ℝ) + 1) < (3 / 2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    push_cast
    have hk' : (150 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith

lemma polyP_root_loc {n : ℕ} (hn : 2400 ≤ n) {w : ℂ} (hw : w ∈ (polyP n).roots) :
    ‖w - (1 / 4 : ℂ)‖ < 1 / 100000 ∨ (95 / 100 : ℝ) < ‖w‖ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  set m := n / 16 with hm'
  have hm : 150 ≤ m := by omega
  have hw1 : ‖w‖ < 1 := by linarith
  have hBb : (3 / 2 : ℝ) * ‖w‖ ^ 16 ≤ ‖B w‖ ∧ (6 / 1000000 : ℝ) ≤ ‖B w‖ := by
    rcases le_or_gt ‖w‖ (3 / 10) with h3 | h3
    · have : (6 / 1000000 : ℝ) ≤ ‖B w‖ := by
        rw [B, norm_div, le_div_iff₀ (dpos (by linarith))]; linarith [(dle w).2]
      exact ⟨((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) h3 16) (by norm_num)).trans
        (by norm_num)).trans this, this⟩
    have hg := norm_B_ge_of_norm_lt_one hw1 (by linarith)
    rcases le_or_gt ‖w‖ (4 / 5) with h4 | h4
    · have : (54 / 1000 : ℝ) ≤ (‖w‖ - 1 / 4) / (1 - ‖w‖ / 4) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      exact ⟨((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) h4 16) (by norm_num)).trans
        (by norm_num)).trans (this.trans hg), by linarith⟩
    · have : (68 / 100 : ℝ) ≤ (‖w‖ - 1 / 4) / (1 - ‖w‖ / 4) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      exact ⟨((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) h2 16) (by norm_num)).trans
        (by norm_num)).trans (this.trans hg), by linarith⟩
  have hJ := norm_J_ge m hm (norm_B_le h2)
  rw [div_le_iff₀ (by positivity)] at hJ
  have hH := polyP_eval_sub_H (n := n) (by omega) hw1
  rw [((mem_roots (polyP_boundedMonic n).1.ne_zero).1 hw).eq_zero, zero_sub, norm_neg, H_eq_J_B m hw1, norm_mul,
    show ‖(5 / 3 : ℂ)‖ = 5 / 3 by norm_num] at hH
  have hX : ‖w‖ ^ n * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ (16 * m) * 20 :=
    mul_le_mul (pow_le_pow_of_le_one (norm_nonneg w) hw1.le (Nat.mul_div_le n 16))
      (by rw [inv_le_comm₀ (by linarith) (by norm_num), show (20 : ℝ)⁻¹ = 1 / 20 by norm_num]; linarith)
      (inv_nonneg.2 (by linarith)) (by positivity)
  have hY : 6 / 1000000 * ((3 / 2) ^ m * ‖w‖ ^ (16 * m)) ≤ ‖B w‖ ^ (m + 1) := by
    rw [pow_succ', pow_mul, ← mul_pow]
    exact mul_le_mul hBb.2 (pow_le_pow_left₀ (by positivity) hBb.1 m) (by positivity) (by positivity)
  have hK := three_halves_pow_gt m hm
  have hpos : 0 < ‖B w‖ ^ (m + 1) := pow_pos (by linarith [hBb.2]) _
  have hJle : ‖J m (B w)‖ ≤ 24 * ‖w‖ ^ (16 * m) := by linarith
  linarith [mul_le_mul_of_nonneg_left hJle (by positivity : (0 : ℝ) ≤ 8 * (m + 1)),
    mul_le_mul_of_nonneg_right hK.le (by positivity : (0 : ℝ) ≤ ‖w‖ ^ (16 * m))]

lemma polyPk_no_root_near {n k : ℕ} (hn : 2400 ≤ n) (hk1 : 4 * (n / 16) ≤ k)
    (hk2 : k < 5 * (n / 16)) {ζ : ℂ}
    (hζ : ζ ∈ (polyP n - C ((polyP n).coeff k) * X ^ k).roots) :
    (1 / 2500 : ℝ) < ‖ζ - (1 / 4 : ℂ)‖ := by
  by_contra h
  push Not at h
  set m := n / 16 with hm'
  have hm : 150 ≤ m := by omega
  have hkn : k < n := by omega
  have hz1 := norm_sub_norm_le ζ (1 / 4)
  have hz2 := norm_sub_norm_le (1 / 4) ζ
  rw [q4] at hz1 hz2
  rw [norm_sub_rev] at hz2
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have heq : (polyP n).eval ζ = (polyP n).coeff k * ζ ^ k := by
    have := ((mem_roots (Qk hkn).1.ne_zero).1 hζ).eq_zero
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
    exact sub_eq_zero.1 this
  have hak : (1 / 2 : ℝ) ≤ ‖(polyP n).coeff k‖ := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [polyP_coeff_eq hkn, aCoeff, norm_real]
    exact (sigma_ge_half m j (by omega) (by omega)).trans (le_abs_self _)
  have hB : ‖B ζ‖ ≤ 45 / 100000 := by
    rw [B, norm_div, div_le_iff₀ (dpos (by linarith))]; linarith [(dle ζ).1]
  have hJ := norm_J_le m (norm_B_lt_one_of_norm_lt_one hζ1)
  have hE := polyP_eval_sub_H (n := n) (by omega) hζ1
  rw [H_eq_J_B m hζ1] at hE
  have hq : ‖B ζ‖ ^ (m + 1) * (1 - ‖B ζ‖)⁻¹ ≤ (45 / 100000) ^ m := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB m) (by linarith) (norm_nonneg _) (by positivity)
  have hr : ‖ζ‖ ^ n ≤ (45 / 100000) ^ m :=
    (pow_le_pow_of_le_one (norm_nonneg _) hζ1.le (Nat.mul_div_le n 16)).trans (by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (norm_nonneg _)
        (by linarith : ‖ζ‖ ≤ 2504 / 10000) 16).trans (by norm_num)) m)
  have hlow : (96 / 100000 : ℝ) ^ m ≤ ‖ζ‖ ^ k :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (96 / 100000 : ℝ) ≤ (2496 / 10000) ^ 5) m).trans_eq
      (pow_mul _ _ _).symm).trans ((pow_le_pow_left₀ (by norm_num) (by linarith) _).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hζ1.le hk2.le))
  have h10 : 10 * (45 / 100000 : ℝ) ^ m ≤ (96 / 100000) ^ m := by
    rw [show (96 / 100000 : ℝ) ^ m = (96 / 45) ^ m * (45 / 100000) ^ m by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (10 : ℝ) ≤ (96 / 45) ^ 4).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
  have hinv : (1 - ‖ζ‖)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num), show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]; linarith
  rw [heq] at hE
  have h5 := norm_sub_norm_le ((polyP n).coeff k * ζ ^ k) (5 / 3 * J m (B ζ))
  rw [norm_mul, norm_mul, show ‖(5 / 3 : ℂ)‖ = 5 / 3 by norm_num, norm_pow] at h5
  linarith [mul_le_mul_of_nonneg_right hak (pow_nonneg (norm_nonneg ζ) k),
    mul_le_mul hr hinv (inv_nonneg.2 (by linarith)) (by positivity),
    (by positivity : (0 : ℝ) < (45 / 100000) ^ m)]

lemma prodB (s : Multiset ℂ) (hs : ∀ ζ ∈ s, ζ ≠ 4) :
    (s.map fun ζ => ‖B ζ‖).prod * ‖(s.map ((4 : ℂ) - ·)).prod‖ =
      4 ^ Multiset.card s * ‖(s.map ((1 / 4 : ℂ) - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ‖B a‖ * ‖4 - a‖ = 4 * ‖1 / 4 - a‖ := by
      have h4 : (4 : ℂ) - a ≠ 0 := sub_ne_zero.2 (hs a (Multiset.mem_cons_self a s)).symm
      have h1 : (1 : ℂ) - 1 / 4 * a ≠ 0 := fun h => h4 (by linear_combination 4 * h)
      rw [← norm_mul, show B a * (4 - a) = -(4 * (1 / 4 - a)) by rw [B]; field_simp; ring, norm_neg,
        norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have ih := ih fun ζ h => hs ζ (Multiset.mem_cons_of_mem h)
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    linear_combination ‖B a‖ * ‖(4 : ℂ) - a‖ * ih +
      4 ^ Multiset.card s * ‖(s.map ((1 / 4 : ℂ) - ·)).prod‖ * ha

lemma mpc {s : Multiset ℂ} {f : ℂ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ s, b ≤ f x) :
    b ^ Multiset.card s ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hb _) (hb.trans ha)

open Classical in
lemma polyPk_far_roots_ge {n k : ℕ} (hn : 2400 ≤ n) (hk1 : 4 * (n / 16) ≤ k)
    (hk2 : k < 5 * (n / 16)) :
    n ≤ 50 * ((polyP n - C ((polyP n).coeff k) * X ^ k).roots.filter
      (OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000))).card := by
  set Q := polyP n - C ((polyP n).coeff k) * X ^ k
  have hkn : k < n := by omega
  obtain ⟨hQm, hQd⟩ := Qk hkn
  have hQc : Q.roots.card = n := by rw [← hQd, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
  have hev := (IsAlgClosed.splits Q).eval_eq_prod_roots_of_monic hQm
  have h4 : 2 / 3 * 4 ^ n ≤ ‖Q.eval 4‖ := by
    have hlead : Q.coeff n = 1 := hQd ▸ hQm.coeff_natDegree
    rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, hlead, one_mul]
    have : ‖∑ i ∈ Finset.range n, Q.coeff i * 4 ^ i‖ ≤ (4 ^ n - 1) / 3 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => (4 : ℝ) ^ i) fun i hi => ?_).trans_eq
        (by rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]; norm_num))
      rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
      refine mul_le_of_le_one_left (by positivity) ?_
      simp only [Q, coeff_sub, coeff_C_mul_X_pow]
      split_ifs with h
      · simp [h]
      · rw [sub_zero]; exact (polyP_boundedMonic n).2.2 i (Finset.mem_range.1 hi)
    have := norm_sub_le (∑ i ∈ Finset.range n, Q.coeff i * 4 ^ i + 4 ^ n) (∑ i ∈ Finset.range n, Q.coeff i * 4 ^ i)
    rw [add_sub_cancel_left, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num] at this
    linarith
  have h14 : ‖Q.eval (1 / 4)‖ ≤ 4 * (1 / 4) ^ k := by
    have h := polyP_eval_sub_H (n := n) (by omega) (z := 1 / 4) (by norm_num)
    rw [H_eq_J_B _ (by norm_num), show B (1 / 4) = 0 by simp [B], show J (n / 16) 0 = 0 by simp [J],
      mul_zero, sub_zero, q4, show ((1 : ℝ) - 1 / 4)⁻¹ = 4 / 3 by norm_num] at h
    simp only [Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hkn.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, q4]
    linarith [mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k) ((polyP_boundedMonic n).2.2 k hkn),
      (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k)]
  have hne4 : ∀ ζ ∈ Q.roots, ζ ≠ 4 := fun ζ hζ h => by
    have := ((mem_roots hQm.ne_zero).1 hζ).eq_zero
    rw [h] at this
    rw [this, norm_zero] at h4
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  have hP := prodB Q.roots hne4
  rw [← hev, ← hev, hQc] at hP
  have hBa : ∀ ζ ∈ Q.roots, (1 / 4 : ℝ) ^ 7 ≤ ‖B ζ‖ := fun ζ hζ => by
    rcases le_or_gt 1 ‖ζ‖ with h | h
    · exact (by norm_num : (1 / 4 : ℝ) ^ 7 ≤ 1).trans (one_le_norm_B_of_one_le_norm h (hne4 ζ hζ))
    · rw [B, norm_div, le_div_iff₀ (dpos (by linarith))]
      linarith [(dle ζ).2, polyPk_no_root_near hn hk1 hk2 hζ]
  have hBn : ∀ ζ ∈ Q.roots, ¬ OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000) ζ → (9 / 10 : ℝ) ≤ ‖B ζ‖ := by
    intro ζ hζ hnf
    dsimp [OMA.S_mse_5120935.IsFar] at hnf
    push Not at hnf
    obtain ⟨w, hw, hd⟩ := hnf
    have h1 := polyPk_no_root_near hn hk1 hk2 hζ
    have h2 := norm_sub_le_norm_sub_add_norm_sub ζ w (1 / 4)
    have h3 := norm_sub_norm_le w ζ
    rw [norm_sub_rev] at h3
    rcases polyP_root_loc hn hw with h | h
    · linarith
    rcases le_or_gt 1 ‖ζ‖ with h' | h'
    · exact (by norm_num : (9 / 10 : ℝ) ≤ 1).trans (one_le_norm_B_of_one_le_norm h' (hne4 ζ hζ))
    · refine le_trans ?_ (norm_B_ge_of_norm_lt_one h' (by linarith))
      rw [le_div_iff₀ (by linarith)]; linarith
  set F := (Q.roots.filter (OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000))).card
  set G := (Q.roots.filter fun ζ => ¬ OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000) ζ).card
  have hFG : F + G = n := by rw [← Multiset.card_add, Multiset.filter_add_not, hQc]
  have hlow : (1 / 4 : ℝ) ^ (7 * F) * (9 / 10) ^ G ≤ (Q.roots.map fun ζ => ‖B ζ‖).prod := by
    conv_rhs => rw [← Multiset.filter_add_not (OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000)) Q.roots]
    rw [Multiset.map_add, Multiset.prod_add]
    have hf := mpc (s := Q.roots.filter (OMA.S_mse_5120935.IsFar (polyP n) (1 / 5000)))
      (f := fun ζ => ‖B ζ‖) (by positivity) fun x hx => hBa x (Multiset.mem_of_mem_filter hx)
    rw [← pow_mul] at hf
    exact mul_le_mul hf (mpc (by norm_num) fun x hx => hBn x (Multiset.mem_of_mem_filter hx)
      (Multiset.mem_filter.1 hx).2) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hf)
  have hp0 : 0 ≤ (Q.roots.map fun ζ => ‖B ζ‖).prod := (by positivity : (0 : ℝ) ≤ _).trans hlow
  have hup : (Q.roots.map fun ζ => ‖B ζ‖).prod ≤ 6 * (1 / 4) ^ k := le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left h4 hp0, mul_le_mul_of_nonneg_left h14
      (by positivity : (0 : ℝ) ≤ 4 ^ n)] : _ * (4 : ℝ) ^ n ≤ _ * 4 ^ n) (by positivity)
  have h913 : (1 / 4 : ℝ) ^ G ≤ ((9 / 10) ^ G) ^ 13 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) G
  have hfin : (1 / 4 : ℝ) ^ (91 * F + G + 17) ≤ (1 / 4) ^ (13 * k) :=
    calc (1 / 4 : ℝ) ^ (91 * F + G + 17) = ((1 / 4) ^ (7 * F)) ^ 13 * (1 / 4) ^ G * (1 / 4) ^ 17 := by ring
      _ ≤ ((1 / 4) ^ (7 * F)) ^ 13 * ((9 / 10) ^ G) ^ 13 * (1 / 4) ^ 17 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h913 (by positivity)) (by positivity)
      _ = ((1 / 4) ^ (7 * F) * (9 / 10) ^ G) ^ 13 * (1 / 4) ^ 17 := by ring
      _ ≤ (6 * (1 / 4) ^ k) ^ 13 * (1 / 4) ^ 17 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hlow.trans hup) 13) (by positivity)
      _ ≤ (1 / 4) ^ (13 * k) := by
        rw [show (6 * (1 / 4 : ℝ) ^ k) ^ 13 * (1 / 4) ^ 17 = 6 ^ 13 * (1 / 4) ^ 17 * (1 / 4) ^ (13 * k) by ring]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 hfin
  omega

lemma farProportion_ge {n : ℕ} (hn : 2400 ≤ n) :
    (1 / 2000 : ℝ) ≤ OMA.S_mse_5120935.farProportion (polyP n) (1 / 5000) := by
  classical
  unfold OMA.S_mse_5120935.farProportion
  set P := polyP n
  have hdeg : P.natDegree = n := (polyP_boundedMonic n).2.1
  set S := OMA.S_mse_5120935.modRoots P
  set T := S.filter (OMA.S_mse_5120935.IsFar P (1 / 5000))
  have hS : S.card ≤ (n + 1) * n := by
    simp only [S, OMA.S_mse_5120935.modRoots, hdeg, Multiset.card_sum]
    exact (Finset.sum_le_sum fun k hk => (card_roots' _).trans ((natDegree_sub_le_iff_left
      ((natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range_succ_iff.1 hk))).2 hdeg.le)).trans_eq
      (by simp)
  have hT : n / 16 * n ≤ 50 * T.card := by
    calc n / 16 * n = ∑ _k ∈ Finset.Ico (4 * (n / 16)) (5 * (n / 16)), n := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
      _ ≤ ∑ k ∈ Finset.Ico (4 * (n / 16)) (5 * (n / 16)),
            50 * ((P - C (P.coeff k) * X ^ k).roots.filter (OMA.S_mse_5120935.IsFar P (1 / 5000))).card :=
          Finset.sum_le_sum fun k hk => polyPk_far_roots_ge hn (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
      _ ≤ 50 * T.card := by
          rw [← Finset.mul_sum]
          gcongr
          have hfs : ∀ (s : Finset ℕ) (f : ℕ → Multiset ℂ),
              ((∑ k ∈ s, f k).filter (OMA.S_mse_5120935.IsFar P (1 / 5000))).card =
                ∑ k ∈ s, ((f k).filter (OMA.S_mse_5120935.IsFar P (1 / 5000))).card := fun s f => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Multiset.filter_add, Multiset.card_add, ih, Finset.sum_cons]
          simp only [T, S, OMA.S_mse_5120935.modRoots, hdeg, hfs]
          exact Finset.sum_le_sum_of_subset fun k hk => by
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  have h1 : S.card ≤ 2000 * T.card := by
    linarith [Nat.mul_le_mul_right n (show n + 1 ≤ 2 * n by omega),
      Nat.mul_le_mul_right n (show n ≤ 20 * (n / 16) by omega)]
  have hT0 : 0 < T.card := by
    have := (Nat.mul_pos (by omega : 0 < n / 16) (by omega : 0 < n)).trans_le hT; omega
  rw [le_div_iff₀ (by exact_mod_cast hT0.trans_le (Multiset.card_le_card (Multiset.filter_le _ _)))]
  have : (S.card : ℝ) ≤ 2000 * T.card := by exact_mod_cast h1
  linarith

end

end OMA.P_mse_5120935


theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5120935.main) := by
  intro hmain
  have htend := hmain 1 (by norm_num) (1 / 5000) (by norm_num)
    OMA.P_mse_5120935.polyP OMA.P_mse_5120935.polyP_boundedMonic
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2000) (by norm_num)
  have h1 := hN (max N 2400) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := OMA.P_mse_5120935.farProportion_ge (le_max_right N 2400)
  have h3 : (1 / 2000 : ℝ) ≤ |OMA.S_mse_5120935.farProportion (OMA.P_mse_5120935.polyP (max N 2400)) (1 / 5000)| :=
    le_trans h2 (le_abs_self _)
  linarith
