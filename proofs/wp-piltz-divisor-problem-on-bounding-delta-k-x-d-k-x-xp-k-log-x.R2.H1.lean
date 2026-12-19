import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2

-- Credit: @longvvy

/-!
# Proof of `wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R2.H1`

We prove by induction on `k ≥ 1` using Dirichlet's hyperbola method and elementary discrete
Euler–Maclaurin / Abel summation (via the 1D Mean Value Theorem, with no integration or complex
analysis) that for every `k ≥ 1`, there exist a polynomial `P : Polynomial ℝ` of degree `k - 1`
with leading coefficient `1 / (k - 1)!`, an exponent `θ ∈ [0, 1)`, and a constant `C ≥ 0` such
that for all `x ≥ 1`:
  `|Dk k x - x * P.eval (Real.log x)| ≤ C * x ^ θ`.
Substituting `x = exp t` yields `Dk k (exp t) / exp t - P.eval t → 0` as `t → ∞`, proving `H1`.
-/

namespace PiltzR2H1

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x
open OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2
open Filter Real
open scoped Topology

/-! ## Section 1: Elementary analytic estimates (MVT, log domination, Cauchy tails) -/

private lemma log_pow_le_rpow (j : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → (Real.log u) ^ j ≤ C * u ^ α := by
  let β : ℝ := α / ((j : ℝ) + 1)
  have hβ : 0 < β := by positivity
  refine ⟨(1 / β) ^ j, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : Real.log (u ^ β) ≤ u ^ β := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 β)
    linarith
  rw [Real.log_rpow hu0] at h1
  have h2 : Real.log u ≤ (1 / β) * u ^ β := by
    have : β * Real.log u ≤ u ^ β := h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have h3 : (Real.log u) ^ j ≤ ((1 / β) * u ^ β) ^ j :=
    pow_le_pow_left₀ hlog_nn h2 j
  rw [mul_pow, ← Real.rpow_natCast (u ^ β) j, ← Real.rpow_mul hu0.le] at h3
  have hexp : β * (j : ℝ) ≤ α := by
    dsimp only [β]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : u ^ (β * (j : ℝ)) ≤ u ^ α := Real.rpow_le_rpow_of_exponent_le hu hexp
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

private lemma poly_abs_le_rpow (P : Polynomial ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → |P.eval (Real.log u)| ≤ C * u ^ α := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Cp, hCp, hp⟩ := ihp
    obtain ⟨Cq, hCq, hq⟩ := ihq
    refine ⟨Cp + Cq, by positivity, fun u hu => ?_⟩
    rw [Polynomial.eval_add]
    calc |p.eval (Real.log u) + q.eval (Real.log u)|
        ≤ |p.eval (Real.log u)| + |q.eval (Real.log u)| := abs_add_le _ _
      _ ≤ Cp * u ^ α + Cq * u ^ α := add_le_add (hp u hu) (hq u hu)
      _ = (Cp + Cq) * u ^ α := by ring
  | monomial n a =>
    obtain ⟨C, hC, h⟩ := log_pow_le_rpow n hα
    refine ⟨(|a| + 1) * C, by positivity, fun u hu => ?_⟩
    rw [Polynomial.eval_monomial, abs_mul, abs_pow, abs_of_nonneg (Real.log_nonneg hu)]
    have ha0 : 0 ≤ |a| := abs_nonneg a
    have hC0 : 0 ≤ C * u ^ α := by positivity
    have h1 : |a| * (Real.log u) ^ n ≤ |a| * (C * u ^ α) :=
      mul_le_mul_of_nonneg_left (h u hu) ha0
    nlinarith

private lemma poly_lip_on_log (P : Polynomial ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      |P.eval y - P.eval x| ≤ C * (Real.exp y) ^ α * (y - x) := by
  obtain ⟨C, hC, hP'⟩ := poly_abs_le_rpow P.derivative hα
  refine ⟨C, hC, fun x y hx hxy => ?_⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc x y) :=
      P.continuous.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t => P.eval t) (P.derivative.eval t) t :=
      fun t _ => P.hasDerivAt t
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t) _ hlt hcont hderiv
    have hdiff : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hslope
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y - x)]
    have hc0 : 0 ≤ c := le_trans hx hc.1.le
    have hcexp : 1 ≤ Real.exp c := Real.one_le_exp hc0
    have hbound : |P.derivative.eval c| ≤ C * (Real.exp c) ^ α := by
      simpa [Real.log_exp] using hP' (Real.exp c) hcexp
    have hmono : (Real.exp c) ^ α ≤ (Real.exp y) ^ α :=
      Real.rpow_le_rpow (Real.exp_pos c).le (Real.exp_le_exp.mpr hc.2.le) hα.le
    have h1 : |P.derivative.eval c| ≤ C * (Real.exp y) ^ α :=
      hbound.trans (mul_le_mul_of_nonneg_left hmono hC.le)
    exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-- Elementary MVT telescoping upper bound for `∑_{m=M}^{N-1} m^{-(1+δ)}` (`δ > 0`). -/
private lemma sum_Ico_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ico M N, ((m : ℝ) ^ (-(1 + δ))) ≤
      ((2 : ℝ) ^ (1 + δ) / δ) * (M : ℝ) ^ (-δ) := by
  let f : ℝ → ℝ := fun u => -(u ^ (-δ)) / δ
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (-(1 + δ)) ≤ (2 : ℝ) ^ (1 + δ) * (f (m + 1 : ℕ) - f (m : ℕ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hderiv : ∀ u ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt f (u ^ (-(1 + δ))) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hm_pos hu.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-δ)) ((-δ) * u ^ (-δ - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
      have h2 : HasDerivAt f (-((-δ) * u ^ (-δ - 1)) / δ) u := (h1.neg).div_const δ
      have heq : -((-δ) * u ^ (-δ - 1)) / δ = u ^ (-(1 + δ)) := by
        have hne : δ ≠ 0 := hδ.ne'
        rw [show -δ - 1 = -(1 + δ) by ring]
        field_simp [hne]
      rwa [heq] at h2
    have hcont : ContinuousOn f (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => u ^ (-(1 + δ))) hlt hcont
      (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
    have hdiff : f ((m + 1 : ℕ) : ℝ) - f (m : ℝ) = c ^ (-(1 + δ)) := by
      have h1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [h1, div_one] at hslope
      exact hslope.symm
    rw [hdiff]
    have hc_pos : 0 < c := lt_trans hm_pos hc.1
    have hc_le : c ≤ 2 * (m : ℝ) := by
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      linarith [hc.2]
    have hpow : (2 * (m : ℝ)) ^ (-(1 + δ)) ≤ c ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
    have hmul : (2 : ℝ) ^ (1 + δ) * (2 * (m : ℝ)) ^ (-(1 + δ)) = (m : ℝ) ^ (-(1 + δ)) := by
      rw [Real.mul_rpow (by norm_num) hm_pos.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
    calc (m : ℝ) ^ (-(1 + δ))
        = (2 : ℝ) ^ (1 + δ) * (2 * (m : ℝ)) ^ (-(1 + δ)) := hmul.symm
      _ ≤ (2 : ℝ) ^ (1 + δ) * c ^ (-(1 + δ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum_le : ∑ m ∈ Finset.Ico M N, ((m : ℝ) ^ (-(1 + δ))) ≤
      (2 : ℝ) ^ (1 + δ) * ∑ m ∈ Finset.Ico M N, (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    exact hstep m (le_trans hM (Finset.mem_Ico.mp hm).1)
  have htele : ∑ m ∈ Finset.Ico M N, (f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)) = f (N : ℝ) - f (M : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub (fun k => f ((M + k : ℕ) : ℝ)) (N - M)
    have hNM : M + (N - M) = N := Nat.add_sub_of_le hMN
    simpa only [Nat.add_zero, hNM, Nat.add_assoc] using h
  rw [htele] at hsum_le
  have hN_nonpos : f (N : ℝ) ≤ 0 := by
    dsimp only [f]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg N) (-δ)
    have : -(N : ℝ) ^ (-δ) ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg this hδ.le
  have hdiff_le : f (N : ℝ) - f (M : ℝ) ≤ (M : ℝ) ^ (-δ) / δ := by
    dsimp only [f] at hN_nonpos ⊢
    simp only [neg_div, sub_neg_eq_add] at hN_nonpos ⊢
    linarith
  calc ∑ m ∈ Finset.Ico M N, ((m : ℝ) ^ (-(1 + δ)))
      ≤ (2 : ℝ) ^ (1 + δ) * (f (N : ℝ) - f (M : ℝ)) := hsum_le
    _ ≤ (2 : ℝ) ^ (1 + δ) * ((M : ℝ) ^ (-δ) / δ) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = ((2 : ℝ) ^ (1 + δ) / δ) * (M : ℝ) ^ (-δ) := by ring

/-- Any real sequence whose steps decay like `K * m^{-(1+δ)}` converges with tail `O(M^{-δ})`. -/
private lemma cauchy_tail_of_step_bound (a : ℕ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hstep : ∀ m : ℕ, 1 ≤ m → |a (m + 1) - a m| ≤ K * (m : ℝ) ^ (-(1 + δ))) :
    ∃ L : ℝ, ∀ M : ℕ, 1 ≤ M → |a M - L| ≤ K * ((2 : ℝ) ^ (1 + δ) / δ) * (M : ℝ) ^ (-δ) := by
  let B : ℝ := K * ((2 : ℝ) ^ (1 + δ) / δ)
  have hdiff : ∀ M N : ℕ, 1 ≤ M → M ≤ N → |a N - a M| ≤ B * (M : ℝ) ^ (-δ) := by
    intro M N hM hMN
    have htele : a N - a M = ∑ k ∈ Finset.range (N - M), (a (M + k + 1) - a (M + k)) := by
      have h := Finset.sum_range_sub (fun k => a (M + k)) (N - M)
      have hNM : M + (N - M) = N := Nat.add_sub_of_le hMN
      simpa only [Nat.add_zero, hNM, Nat.add_assoc] using h.symm
    rw [htele]
    calc |∑ k ∈ Finset.range (N - M), (a (M + k + 1) - a (M + k))|
        ≤ ∑ k ∈ Finset.range (N - M), |a (M + k + 1) - a (M + k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N - M), (K * ((M + k : ℕ) : ℝ) ^ (-(1 + δ))) := by
          apply Finset.sum_le_sum
          intro k _
          exact hstep (M + k) (by omega)
      _ = K * ∑ m ∈ Finset.Ico M N, ((m : ℝ) ^ (-(1 + δ))) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      _ ≤ K * (((2 : ℝ) ^ (1 + δ) / δ) * (M : ℝ) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_le hδ hM hMN) hK
      _ = B * (M : ℝ) ^ (-δ) := by dsimp only [B]; ring
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun m : ℕ => B * (m : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hδ
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      simpa using h2.const_mul B
    obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp htend).2 (ε / 2) (by linarith) |> Filter.eventually_atTop.mp
    refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hN₀m : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hN₀n : N₀ ≤ n := le_trans (le_max_left _ _) hn
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (hdiff m n hm1 hmn).trans_lt (lt_trans (hN₀ m hN₀m) (by linarith))
    · exact (hdiff n m hn1 hnm).trans_lt (lt_trans (hN₀ n hN₀n) (by linarith))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun M hM => ?_⟩
  have hlim : Tendsto (fun N => |a N - a M|) atTop (𝓝 |L - a M|) :=
    (hL.sub tendsto_const_nhds).abs
  have hle : |L - a M| ≤ B * (M : ℝ) ^ (-δ) :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨M, fun N hMN => hdiff M N hM hMN⟩)
  rwa [abs_sub_comm] at hle

/-- Elementary MVT upper bound for `∑_{a=1}^M a^{-θ}` when `0 ≤ θ < 1`. -/
private lemma sum_Icc_rpow_neg_lt_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ((a : ℝ) ^ (-θ)) ≤ (1 / (1 - θ)) * (M : ℝ) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hstep : ∀ a : ℕ, 1 ≤ a →
      (a : ℝ) ^ (-θ) ≤ (1 / (1 - θ)) * (((a : ℝ) ^ (1 - θ)) - ((a - 1 : ℕ) : ℝ) ^ (1 - θ)) := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1θ.ne', sub_zero, mul_one]
      rw [one_le_div h1θ]
      linarith
    · have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have hlt : ((a - 1 : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : a - 1 < a)
      have hderiv : ∀ u ∈ Set.Icc ((a - 1 : ℕ) : ℝ) (a : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (1 - θ)) ((1 - θ) * u ^ (-θ)) u := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ha1_pos hu.1
        have h := Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hu0.ne')
        simpa [show 1 - θ - 1 = -θ by ring] using h
      have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - θ)) (Set.Icc ((a - 1 : ℕ) : ℝ) (a : ℝ)) :=
        fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - θ))
        (fun u => (1 - θ) * u ^ (-θ)) hlt hcont
        (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
      have hdiff : (a : ℝ) ^ (1 - θ) - ((a - 1 : ℕ) : ℝ) ^ (1 - θ) = (1 - θ) * c ^ (-θ) := by
        have h1 : (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 := by
          have : (a - 1) + 1 = a := by omega
          have hcast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast this
          linarith
        rw [h1, div_one] at hslope
        exact hslope.symm
      rw [hdiff]
      have hc_pos : 0 < c := lt_trans ha1_pos hc.1
      have hpow : (a : ℝ) ^ (-θ) ≤ c ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      have hmul : (1 / (1 - θ)) * ((1 - θ) * c ^ (-θ)) = c ^ (-θ) := by
        field_simp [h1θ.ne']
      linarith
  calc ∑ a ∈ Finset.Icc 1 M, ((a : ℝ) ^ (-θ))
      ≤ ∑ a ∈ Finset.Icc 1 M,
          ((1 / (1 - θ)) * (((a : ℝ) ^ (1 - θ)) - ((a - 1 : ℕ) : ℝ) ^ (1 - θ))) := by
        apply Finset.sum_le_sum
        intro a ha
        exact hstep a (Finset.mem_Icc.mp ha).1
    _ = (1 / (1 - θ)) *
          ∑ a ∈ Finset.Icc 1 M, (((a : ℝ) ^ (1 - θ)) - ((a - 1 : ℕ) : ℝ) ^ (1 - θ)) := by
        rw [← Finset.mul_sum]
    _ = (1 / (1 - θ)) * (M : ℝ) ^ (1 - θ) := by
        congr 1
        induction M with
        | zero => simp [Real.zero_rpow h1θ.ne']
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          simp only [Nat.add_sub_cancel, ih]
          ring

/-- Elementary Euler–Maclaurin for `∑_{a=1}^M (log a)^j / a` (no integrals). -/
private lemma euler_maclaurin_log_pow (j : ℕ) :
    ∃ (γ C : ℝ), 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      |∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
        ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ)| ≤ C * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let S : ℕ → ℝ := fun M =>
    ∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) - (Real.log M) ^ (j + 1) / ((j : ℝ) + 1)
  obtain ⟨C₁, hC₁, hlog₁⟩ := log_pow_le_rpow j (α := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, hlog₂⟩ := log_pow_le_rpow (j - 1) (α := 1 / 2) (by norm_num)
  let K : ℝ := ((j : ℝ) * C₂ + C₁) * (2 : ℝ) ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by positivity
  have hstep : ∀ m : ℕ, 1 ≤ m → |S (m + 1) - S m| ≤ K * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSdiff : S (m + 1) - S m =
        (Real.log ((m + 1 : ℕ) : ℝ)) ^ j / ((m + 1 : ℕ) : ℝ) -
          ((Real.log ((m + 1 : ℕ) : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) -
            (Real.log (m : ℝ)) ^ (j + 1) / ((j : ℝ) + 1)) := by
      dsimp only [S]
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    rw [hSdiff]
    let g : ℝ → ℝ := fun u => (Real.log u) ^ (j + 1) / ((j : ℝ) + 1)
    let h : ℝ → ℝ := fun u => (Real.log u) ^ j / u
    have hg_deriv : ∀ u ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt g (h u) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hm_pos hu.1
      have h1 : HasDerivAt (fun t : ℝ => (Real.log t) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (Real.log u) ^ j * u⁻¹) u := by
        have hp := (hasDerivAt_pow (j + 1) (Real.log u)).comp u (Real.hasDerivAt_log hu0.ne')
        simpa [Function.comp_def, Nat.add_sub_cancel] using hp
      have h2 := h1.div_const ((j : ℝ) + 1)
      have heq : ((j + 1 : ℕ) : ℝ) * (Real.log u) ^ j * u⁻¹ / ((j : ℝ) + 1) = h u := by
        dsimp only [h]
        have hne : (j : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hne, hu0.ne']
      rwa [heq] at h2
    have hg_cont : ContinuousOn g (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hg_slope⟩ := exists_hasDerivAt_eq_slope g h hlt hg_cont
      (fun u hu => hg_deriv u (Set.Ioo_subset_Icc_self hu))
    have hg_eq : g ((m + 1 : ℕ) : ℝ) - g (m : ℝ) = h ξ := by
      have h1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [h1, div_one] at hg_slope
      exact hg_slope.symm
    change |h ((m + 1 : ℕ) : ℝ) - (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ))| ≤ _
    rw [hg_eq]
    have hξ_lt : ξ < ((m + 1 : ℕ) : ℝ) := hξ.2
    let h' : ℝ → ℝ := fun u =>
      ((j : ℝ) * (Real.log u) ^ (j - 1) - (Real.log u) ^ j) / u ^ 2
    have hh_deriv : ∀ u ∈ Set.Icc ξ ((m + 1 : ℕ) : ℝ), HasDerivAt h (h' u) u := by
      intro u hu
      have hu0 : 0 < u := lt_trans hm_pos (lt_of_lt_of_le hξ.1 hu.1)
      have hnum : HasDerivAt (fun t : ℝ => (Real.log t) ^ j)
          ((j : ℝ) * (Real.log u) ^ (j - 1) * u⁻¹) u := by
        have hp := (hasDerivAt_pow j (Real.log u)).comp u (Real.hasDerivAt_log hu0.ne')
        simpa [Function.comp_def] using hp
      have hm := hnum.mul (hasDerivAt_inv hu0.ne')
      have hfun : ((fun t : ℝ => (Real.log t) ^ j) * fun y : ℝ => y⁻¹) = h := by
        funext t; simp [h, div_eq_mul_inv]
      have hval : (j : ℝ) * (Real.log u) ^ (j - 1) * u⁻¹ * u⁻¹ +
          (Real.log u) ^ j * -(u ^ 2)⁻¹ = h' u := by
        dsimp only [h']
        field_simp [hu0.ne']
        ring
      rwa [hfun, hval] at hm
    have hh_cont : ContinuousOn h (Set.Icc ξ ((m + 1 : ℕ) : ℝ)) :=
      fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hh_slope⟩ := exists_hasDerivAt_eq_slope h h' hξ_lt hh_cont
      (fun u hu => hh_deriv u (Set.Ioo_subset_Icc_self hu))
    have hh_eq : h ((m + 1 : ℕ) : ℝ) - h ξ = h' η * (((m + 1 : ℕ) : ℝ) - ξ) := by
      have hne : ((m + 1 : ℕ) : ℝ) - ξ ≠ 0 := by linarith
      field_simp [hne] at hh_slope
      linarith
    rw [hh_eq, abs_mul]
    have hlen_le : |((m + 1 : ℕ) : ℝ) - ξ| ≤ 1 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ ((m + 1 : ℕ) : ℝ) - ξ)]
      have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith [hξ.1]
    have hη_ge_m : (m : ℝ) ≤ η := le_trans hξ.1.le hη.1.le
    have hη_ge1 : (1 : ℝ) ≤ η := le_trans (by exact_mod_cast hm) hη_ge_m
    have hη_le_2m : η ≤ 2 * (m : ℝ) := by
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; linarith
      linarith [hη.2]
    have hη0 : 0 < η := lt_of_lt_of_le (by norm_num) hη_ge1
    have hh'_bound : |h' η| ≤ K * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [h']
      rw [abs_div, abs_of_pos (sq_pos_of_pos hη0)]
      have hnum_le : |(j : ℝ) * (Real.log η) ^ (j - 1) - (Real.log η) ^ j| ≤
          ((j : ℝ) * C₂ + C₁) * η ^ (1 / 2 : ℝ) := by
        have h1 : |(j : ℝ) * (Real.log η) ^ (j - 1) - (Real.log η) ^ j| ≤
            |(j : ℝ) * (Real.log η) ^ (j - 1)| + |(Real.log η) ^ j| := abs_sub _ _
        have hlog_nn : 0 ≤ Real.log η := Real.log_nonneg hη_ge1
        have h1a : |(j : ℝ) * (Real.log η) ^ (j - 1)| = (j : ℝ) * (Real.log η) ^ (j - 1) :=
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hlog_nn _))
        have h1b : |(Real.log η) ^ j| = (Real.log η) ^ j :=
          abs_of_nonneg (pow_nonneg hlog_nn _)
        rw [h1a, h1b] at h1
        have ha := hlog₂ η hη_ge1
        have hb := hlog₁ η hη_ge1
        have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hη_rpow : η ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        exact Real.rpow_le_rpow hη0.le hη_le_2m (by norm_num)
      have hden_ge : (m : ℝ) ^ 2 ≤ η ^ 2 := by nlinarith
      have hdiv_le : (((j : ℝ) * C₂ + C₁) * η ^ (1 / 2 : ℝ)) / η ^ 2 ≤
          K * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hnum_le2 : ((j : ℝ) * C₂ + C₁) * η ^ (1 / 2 : ℝ) ≤ K * (m : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp only [K]
          have : 0 ≤ (j : ℝ) * C₂ + C₁ := by positivity
          nlinarith
        have hpow_eq : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 = (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_sub hm_pos]
          congr 1; norm_num
        calc (((j : ℝ) * C₂ + C₁) * η ^ (1 / 2 : ℝ)) / η ^ 2
            ≤ (K * (m : ℝ) ^ (1 / 2 : ℝ)) / η ^ 2 :=
              div_le_div_of_nonneg_right hnum_le2 (sq_nonneg η)
          _ ≤ (K * (m : ℝ) ^ (1 / 2 : ℝ)) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hden_ge
          _ = K * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2) := mul_div_assoc _ _ _
          _ = K * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_eq]
      exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg η)).trans hdiv_le
    calc |h' η| * |((m + 1 : ℕ) : ℝ) - ξ|
        ≤ |h' η| * 1 := mul_le_mul_of_nonneg_left hlen_le (abs_nonneg _)
      _ = |h' η| := mul_one _
      _ ≤ K * (m : ℝ) ^ (-(3 / 2 : ℝ)) := hh'_bound
  have hstep' : ∀ m : ℕ, 1 ≤ m → |S (m + 1) - S m| ≤ K * (m : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
    intro m hm
    have h32 : -(1 + (1 / 2 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
    rw [h32]
    exact hstep m hm
  obtain ⟨γ, hγ⟩ := cauchy_tail_of_step_bound S hK (by norm_num : (0 : ℝ) < 1 / 2) hstep'
  refine ⟨γ, K * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)), by positivity, fun M hM => ?_⟩
  have h := hγ M hM
  dsimp only [S] at h
  have heq : ∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
      (Real.log M) ^ (j + 1) / ((j : ℝ) + 1) - γ =
      ∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
        ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ) := by ring
  rwa [heq] at h

/-! ## Section 2: Combinatorics of `dk`, `Dk`, and Dirichlet's hyperbola identity -/

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    ⌊x / (a : ℝ)⌋₊ = ⌊x⌋₊ / a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    apply Nat.floor_eq_iff (div_nonneg hx ha_pos.le) |>.mpr
    constructor
    · rw [le_div_iff₀ ha_pos]
      have h1 : (⌊x⌋₊ / a) * a ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ a
      have h2 : (((⌊x⌋₊ / a) * a : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2.trans (Nat.floor_le hx)
    · rw [div_lt_iff₀ ha_pos]
      have h1 : ⌊x⌋₊ < (⌊x⌋₊ / a + 1) * a := by
        have h := Nat.lt_div_mul_add (a := ⌊x⌋₊) ha
        linarith
      have h2 : (⌊x⌋₊ + 1 : ℕ) ≤ (⌊x⌋₊ / a + 1) * a := h1
      have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊x⌋₊ / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      exact lt_of_lt_of_le (Nat.lt_floor_add_one x) h3

private def tupleFinset (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)).filter (fun f => ∏ i, f i ≤ N)

private def exactTupleFinset (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter (fun f => ∏ i, f i = n)

private lemma dk_eq_card_exactTuple (k n : ℕ) (hn : 1 ≤ n) :
    dk k n = (exactTupleFinset k n).card := by
  unfold dk
  rw [← Fintype.card_coe (exactTupleFinset k n), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨f, hf⟩ => ⟨f, ?_⟩
      invFun := fun ⟨f, hf⟩ => ⟨f, ?_⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  · simp only [exactTupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ⟨hf.1 i, ?_⟩, hf.2⟩
    have hdvd : f i ∣ ∏ j, f j := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    rw [hf.2] at hdvd
    exact Nat.le_of_dvd (by omega) hdvd
  · simp only [exactTupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hf
    exact ⟨fun i => (hf.1 i).1, hf.2⟩

private lemma Dk_eq_card_tuple (k : ℕ) (x : ℝ) :
    Dk k x = ((tupleFinset k ⌊x⌋₊).card : ℝ) := by
  unfold Dk
  have hdisj : (Finset.Icc 1 ⌊x⌋₊).biUnion (fun n => exactTupleFinset k n) =
      tupleFinset k ⌊x⌋₊ := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_Icc, exactTupleFinset, tupleFinset,
      Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, ⟨hf, hprod⟩⟩
      exact ⟨fun i => ⟨(hf i).1, le_trans (hf i).2 hn2⟩, hprod ▸ hn2⟩
    · rintro ⟨hf, hprod⟩
      have hpos : 1 ≤ ∏ i, f i :=
        Finset.one_le_prod' (fun i _ => (hf i).1)
      refine ⟨∏ i, f i, ⟨hpos, hprod⟩, ⟨fun i => ⟨(hf i).1, ?_⟩, rfl⟩⟩
      exact Nat.le_of_dvd (by omega) (Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  have hpw : Set.PairwiseDisjoint (Finset.Icc 1 ⌊x⌋₊ : Set ℕ) (fun n => exactTupleFinset k n) := by
    intro a _ b _ hab
    change Disjoint (exactTupleFinset k a) (exactTupleFinset k b)
    rw [Finset.disjoint_left]
    intro f hfa hfb
    simp only [exactTupleFinset, Finset.mem_filter] at hfa hfb
    exact hab (hfa.2.symm.trans hfb.2)
  rw [← hdisj, Finset.card_biUnion hpw, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [dk_eq_card_exactTuple k n (Finset.mem_Icc.mp hn).1]

private lemma Dk_one (x : ℝ) : Dk 1 x = (⌊x⌋₊ : ℝ) := by
  rw [Dk_eq_card_tuple]
  congr 1
  have hbij : (tupleFinset 1 ⌊x⌋₊).card = (Finset.Icc 1 ⌊x⌋₊).card := by
    apply Finset.card_bij (fun f _ => f 0)
    · intro f hf
      simp only [tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hf ⊢
      exact hf.1 0
    · intro f₁ _ f₂ _ h
      funext i
      have : i = 0 := Fin.eq_zero i
      subst this
      exact h
    · intro n hn
      refine ⟨fun _ => n, ?_, rfl⟩
      simp only [tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Fin.prod_univ_one] at hn ⊢
      exact ⟨fun _ => hn, hn.2⟩
  rw [hbij, Nat.card_Icc]
  omega

private lemma Dk_mono (k : ℕ) {x y : ℝ} (hxy : x ≤ y) : Dk k x ≤ Dk k y := by
  unfold Dk
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
  · intro _ _ _; exact Nat.cast_nonneg _

private lemma Dk_nonneg (k : ℕ) (x : ℝ) : 0 ≤ Dk k x := by
  unfold Dk
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Exact Dirichlet hyperbola identity for `Dk (k + 1) x` with `M = ⌊√x⌋₊`. -/
private lemma Dk_hyperbola (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    let M := ⌊Real.sqrt x⌋₊
    Dk (k + 1) x =
      ∑ a ∈ Finset.Icc 1 M, Dk k (x / (a : ℝ)) +
      ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
      (M : ℝ) * Dk k (M : ℝ) := by
  intro M
  set N := ⌊x⌋₊ with hNdef
  have hx0 : 0 ≤ x := by linarith
  have hM_sq_le : M * M ≤ N := by
    have h1 : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have h2 : ((M * M : ℕ) : ℝ) ≤ x := by
      push_cast
      calc (M : ℝ) * (M : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul h1 h1 (Nat.cast_nonneg M) (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx0
    exact Nat.le_floor h2
  have hN_lt_M1 : N < (M + 1) * (M + 1) := by
    have h1 : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
    have h2 : x < (((M + 1) * (M + 1) : ℕ) : ℝ) := by
      push_cast
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
        _ < ((M : ℝ) + 1) * ((M : ℝ) + 1) :=
            mul_lt_mul'' h1 h1 (Real.sqrt_nonneg x) (Real.sqrt_nonneg x)
    have h3 : (N : ℝ) ≤ x := Nat.floor_le hx0
    exact_mod_cast lt_of_le_of_lt h3 h2
  let S := tupleFinset (k + 1) N
  let SA := S.filter (fun f => f 0 ≤ M)
  let SB := S.filter (fun f => (∏ i : Fin k, f i.succ) ≤ M)
  have hunion : SA ∪ SB = S := by
    ext f
    simp only [SA, SB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hf
      by_cases h0 : f 0 ≤ M
      · exact Or.inl ⟨hf, h0⟩
      · right
        refine ⟨hf, ?_⟩
        by_contra h1
        have hprod : ∏ i : Fin (k + 1), f i ≤ N := (Finset.mem_filter.mp hf).2
        rw [Fin.prod_univ_succ] at hprod
        have hge : (M + 1) * (M + 1) ≤ f 0 * ∏ i : Fin k, f i.succ :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
  have hcard_eq : S.card + (SA ∩ SB).card = SA.card + SB.card := by
    rw [← hunion, Finset.card_union_add_card_inter]
  have hSA : (SA.card : ℝ) = ∑ a ∈ Finset.Icc 1 M, Dk k (x / (a : ℝ)) := by
    have hfib : SA.card = ∑ a ∈ Finset.Icc 1 M, (tupleFinset k (N / a)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun f _ => (⟨f 0, fun i => f i.succ⟩ : Σ _ : ℕ, Fin k → ℕ))
      · intro f hf
        simp only [SA, S, tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
          Finset.mem_sigma] at hf ⊢
        obtain ⟨⟨hmem, hprod⟩, hf0⟩ := hf
        rw [Fin.prod_univ_succ] at hprod
        have ha1 : 1 ≤ f 0 := (hmem 0).1
        have hprod_div : ∏ i : Fin k, f i.succ ≤ N / f 0 :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hprod)
        refine ⟨⟨ha1, hf0⟩, ⟨fun i => ⟨(hmem i.succ).1, ?_⟩, hprod_div⟩⟩
        have hpos : 1 ≤ ∏ j : Fin k, f j.succ :=
          Finset.one_le_prod' (fun j _ => (hmem j.succ).1)
        exact le_trans (Nat.le_of_dvd (by omega)
          (Finset.dvd_prod_of_mem (fun j : Fin k => f j.succ) (Finset.mem_univ i))) hprod_div
      · intro f₁ _ f₂ _ h
        have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst h
        have h1 : (fun i : Fin k => f₁ i.succ) = (fun i : Fin k => f₂ i.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun h1 j
      · rintro ⟨a, g⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc, tupleFinset, Finset.mem_filter,
          Fintype.mem_piFinset] at h
        obtain ⟨⟨ha1, haM⟩, ⟨hg, hgprod⟩⟩ := h
        let fc : Fin (k + 1) → ℕ := Fin.cons a g
        refine ⟨fc, ?_, ?_⟩
        · simp only [SA, S, tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          have hprodN : a * ∏ i : Fin k, g i ≤ N := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp hgprod
            linarith
          have haN : a ≤ N := by
            have h1 : 1 ≤ ∏ i : Fin k, g i := Finset.one_le_prod' (fun i _ => (hg i).1)
            nlinarith
          refine ⟨⟨fun i => ?_, ?_⟩, by simpa [fc] using haM⟩
          · cases i using Fin.cases with
            | zero => simpa [fc] using And.intro ha1 haN
            | succ j =>
              simpa [fc] using And.intro (hg j).1 (le_trans (hg j).2 (Nat.div_le_self N a))
          · rw [Fin.prod_univ_succ]; simpa [fc] using hprodN
        · ext
          · simp [fc]
          · simp [fc]
    rw [hfib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Dk_eq_card_tuple, floor_div_nat hx0 a]
  have hSB : (SB.card : ℝ) =
      ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) := by
    have hfib : SB.card = ∑ b ∈ Finset.Icc 1 M, (exactTupleFinset k b).card * (N / b) := by
      have hsum : ∑ b ∈ Finset.Icc 1 M, (exactTupleFinset k b).card * (N / b) =
          ((Finset.Icc 1 M).sigma (fun b => exactTupleFinset k b ×ˢ Finset.Icc 1 (N / b))).card := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
      rw [hsum]
      apply Finset.card_bij
        (fun f _ => (⟨∏ i : Fin k, f i.succ, (fun i => f i.succ, f 0)⟩ :
          Σ _ : ℕ, (Fin k → ℕ) × ℕ))
      · intro f hf
        simp only [SB, S, tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
          Finset.mem_sigma, Finset.mem_product, exactTupleFinset] at hf ⊢
        obtain ⟨⟨hmem, hprod⟩, hbM⟩ := hf
        rw [Fin.prod_univ_succ] at hprod
        have hb1 : 1 ≤ ∏ i : Fin k, f i.succ :=
          Finset.one_le_prod' (fun i _ => (hmem i.succ).1)
        refine ⟨⟨hb1, hbM⟩, ⟨⟨fun i => ⟨(hmem i.succ).1, ?_⟩, trivial⟩, ⟨(hmem 0).1, ?_⟩⟩⟩
        · exact Nat.le_of_dvd (by omega)
            (Finset.dvd_prod_of_mem (fun j : Fin k => f j.succ) (Finset.mem_univ i))
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hprod
      · intro f₁ _ f₂ _ h
        have hpair : (fun i : Fin k => f₁ i.succ, f₁ 0) = (fun i : Fin k => f₂ i.succ, f₂ 0) :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.snd hpair
        have h1 : (fun i : Fin k => f₁ i.succ) = (fun i : Fin k => f₂ i.succ) :=
          congrArg Prod.fst hpair
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun h1 j
      · rintro ⟨b, g, a⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, exactTupleFinset,
          Finset.mem_filter, Fintype.mem_piFinset] at h
        obtain ⟨⟨hb1, hbM⟩, ⟨⟨hg, hgprod⟩, ⟨ha1, haN⟩⟩⟩ := h
        let fc : Fin (k + 1) → ℕ := Fin.cons a g
        refine ⟨fc, ?_, ?_⟩
        · simp only [SB, S, tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          have hprodN : a * b ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp haN
          have hbN : b ≤ N := by nlinarith
          refine ⟨⟨fun i => ?_, ?_⟩, by simpa [fc, hgprod] using hbM⟩
          · cases i using Fin.cases with
            | zero => simpa [fc] using And.intro ha1 (le_trans haN (Nat.div_le_self N b))
            | succ j => simpa [fc] using And.intro (hg j).1 (le_trans (hg j).2 hbN)
          · rw [Fin.prod_univ_succ]; simpa [fc, hgprod] using hprodN
        · ext
          · simpa [fc] using hgprod
          · simp [fc]
    rw [hfib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_mul, dk_eq_card_exactTuple k b (Finset.mem_Icc.mp hb).1, floor_div_nat hx0 b]
  have hSAB : ((SA ∩ SB).card : ℝ) = (M : ℝ) * Dk k (M : ℝ) := by
    have hcard : (SA ∩ SB).card = M * (tupleFinset k M).card := by
      have hprod_card : M * (tupleFinset k M).card =
          (Finset.Icc 1 M ×ˢ tupleFinset k M).card := by
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
      rw [hprod_card]
      apply Finset.card_bij (fun f _ => (f 0, fun i => f i.succ))
      · intro f hf
        simp only [SA, SB, S, tupleFinset, Finset.mem_inter, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_product] at hf ⊢
        obtain ⟨⟨⟨hmem, _⟩, hf0⟩, ⟨_, hbM⟩⟩ := hf
        have hb1 : 1 ≤ ∏ i : Fin k, f i.succ :=
          Finset.one_le_prod' (fun i _ => (hmem i.succ).1)
        refine ⟨⟨(hmem 0).1, hf0⟩, ⟨fun i => ⟨(hmem i.succ).1, ?_⟩, hbM⟩⟩
        exact le_trans (Nat.le_of_dvd (by omega)
          (Finset.dvd_prod_of_mem (fun j : Fin k => f j.succ) (Finset.mem_univ i))) hbM
      · intro f₁ _ f₂ _ h
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst h
        have h1 : (fun i : Fin k => f₁ i.succ) = (fun i : Fin k => f₂ i.succ) :=
          congrArg Prod.snd h
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun h1 j
      · rintro ⟨a, g⟩ h
        simp only [Finset.mem_product, Finset.mem_Icc, tupleFinset, Finset.mem_filter,
          Fintype.mem_piFinset] at h
        obtain ⟨⟨ha1, haM⟩, ⟨hg, hgprod⟩⟩ := h
        let fc : Fin (k + 1) → ℕ := Fin.cons a g
        refine ⟨fc, ?_, by simp [fc]⟩
        simp only [SA, SB, S, tupleFinset, Finset.mem_inter, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_Icc]
        have hMN : M ≤ N := le_trans (Nat.le_mul_self M) hM_sq_le
        have hprodN : a * ∏ i : Fin k, g i ≤ N :=
          le_trans (Nat.mul_le_mul haM hgprod) hM_sq_le
        have hmem_cons : ∀ i : Fin (k + 1), 1 ≤ fc i ∧ fc i ≤ N := by
          intro i
          cases i using Fin.cases with
          | zero => simpa [fc] using And.intro ha1 (le_trans haM hMN)
          | succ j => simpa [fc] using And.intro (hg j).1 (le_trans (hg j).2 hMN)
        have hprod_cons : ∏ i : Fin (k + 1), fc i ≤ N := by
          rw [Fin.prod_univ_succ]; simpa [fc] using hprodN
        exact ⟨⟨⟨hmem_cons, hprod_cons⟩, by simpa [fc] using haM⟩,
          ⟨⟨hmem_cons, hprod_cons⟩, by simpa [fc] using hgprod⟩⟩
    rw [hcard, Nat.cast_mul, Dk_eq_card_tuple, Nat.floor_natCast]
  have hS : (S.card : ℝ) = Dk (k + 1) x := (Dk_eq_card_tuple (k + 1) x).symm
  have hcast : (S.card : ℝ) + ((SA ∩ SB).card : ℝ) = (SA.card : ℝ) + (SB.card : ℝ) := by
    exact_mod_cast hcard_eq
  linarith

private lemma Dk_succ_sub (k b : ℕ) (hb : 1 ≤ b) :
    Dk k (b : ℝ) - Dk k ((b - 1 : ℕ) : ℝ) = (dk k b : ℝ) := by
  unfold Dk
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  ring

/-- Discrete Abel summation (summation by parts) for `∑_{b=1}^M dk k b / b`. -/
private lemma abel_sum_dk (k M : ℕ) (hM : 1 ≤ M) :
    ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) / (b : ℝ) =
      Dk k (M : ℝ) / (M : ℝ) +
      ∑ b ∈ Finset.Icc 1 (M - 1), Dk k (b : ℝ) / ((b : ℝ) * ((b : ℝ) + 1)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.reduceAdd, Nat.sub_self, Finset.Icc_self, Finset.sum_singleton,
        Nat.cast_one, div_one]
      have h0 : Dk k 0 = 0 := by unfold Dk; simp
      have h1 := Dk_succ_sub k 1 le_rfl
      simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, h0, sub_zero] at h1
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty, add_zero, h1]
    · have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), ih hm, Nat.add_sub_cancel,
        hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hsub := Dk_succ_sub k (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hsub
      rw [← hsub]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm_ne, hm1_ne]
      ring

/-! ## Section 3: Modular polynomial step and hyperbola error bounds -/

private lemma binom_leading_identity (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k,
      (((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) +
      (1 / 2 : ℝ) ^ k / (k : ℝ) = 1 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hmul : (k : ℝ) * (∑ j ∈ Finset.range k,
      (((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) =
      1 - (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range k,
        (k : ℝ) * (((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) =
        -((k.choose (j + 1) : ℝ) * (-(1 / 2 : ℝ)) ^ (j + 1)) := by
      intro j _
      have hch : (j + 1) * k.choose (j + 1) = k * (k - 1).choose j := by
        have h := Nat.add_one_mul_choose_eq (k - 1) j
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at h
        linarith
      have hchR : ((j : ℝ) + 1) * (k.choose (j + 1) : ℝ) = (k : ℝ) * ((k - 1).choose j : ℝ) := by
        exact_mod_cast hch
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hpow : (-(1 / 2 : ℝ)) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]; congr 1; ring
      have hneg : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
      rw [hpow, hneg]
      field_simp [hj1]
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hbin : ((-(1 / 2 : ℝ)) + 1) ^ k =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (-(1 / 2 : ℝ)) ^ i := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    rw [Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hbin
    have hhalf : ((-(1 / 2 : ℝ)) + 1) ^ k = (1 / 2 : ℝ) ^ k := by
      congr 1; norm_num
    linarith
  field_simp [hk0]
  linarith

private noncomputable def halfX : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) * Polynomial.X

private noncomputable def P1_poly (k : ℕ) (P : Polynomial ℝ) (γ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range k, Polynomial.C (P.coeff r) *
    ∑ j ∈ Finset.range (r + 1),
      (Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) *
        Polynomial.X ^ (r + 1) +
       Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * γ j) * Polynomial.X ^ (r - j))

private noncomputable def Q_poly (k : ℕ) (P : Polynomial ℝ) (γ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range k, Polynomial.C (P.coeff r) *
    (Polynomial.C (1 / ((r : ℝ) + 1)) * Polynomial.X ^ (r + 1) + Polynomial.C (γ r))

private lemma P1_poly_eval (k : ℕ) (P : Polynomial ℝ) (γ : ℕ → ℝ) (t : ℝ) :
    (P1_poly k P γ).eval t =
      ∑ r ∈ Finset.range k, P.coeff r *
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * t ^ (r - j) *
            ((t / 2) ^ (j + 1) / ((j : ℝ) + 1) + γ j) := by
  dsimp only [P1_poly]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : t ^ (r + 1) = t ^ (r - j) * t ^ (j + 1) := by
    rw [← pow_add, show r - j + (j + 1) = r + 1 by omega]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [hexp, div_pow, div_pow, one_pow]
  ring

private lemma Q_poly_eval (k : ℕ) (P : Polynomial ℝ) (γ : ℕ → ℝ) (t : ℝ) :
    (Q_poly k P γ).eval t =
      ∑ r ∈ Finset.range k, P.coeff r * (t ^ (r + 1) / ((r : ℝ) + 1) + γ r) := by
  dsimp only [Q_poly]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma Pnew_deg_and_lead (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℝ) (γ : ℕ → ℝ) (κ : ℝ)
    (hcoeff_top : P.coeff (k - 1) = 1 / ((k - 1).factorial : ℝ)) :
    let P_new := P1_poly k P γ + (Q_poly k P γ).comp halfX + Polynomial.C κ
    P_new.natDegree = k ∧ P_new.leadingCoeff = 1 / (k.factorial : ℝ) := by
  intro P_new
  have hP1_coeff : ∀ m : ℕ, k ≤ m → (P1_poly k P γ).coeff m =
      if m = k then
        P.coeff (k - 1) * ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)
      else 0 := by
    intro m hm
    dsimp only [P1_poly]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range k,
        (Polynomial.C (P.coeff r) *
          ∑ j ∈ Finset.range (r + 1),
            (Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) *
              Polynomial.X ^ (r + 1) +
             Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * γ j) * Polynomial.X ^ (r - j))).coeff m =
        if r = k - 1 ∧ m = k then
          P.coeff (k - 1) * ∑ j ∈ Finset.range k,
            ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)
        else 0 := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      have hinner : ∀ j ∈ Finset.range (r + 1),
          (Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) *
            Polynomial.X ^ (r + 1) +
           Polynomial.C (((r.choose j : ℝ) * (-1 : ℝ) ^ j) * γ j) * Polynomial.X ^ (r - j)).coeff m =
          if r = k - 1 ∧ m = k then
            ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)
          else 0 := by
        intro j _
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        have hne2 : m ≠ r - j := by omega
        rw [if_neg hne2, add_zero]
        by_cases hcond : r = k - 1 ∧ m = k
        · rw [if_pos (by omega : m = r + 1), if_pos hcond, hcond.1]
        · rw [if_neg (by omega : m ≠ r + 1), if_neg hcond]
      rw [Finset.sum_congr rfl hinner]
      split_ifs with hcond
      · rw [hcond.1, show k - 1 + 1 = k by omega]
      · simp
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hmk
    · subst m
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 1)]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · simp [hmk]
  have hQ_coeff : ∀ m : ℕ, k ≤ m → ((Q_poly k P γ).comp halfX).coeff m =
      if m = k then P.coeff (k - 1) * (1 / 2 : ℝ) ^ k / (k : ℝ) else 0 := by
    intro m hm
    have hhalf_pow : ∀ n : ℕ, halfX ^ n = Polynomial.C ((1 / 2 : ℝ) ^ n) * Polynomial.X ^ n := by
      intro n; dsimp only [halfX]; rw [mul_pow, ← map_pow]
    have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
        (∑ r ∈ s, f r).comp halfX = ∑ r ∈ s, (f r).comp halfX := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]
    have hcomp : (Q_poly k P γ).comp halfX =
        ∑ r ∈ Finset.range k,
          (Polynomial.C (P.coeff r * (1 / ((r : ℝ) + 1)) * (1 / 2 : ℝ) ^ (r + 1)) *
            Polynomial.X ^ (r + 1) + Polynomial.C (P.coeff r * γ r)) := by
      dsimp only [Q_poly]
      rw [hsum_comp]
      apply Finset.sum_congr rfl
      intro r _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
        hhalf_pow (r + 1), mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
    rw [hcomp, Polynomial.finsetSum_coeff]
    have hterm : ∀ r ∈ Finset.range k,
        (Polynomial.C (P.coeff r * (1 / ((r : ℝ) + 1)) * (1 / 2 : ℝ) ^ (r + 1)) *
          Polynomial.X ^ (r + 1) + Polynomial.C (P.coeff r * γ r)).coeff m =
        if r = k - 1 ∧ m = k then P.coeff (k - 1) * (1 / 2 : ℝ) ^ k / (k : ℝ) else 0 := by
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
        if_neg (by omega : m ≠ 0), add_zero]
      by_cases hcond : r = k - 1 ∧ m = k
      · rw [if_pos (by omega : m = r + 1), if_pos hcond, hcond.1]
        have hr1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        rw [show k - 1 + 1 = k by omega, hr1]
        ring
      · rw [if_neg (by omega : m ≠ r + 1), if_neg hcond]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hmk
    · subst m
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - 1)]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · simp [hmk]
  have hPnew_coeff : ∀ m : ℕ, k ≤ m → P_new.coeff m =
      if m = k then 1 / (k.factorial : ℝ) else 0 := by
    intro m hm
    dsimp only [P_new]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hP1_coeff m hm, hQ_coeff m hm,
      Polynomial.coeff_C, if_neg (by omega : m ≠ 0), add_zero]
    split_ifs with hmk
    · have hbin := binom_leading_identity k hk
      rw [hcoeff_top]
      have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have h := Nat.mul_factorial_pred (by omega : k ≠ 0)
        exact_mod_cast h.symm
      rw [hfact]
      have h1 : 1 / ((k - 1).factorial : ℝ) *
          ∑ j ∈ Finset.range k,
            ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1) +
          1 / ((k - 1).factorial : ℝ) * (1 / 2 : ℝ) ^ k / (k : ℝ) =
          (1 / ((k - 1).factorial : ℝ)) *
            ((∑ j ∈ Finset.range k,
              ((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) +
              (1 / 2 : ℝ) ^ k / (k : ℝ)) := by ring
      rw [h1, hbin]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hf0 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hk0, hf0]
    · ring
  have hdeg : P_new.natDegree = k := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hPnew_coeff m (by omega), if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hPnew_coeff k le_rfl, if_pos rfl]
      positivity
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hPnew_coeff k le_rfl, if_pos rfl]

private lemma M_inv_rpow_le {x α : ℝ} (hx4 : 4 ≤ x) (hα : 0 < α) :
    (⌊Real.sqrt x⌋₊ : ℝ) ^ (-α) ≤ (2 : ℝ) ^ α * x ^ (-α / 2) := by
  have hx0 : 0 < x := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hsq_lt : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hM_ge : Real.sqrt x / 2 ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by linarith
  have h1 : (⌊Real.sqrt x⌋₊ : ℝ) ^ (-α) ≤ (Real.sqrt x / 2) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by linarith)
  have h2 : (Real.sqrt x / 2) ^ (-α) = (2 : ℝ) ^ α * x ^ (-α / 2) := by
    rw [Real.div_rpow (Real.sqrt_nonneg x) (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    ring_nf
  exact h1.trans_eq h2

private lemma log_half_gap {x : ℝ} (hx4 : 4 ≤ x) :
    0 ≤ Real.log x / 2 - Real.log (⌊Real.sqrt x⌋₊ : ℝ) ∧
    Real.log x / 2 - Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hM_ge2 : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor hsqrt_ge2
  have hM_pos : (0 : ℝ) < (⌊Real.sqrt x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Real.sqrt x⌋₊)
  have hM_le : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsq_lt : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hM_ge : Real.sqrt x / 2 ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by linarith
  constructor
  · have h1 : Real.log (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.log (Real.sqrt x) :=
      Real.log_le_log hM_pos hM_le
    rw [Real.log_sqrt hx0.le] at h1
    linarith
  · rw [← Real.log_sqrt hx0.le, ← Real.log_div (Real.sqrt_pos.mpr hx0).ne' hM_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hx0) hM_pos)
    have h2 : Real.sqrt x / (⌊Real.sqrt x⌋₊ : ℝ) - 1 =
        (Real.sqrt x - (⌊Real.sqrt x⌋₊ : ℝ)) / (⌊Real.sqrt x⌋₊ : ℝ) := by
      field_simp [hM_pos.ne']
    rw [h2] at h1
    have h3 : (Real.sqrt x - (⌊Real.sqrt x⌋₊ : ℝ)) / (⌊Real.sqrt x⌋₊ : ℝ) ≤
        1 / (Real.sqrt x / 2) := by
      calc (Real.sqrt x - (⌊Real.sqrt x⌋₊ : ℝ)) / (⌊Real.sqrt x⌋₊ : ℝ)
          ≤ 1 / (⌊Real.sqrt x⌋₊ : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
        _ ≤ 1 / (Real.sqrt x / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_ge
    have h4 : 1 / (Real.sqrt x / 2) = 2 * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le]
      field_simp [(Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)).ne']
    linarith

private lemma part1_bound (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℝ) (θ C : ℝ)
    (hdegP : P.natDegree = k - 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC0 : 0 ≤ C)
    (hDk : ∀ x : ℝ, 1 ≤ x → |Dk k x - x * P.eval (Real.log x)| ≤ C * x ^ θ)
    (γ E_em : ℕ → ℝ) (hE_nn : ∀ j, 0 ≤ E_em j)
    (hEM : ∀ (j M : ℕ), 1 ≤ M →
      |∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
        ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)| ≤ E_em j * (M : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 4 ≤ x →
      |∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, Dk k (x / (a : ℝ)) -
        x * (P1_poly k P γ).eval (Real.log x)| ≤ B * x ^ (max ((1 + θ) / 2) (7 / 8)) := by
  have hall : ∀ n : ℕ, ∃ C₀ > 0, ∀ u ≥ 1, (Real.log u) ^ n ≤ C₀ * u ^ (1 / 8 : ℝ) :=
    fun n => log_pow_le_rpow n (α := 1 / 8) (by norm_num)
  let cfn : ℕ → ℝ := fun n => Classical.choose (hall n)
  let C_log : ℝ := (∑ n ∈ Finset.range k, cfn n) + 1
  have hC_log_pos : 0 < C_log := by
    have hnn : ∀ n, 0 ≤ cfn n := fun n => (Classical.choose_spec (hall n)).1.le
    have : 0 ≤ ∑ n ∈ Finset.range k, cfn n := Finset.sum_nonneg (fun n _ => hnn n)
    dsimp only [C_log]; linarith
  have hlog_unif : ∀ n ∈ Finset.range k, ∀ u ≥ 1, (Real.log u) ^ n ≤ C_log * u ^ (1 / 8 : ℝ) := by
    intro n hn u hu
    have hnn : ∀ m ∈ Finset.range k, 0 ≤ cfn m := fun m _ => (Classical.choose_spec (hall m)).1.le
    have hle : cfn n ≤ C_log := by
      dsimp only [C_log]
      have := Finset.single_le_sum hnn hn
      linarith
    exact ((Classical.choose_spec (hall n)).2 u hu).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))
  let W_em : ℝ := ∑ r ∈ Finset.range k, |P.coeff r| *
    ∑ j ∈ Finset.range (r + 1), ((r.choose j : ℝ) * E_em j)
  let W_lip : ℝ := ∑ r ∈ Finset.range k, |P.coeff r| *
    ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)
  have hW_em : 0 ≤ W_em := Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hE_nn j))))
  have hW_lip : 0 ≤ W_lip := Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)))
  let B1 : ℝ := C / (1 - θ)
  let B2 : ℝ := W_em * C_log * (2 : ℝ) ^ (1 / 2 : ℝ)
  let B3 : ℝ := W_lip * C_log * C_log * 2
  have hδ : 0 < 1 - θ := by linarith
  refine ⟨B1 + B2 + B3, by positivity, fun x hx4 => ?_⟩
  let θ' : ℝ := max ((1 + θ) / 2) (7 / 8)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let M : ℕ := ⌊Real.sqrt x⌋₊
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hM_ge2 : 2 ≤ M := Nat.le_floor hsqrt_ge2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_le_sq : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsq_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hM_inv_half : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
    have h := M_inv_rpow_le hx4 (α := 1 / 2) (by norm_num)
    rw [show -(1 / 2 : ℝ) / 2 = -(1 / 4 : ℝ) by norm_num] at h
    exact h
  obtain ⟨hlogM_le_sub, hlog_gap⟩ := log_half_gap hx4
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log x / 2 := by linarith
  have hpow_le : ∀ α : ℝ, α ≤ θ' → x ^ α ≤ x ^ θ' :=
    fun α hα => Real.rpow_le_rpow_of_exponent_le hx1 hα
  let E_k : ℝ → ℝ := fun u => Dk k u - u * P.eval (Real.log u)
  have hsplit1 : ∑ a ∈ Finset.Icc 1 M, Dk k (x / (a : ℝ)) =
      (∑ a ∈ Finset.Icc 1 M, (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ)))) +
      (∑ a ∈ Finset.Icc 1 M, E_k (x / (a : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; dsimp only [E_k]; ring
  have hErr1 : |∑ a ∈ Finset.Icc 1 M, E_k (x / (a : ℝ))| ≤ B1 * x ^ θ' := by
    calc |∑ a ∈ Finset.Icc 1 M, E_k (x / (a : ℝ))|
        ≤ ∑ a ∈ Finset.Icc 1 M, |E_k (x / (a : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 M, (C * (x / (a : ℝ)) ^ θ) := by
          apply Finset.sum_le_sum; intro a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          have hxa : 1 ≤ x / (a : ℝ) := by
            rw [one_le_div ha_pos]
            have ha_le_sq : (a : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast haM) hM_le_sq
            have hsq_le_x : Real.sqrt x ≤ x := by nlinarith [Real.mul_self_sqrt hx0.le]
            linarith
          exact hDk (x / (a : ℝ)) hxa
      _ = C * x ^ θ * ∑ a ∈ Finset.Icc 1 M, ((a : ℝ) ^ (-θ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
          rw [Real.div_rpow hx0.le ha_pos.le, Real.rpow_neg ha_pos.le]; ring
      _ ≤ C * x ^ θ * ((1 / (1 - θ)) * (M : ℝ) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_lt_one hθ0 hθ1 M) (by positivity)
      _ ≤ B1 * x ^ ((1 + θ) / 2) := by
          have hMpow : (M : ℝ) ^ (1 - θ) ≤ x ^ ((1 - θ) / 2) := by
            calc (M : ℝ) ^ (1 - θ) ≤ (Real.sqrt x) ^ (1 - θ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_sq hδ.le
              _ = x ^ ((1 - θ) / 2) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; ring
          have hmul_pow : x ^ θ * x ^ ((1 - θ) / 2) = x ^ ((1 + θ) / 2) := by
            rw [← Real.rpow_add hx0]; congr 1; ring
          dsimp only [B1]
          calc C * x ^ θ * ((1 / (1 - θ)) * (M : ℝ) ^ (1 - θ))
              = (C / (1 - θ)) * (x ^ θ * (M : ℝ) ^ (1 - θ)) := by ring
            _ ≤ (C / (1 - θ)) * (x ^ θ * x ^ ((1 - θ) / 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hMpow (by positivity)) (by positivity)
            _ = (C / (1 - θ)) * x ^ ((1 + θ) / 2) := by rw [hmul_pow]
      _ ≤ B1 * x ^ θ' := mul_le_mul_of_nonneg_left (hpow_le _ (le_max_left _ _)) (by positivity)
  have hP_expand : ∀ t : ℝ, P.eval t = ∑ r ∈ Finset.range k, P.coeff r * t ^ r := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (le_of_eq hdegP) (by omega : k - 1 < k))]
  let H : ℕ → ℝ := fun j => ∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ)
  have hMain1_eq : ∑ a ∈ Finset.Icc 1 M, (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ))) =
      x * ∑ r ∈ Finset.range k, P.coeff r *
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (Real.log x) ^ (r - j) * H j := by
    rw [Finset.mul_sum]
    have h1 : ∀ a ∈ Finset.Icc 1 M,
        (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ))) =
        ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range (r + 1),
          x * P.coeff r * ((r.choose j : ℝ) * (-1 : ℝ) ^ j) *
            (Real.log x) ^ (r - j) * ((Real.log a) ^ j / (a : ℝ)) := by
      intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      rw [hP_expand, Real.log_div hx0.ne' ha_pos.ne', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      have hbin : (Real.log x - Real.log (a : ℝ)) ^ r =
          ∑ j ∈ Finset.range (r + 1),
            ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (Real.log x) ^ (r - j) *
              (Real.log (a : ℝ)) ^ j := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        apply Finset.sum_congr rfl; intro j _
        rw [neg_eq_neg_one_mul, mul_pow]; ring
      rw [hbin, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [H]; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  have hterm_diff : ∀ r ∈ Finset.range k, ∀ j ∈ Finset.range (r + 1),
      |H j - ((Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1) + γ j)| ≤
        E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) +
        2 * C_log * x ^ (-(3 / 8 : ℝ)) := by
    intro r hr j hj
    have hjk : j ∈ Finset.range k := Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hj; omega)
    have h1 : |H j - ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)| ≤
        E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
      calc |H j - ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)|
          ≤ E_em j * (M : ℝ) ^ (-(1 / 2 : ℝ)) := hEM j M hM_ge1
        _ ≤ E_em j * ((2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_inv_half (hE_nn j)
        _ = E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by ring
    have h2 : |(Real.log M) ^ (j + 1) / ((j : ℝ) + 1) -
        (Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1)| ≤
        2 * C_log * x ^ (-(3 / 8 : ℝ)) := by
      rw [abs_sub_comm]
      have ha0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_ge1)
      rcases eq_or_lt_of_le hlogM_le with heq | hlt
      · rw [heq, sub_self, abs_zero]; positivity
      · have hderiv : ∀ t ∈ Set.Icc (Real.log (M : ℝ)) (Real.log x / 2),
            HasDerivAt (fun u : ℝ => u ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := by
          intro t _
          have hd := (hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1)
          have he : (((j + 1 : ℕ) : ℝ) * t ^ (j + 1 - 1)) / ((j : ℝ) + 1) = t ^ j := by
            have hne : (j : ℝ) + 1 ≠ 0 := by positivity
            rw [Nat.add_sub_cancel]; push_cast; field_simp [hne]
          rwa [he] at hd
        have hcont : ContinuousOn (fun u : ℝ => u ^ (j + 1) / ((j : ℝ) + 1))
            (Set.Icc (Real.log (M : ℝ)) (Real.log x / 2)) :=
          fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ (fun t => t ^ j) hlt hcont
          (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
        have hdiff : (Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1) -
            (Real.log (M : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) =
            c ^ j * (Real.log x / 2 - Real.log (M : ℝ)) := by
          have hne : Real.log x / 2 - Real.log (M : ℝ) ≠ 0 := by linarith
          exact ((eq_div_iff hne).mp hslope).symm
        rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg (le_trans ha0 hc.1.le) j),
          abs_of_nonneg hlogM_le_sub]
        have hc_le : c ^ j ≤ (Real.log x) ^ j :=
          pow_le_pow_left₀ (le_trans ha0 hc.1.le) (by linarith [hc.2, Real.log_nonneg hx1]) j
        have hlogx : (Real.log x) ^ j ≤ C_log * x ^ (1 / 8 : ℝ) := hlog_unif j hjk x hx1
        calc c ^ j * (Real.log x / 2 - Real.log (M : ℝ))
            ≤ (C_log * x ^ (1 / 8 : ℝ)) * (2 * x ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hc_le.trans hlogx) hlog_gap hlogM_le_sub (by positivity)
          _ = 2 * C_log * (x ^ (1 / 8 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * C_log * x ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
    have htri : H j - ((Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1) + γ j) =
        (H j - ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)) +
        ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) -
          (Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1)) := by ring
    rw [htri]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hMain1_diff : |∑ a ∈ Finset.Icc 1 M, (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ))) -
      x * (P1_poly k P γ).eval (Real.log x)| ≤ (B2 + B3) * x ^ θ' := by
    rw [hMain1_eq, P1_poly_eval, ← mul_sub, abs_mul, abs_of_pos hx0, ← Finset.sum_sub_distrib]
    have hsum_le : |∑ r ∈ Finset.range k,
        (P.coeff r * ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (Real.log x) ^ (r - j) * H j -
         P.coeff r * ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (Real.log x) ^ (r - j) *
            ((Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1) + γ j))| ≤
        (B2 + B3) * x ^ (-(1 / 8 : ℝ)) := by
      calc _ ≤ ∑ r ∈ Finset.range k, |P.coeff r *
            ∑ j ∈ Finset.range (r + 1),
              ((r.choose j : ℝ) * (-1 : ℝ) ^ j) * (Real.log x) ^ (r - j) *
                (H j - ((Real.log x / 2) ^ (j + 1) / ((j : ℝ) + 1) + γ j))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            apply Finset.sum_congr rfl; intro r _
            rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 2
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ r ∈ Finset.range k, |P.coeff r| *
            ∑ j ∈ Finset.range (r + 1),
              (r.choose j : ℝ) * (C_log * x ^ (1 / 8 : ℝ)) *
                (E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) +
                  2 * C_log * x ^ (-(3 / 8 : ℝ))) := by
            apply Finset.sum_le_sum; intro r hr
            rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _)]
            have hrj : r - j ∈ Finset.range k := Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hr; omega)
            have hlog := hlog_unif (r - j) hrj x hx1
            have hd := hterm_diff r hr j hj
            have h1 : (r.choose j : ℝ) * (Real.log x) ^ (r - j) ≤
                (r.choose j : ℝ) * (C_log * x ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
            exact mul_le_mul h1 hd (abs_nonneg _) (by positivity)
        _ = B2 * x ^ (-(1 / 8 : ℝ)) + B3 * x ^ (-(1 / 4 : ℝ)) := by
            have hpow1 : x ^ (1 / 8 : ℝ) * x ^ (-(1 / 4 : ℝ)) = x ^ (-(1 / 8 : ℝ)) := by
              rw [← Real.rpow_add hx0]; congr 1; norm_num
            have hpow2 : x ^ (1 / 8 : ℝ) * x ^ (-(3 / 8 : ℝ)) = x ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_add hx0]; congr 1; norm_num
            have hrewrite : ∀ r ∈ Finset.range k,
                |P.coeff r| * ∑ j ∈ Finset.range (r + 1),
                  (r.choose j : ℝ) * (C_log * x ^ (1 / 8 : ℝ)) *
                    (E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) +
                      2 * C_log * x ^ (-(3 / 8 : ℝ))) =
                (|P.coeff r| * ∑ j ∈ Finset.range (r + 1), ((r.choose j : ℝ) * E_em j)) *
                  (C_log * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 8 : ℝ))) +
                (|P.coeff r| * ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) *
                  (C_log * C_log * 2 * x ^ (-(1 / 4 : ℝ))) := by
              intro r _
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _
              calc |P.coeff r| * ((r.choose j : ℝ) * (C_log * x ^ (1 / 8 : ℝ)) *
                    (E_em j * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) +
                      2 * C_log * x ^ (-(3 / 8 : ℝ))))
                  = |P.coeff r| * ((r.choose j : ℝ) * E_em j) *
                      (C_log * (2 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (1 / 8 : ℝ) * x ^ (-(1 / 4 : ℝ)))) +
                    |P.coeff r| * (r.choose j : ℝ) *
                      (C_log * C_log * 2 * (x ^ (1 / 8 : ℝ) * x ^ (-(3 / 8 : ℝ)))) := by ring
                _ = _ := by rw [hpow1, hpow2]
            rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.sum_mul]
            dsimp only [B2, B3, W_em, W_lip]; ring
        _ ≤ (B2 + B3) * x ^ (-(1 / 8 : ℝ)) := by
            have hle : x ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            have hB3nn : 0 ≤ B3 := by positivity
            nlinarith
    calc x * |∑ r ∈ Finset.range k, _|
        ≤ x * ((B2 + B3) * x ^ (-(1 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hx0.le
      _ = (B2 + B3) * (x ^ (1 : ℝ) * x ^ (-(1 / 8 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = (B2 + B3) * x ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ (B2 + B3) * x ^ θ' := mul_le_mul_of_nonneg_left (hpow_le _ (le_max_right _ _)) (by positivity)
  rw [hsplit1]
  have htri : (∑ a ∈ Finset.Icc 1 M, (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ)))) +
      (∑ a ∈ Finset.Icc 1 M, E_k (x / (a : ℝ))) - x * (P1_poly k P γ).eval (Real.log x) =
      ((∑ a ∈ Finset.Icc 1 M, (x / (a : ℝ)) * P.eval (Real.log (x / (a : ℝ)))) -
        x * (P1_poly k P γ).eval (Real.log x)) +
      (∑ a ∈ Finset.Icc 1 M, E_k (x / (a : ℝ))) := by ring
  rw [htri]
  have h := (abs_add_le _ _).trans (add_le_add hMain1_diff hErr1)
  linarith

private lemma part3_bound (k : ℕ) (P : Polynomial ℝ) (θ C : ℝ)
    (hθ0 : 0 ≤ θ) (hC0 : 0 ≤ C)
    (hDk : ∀ x : ℝ, 1 ≤ x → |Dk k x - x * P.eval (Real.log x)| ≤ C * x ^ θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 4 ≤ x →
      let M := ⌊Real.sqrt x⌋₊
      |(M : ℝ) * Dk k (M : ℝ) - x * P.eval (Real.log M)| ≤ B * x ^ (max ((1 + θ) / 2) (7 / 8)) := by
  obtain ⟨C_P8, hC_P8, hP_rpow8⟩ := poly_abs_le_rpow P (α := 1 / 8) (by norm_num)
  refine ⟨3 * C_P8 + C, by positivity, fun x hx4 => ?_⟩
  let θ' : ℝ := max ((1 + θ) / 2) (7 / 8)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let M : ℕ := ⌊Real.sqrt x⌋₊
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hM_ge2 : 2 ≤ M := Nat.le_floor hsqrt_ge2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_le_sq : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsq_lt_M1 : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hsq_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hpow_le : ∀ α : ℝ, α ≤ θ' → x ^ α ≤ x ^ θ' :=
    fun α hα => Real.rpow_le_rpow_of_exponent_le hx1 hα
  let E_k : ℝ → ℝ := fun u => Dk k u - u * P.eval (Real.log u)
  change |(M : ℝ) * Dk k (M : ℝ) - x * P.eval (Real.log M)| ≤ (3 * C_P8 + C) * x ^ θ'
  have heq : (M : ℝ) * Dk k (M : ℝ) - x * P.eval (Real.log M) =
      ((M : ℝ) * (M : ℝ) - x) * P.eval (Real.log M) + (M : ℝ) * E_k (M : ℝ) := by
    dsimp only [E_k]; ring
  rw [heq]
  have hM2_gap : |(M : ℝ) * (M : ℝ) - x| ≤ 3 * Real.sqrt x := by
    have h1 : (M : ℝ) * (M : ℝ) ≤ x := by
      calc (M : ℝ) * (M : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul hM_le_sq hM_le_sq hM_pos.le (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx0.le
    have h2 : x ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) := by
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
        _ ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) :=
            mul_le_mul hsq_lt_M1.le hsq_lt_M1.le (Real.sqrt_nonneg x) (by linarith)
    rw [abs_le]; constructor <;> nlinarith
  have h1 : |((M : ℝ) * (M : ℝ) - x) * P.eval (Real.log M)| ≤ 3 * C_P8 * x ^ θ' := by
    rw [abs_mul]
    have hP := hP_rpow8 (M : ℝ) (by exact_mod_cast hM_ge1)
    have hM8 : (M : ℝ) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
      calc (M : ℝ) ^ (1 / 8 : ℝ) ≤ (Real.sqrt x) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hM_pos.le hM_le_sq (by norm_num)
        _ = x ^ (1 / 16 : ℝ) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; norm_num
    calc |(M : ℝ) * (M : ℝ) - x| * |P.eval (Real.log M)|
        ≤ (3 * Real.sqrt x) * (C_P8 * x ^ (1 / 16 : ℝ)) :=
          mul_le_mul hM2_gap (hP.trans (mul_le_mul_of_nonneg_left hM8 hC_P8.le))
            (abs_nonneg _) (by positivity)
      _ = 3 * C_P8 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 16 : ℝ)) := by rw [hsq_eq]; ring
      _ = 3 * C_P8 * x ^ (9 / 16 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ 3 * C_P8 * x ^ θ' := mul_le_mul_of_nonneg_left
          (hpow_le _ (le_trans (by norm_num) (le_max_right _ _))) (by positivity)
  have h2 : |(M : ℝ) * E_k (M : ℝ)| ≤ C * x ^ θ' := by
    rw [abs_mul, abs_of_pos hM_pos]
    have hE := hDk (M : ℝ) (by exact_mod_cast hM_ge1)
    have hMθ : (M : ℝ) ^ θ ≤ x ^ (θ / 2) := by
      calc (M : ℝ) ^ θ ≤ (Real.sqrt x) ^ θ := Real.rpow_le_rpow hM_pos.le hM_le_sq hθ0
        _ = x ^ (θ / 2) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; ring
    calc (M : ℝ) * |E_k (M : ℝ)|
        ≤ Real.sqrt x * (C * x ^ (θ / 2)) :=
          mul_le_mul hM_le_sq (hE.trans (mul_le_mul_of_nonneg_left hMθ hC0))
            (abs_nonneg _) (Real.sqrt_nonneg x)
      _ = C * (x ^ (1 / 2 : ℝ) * x ^ (θ / 2)) := by rw [hsq_eq]; ring
      _ = C * x ^ ((1 + θ) / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
      _ ≤ C * x ^ θ' := mul_le_mul_of_nonneg_left (hpow_le _ (le_max_left _ _)) hC0
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma part2_bound (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℝ) (θ C : ℝ)
    (hdegP : P.natDegree = k - 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC0 : 0 ≤ C)
    (hDk : ∀ x : ℝ, 1 ≤ x → |Dk k x - x * P.eval (Real.log x)| ≤ C * x ^ θ)
    (γ E_em : ℕ → ℝ) (hE_nn : ∀ j, 0 ≤ E_em j)
    (hEM : ∀ (j M : ℕ), 1 ≤ M →
      |∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
        ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)| ≤ E_em j * (M : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ (κ B : ℝ), 0 ≤ B ∧ ∀ x : ℝ, 4 ≤ x →
      let M := ⌊Real.sqrt x⌋₊
      |∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
        x * (P.eval (Real.log M) + ((Q_poly k P γ).comp halfX).eval (Real.log x) + κ)| ≤
          B * x ^ (max ((1 + θ) / 2) (7 / 8)) := by
  let E_k : ℝ → ℝ := fun u => Dk k u - u * P.eval (Real.log u)
  let S_P : ℕ → ℝ := fun M =>
    ∑ b ∈ Finset.Icc 1 (M - 1), P.eval (Real.log b) / ((b : ℝ) * ((b : ℝ) + 1))
  let S_E : ℕ → ℝ := fun M =>
    ∑ b ∈ Finset.Icc 1 (M - 1), E_k (b : ℝ) / ((b : ℝ) * ((b : ℝ) + 1))
  obtain ⟨C_P, hC_P, hP_rpow⟩ := poly_abs_le_rpow P (α := 1 / 2) (by norm_num)
  have hS_P_step : ∀ m : ℕ, 1 ≤ m →
      |S_P (m + 1) - S_P m| ≤ C_P * (m : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiff : S_P (m + 1) - S_P m = P.eval (Real.log m) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      dsimp only [S_P]
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) * ((m : ℝ) + 1))]
    have h1 := hP_rpow (m : ℝ) (by exact_mod_cast hm)
    have hden : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    calc |P.eval (Real.log m)| / ((m : ℝ) * ((m : ℝ) + 1))
        ≤ (C_P * (m : ℝ) ^ (1 / 2 : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (C_P * (m : ℝ) ^ (1 / 2 : ℝ)) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hden
      _ = C_P * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2) := mul_div_assoc _ _ _
      _ = C_P * (m : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
          rw [show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hm_pos]
          congr 2; norm_num
  obtain ⟨κ₁, hκ₁⟩ := cauchy_tail_of_step_bound S_P hC_P.le (by norm_num) hS_P_step
  have hδ : 0 < 1 - θ := by linarith
  have hS_E_step : ∀ m : ℕ, 1 ≤ m →
      |S_E (m + 1) - S_E m| ≤ C * (m : ℝ) ^ (-(1 + (1 - θ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiff : S_E (m + 1) - S_E m = E_k (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      dsimp only [S_E]
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) * ((m : ℝ) + 1))]
    have h1 : |E_k (m : ℝ)| ≤ C * (m : ℝ) ^ θ := hDk (m : ℝ) (by exact_mod_cast hm)
    have hden : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    calc |E_k (m : ℝ)| / ((m : ℝ) * ((m : ℝ) + 1))
        ≤ (C * (m : ℝ) ^ θ) / ((m : ℝ) * ((m : ℝ) + 1)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (C * (m : ℝ) ^ θ) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hden
      _ = C * ((m : ℝ) ^ θ / (m : ℝ) ^ 2) := mul_div_assoc _ _ _
      _ = C * (m : ℝ) ^ (-(1 + (1 - θ))) := by
          rw [show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hm_pos]
          congr 2; ring
  obtain ⟨κ₂, hκ₂⟩ := cauchy_tail_of_step_bound S_E hC0 hδ hS_E_step
  obtain ⟨C_P8, hC_P8, hP_rpow8⟩ := poly_abs_le_rpow P (α := 1 / 8) (by norm_num)
  obtain ⟨C_Qlip, hC_Qlip, hQ_lip⟩ := poly_lip_on_log (Q_poly k P γ) (α := 1 / 8) (by norm_num)
  let W_Q : ℝ := ∑ r ∈ Finset.range k, |P.coeff r| * E_em r
  have hW_Q : 0 ≤ W_Q := Finset.sum_nonneg (fun r _ => mul_nonneg (abs_nonneg _) (hE_nn r))
  let B4 : ℝ := C_P8 + C
  let B5 : ℝ := W_Q * (2 : ℝ) ^ (1 / 2 : ℝ)
  let B6 : ℝ := C_P8 * 2
  let B7 : ℝ := C_P * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ)
  let B8 : ℝ := C * ((2 : ℝ) ^ (1 + (1 - θ)) / (1 - θ)) * (2 : ℝ) ^ (1 - θ)
  let B9 : ℝ := C * (2 : ℝ) ^ (1 - θ)
  let B10 : ℝ := 2 * C_Qlip
  refine ⟨κ₂ - κ₁, B4 + B5 + B6 + B7 + B8 + B9 + B10, by positivity, fun x hx4 => ?_⟩
  let θ' : ℝ := max ((1 + θ) / 2) (7 / 8)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let M : ℕ := ⌊Real.sqrt x⌋₊
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hM_ge2 : 2 ≤ M := Nat.le_floor hsqrt_ge2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_le_sq : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsq_lt_M1 : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hM_ge_half_sq : Real.sqrt x / 2 ≤ (M : ℝ) := by linarith
  have hsq_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hM_inv_half : (M : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
    have h := M_inv_rpow_le hx4 (α := 1 / 2) (by norm_num)
    rw [show -(1 / 2 : ℝ) / 2 = -(1 / 4 : ℝ) by norm_num] at h
    exact h
  have hM_inv_δ : (M : ℝ) ^ (-(1 - θ)) ≤ (2 : ℝ) ^ (1 - θ) * x ^ (-(1 - θ) / 2) :=
    M_inv_rpow_le hx4 hδ
  obtain ⟨hlogM_le_sub, hlog_gap⟩ := log_half_gap hx4
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log x / 2 := by linarith
  have hpow_le : ∀ α : ℝ, α ≤ θ' → x ^ α ≤ x ^ θ' :=
    fun α hα => Real.rpow_le_rpow_of_exponent_le hx1 hα
  have hP_expand : ∀ t : ℝ, P.eval t = ∑ r ∈ Finset.range k, P.coeff r * t ^ r := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (le_of_eq hdegP) (by omega : k - 1 < k))]
  have hfrac : |∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
      x * ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) / (b : ℝ)| ≤ B4 * x ^ θ' := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : |∑ b ∈ Finset.Icc 1 M, ((dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
        x * ((dk k b : ℝ) / (b : ℝ)))| ≤ Dk k (M : ℝ) := by
      calc _ ≤ ∑ b ∈ Finset.Icc 1 M, |(dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
            x * ((dk k b : ℝ) / (b : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) := by
            apply Finset.sum_le_sum; intro b hb
            have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
            have heq : (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
                x * ((dk k b : ℝ) / (b : ℝ)) =
                (dk k b : ℝ) * (((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) - x / (b : ℝ)) := by ring
            rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hfl1 : ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) ≤ x / (b : ℝ) := Nat.floor_le (by positivity)
            have hfl2 : x / (b : ℝ) < ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) + 1 :=
              Nat.lt_floor_add_one (x / (b : ℝ))
            have habs : |((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) - x / (b : ℝ)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (dk k b)]
        _ = Dk k (M : ℝ) := by unfold Dk; rw [Nat.floor_natCast]
    have hDkM : Dk k (M : ℝ) ≤ B4 * x ^ θ' := by
      have hM_ge1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      have hDk_est := hDk (M : ℝ) hM_ge1R
      have hP_est := hP_rpow8 (M : ℝ) hM_ge1R
      have h1' : Dk k (M : ℝ) ≤ (M : ℝ) * |P.eval (Real.log M)| + C * (M : ℝ) ^ θ := by
        have := (abs_le.mp hDk_est).2
        have h2 : (M : ℝ) * P.eval (Real.log M) ≤ (M : ℝ) * |P.eval (Real.log M)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hM_pos.le
        linarith
      have hM98 : (M : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) ≤ x ^ (9 / 16 : ℝ) := by
        calc (M : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) = (M : ℝ) ^ (9 / 8 : ℝ) := by
              rw [← Real.rpow_one_add' hM_pos.le (by norm_num)]; congr 1; norm_num
          _ ≤ (Real.sqrt x) ^ (9 / 8 : ℝ) := Real.rpow_le_rpow hM_pos.le hM_le_sq (by norm_num)
          _ = x ^ (9 / 16 : ℝ) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; norm_num
      have hMθ : (M : ℝ) ^ θ ≤ x ^ (θ / 2) := by
        calc (M : ℝ) ^ θ ≤ (Real.sqrt x) ^ θ := Real.rpow_le_rpow hM_pos.le hM_le_sq hθ0
          _ = x ^ (θ / 2) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; ring
      dsimp only [B4]
      calc Dk k (M : ℝ) ≤ (M : ℝ) * (C_P8 * (M : ℝ) ^ (1 / 8 : ℝ)) + C * (M : ℝ) ^ θ :=
            h1'.trans (add_le_add (mul_le_mul_of_nonneg_left hP_est hM_pos.le) le_rfl)
        _ = C_P8 * ((M : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ)) + C * (M : ℝ) ^ θ := by ring
        _ ≤ C_P8 * x ^ θ' + C * x ^ θ' :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hM98.trans (hpow_le _ (le_trans (by norm_num) (le_max_right _ _)))) hC_P8.le)
              (mul_le_mul_of_nonneg_left (hMθ.trans (hpow_le _ (le_trans (by linarith) (le_max_left _ _)))) hC0)
        _ = (C_P8 + C) * x ^ θ' := by ring
    exact h1.trans hDkM
  have habel := abel_sum_dk k M hM_ge1
  have habel_split : ∑ b ∈ Finset.Icc 1 (M - 1),
      Dk k (b : ℝ) / ((b : ℝ) * ((b : ℝ) + 1)) =
      (∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ)) -
      P.eval (Real.log M) / (M : ℝ) - S_P M + S_E M := by
    have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [S_P, S_E]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hrew : (∑ b ∈ Finset.Icc 1 (M - 1), P.eval (Real.log b) / (b : ℝ)) -
        (∑ b ∈ Finset.Icc 1 (M - 1), P.eval (Real.log b) / ((b : ℝ) * ((b : ℝ) + 1))) +
        (∑ b ∈ Finset.Icc 1 (M - 1), E_k (b : ℝ) / ((b : ℝ) * ((b : ℝ) + 1))) =
        ∑ b ∈ Finset.Icc 1 (M - 1), Dk k (b : ℝ) / ((b : ℝ) * ((b : ℝ) + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b hb
      have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hb).1; omega : b ≠ 0)
      have hb1_ne : (b : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [E_k]; field_simp [hb_ne, hb1_ne]; ring
    linarith
  have hQ_sum_x : x * |∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) -
      (Q_poly k P γ).eval (Real.log M)| ≤ B5 * x ^ θ' := by
    have hLHS : ∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) =
        ∑ r ∈ Finset.range k, P.coeff r * ∑ b ∈ Finset.Icc 1 M, (Real.log b) ^ r / (b : ℝ) := by
      have h1 : ∀ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) =
          ∑ r ∈ Finset.range k, P.coeff r * ((Real.log b) ^ r / (b : ℝ)) := by
        intro b _; rw [hP_expand, Finset.sum_div]; apply Finset.sum_congr rfl; intro r _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
    have hQ_sum : |∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) -
        (Q_poly k P γ).eval (Real.log M)| ≤ B5 * x ^ (-(1 / 4 : ℝ)) := by
      rw [hLHS, Q_poly_eval, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ r ∈ Finset.range k, |P.coeff r| *
            |∑ b ∈ Finset.Icc 1 M, (Real.log b) ^ r / (b : ℝ) -
              ((Real.log M) ^ (r + 1) / ((r : ℝ) + 1) + γ r)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            apply Finset.sum_congr rfl; intro r _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ r ∈ Finset.range k, |P.coeff r| * (E_em r * (M : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hEM r M hM_ge1) (abs_nonneg _)
        _ = W_Q * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [W_Q]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ W_Q * ((2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_inv_half hW_Q
        _ = B5 * x ^ (-(1 / 4 : ℝ)) := by dsimp only [B5]; ring
    calc x * |∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) - (Q_poly k P γ).eval (Real.log M)|
        ≤ x * (B5 * x ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hQ_sum hx0.le
      _ = B5 * (x ^ (1 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = B5 * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ B5 * x ^ θ' := mul_le_mul_of_nonneg_left
          (hpow_le _ (le_trans (by norm_num) (le_max_right _ _))) (by positivity)
  have hPM_div : x * |P.eval (Real.log M) / (M : ℝ)| ≤ B6 * x ^ θ' := by
    rw [abs_div, abs_of_pos hM_pos]
    have h1 := hP_rpow8 (M : ℝ) (by exact_mod_cast hM_ge1)
    have hM78 : (M : ℝ) ^ (1 / 8 : ℝ) / (M : ℝ) ≤ 2 * x ^ (-(3 / 8 : ℝ)) := by
      have hM8 : (M : ℝ) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
        calc (M : ℝ) ^ (1 / 8 : ℝ) ≤ (Real.sqrt x) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow hM_pos.le hM_le_sq (by norm_num)
          _ = x ^ (1 / 16 : ℝ) := by rw [hsq_eq, ← Real.rpow_mul hx0.le]; congr 1; norm_num
      have hinv : 1 / (M : ℝ) ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
        calc 1 / (M : ℝ) ≤ 1 / (Real.sqrt x / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_ge_half_sq
          _ = 2 * x ^ (-(1 / 2 : ℝ)) := by
              rw [hsq_eq, Real.rpow_neg hx0.le]
              field_simp [(Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)).ne']
      calc (M : ℝ) ^ (1 / 8 : ℝ) / (M : ℝ) = (M : ℝ) ^ (1 / 8 : ℝ) * (1 / (M : ℝ)) := by ring
        _ ≤ x ^ (1 / 16 : ℝ) * (2 * x ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hM8 hinv (by positivity) (by positivity)
        _ = 2 * (x ^ (1 / 16 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * x ^ (-(7 / 16 : ℝ)) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
        _ ≤ 2 * x ^ (-(3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
    dsimp only [B6]
    calc x * (|P.eval (Real.log M)| / (M : ℝ))
        ≤ x * ((C_P8 * (M : ℝ) ^ (1 / 8 : ℝ)) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hM_pos.le) hx0.le
      _ = C_P8 * x * ((M : ℝ) ^ (1 / 8 : ℝ) / (M : ℝ)) := by ring
      _ ≤ C_P8 * x * (2 * x ^ (-(3 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hM78 (by positivity)
      _ = (C_P8 * 2) * (x ^ (1 : ℝ) * x ^ (-(3 / 8 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = (C_P8 * 2) * x ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ (C_P8 * 2) * x ^ θ' :=
          mul_le_mul_of_nonneg_left (hpow_le _ (le_trans (by norm_num) (le_max_right _ _))) (by positivity)
  have hSP_err : x * |S_P M - κ₁| ≤ B7 * x ^ θ' := by
    have h1 := hκ₁ M hM_ge1
    dsimp only [B7]
    calc x * |S_P M - κ₁|
        ≤ x * (C_P * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hx0.le
      _ ≤ x * (C_P * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_inv_half (by positivity)) hx0.le
      _ = C_P * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            (x ^ (1 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = C_P * ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
            x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (le_trans (by norm_num) (le_max_right _ _))) (by positivity)
  have hSE_err : x * |S_E M - κ₂| ≤ B8 * x ^ θ' := by
    have h1 := hκ₂ M hM_ge1
    dsimp only [B8]
    calc x * |S_E M - κ₂|
        ≤ x * (C * ((2 : ℝ) ^ (1 + (1 - θ)) / (1 - θ)) * (M : ℝ) ^ (-(1 - θ))) :=
          mul_le_mul_of_nonneg_left h1 hx0.le
      _ ≤ x * (C * ((2 : ℝ) ^ (1 + (1 - θ)) / (1 - θ)) *
            ((2 : ℝ) ^ (1 - θ) * x ^ (-(1 - θ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_inv_δ (by positivity)) hx0.le
      _ = C * ((2 : ℝ) ^ (1 + (1 - θ)) / (1 - θ)) * (2 : ℝ) ^ (1 - θ) *
            (x ^ (1 : ℝ) * x ^ (-(1 - θ) / 2)) := by rw [Real.rpow_one]; ring
      _ = C * ((2 : ℝ) ^ (1 + (1 - θ)) / (1 - θ)) * (2 : ℝ) ^ (1 - θ) *
            x ^ ((1 + θ) / 2) := by rw [← Real.rpow_add hx0]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (le_max_left _ _)) (by positivity)
  have hEM_div : x * |E_k (M : ℝ) / (M : ℝ)| ≤ B9 * x ^ θ' := by
    rw [abs_div, abs_of_pos hM_pos]
    have h1 : |E_k (M : ℝ)| ≤ C * (M : ℝ) ^ θ := hDk (M : ℝ) (by exact_mod_cast hM_ge1)
    have h2 : (M : ℝ) ^ θ / (M : ℝ) = (M : ℝ) ^ (-(1 - θ)) := by
      rw [← Real.rpow_sub_one hM_pos.ne']; congr 1; ring
    dsimp only [B9]
    calc x * (|E_k (M : ℝ)| / (M : ℝ))
        ≤ x * ((C * (M : ℝ) ^ θ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hM_pos.le) hx0.le
      _ = x * (C * (M : ℝ) ^ (-(1 - θ))) := by rw [mul_div_assoc, h2]
      _ ≤ x * (C * ((2 : ℝ) ^ (1 - θ) * x ^ (-(1 - θ) / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_inv_δ hC0) hx0.le
      _ = C * (2 : ℝ) ^ (1 - θ) * (x ^ (1 : ℝ) * x ^ (-(1 - θ) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = C * (2 : ℝ) ^ (1 - θ) * x ^ ((1 + θ) / 2) := by
          rw [← Real.rpow_add hx0]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (le_max_left _ _)) (by positivity)
  have hQ_lip_err : x * |(Q_poly k P γ).eval (Real.log M) -
      ((Q_poly k P γ).comp halfX).eval (Real.log x)| ≤ B10 * x ^ θ' := by
    have hcomp_eval : ((Q_poly k P γ).comp halfX).eval (Real.log x) =
        (Q_poly k P γ).eval (Real.log x / 2) := by
      rw [Polynomial.eval_comp]; dsimp only [halfX]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; congr 1; ring
    rw [hcomp_eval, abs_sub_comm]
    have h1 := hQ_lip (Real.log (M : ℝ)) (Real.log x / 2)
      (Real.log_nonneg (by exact_mod_cast hM_ge1)) hlogM_le
    have hexp : Real.exp (Real.log x / 2) = Real.sqrt x := by
      rw [← Real.log_sqrt hx0.le, Real.exp_log (Real.sqrt_pos.mpr hx0)]
    rw [hexp, hsq_eq, ← Real.rpow_mul hx0.le] at h1
    dsimp only [B10]
    calc x * |(Q_poly k P γ).eval (Real.log x / 2) - (Q_poly k P γ).eval (Real.log M)|
        ≤ x * (C_Qlip * x ^ (1 / 2 * (1 / 8) : ℝ) * (Real.log x / 2 - Real.log M)) :=
          mul_le_mul_of_nonneg_left h1 hx0.le
      _ ≤ x * (C_Qlip * x ^ (1 / 2 * (1 / 8) : ℝ) * (2 * x ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_gap (by positivity)) hx0.le
      _ = 2 * C_Qlip * (x ^ (1 : ℝ) * x ^ (1 / 16 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_one]; norm_num; ring
      _ = 2 * C_Qlip * x ^ (9 / 16 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hpow_le _ (le_trans (by norm_num) (le_max_right _ _))) (by positivity)
  have hDkM_eq : Dk k (M : ℝ) / (M : ℝ) = P.eval (Real.log M) + E_k (M : ℝ) / (M : ℝ) := by
    dsimp only [E_k]; field_simp [hM_pos.ne']; ring
  have hdiff_all : ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
      x * (P.eval (Real.log M) + ((Q_poly k P γ).comp halfX).eval (Real.log x) + (κ₂ - κ₁)) =
      (∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
        x * ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) / (b : ℝ)) +
      x * (E_k (M : ℝ) / (M : ℝ)) +
      x * (∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) - (Q_poly k P γ).eval (Real.log M)) +
      x * ((Q_poly k P γ).eval (Real.log M) - ((Q_poly k P γ).comp halfX).eval (Real.log x)) -
      x * (P.eval (Real.log M) / (M : ℝ)) -
      x * (S_P M - κ₁) +
      x * (S_E M - κ₂) := by
    have hsum_eq : x * ∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) / (b : ℝ) =
        x * (P.eval (Real.log M) + E_k (M : ℝ) / (M : ℝ) +
          (∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ)) -
          P.eval (Real.log M) / (M : ℝ) - S_P M + S_E M) := by
      rw [habel, habel_split, hDkM_eq]; ring
    linarith
  change |∑ b ∈ Finset.Icc 1 M, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
      x * (P.eval (Real.log M) + ((Q_poly k P γ).comp halfX).eval (Real.log x) + (κ₂ - κ₁))| ≤ _
  rw [hdiff_all]
  have htri7 : ∀ a1 a2 a3 a4 a5 a6 a7 : ℝ,
      |a1 + a2 + a3 + a4 - a5 - a6 + a7| ≤
        |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| := by
    intro a1 a2 a3 a4 a5 a6 a7
    have t1 := abs_add_le (a1 + a2 + a3 + a4 - a5 - a6) a7
    have t2 := abs_sub (a1 + a2 + a3 + a4 - a5) a6
    have t3 := abs_sub (a1 + a2 + a3 + a4) a5
    have t4 := abs_add_le (a1 + a2 + a3) a4
    have t5 := abs_add_le (a1 + a2) a3
    have t6 := abs_add_le a1 a2
    linarith
  refine (htri7 _ _ _ _ _ _ _).trans ?_
  have hm2 : |x * (E_k (M : ℝ) / (M : ℝ))| = x * |E_k (M : ℝ) / (M : ℝ)| := by
    rw [abs_mul, abs_of_pos hx0]
  have hm3 : |x * (∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) -
      (Q_poly k P γ).eval (Real.log M))| =
      x * |∑ b ∈ Finset.Icc 1 M, P.eval (Real.log b) / (b : ℝ) - (Q_poly k P γ).eval (Real.log M)| := by
    rw [abs_mul, abs_of_pos hx0]
  have hm4 : |x * ((Q_poly k P γ).eval (Real.log M) -
      ((Q_poly k P γ).comp halfX).eval (Real.log x))| =
      x * |(Q_poly k P γ).eval (Real.log M) - ((Q_poly k P γ).comp halfX).eval (Real.log x)| := by
    rw [abs_mul, abs_of_pos hx0]
  have hm5 : |x * (P.eval (Real.log M) / (M : ℝ))| = x * |P.eval (Real.log M) / (M : ℝ)| := by
    rw [abs_mul, abs_of_pos hx0]
  have hm6 : |x * (S_P M - κ₁)| = x * |S_P M - κ₁| := by rw [abs_mul, abs_of_pos hx0]
  have hm7 : |x * (S_E M - κ₂)| = x * |S_E M - κ₂| := by rw [abs_mul, abs_of_pos hx0]
  rw [hm2, hm3, hm4, hm5, hm6, hm7]
  linarith

/-- Induction on `k ≥ 1`: power-saving polynomial asymptotic for `Dk k x`. -/
private lemma Dk_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    ∃ (P : Polynomial ℝ) (θ C : ℝ),
      P.natDegree = k - 1 ∧
      P.leadingCoeff = 1 / ((k - 1).factorial : ℝ) ∧
      0 ≤ θ ∧ θ < 1 ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → |Dk k x - x * P.eval (Real.log x)| ≤ C * x ^ θ := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨Polynomial.C 1, 0, 1, by simp, by simp, le_rfl, by norm_num, by norm_num, ?_⟩
      intro x hx
      rw [Dk_one, Polynomial.eval_C, mul_one, Real.rpow_zero, mul_one]
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨P, θ, C, hdegP, hleadP, hθ0, hθ1, hC0, hDk⟩ := ih hk_pos
      have hcoeff_top : P.coeff (k - 1) = 1 / ((k - 1).factorial : ℝ) := by
        rw [← hleadP, Polynomial.leadingCoeff, hdegP]
      let γ : ℕ → ℝ := fun j => Classical.choose (euler_maclaurin_log_pow j)
      let E_em : ℕ → ℝ := fun j => Classical.choose (Classical.choose_spec (euler_maclaurin_log_pow j))
      have hE_nn : ∀ j : ℕ, 0 ≤ E_em j := fun j =>
        (Classical.choose_spec (Classical.choose_spec (euler_maclaurin_log_pow j))).1
      have hEM : ∀ (j M : ℕ), 1 ≤ M →
          |∑ a ∈ Finset.Icc 1 M, (Real.log a) ^ j / (a : ℝ) -
            ((Real.log M) ^ (j + 1) / ((j : ℝ) + 1) + γ j)| ≤ E_em j * (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        fun j => (Classical.choose_spec (Classical.choose_spec (euler_maclaurin_log_pow j))).2
      obtain ⟨B1, hB1_nn, hB1⟩ :=
        part1_bound k hk_pos P θ C hdegP hθ0 hθ1 hC0 hDk γ E_em hE_nn hEM
      obtain ⟨κ, B2, hB2_nn, hB2⟩ :=
        part2_bound k hk_pos P θ C hdegP hθ0 hθ1 hC0 hDk γ E_em hE_nn hEM
      obtain ⟨B3, hB3_nn, hB3⟩ :=
        part3_bound k P θ C hθ0 hC0 hDk
      let P_new : Polynomial ℝ := P1_poly k P γ + (Q_poly k P γ).comp halfX + Polynomial.C κ
      obtain ⟨hPnew_deg, hPnew_lead⟩ := Pnew_deg_and_lead k hk_pos P γ κ hcoeff_top
      let θ' : ℝ := max ((1 + θ) / 2) (7 / 8)
      have hθ'_nn : 0 ≤ θ' := le_trans (by norm_num) (le_max_right _ _)
      have hθ'_lt : θ' < 1 := max_lt (by linarith) (by norm_num)
      obtain ⟨C_small_P, hC_small_P, hPnew_rpow⟩ := poly_abs_le_rpow P_new (α := 1) (by norm_num)
      let C_all : ℝ := max (B1 + B2 + B3) (Dk (k + 1) 4 + 16 * C_small_P)
      have hC_all_nn : 0 ≤ C_all := le_trans (by linarith) (le_max_left _ _)
      refine ⟨P_new, θ', C_all, hPnew_deg, hPnew_lead,
        hθ'_nn, hθ'_lt, hC_all_nn, fun x hx1 => ?_⟩
      by_cases hx4 : 4 ≤ x
      · have hhyp := Dk_hyperbola k hx1
        have hp1 := hB1 x hx4
        have hp2 := hB2 x hx4
        have hp3 := hB3 x hx4
        have hPnew_eval : P_new.eval (Real.log x) =
            (P1_poly k P γ).eval (Real.log x) +
            (((Q_poly k P γ).comp halfX).eval (Real.log x) + κ) := by
          dsimp only [P_new]; simp only [Polynomial.eval_add, Polynomial.eval_C]; ring
        have hcomb : Dk (k + 1) x - x * P_new.eval (Real.log x) =
            (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, Dk k (x / (a : ℝ)) -
              x * (P1_poly k P γ).eval (Real.log x)) +
            (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
              x * (P.eval (Real.log (⌊Real.sqrt x⌋₊ : ℝ)) +
                ((Q_poly k P γ).comp halfX).eval (Real.log x) + κ)) -
            ((⌊Real.sqrt x⌋₊ : ℝ) * Dk k (⌊Real.sqrt x⌋₊ : ℝ) -
              x * P.eval (Real.log (⌊Real.sqrt x⌋₊ : ℝ))) := by
          rw [hhyp, hPnew_eval]; ring
        have hsum : |Dk (k + 1) x - x * P_new.eval (Real.log x)| ≤ (B1 + B2 + B3) * x ^ θ' := by
          rw [hcomb]
          have t1 := abs_sub
            ((∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, Dk k (x / (a : ℝ)) -
              x * (P1_poly k P γ).eval (Real.log x)) +
            (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
              x * (P.eval (Real.log (⌊Real.sqrt x⌋₊ : ℝ)) +
                ((Q_poly k P γ).comp halfX).eval (Real.log x) + κ)))
            ((⌊Real.sqrt x⌋₊ : ℝ) * Dk k (⌊Real.sqrt x⌋₊ : ℝ) -
              x * P.eval (Real.log (⌊Real.sqrt x⌋₊ : ℝ)))
          have t2 := abs_add_le
            (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, Dk k (x / (a : ℝ)) -
              x * (P1_poly k P γ).eval (Real.log x))
            (∑ b ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (dk k b : ℝ) * ((⌊x / (b : ℝ)⌋₊ : ℕ) : ℝ) -
              x * (P.eval (Real.log (⌊Real.sqrt x⌋₊ : ℝ)) +
                ((Q_poly k P γ).comp halfX).eval (Real.log x) + κ))
          linarith
        exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · push Not at hx4
        have hx0 : 0 ≤ x := by linarith
        have h1 : |Dk (k + 1) x| ≤ Dk (k + 1) 4 := by
          rw [abs_of_nonneg (Dk_nonneg (k + 1) x)]
          exact Dk_mono (k + 1) hx4.le
        have h2 : |x * P_new.eval (Real.log x)| ≤ 16 * C_small_P := by
          rw [abs_mul, abs_of_nonneg hx0]
          have hP := hPnew_rpow x hx1
          rw [Real.rpow_one] at hP
          have hCnn : 0 ≤ C_small_P := hC_small_P.le
          have hxx : x * x ≤ 16 := by nlinarith
          have h1' : x * |P_new.eval (Real.log x)| ≤ x * (C_small_P * x) :=
            mul_le_mul_of_nonneg_left hP hx0
          nlinarith
        have h3 : |Dk (k + 1) x - x * P_new.eval (Real.log x)| ≤ Dk (k + 1) 4 + 16 * C_small_P := by
          have := abs_sub (Dk (k + 1) x) (x * P_new.eval (Real.log x))
          linarith
        have hxθ : (1 : ℝ) ≤ x ^ θ' := Real.one_le_rpow hx1 hθ'_nn
        have hle_max : Dk (k + 1) 4 + 16 * C_small_P ≤ C_all := le_max_right _ _
        have hnn : 0 ≤ Dk (k + 1) 4 + 16 * C_small_P := by
          have := Dk_nonneg (k + 1) 4; positivity
        nlinarith

/-! ## Section 4: Final assembly of `H1` -/

theorem main_proof : H1 := by
  intro k hk
  obtain ⟨P, θ, C, hdeg, _, _, hθ1, hC0, hDk⟩ := Dk_asymptotic k (by omega)
  refine ⟨P, hdeg, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hneg : θ - 1 < 0 := by linarith
  have htend : Tendsto (fun t : ℝ => C * Real.exp ((θ - 1) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (θ - 1) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp ((θ - 1) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul C
  obtain ⟨T₀, hT₀⟩ := (tendsto_order.mp htend).2 ε hε |> Filter.eventually_atTop.mp
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T₀ ≤ t := le_trans (le_max_left _ _) ht
  rw [Real.dist_eq, sub_zero]
  have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hbound := hDk (Real.exp t) hexp_ge1
  rw [Real.log_exp] at hbound
  have hdiv : Dk k (Real.exp t) / Real.exp t - P.eval t =
      (Dk k (Real.exp t) - Real.exp t * P.eval t) / Real.exp t := by
    field_simp [hexp_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hexp_pos]
  have hrpow : (Real.exp t) ^ θ / Real.exp t = Real.exp ((θ - 1) * t) := by
    rw [← Real.exp_mul, ← Real.exp_sub]
    congr 1; ring
  calc |Dk k (Real.exp t) - Real.exp t * P.eval t| / Real.exp t
      ≤ (C * (Real.exp t) ^ θ) / Real.exp t := div_le_div_of_nonneg_right hbound hexp_pos.le
    _ = C * Real.exp ((θ - 1) * t) := by rw [mul_div_assoc, hrpow]
    _ < ε := hT₀ t htT

end PiltzR2H1

theorem OMA.solution :
    OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2.H1 := by
  exact PiltzR2H1.main_proof
