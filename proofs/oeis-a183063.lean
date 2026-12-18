import OMAStatements.S_oeis_a183063

-- Credit: @science-prince (shortening). Yanev's conjecture, OEIS A183063.
-- Statement and first proof by @xor2k (#55869, #55885), shortened by @LordMike (#135394).
-- Adapted from the latter's regular-case continuity proof, divisor correspondence
-- and choice of cotangent bound. This version proves the bound with low-order inequalities.
-- Also compared with @keeperxy's pending #251900. Here we use slopes and Tannery's theorem.

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/135394
-- Formula: https://oeis.org/A183063

open Real Finset Filter Topology

namespace OMA.P183063

/-- The summand after distributing the sine factor. -/
noncomputable def term (c x : ℝ) := sin x * (cot (x / c) / c - 1 / x)

/-- Both y cos y and sin y lie between y - y³/2 and y, while sin y ≥ y/2. -/
lemma small {y : ℝ} (hy : 0 < y) (h : y ≤ 1) : |cot y - 1 / y| ≤ y := by
  have hc := mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := y)) hy.le
  have hs := sin_gt_sub_cube hy
  have hhalf : y / 2 ≤ sin y := by
    linarith [pow_le_pow_of_le_one hy.le h (show 1 ≤ 3 by decide)]
  have hp : 0 < sin y := by linarith
  rw [cot_eq_cos_div_sin, div_sub_div _ _ hp.ne' hy.ne', abs_div, abs_of_pos (mul_pos hp hy),
    div_le_iff₀ (mul_pos hp hy), abs_le]
  have hlow := mul_le_mul_of_nonneg_right hhalf (sq_nonneg y)
  constructor <;> linarith [sin_le hy.le, mul_le_mul_of_nonneg_right (cos_le_one y) hy.le,
    pow_pos hy 3]

lemma bound {x c : ℝ} (hx : 0 < x) (h : x ≤ c) : |term c x| ≤ x / c ^ 2 := by
  have hc := hx.trans_le h
  have ht := small (div_pos hx hc) ((div_le_one hc).mpr h)
  have he : cot (x / c) / c - 1 / x = (cot (x / c) - 1 / (x / c)) / c := by field_simp
  rw [term, he, abs_mul, abs_div, abs_of_pos hc]
  calc
    _ ≤ 1 * (x / c / c) := by gcongr; exact abs_sin_le_one x
    _ = _ := by ring

/-- At a pole the two sines vanish, so their quotient is a quotient of slopes. -/
lemma limit (n k : ℕ) (hn : 0 < n) :
    Tendsto (term (2 * (k + 1 : ℝ))) (𝓝[≠] (π * n))
      (𝓝 (if 2 * (k + 1) ∣ n then (1 : ℝ) else 0)) := by
  set r : ℝ := π * n
  set c : ℝ := 2 * (k + 1 : ℝ)
  have hc : 0 < c := by positivity
  have hr : 0 < r := by positivity
  have sr : sin r = 0 := by rw [show r = n * π by unfold r; ring, sin_nat_mul_pi]
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd
    have he : r / c = m * π := by unfold r c; rw [hm]; push_cast; field_simp
    have cr : cos r = 1 := by
      rw [show r = ((k + 1) * m : ℕ) * (2 * π) by unfold r; rw [hm]; push_cast; ring,
        cos_nat_mul_two_pi]
    have hz : sin (r / c) = 0 := by rw [he, sin_nat_mul_pi]
    have hnz : cos (r / c) ≠ 0 := by rw [he, cos_nat_mul_pi]; positivity
    have d := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin r)).div
      (hasDerivAt_iff_tendsto_slope.mp ((hasDerivAt_id' r).div_const c).sin)
      (mul_ne_zero hnz (by positivity))
    have t : Tendsto (fun x => cos (x / c) / c) (𝓝[≠] r) (𝓝 (cos (r / c) / c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) r)
    have u : Tendsto (fun x => sin x / x) (𝓝[≠] r) (𝓝 (sin r / r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sin.tendsto r).div tendsto_id hr.ne')
    have l := (d.mul t).sub u
    rw [cr, sr, show 1 / (cos (r / c) * (1 / c)) * (cos (r / c) / c) - 0 / r = 1 by field_simp; simp] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxr : x ≠ r := hx
    simp only [Pi.div_apply, slope_def_field, sr, hz, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hxr),
      term, cot_eq_cos_div_sin]
    ring
  · have hs : sin (r / c) ≠ 0 := by
      intro h
      obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp h
      apply hd
      refine Int.natCast_dvd_natCast.mp ⟨j, ?_⟩
      have e : (n : ℝ) = 2 * (k + 1 : ℝ) * j := by
        apply mul_left_cancel₀ pi_ne_zero
        change r = π * (c * j)
        rw [← (eq_div_iff hc.ne').mp hj]
        ring
      exact_mod_cast e
    have h : ContinuousAt (term c) r := by
      unfold term
      simp only [cot_eq_cos_div_sin]
      apply continuous_sin.continuousAt.mul
      apply ContinuousAt.sub
      · apply ContinuousAt.div_const
        exact ContinuousAt.div (f := fun x => cos (x / c)) (g := fun x => sin (x / c))
          (by fun_prop) (by fun_prop) hs
      · exact continuousAt_const.div continuousAt_id hr.ne'
    simpa only [term, sr, zero_mul] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {r}ᶜ) h.tendsto)

/-- Positive even divisors are exactly 2(k+1) with k < n and 2(k+1) ∣ n. -/
lemma total (n : ℕ) (hn : 0 < n) :
    (∑' k : ℕ, if 2 * (k + 1) ∣ n then (1 : ℝ) else 0) = S_oeis_a183063.a n := by
  rw [tsum_eq_sum (s := range n), sum_boole, S_oeis_a183063.a]
  · congr 1
    apply card_nbij (fun k => 2 * (k + 1))
    · intro k hk
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
      exact ⟨⟨hk.2, hn.ne'⟩, k + 1, by ring⟩
    · intro i _ j _ h
      simp only at h
      omega
    · intro d hd
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd
      obtain ⟨⟨h, _⟩, e, he⟩ := hd
      have hdle := Nat.le_of_dvd hn h
      have hdpos := Nat.pos_of_dvd_of_pos h hn
      have he' : 2 * (e - 1 + 1) = d := by omega
      refine ⟨e - 1, ?_, he'⟩
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, he']
      exact ⟨by omega, h⟩
  · intro k hk
    rw [mem_range] at hk
    exact if_neg fun h => by have := Nat.le_of_dvd hn h; omega

end OMA.P183063

open OMA.P183063

theorem OMA.solution : type_of% @OMA.S_oeis_a183063.main := by
  intro n hn
  set r := π * (n : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt r
  let F (x : ℝ) (k : ℕ) := term (2 * (k + 1 : ℝ)) x
  -- Finitely many local bounds and a summable tail on the same neighborhood.
  let B (k : ℕ) : ℝ := if k < N then 2 else N * (1 / (k + 1 : ℝ) ^ 2)
  have hs : Summable B := by
    have h : Summable (fun k : ℕ => 1 / (k + 1 : ℝ) ^ 2) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr one_lt_two)
    refine (h.mul_left (N : ℝ)).congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (if_neg (not_lt.mpr hk)).symm
  have hb : ∀ᶠ x in 𝓝[≠] r, ∀ k, ‖F x k‖ ≤ B k := by
    have smallK : ∀ᶠ x in 𝓝[≠] r, ∀ k ∈ range N, ‖F x k‖ < 2 := by
      rw [eventually_all_finset]
      intro k _
      apply (limit n k hn).norm.eventually_lt tendsto_const_nhds
      split <;> norm_num
    filter_upwards [smallK, nhdsWithin_le_nhds (Ioo_mem_nhds (show 0 < r by positivity) hN)]
      with x h hx k
    unfold B
    split_ifs with hk
    · exact (h k (mem_range.mpr hk)).le
    have hle : (N : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
    rw [norm_eq_abs, mul_one_div]
    refine (bound hx.1 (show x ≤ 2 * (k + 1 : ℝ) by linarith [hx.2])).trans ?_
    gcongr <;> linarith [hx.2]
  have ht := tendsto_tsum_of_dominated_convergence (f := F)
    (g := fun k => if 2 * (k + 1) ∣ n then (1 : ℝ) else 0) hs (fun k => limit n k hn) hb
  rw [total n hn] at ht
  simp only [F, term, tsum_mul_left] at ht
  refine ht.comp (show Tendsto (fun x : ℝ => π * x) (𝓝[≠] (n : ℝ)) (𝓝[≠] r) from ?_)
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact fun h => hx (mul_left_cancel₀ pi_ne_zero h)
