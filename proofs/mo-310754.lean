import OMAStatements.S_mo_310754
import Mathlib

/-!
Write `α = s ^ 2` with `0 ≤ s < 1`. If `X k = 2` then `k ≥ 1` and the factor `(2 - X k) ^ 2` kills
the middle term, so `X (k + 1) = s * X k`. Once `X (t + 1) = s * X t`, the middle term vanishes
again and `X (t + 2) = s * X (t + 1)`. Hence `X (k + m) = 2 * s ^ m`, which tends to `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _ hrec hk
  obtain ⟨k, hk⟩ := hk
  obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = α :=
    ⟨Real.sqrt α, Real.sqrt_nonneg _, Real.sq_sqrt hα0.le⟩
  subst hss
  have hs1 : s < 1 := by nlinarith
  cases k with
  | zero => rw [hX0] at hk; norm_num at hk
  | succ j =>
    have h1 : X (j + 2) = s * X (j + 1) := by
      have e : X (j + 2) = Real.sqrt ((s * 2) ^ 2) := by
        rw [hrec j, hk]
        congr 1
        ring
      rw [e, Real.sqrt_sq (mul_nonneg hs0 zero_le_two), hk]
    have step : ∀ t, X (t + 1) = s * X t → 0 ≤ X t → X (t + 2) = s * X (t + 1) := by
      intro t h h0
      have e : X (t + 2) = Real.sqrt ((s * (s * X t)) ^ 2) := by
        rw [hrec t, h]
        congr 1
        ring
      rw [e, Real.sqrt_sq (mul_nonneg hs0 (mul_nonneg hs0 h0)), h]
    have main : ∀ m, X (j + 1 + m) = 2 * s ^ m ∧ X (j + 1 + m + 1) = 2 * s ^ (m + 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨by rw [add_zero, hk, pow_zero, mul_one], ?_⟩
        rw [add_zero, show j + 1 + 1 = j + 2 by ring, h1, hk]
        ring
      | succ m ih =>
        refine ⟨by rw [← add_assoc, ih.2], ?_⟩
        have := step (j + 1 + m) (by rw [ih.1, ih.2]; ring) (by rw [ih.1]; positivity)
        rw [show j + 1 + (m + 1) + 1 = j + 1 + m + 2 by ring, this, ih.2]
        ring
    rw [← Filter.tendsto_add_atTop_iff_nat (j + 1)]
    have hfun : (fun n => X (n + (j + 1))) = fun n => 2 * s ^ n :=
      funext fun n => by rw [add_comm n]; exact (main n).1
    rw [hfun]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul 2
    rw [mul_zero] at this
    exact this
