import OMAStatements.S_mo_190904

/-!
Following #80372 by @joaonevess and the shorter proof in #230376.
Multiply by the factors from both derivatives before telescoping. No division
by x or by x+k is required, so the same computation covers x = 0.
-/

open Finset OMA.S_mo_190904

private lemma ratio_cancel (x k : ℕ) :
    ratio x k * (x + 1 + k : ℕ) * (x + k : ℕ) = (x : ℝ) * (x + 1) := by
  induction k with
  | zero => simp [ratio, mul_comm]
  | succ k ih =>
    rw [ratio, prod_range_succ, ← ratio, ← ih]
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_190904.main := by
  intro x t _
  let n := t - x
  let s := range (n + 1)
  let c (k : ℕ) := ratio x k * (n.choose k : ℝ) * (-1 : ℝ) ^ k
  let f₁ (u : ℝ) := ∑ k ∈ s, c k * (x + 1 + k : ℕ) * u ^ (x + k)
  let f₂ (u : ℝ) := (x : ℝ) * (x + 1) * u ^ (x - 1) * (1 - u) ^ n
  have h₁ (u : ℝ) : HasDerivAt (hypergeom x t) (f₁ u) u := by
    have hf : hypergeom x t = fun v => ∑ k ∈ s, c k * v ^ (x + 1 + k) := by
      funext v
      rw [hypergeom, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [show -v = (-1 : ℝ) * v by ring, mul_pow, pow_add]
      dsimp [c, n]
      ring
    rw [hf]
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [mul_assoc, show x + 1 + k - 1 = x + k by omega] using
      (hasDerivAt_pow (x + 1 + k) u).const_mul (c k)
  have h₂ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    unfold f₁ f₂
    rw [sub_eq_add_neg, add_comm (1 : ℝ), add_pow, mul_sum]
    apply HasDerivAt.fun_sum
    intro k _
    refine HasDerivAt.congr_deriv ((hasDerivAt_pow (x + k) u).const_mul (c k * (x + 1 + k : ℕ))) ?_
    simp only [c, one_pow, mul_one, show -u = (-1 : ℝ) * u by ring, mul_pow]
    have hc := ratio_cancel x k
    by_cases hx : x = 0
    · rw [hx] at hc ⊢
      simp only [Nat.cast_zero, zero_mul] at hc ⊢
      linear_combination (n.choose k : ℝ) * (-1 : ℝ) ^ k * u ^ (0 + k - 1) * hc
    · rw [show x + k - 1 = x - 1 + k by omega, pow_add]
      linear_combination (n.choose k : ℝ) * (-1 : ℝ) ^ k * u ^ (x - 1) * u ^ k * hc
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo (0 : ℝ) 1)
    (fun u _ => (h₁ u).continuousAt.continuousWithinAt)
    (fun u _ => (h₁ u).hasDerivWithinAt)
    (fun u _ => (h₂ u).hasDerivWithinAt) ?_
  intro u hu
  rw [interior_Ioo] at hu
  have := hu.1
  have := sub_pos.mpr hu.2
  unfold f₂
  positivity
