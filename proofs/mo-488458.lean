import OMAStatements.S_mo_488458
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf
  have hD : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f) := fun k =>
    ContDiff.differentiable_iteratedDeriv' k (by
      have := contDiff_infty.1 hf (k + 1)
      exact_mod_cast this)
  have key : ∀ n : ℕ, ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) =
      fun x => ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
    intro n
    induction n with
    | zero => funext x; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      have hder : ∀ k ∈ Finset.range (n + 1), HasDerivAt
          (fun t => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t)
          ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) * iteratedDeriv k f x +
            (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x) x := by
        intro k _
        have h1 := (hasDerivAt_pow k x).const_mul (Nat.stirlingSecond n k : ℝ)
        have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
          rw [iteratedDeriv_succ]
          exact (hD k x).hasDerivAt
        exact h1.mul h2
      have hsumder := HasDerivAt.fun_sum hder
      rw [hsumder.deriv]
      have hterm : ∀ k : ℕ, x * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1)) *
            iteratedDeriv k f x + (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv (k + 1) f x)
          = (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x) +
            (Nat.stirlingSecond n k : ℝ) * (x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
        intro k
        rcases k with _ | k
        · simp
          ring
        · rw [Nat.add_sub_cancel, pow_succ]
          push_cast
          ring
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
      have hshift : ∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x) =
          ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) *
            (x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
        have h1 := Finset.sum_range_succ
          (fun k => (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x)) (n + 1)
        have h2 := Finset.sum_range_succ'
          (fun k => (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * (x ^ k * iteratedDeriv k f x)) (n + 1)
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < n + 1)] at h1
        push_cast at h1 h2
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h1 h2
        rw [← h1, h2]
      rw [hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]
      push_cast
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      ring
  intro n x
  rw [key n]
