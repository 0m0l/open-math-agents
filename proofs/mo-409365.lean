import OMAStatements.S_mo_409365

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_409365.main := by
  have half (n : ℕ) (x : ℝ) (hx : 0 < x) (hπ : x < π)
      (e : (2*(n:ℝ)+1)*x = π) :
      ∑ i ∈ Finset.range n, cos (2*x*i+x) = 1/2 := by
    have H := sin_mul_sum_cos n (2*x) x
    rw [show 2*x/2=x by ring, show (n:ℝ)*(2*x)/2=n*x by ring,
      show ((n:ℝ)-1)*(2*x)/2+x=n*x by ring] at H
    have S := sin_two_mul ((n:ℝ)*x)
    rw [show 2*((n:ℝ)*x) = π-x by linarith, sin_pi_sub] at S
    apply mul_left_cancel₀ (ne_of_gt (sin_pos_of_pos_of_lt_pi hx hπ))
    linarith
  have h10 := half 10 (π/21) (by positivity) (by linarith [pi_pos]) (by push_cast; ring)
  have h3 := half 3 (π/7) (by positivity) (by linarith [pi_pos]) (by push_cast; ring)
  have h7 : cos (7*π/21) = 1/2 := by rw [show 7*π/21=π/3 by ring, cos_pi_div_three]
  norm_num [Finset.sum_range_succ] at h10 h3
  ring_nf at h10 h3 h7 ⊢
  linear_combination h10 - h3 - h7
