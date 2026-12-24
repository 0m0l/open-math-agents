import OMAStatements.S_mo_206497

open OMA.S_mo_206497

theorem OMA.solution : type_of% @OMA.S_mo_206497.main := by
  intro q v m k c a hq hv hc he
  have h (t : ℝ) :
      HasDerivAt (fun s => m * (v s)^2 + k * (q s)^2)
        (-2 * c * (v t)^2) t := by
    have hd : HasDerivAt (fun s => m * (v s)^2 + k * (q s)^2)
        (m * (2 * v t ^ (2 - 1 : ℕ) * a t) + k * (2 * q t ^ (2 - 1 : ℕ) * v t)) t :=
      (((hv t).pow 2).const_mul m).add (((hq t).pow 2).const_mul k)
    have heq : m * (2 * v t ^ (2 - 1 : ℕ) * a t) +
        k * (2 * q t ^ (2 - 1 : ℕ) * v t) = -2 * c * (v t)^2 := by
      simp only [Nat.reduceSub, pow_one]
      linear_combination (2 * v t : ℝ) * (he t)
    rwa [heq] at hd
  apply antitone_of_deriv_nonpos
  · exact fun t => (h t).differentiableAt
  · intro t
    rw [(h t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
