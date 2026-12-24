import OMAStatements.S_mo_337573
open OMA.S_mo_337573
theorem OMA.solution : type_of% @OMA.S_mo_337573.main := fun ψ lam hlam _ _ hψ hψ' s1 s2 ξ1 ξ2 _ _ h1 h2 =>
  have hd (t : ℝ) : HasDerivAt (fun x => ξ1 x * ξ1 x - ξ2 x * ξ2 x)
      (2 * Real.log lam * (ψ (r2 s1 s2 t) * (ξ1 t ^ 2 + ξ2 t ^ 2) +
        2 * deriv ψ (r2 s1 s2 t) * (s1 t * ξ1 t + s2 t * ξ2 t) ^ 2)) t :=
    (((h1 t).mul (h1 t)).sub ((h2 t).mul (h2 t))).congr_deriv (by ring)
  have hm : Monotone fun x => ξ1 x * ξ1 x - ξ2 x * ξ2 x := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hlam).le)
      (add_nonneg (mul_nonneg (hψ _) (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) (hψ' _)) (sq_nonneg _)))
  ⟨fun h0 t ht => sq_le_sq.1 <| by nlinarith [sq_le_sq.2 h0, hm ht],
   fun h0 t ht => sq_le_sq.1 <| by nlinarith [sq_le_sq.2 h0, hm ht]⟩
