import OMAStatements.S_mo_322648

-- E = cos with phi, psi the shifts by pi; the chain rule c gives the covariance of P,
-- and the shift identities are closed by ring.
open OMA.S_mo_322648 Real

theorem OMA.solution : type_of% @OMA.S_mo_322648.main :=
  ⟨cos, (· + π), (· - π), contDiff_cos, cos_periodic, fun h u hh hn hu => by
    have c (v : ℝ → ℝ) (hv : Differentiable ℝ v) : D (deriv h) (v ∘ h) = deriv v ∘ h := funext fun x => by
      simp [D, deriv_comp x (hv _) (hh.differentiable (by simp) _), hn]
    funext x
    simp [P, c u (hu.differentiable (by simp)), c (deriv u) ((hu.iterate_deriv 1).differentiable (by simp))]
    unfold D
    simp,
   by fun_prop, by fun_prop, fun _ => by ring, fun _ => by ring, fun _ => by ring, fun _ => by ring, 0, by norm_num⟩
