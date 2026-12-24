import OMAStatements.S_mo_327475

-- Problem: mo-327475
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Matrix

namespace MetricBounds

variable {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ} {Q : ℝ}

lemma det_bounds (hQ : 0 < Q) (hg : g.IsSymm)
    (h : ∀ v : Fin n → ℝ, Q⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ g *ᵥ v ∧
      v ⬝ᵥ g *ᵥ v ≤ Q * (v ⬝ᵥ v)) :
    (Q⁻¹) ^ n ≤ g.det ∧ g.det ≤ Q ^ n := by
  have H : g.IsHermitian := isHermitian_iff_isSymm.mpr hg
  have he (i : Fin n) : Q⁻¹ ≤ H.eigenvalues i ∧ H.eigenvalues i ≤ Q := by
    have hu := real_inner_self_eq_norm_sq (H.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      H.eigenvectorBasis.orthonormal.1 i, one_pow] at hu
    simpa only [H.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hu, mul_one]
      using h (H.eigenvectorBasis i)
  rw [H.det_eq_prod_eigenvalues]
  have h0 := (inv_pos.mpr hQ).le
  constructor
  · simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => h0)
      (fun i _ => (he i).1)
  · simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => h0.trans (he i).1) (fun i _ => (he i).2)

lemma solution_bounds (hQ : 0 < Q) (hg : g.IsSymm)
    (h : ∀ v : Fin n → ℝ, Q⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ g *ᵥ v ∧
      v ⬝ᵥ g *ᵥ v ≤ Q * (v ⬝ᵥ v))
    (x w : Fin n → ℝ) (hx : g *ᵥ x = w) :
    Q⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ x ∧ w ⬝ᵥ x ≤ Q * (w ⬝ᵥ w) := by
  have nn (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  constructor
  · -- Expand the g-quadratic form at Q • x - w.
    have cross := dotProduct_transpose_mulVec g x w
    rw [hg.eq, hx] at cross
    have hs := (mul_nonneg (inv_pos.mpr hQ).le (nn (Q • x - w))).trans (h _).1
    simp only [mulVec_sub, mulVec_smul, hx, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, cross, dotProduct_comm x w] at hs
    rw [inv_mul_le_iff₀ hQ]
    refine le_of_mul_le_mul_left ?_ hQ
    linarith only [hs, (h w).2]
  · -- Expand the ordinary squared length of x - Q • w.
    have hs := nn (x - Q • w)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x w] at hs
    have hb := (inv_mul_le_iff₀ hQ).mp (h x).1
    rw [hx, dotProduct_comm x w] at hb
    refine le_of_mul_le_mul_left ?_ hQ
    linarith only [hs, hb]

end MetricBounds

theorem OMA.solution : type_of% @OMA.S_mo_327475.main := by
  intro n g Q hQ hg h
  obtain ⟨hlo, hhi⟩ := MetricBounds.det_bounds hQ hg h
  have hu : IsUnit g.det :=
    isUnit_iff_ne_zero.mpr ((pow_pos (inv_pos.mpr hQ) n).trans_le hlo).ne'
  refine ⟨hu, hg.inv, hlo, hhi, fun w => ?_⟩
  apply MetricBounds.solution_bounds hQ hg h
  rw [mulVec_mulVec, mul_nonsing_inv g hu, one_mulVec]
