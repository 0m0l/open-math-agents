import OMAStatements.S_mo_59448
import Mathlib

-- Credit: @pankajarm

theorem OMA.X207w1.eig_inv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
    (hTD : ∀ x : H, T x ∈ D) (hinj : Function.Injective T)
    (hAT : ∀ x : H, A ⟨T x, hTD x⟩ = x) (v : H) (hv : v ≠ 0) (μ : ℝ)
    (hTv : T v = μ • v) : μ ≠ 0 ∧ ∃ (hi : v ∈ D), A ⟨v, hi⟩ = μ⁻¹ • v := by
  have hμ : μ ≠ 0 := by
    intro h0
    apply hv
    apply hinj
    rw [hTv, h0, zero_smul, map_zero]
  have hv' : T (μ⁻¹ • v) = v := by
    rw [map_smul, hTv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine ⟨hμ, hv' ▸ hTD (μ⁻¹ • v), ?_⟩
  have := hAT (μ⁻¹ • v)
  calc A ⟨v, _⟩ = A ⟨T (μ⁻¹ • v), hTD _⟩ := congrArg A (Subtype.ext hv'.symm)
    _ = μ⁻¹ • v := this

theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  refine ⟨?_, ?_⟩
  · intro H ι _ _ D A T hTD hinj hAT e μ he hTe i
    exact OMA.X207w1.eig_inv D A T hTD hinj hAT (e i) (he.ne_zero i) (μ i) (hTe i)
  · intro E _ _ _ n D A T hTD hn hT hinj hAT
    refine ⟨hT.eigenvectorBasis hn, fun i => (hT.eigenvalues hn i)⁻¹, fun i => ?_⟩
    have h1 := hT.apply_eigenvectorBasis hn i
    simp only [RCLike.ofReal_real_eq_id, id] at h1
    exact (OMA.X207w1.eig_inv D A T hTD hinj hAT _
      ((hT.eigenvectorBasis hn).orthonormal.ne_zero i) _ h1).2
