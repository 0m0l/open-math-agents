import OMAStatements.S_arxiv_2302_06824
-- Problem: Rank of the projected limit Gram matrix versus the stacked constraint matrix
--   (arXiv:2302.06824, Lemma 2, first assertion; K. Aishima)
-- Upstream: lefttosolve statements/arxiv-2302.06824.lean (declaration OMA.S_arxiv_2302_06824.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Proof idea: the columns of P form a basis of ker U, and for PSD S one has S(Py) = 0 iff
-- PᵀSPy = 0, so ker [U; S] = P (ker PᵀSP). Rank–nullity then gives rank [U; S] = j + rank PᵀSP.

namespace OMA.P_arxiv_2302_06824

open Matrix Module

theorem key (N j : ℕ) (U : Matrix (Fin j) (Fin N) ℝ) (P : Matrix (Fin N) (Fin (N - j)) ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (hU : U.rank = j) (hP : Pᵀ * P = 1) (hUP : U * P = 0)
    (hS : S.PosSemidef) : (fromRows U S).rank = j + (Pᵀ * S * P).rank := by
  have hj : j ≤ N := hU ▸ rank_le_width U
  -- P is injective
  have hPinj : Function.Injective P.mulVecLin := by
    intro y y' h
    have h' : Pᵀ *ᵥ (P *ᵥ y) = Pᵀ *ᵥ (P *ᵥ y') := by
      simp only [mulVecLin_apply] at h; rw [h]
    simpa [mulVec_mulVec, hP] using h'
  -- range P = ker U
  have hrange : LinearMap.range P.mulVecLin = LinearMap.ker U.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨y, rfl⟩
      simp [LinearMap.mem_ker, mulVec_mulVec, hUP]
    · rw [LinearMap.finrank_range_of_inj hPinj]
      have h1 := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
      have h2 : finrank ℝ (LinearMap.range U.mulVecLin) = j := hU
      simp only [finrank_fin_fun] at h1 ⊢
      omega
  -- kernel description
  have hker : LinearMap.ker (fromRows U S).mulVecLin =
      (LinearMap.ker (Pᵀ * S * P).mulVecLin).map P.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map, fromRows_mulVec]
    constructor
    · intro hx
      have hUx : U *ᵥ x = 0 := by
        funext i; simpa using congrFun hx (Sum.inl i)
      have hSx : S *ᵥ x = 0 := by
        funext i; simpa using congrFun hx (Sum.inr i)
      have : x ∈ LinearMap.range P.mulVecLin := by
        rw [hrange, LinearMap.mem_ker]; simpa using hUx
      obtain ⟨y, rfl⟩ := this
      refine ⟨y, ?_, rfl⟩
      simp only [mulVecLin_apply] at hSx ⊢
      rw [← mulVec_mulVec, ← mulVec_mulVec, hSx, mulVec_zero]
    · rintro ⟨y, hy, rfl⟩
      try simp only [mulVecLin_apply] at hy ⊢
      have hUx : U *ᵥ (P *ᵥ y) = 0 := by simp [mulVec_mulVec, hUP]
      have hSx : S *ᵥ (P *ᵥ y) = 0 := by
        rw [← hS.dotProduct_mulVec_zero_iff]
        have h1 : y ⬝ᵥ (Pᵀ *ᵥ (S *ᵥ (P *ᵥ y))) = 0 := by
          rw [mulVec_mulVec, mulVec_mulVec, hy, dotProduct_zero]
        rw [dotProduct_transpose_mulVec, dotProduct_comm] at h1
        simpa using h1
      rw [hUx, hSx]
      funext i; cases i <;> rfl
  have hfin : finrank ℝ (LinearMap.ker (fromRows U S).mulVecLin) =
      finrank ℝ (LinearMap.ker (Pᵀ * S * P).mulVecLin) := by
    rw [hker]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hPinj _)).symm
  have hA := LinearMap.finrank_range_add_finrank_ker (fromRows U S).mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker (Pᵀ * S * P).mulVecLin
  simp only [finrank_fin_fun] at hA hB
  have eA : (fromRows U S).rank = finrank ℝ (LinearMap.range (fromRows U S).mulVecLin) := rfl
  have eB : (Pᵀ * S * P).rank = finrank ℝ (LinearMap.range (Pᵀ * S * P).mulVecLin) := rfl
  omega

end OMA.P_arxiv_2302_06824

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06824.main := by
  intro N j n U P S hjn hU hP hUP hS
  rw [OMA.P_arxiv_2302_06824.key N j U P S hU hP hUP hS]
  omega
