import OMAStatements.S_mo_188
import Mathlib

-- Problem: mo-188
-- Upstream: https://mathoverflow.net/questions/188
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_188 in
theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R _ P G
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  · intro n R _ P PInv T h
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination (Matrix.det T) * h1
  · intro n R _ P PInv G G₀ G₀Inv hP _ hG
    have h1 := congrArg Matrix.det hP
    have h2 := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_one] at h1 h2
    refine ⟨?_, ?_⟩
    · simp only [Matrix.det_mul, Matrix.det_transpose]
      linear_combination
        (Matrix.det G * Matrix.det G₀Inv * (Matrix.det P * Matrix.det PInv + 1)) * h1
    · rw [Matrix.det_mul]
      linear_combination (Matrix.det G) * h2
  · intro n R _ G₀ G₀Inv G₁ G₁Inv G₂ h
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h1
    simp only [Matrix.det_mul]
    linear_combination (-(Matrix.det G₂ * Matrix.det G₀Inv)) * h1
  · intro n hn D hs hi G
    have e1 := hs ((2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) G
    have e2 := hi ((2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
      ((1 / 2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) G
      (by rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num)
      (by rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num)
    rw [e2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at e1
    have hp : (1 : ℚ) < ((2 : ℚ) ^ n * 1) ^ 2 := by
      have : (2 : ℚ) ≤ 2 ^ n := by
        calc (2 : ℚ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      nlinarith
    have : (((2 : ℚ) ^ n * 1) ^ 2 - 1) * D G = 0 := by linear_combination -e1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  · intro m r R _ P Q
    exact Matrix.det_one_add_mul_comm P Q
  · intro n m R _ d
    let U : Matrix (Fin n) (Fin m) R := Matrix.of fun a i => d.u i a
    let Φ : Matrix (Fin m) (Fin n) R := Matrix.of fun i b => d.φ i (Pi.single b 1)
    have hT : d.toMatrix = U * Φ := by
      ext a b
      simp [FiniteRankData.toMatrix, U, Φ, Matrix.mul_apply]
    have hG : d.gramMatrix = Φ * U := by
      ext i j
      have hu : d.u j = ∑ b, d.u j b • (Pi.single b 1 : Fin n → R) := by
        ext a
        simp [Finset.sum_apply, Pi.single_apply]
      simp only [FiniteRankData.gramMatrix, Matrix.of_apply, Matrix.mul_apply, U, Φ]
      conv_lhs => rw [hu]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [fredholmDet, hT, hG]
    exact Matrix.det_one_add_mul_comm Φ U
  · intro V R _ _ _ m g d
    refine ⟨?_, ?_⟩
    · intro v
      simp [FiniteRankData.op, FiniteRankData.conj, map_sum]
    · have : (d.conj g).gramMatrix = d.gramMatrix := by
        ext i j
        simp [FiniteRankData.gramMatrix, FiniteRankData.conj]
      rw [fredholmDet, fredholmDet, this]
  · intro V R _ _ _ m₁ m₂ d₁ d₂ h
    refine ⟨?_, ?_⟩
    · intro v
      simp [FiniteRankData.op, FiniteRankData.append, Fin.sum_univ_add]
    · have hb : (1 + (d₁.append d₂).gramMatrix) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (1 + d₁.gramMatrix) 0 (Matrix.of fun i j => d₂.φ i (d₁.u j))
              (1 + d₂.gramMatrix)) := by
        ext i j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [FiniteRankData.gramMatrix, FiniteRankData.append, Matrix.one_apply, h] <;>
          (intro hc; exfalso; have hv := congrArg Fin.val hc; simp at hv; omega)
      rw [fredholmDet, hb, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
      rfl
  · intro c
    refine ⟨⟨fun _ _ => c, fun _ => LinearMap.proj 0⟩, ?_⟩
    simp [fredholmDet, FiniteRankData.gramMatrix, Matrix.det_unique]
