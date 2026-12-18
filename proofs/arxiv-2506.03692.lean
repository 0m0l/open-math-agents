import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix

theorem OMA.aux1 {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x w : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ x) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ h0 h1 hfeas d e y c b k
  set M : Matrix ι ι ℝ := (T : Matrix ι ι ℝ) with hM
  set N : Matrix ι ι ℝ := (↑T⁻¹ : Matrix ι ι ℝ) with hN
  have hMN : M * N = 1 := by simp [hM, hN]
  have hNM : N * M = 1 := by simp [hM, hN]
  have hTd : M *ᵥ d = b₁ := by
    show M *ᵥ (N *ᵥ b₁) = b₁
    rw [mulVec_mulVec, hMN, one_mulVec]
  have hTe : M *ᵥ e = b₀ := by
    show M *ᵥ (N *ᵥ b₀) = b₀
    rw [mulVec_mulVec, hMN, one_mulVec]
  have hDs : ∀ v w : ι → ℝ, v ⬝ᵥ (diagonal a *ᵥ w) = (diagonal a *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [OMA.aux1, diagonal_transpose]
  -- core identities in terms of u
  have key1 : ∀ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c := by
    intro x
    have e1 : x ⬝ᵥ (A₁ *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
      rw [h1, ← mulVec_mulVec, OMA.aux1]
    have e2 : b₁ ⬝ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ d := by
      rw [← hTd, dotProduct_comm, OMA.aux1]
    show _ = (Mᵀ *ᵥ x + d) ⬝ᵥ (Mᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁)
    rw [e1, e2]
    simp only [dotProduct_add, add_dotProduct]
    rw [dotProduct_comm d (Mᵀ *ᵥ x)]
    ring
  have key0 : ∀ x, x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
          y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    have e1 : x ⬝ᵥ (A₀ *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ (Mᵀ *ᵥ x)) := by
      rw [h0, ← mulVec_mulVec, ← mulVec_mulVec, OMA.aux1]
    have e2 : b₀ ⬝ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ e := by
      rw [← hTe, dotProduct_comm, OMA.aux1]
    show _ = (Mᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ (Mᵀ *ᵥ x + d))
      - 2 * ((diagonal a *ᵥ d - e) ⬝ᵥ (Mᵀ *ᵥ x + d))
      + (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    rw [e1, e2]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, sub_dotProduct]
    rw [hDs d (Mᵀ *ᵥ x), dotProduct_comm (diagonal a *ᵥ d) (Mᵀ *ᵥ x),
      dotProduct_comm e (Mᵀ *ᵥ x), hDs d d]
    ring
  refine ⟨?_, ?_, fun x => ⟨key1 x, key0 x⟩⟩
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun z => Nᵀ *ᵥ (z - d), ?_, ?_⟩
    · intro x
      show Nᵀ *ᵥ (Mᵀ *ᵥ x + d - d) = x
      rw [add_sub_cancel_right, mulVec_mulVec, ← transpose_mul, hMN, transpose_one, one_mulVec]
    · intro z
      show Mᵀ *ᵥ (Nᵀ *ᵥ (z - d)) + d = z
      rw [mulVec_mulVec, ← transpose_mul, hNM, transpose_one, one_mulVec, sub_add_cancel]
  · obtain ⟨x0, hx0⟩ := hfeas
    have := key1 x0
    rw [hx0] at this
    have hnn : 0 ≤ y x0 ⬝ᵥ y x0 := by
      simp only [dotProduct]
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
