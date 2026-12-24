import OMAStatements.S_mo_132673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132673.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Duality formula equivalence, Serre duality symmetry, parity, second-difference pairing
    intro Pic _ B C χ hsym hdual
    have hRR_int : ∀ D : Pic, 2 * χ D = 2 * χ 0 + B D D - B D C := by
      intro D
      have h := hdual D
      have hsub : B D (C - D) = B D C - B D D := map_sub (B D) C D
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D
      have hq : (2 : ℚ) * (χ D : ℚ) = 2 * (χ 0 : ℚ) + (B D D : ℚ) - (B D C : ℚ) := by
        exact_mod_cast hRR_int D
      push_cast; linarith
    · intro D
      have h1 := hdual D
      have h2 := hdual (C - D)
      have hCsub : C - (C - D) = D := sub_sub_cancel C D
      rw [hCsub, hsym (C - D) D] at h2
      linarith
    · intro D
      exact ⟨χ 0 - χ D, by linarith [hdual D]⟩
    · intro D₁ D₂
      have h12 := hRR_int (D₁ + D₂)
      have h1 := hRR_int D₁
      have h2 := hRR_int D₂
      have hBB : B (D₁ + D₂) (D₁ + D₂) = B D₁ D₁ + 2 * B D₁ D₂ + B D₂ D₂ := by
        rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hsym D₂ D₁]; ring
      have hBC : B (D₁ + D₂) C = B D₁ C + B D₂ C := by
        change B (D₁ + D₂) C = B D₁ C + B D₂ C
        rw [map_add]; rfl
      linarith
  · -- 2. Combination with Noether's formula = HRR
    intro D2 DC C2 c2 χ0 χD
    dsimp only [χ0, χD]
    exact ⟨by ring, by ring, by ring⟩
  · -- 3. Classical surface evaluations: P^2, K3, P^1xP^1, degree-d surface in P^3
    intro d a b
    exact ⟨by norm_num, by ring, by norm_num, by norm_num, by ring, by ring⟩
