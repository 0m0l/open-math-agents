import OMAStatements.S_mo_179003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179003.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro A _ ι hinv a
    exact ⟨by rw [map_sub, hinv a]; abel, fun h ↦ by rw [h, sub_self]⟩
  · intro M _ c hc
    rw [two_nsmul]; nth_rw 2 [hc]; exact add_neg_cancel c
  · intro V _ _ c hc
    have h2 : (2 : ℚ) • c = 0 := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
      nth_rw 2 [hc]; exact add_neg_cancel c
    have := congrArg ((2 : ℚ)⁻¹ • ·) h2
    simpa [smul_smul] using this
  · intro g hg
    have hch : 6 * Nat.choose (2 * g) 3 = 2 * g * (2 * g - 1) * (2 * g - 2) := by
      have hdesc : Nat.factorial 3 * Nat.choose (2 * g) 3 = Nat.descFactorial (2 * g) 3 :=
        (Nat.descFactorial_eq_factorial_mul_choose (2 * g) 3).symm
      have hf3 : Nat.factorial 3 = 6 := by decide
      have hd3 : Nat.descFactorial (2 * g) 3 = 2 * g * (2 * g - 1) * (2 * g - 2) := by
        simp [Nat.descFactorial_succ]; ring
      rw [hf3, hd3] at hdesc; exact hdesc
    have hle : 2 * g ≤ Nat.choose (2 * g) 3 := by
      have h1 : 12 * g ≤ 6 * Nat.choose (2 * g) 3 := by
        rw [hch]
        have : 3 * 2 ≤ (2 * g - 1) * (2 * g - 2) := Nat.mul_le_mul (by omega) (by omega)
        calc 12 * g = 2 * g * 6 := by ring
          _ ≤ 2 * g * ((2 * g - 1) * (2 * g - 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * g * (2 * g - 1) * (2 * g - 2) := by ring
      omega
    have hform : 3 * (Nat.choose (2 * g) 3 - 2 * g) = 2 * g * (g - 2) * (2 * g + 1) := by
      have h6 : 6 * (Nat.choose (2 * g) 3 - 2 * g) = 4 * g * (g - 2) * (2 * g + 1) := by
        zify [hle, show 1 ≤ 2 * g by omega, show 2 ≤ 2 * g by omega, show 2 ≤ g by omega] at hch ⊢
        linarith
      linarith
    refine ⟨hle, hform, fun h ↦ by subst h; decide, fun h ↦ by subst h; decide, fun h3 ↦ ?_⟩
    have hpos : 0 < 2 * g * (g - 2) * (2 * g + 1) := by
      have : 0 < 2 * g := by omega
      have : 0 < g - 2 := by omega
      have : 0 < 2 * g + 1 := by omega
      positivity
    have hpos3 : 0 < 3 * (Nat.choose (2 * g) 3 - 2 * g) := hform ▸ hpos
    omega
  · intro m
    exact ⟨by rw [pow_succ, pow_mul]; norm_num, by rw [pow_mul]; norm_num⟩
