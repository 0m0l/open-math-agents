import OMAStatements.S_arxiv_2109_07887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi kähler₁ kähler₂
  have hzero : ∀ x : V, ∀ a : ℝ, R x (a • x) x (a • x) = 0 := by
    intro x a
    have h0 : R x x x x = 0 := by linarith [skew₁ x x x x]
    simp [h0]
  have hJ : ∀ x : V, x ≠ 0 → ¬ ∃ c : ℝ, J x = c • x := by
    rintro x hx ⟨c, hc⟩
    have h1 := congrArg J hc
    rw [complex, map_smul, hc, smul_smul] at h1
    have h2 : (c * c + 1) • x = 0 := by
      rw [add_smul, one_smul, ← h1]; simp
    rcases smul_eq_zero.mp h2 with h | h
    · nlinarith [sq_nonneg c]
    · exact hx h
  have key : ∀ x y : V, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have h := bianchi x (J x) y (J y)
    have h2 := kähler₁ (J x) y x (J y)
    have h3 := kähler₂ y x x y
    have h4 := skew₁ y x x y
    rw [complex, ← neg_one_smul ℝ x] at h2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    linarith
  constructor
  · intro H x y hx hy
    have g : ∀ z, R x z x z ≤ 0 := by
      intro z
      by_cases hz : ∃ a : ℝ, z = a • x
      · obtain ⟨a, rfl⟩ := hz
        rw [hzero]
      · exact H x z hx hz
    rw [key]
    linarith [g y, g (J y)]
  · intro H x y hx hy
    have g : ∀ z, R x z x z ≤ 0 := by
      intro z
      by_cases hz : ∃ a : ℝ, z = a • x
      · obtain ⟨a, rfl⟩ := hz
        rw [hzero]
      · exact (H x z hx hz).le
    rw [key]
    by_cases hy' : ∃ a : ℝ, y = a • x
    · obtain ⟨a, rfl⟩ := hy'
      have ha : a ≠ 0 := by
        rintro rfl
        simp at hy
      have hJy : ¬ ∃ b : ℝ, J (a • x) = b • x := by
        rintro ⟨b, hb⟩
        apply hJ x hx
        refine ⟨b / a, ?_⟩
        rw [map_smul] at hb
        calc J x = a⁻¹ • (a • J x) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (b / a) • x := by
            rw [hb, smul_smul]
            congr 1
            ring
      have h5 := H x _ hx hJy
      linarith [g (a • x)]
    · have h5 := H x y hx hy'
      linarith [g (J y)]
