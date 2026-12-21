import OMAStatements.S_mo_371128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _ G ω J
  have hJJ : ∀ x, J (J x) = -x := by intro x; ext <;> simp [J]
  have h1 : ∀ x y, ω x y = G (J x) y := by
    intro x y; simp only [ω, G, J, inner_neg_left]; ring
  have h2 : ∀ x y, G x y = ω (-J x) y := by
    intro x y; simp only [ω, G, J, Prod.fst_neg, Prod.snd_neg, neg_neg, inner_neg_left]; ring
  refine ⟨hJJ, h1, h2, ?_, ?_⟩
  · intro x y; simp only [G, J, inner_neg_left, inner_neg_right, neg_neg]; ring
  · intro α g hα
    refine ⟨fun y => by rw [← h2, hα], fun X hX => ?_⟩
    have hz : ∀ y, G (J X - g) y = 0 := by
      intro y
      have := hX y
      rw [h1, hα] at this
      simp only [G, Prod.fst_sub, Prod.snd_sub, inner_sub_left] at this ⊢
      linarith
    have h0 := hz (J X - g)
    simp only [G] at h0
    have a1 := real_inner_self_nonneg (x := (J X - g).1)
    have a2 := real_inner_self_nonneg (x := (J X - g).2)
    have e1 : (J X - g).1 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
    have e2 : (J X - g).2 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
    have : J X = g := sub_eq_zero.1 (Prod.ext e1 e2)
    rw [← this, hJJ, neg_neg]
