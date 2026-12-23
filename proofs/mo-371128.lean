import OMAStatements.S_mo_371128
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    ext <;> simp
  · intro x y
    simp only [inner_neg_left]
    ring
  · intro x y
    simp [add_comm]
  · intro x y
    simp [add_comm]
  · intro α g hg
    constructor
    · intro y
      rw [hg y]
      simp [add_comm]
    · intro X hX
      have sep (a b : V) (h : ∀ v, inner ℝ a v = inner ℝ b v) : a = b := by
        have hz : inner ℝ (a - b) (a - b) = 0 := by
          rw [inner_sub_left, h (a - b), sub_self]
        exact sub_eq_zero.mp ((inner_self_eq_zero).mp hz)
      apply Prod.ext
      · apply sep
        intro v
        have h := (hX (0, v)).trans (hg (0, v))
        simpa using h
      · apply sep
        intro v
        have h := (hX (v, 0)).trans (hg (v, 0))
        simp only [inner_zero_right, zero_add, add_zero, zero_sub] at h
        change inner ℝ X.2 v = inner ℝ (-g.1) v
        rw [inner_neg_left]
        linarith
