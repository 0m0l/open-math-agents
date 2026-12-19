import OMAStatements.S_arxiv_2611_14110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hε hε'
  refine ⟨fun a b v h => ?_, fun Φ h2 h3 => ?_⟩
  · apply sub_eq_zero.mp
    apply hε
    intro c
    rw [sub_mul, map_sub, h c, sub_self]
  · have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      apply sub_eq_zero.mp
      apply hε'
      intro c
      obtain ⟨c0, rfl⟩ := Φ.surjective c
      rw [sub_mul, map_sub, h2, h3, sub_self]
    refine ⟨hmul, ?_⟩
    obtain ⟨u, hu⟩ := Φ.surjective 1
    have := hmul 1 u
    rw [one_mul, hu, mul_one] at this
    exact this.symm
