import OMAStatements.S_arxiv_2611_14110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' h h'
  refine ⟨fun a b v hv => sub_eq_zero.mp (h _ fun c => by rw [sub_mul, map_sub, hv, sub_self]), ?_⟩
  intro Φ h2 h3
  have hm : ∀ a b, Φ (a * b) = Φ a * Φ b := by
    intro a b
    refine sub_eq_zero.mp (h' _ fun c' => ?_)
    obtain ⟨c, rfl⟩ := Φ.surjective c'
    rw [sub_mul, map_sub, h2, h3, sub_self]
  refine ⟨hm, ?_⟩
  have := hm 1 (Φ.symm 1)
  simpa using this.symm
