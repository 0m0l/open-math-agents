import OMAStatements.S_mo_45772
import Mathlib

universe u v

lemma OMA.key_mo_45772 (G : Type u) (H : Type v) [Group G] [Group H] [IsSimpleGroup G]
    (h : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) : Nat.card (G →* H) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have hk : ∀ φ : G →* H, φ = 1 := by
    intro φ
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker with h1 | h1
    · exact (h ⟨φ.range, ⟨MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff φ).1 h1)⟩⟩).elim
    · ext x
      have hx : x ∈ φ.ker := h1 ▸ Subgroup.mem_top x
      exact (MonoidHom.mem_ker).1 hx
  exact ⟨⟨fun φ ψ => by rw [hk φ, hk ψ]⟩, ⟨1⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ h1 h2
  rw [OMA.key_mo_45772 G H h1, OMA.key_mo_45772 H G h2]
