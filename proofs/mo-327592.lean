import OMAStatements.S_mo_327592
import Mathlib.RingTheory.Noetherian.Basic

theorem OMA.solution : type_of% @OMA.S_mo_327592.main := by
  intro R N M₁ M₂ _ _ _ _ _ _ _ _ _ i₁ i₂ hi₁ hi₂
  let P : Submodule R (M₁ × M₂) → Prop := fun L =>
    LinearMap.range (i₁.prod i₂) ≤ L ∧
    L ⊓ Submodule.prod ⊤ ⊥ = ⊥ ∧
    L ⊓ Submodule.prod ⊥ ⊤ = ⊥
  let S : Set (Submodule R (M₁ × M₂)) := {L | P L}
  have hX : LinearMap.range (i₁.prod i₂) ∈ S := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro ⟨a, b⟩ ⟨⟨n, hn⟩, _, hb⟩
      change (i₁ n, i₂ n) = (a, b) at hn
      rcases Prod.mk.inj hn with ⟨h1, h2⟩
      change b = 0 at hb
      have hn0 : n = 0 := hi₂ (by rw [h2, hb, map_zero])
      rw [Submodule.mem_bot, Prod.mk_eq_zero]
      exact ⟨by rw [← h1, hn0, map_zero], hb⟩
    · rw [eq_bot_iff]
      rintro ⟨a, b⟩ ⟨⟨n, hn⟩, ha, _⟩
      change (i₁ n, i₂ n) = (a, b) at hn
      rcases Prod.mk.inj hn with ⟨h1, h2⟩
      change a = 0 at ha
      have hn0 : n = 0 := hi₁ (by rw [h1, ha, map_zero])
      rw [Submodule.mem_bot, Prod.mk_eq_zero]
      exact ⟨ha, by rw [← h2, hn0, map_zero]⟩
  obtain ⟨K, hKS, hKmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R (M₁ × M₂)) S ⟨_, hX⟩
  exact ⟨K, hKS, fun L hLP hKL => (hKL.eq_or_lt.resolve_right (hKmax L hLP)).ge⟩
