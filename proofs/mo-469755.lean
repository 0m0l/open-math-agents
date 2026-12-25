import OMAStatements.S_mo_469755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469755.main := by
  refine ⟨?_, ?_⟩
  · intro G H ι _ _ I ρ
    dsimp only
    let N := Subgroup.normalClosure (⋃ i, (I i : Set G))
    have hiff : (∀ i, I i ≤ ρ.ker) ↔ N ≤ ρ.ker := by
      constructor
      · intro h
        refine Subgroup.normalClosure_le_normal ?_
        intro g hg
        obtain ⟨i, hgi⟩ := Set.mem_iUnion.mp hg
        exact h i hgi
      · intro h i g hg
        exact h (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, hg⟩))
    refine ⟨hiff, fun h ↦ ?_⟩
    have hN : N ≤ ρ.ker := hiff.mp h
    let ψ : (G ⧸ N) →* H := QuotientGroup.lift N ρ hN
    refine ⟨ψ, by ext g; rfl, fun ψ' hψ' ↦ ?_⟩
    ext q
    exact congrArg (fun f : G →* H ↦ f q) hψ'
  · intro R _ _ d hd hnu
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne bot_le ?_
      intro hbot
      have hmem : d ∈ (Ideal.span {d} : Ideal R) := Ideal.subset_span (Set.mem_singleton d)
      rw [← hbot, Ideal.mem_bot] at hmem
      exact hd hmem
    · refine lt_of_le_of_ne le_top ?_
      intro htop
      exact hnu (Ideal.span_singleton_eq_top.mp htop)
