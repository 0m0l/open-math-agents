import OMAStatements.S_mo_374779

-- Problem: Properties of subnumerousity and strict subnumerousity (MathOverflow 374779)
-- Upstream: statements/mo-374779.lean (OMA.S_mo_374779.main)
-- Credit: @yhay81

open OMA.S_mo_374779

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  have hcsb : ∀ (α β : Type), Subnumerous α β ∧ Subnumerous β α ↔ Nonempty (α ≃ β) := by
    intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      obtain ⟨h, hbij⟩ := Function.Embedding.schroeder_bernstein f.injective g.injective
      exact ⟨Equiv.ofBijective h hbij⟩
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  refine ⟨hcsb, ?_, ?_, ?_⟩
  · intro α
    refine ⟨⟨⟨fun a => {a}, Set.singleton_injective⟩⟩, ⟨fun e => ?_⟩⟩
    exact Function.cantor_surjective e.toFun e.surjective
  · intro α ⟨_, hemp⟩
    exact hemp.false (Equiv.refl α)
  · intro α β ⟨hab, hne⟩ ⟨hba, _⟩
    obtain ⟨e⟩ := (hcsb α β).mp ⟨hab, hba⟩
    exact hne.false e
