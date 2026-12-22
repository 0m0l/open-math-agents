import OMAStatements.S_mo_148836

open CategoryTheory

namespace OMA.Sol148836

universe u

variable (C : Type u) [SmallCategory C]

/-- The Yoneda embedding, landing in the Karoubi envelope. -/
abbrev G : C ⥤ OMA.S_mo_148836.KaroubiEnvelope C :=
  ObjectProperty.lift _ yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)

instance isDenseSubsite :
    (G C).IsDenseSubsite (⊥ : GrothendieckTopology C)
      (⊥ : GrothendieckTopology (OMA.S_mo_148836.KaroubiEnvelope C)) where
  isCoverDense' := ⟨fun U => by
    rw [GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top]
    obtain ⟨c, ⟨r⟩⟩ := U.property
    exact ⟨{ obj := c
             lift := ObjectProperty.homMk r.i
             map := ObjectProperty.homMk r.r
             fac := by
               apply ObjectProperty.hom_ext
               simp [r.retract] }⟩⟩
  functorPushforward_mem_iff := by
    intro X S
    rw [GrothendieckTopology.bot_covering, GrothendieckTopology.bot_covering]
    constructor
    · intro h
      rw [← Sieve.id_mem_iff_eq_top] at h ⊢
      obtain ⟨Z, g, k, hg, hk⟩ := h
      have : (G C).preimage k ≫ g = 𝟙 X := by
        apply (G C).map_injective
        rw [Functor.map_comp, Functor.map_preimage, ← hk, CategoryTheory.Functor.map_id]
      rw [← this]
      exact S.downward_closed hg _
    · rintro rfl
      exact Sieve.functorPushforward_top _ _

theorem main : ∀ (C : Type u) [SmallCategory C],
    Nonempty (((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≌ (Cᵒᵖ ⥤ Type u)) := by
  intro C _
  exact ⟨(sheafBotEquivalence (Type u)).symm.trans
    ((Functor.IsDenseSubsite.sheafEquiv (G := G C) (J := (⊥ : GrothendieckTopology C))
      (K := (⊥ : GrothendieckTopology (OMA.S_mo_148836.KaroubiEnvelope C)))
      (A := Type u)).symm.trans
      (sheafBotEquivalence (Type u)))⟩

end OMA.Sol148836

theorem OMA.solution : type_of% @OMA.S_mo_148836.main := OMA.Sol148836.main
