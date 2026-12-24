import OMAReductions.R_arxiv_2309_16252_R2

-- Reduction arxiv-2309.16252.R2.H1.R1 of the centerless finite perfect group step
-- Credit: @vubui
-- The projection of the regular wreath product onto its acting group makes these
-- monolithic groups cofinal among finite perfect groups, at a cost of two generators.
-- Wreath structure reference: https://doi.org/10.1007/s13373-016-0091-4

namespace OMA.R_arxiv_2309_16252_R2_H1_R1

/-- A single discrete perfect source for finite perfect groups with a unique minimal
normal subgroup that is a nonempty direct power of the alternating group on five letters. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (W : Type) [Group W] [Finite W], commutator W = ⊤ →
        (∃ s : Finset W, s.card ≤ k ∧ Subgroup.closure (s : Set W) = ⊤) →
        (∃ M : Subgroup W, M.Normal ∧ M ≠ ⊥ ∧
          (∃ (I : Type) (_ : Finite I) (_ : Nonempty I),
            Nonempty (M ≃* (I → alternatingGroup (Fin 5)))) ∧
          ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → M ≤ N) →
        ∃ f : Γ →* W, Function.Surjective f

/-- The regular wreath product has a unique minimal normal subgroup, a copy of its
base, and increases the generator bound by at most two. -/
def H2 : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (d : ℕ), commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    let W := alternatingGroup (Fin 5) ≀ᵣ H
    commutator W = ⊤ ∧
      (∃ t : Finset W, t.card ≤ d+2 ∧ Subgroup.closure (t : Set W) = ⊤) ∧
      ∃ M : Subgroup W, M.Normal ∧ M ≠ ⊥ ∧ Nonempty (M ≃* (H → alternatingGroup (Fin 5))) ∧
        ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → M ≤ N

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2.H1 := by
  intro hsource hwreath d hd
  obtain ⟨Γ, inst, fg, perfect, cover⟩ := hsource (d+2) (by omega)
  refine ⟨Γ, inst, fg, perfect, ?_⟩
  intro H _ _ hp _ hs
  obtain ⟨hw, hg, M, hm, hn, he, hmin⟩ := hwreath H d hp hs
  obtain ⟨f,hf⟩ := cover (alternatingGroup (Fin 5) ≀ᵣ H) hw hg
    ⟨M,hm,hn,⟨H,inferInstance,inferInstance,he⟩,hmin⟩
  have hπ : Function.Surjective (RegularWreathProduct.rightHom :
      (alternatingGroup (Fin 5) ≀ᵣ H) →* H) := fun y => ⟨RegularWreathProduct.inl y,rfl⟩
  exact ⟨RegularWreathProduct.rightHom.comp f, hπ.comp hf⟩

end OMA.R_arxiv_2309_16252_R2_H1_R1
