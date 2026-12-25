import OMAReductions.R_mo_513849_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Defect Hall theorem via dummy targets.
open Finset
theorem OMA.solution : OMA.R_mo_513849_R2_H2_R1.H3 := by
  classical
  intro n d R h
  -- Adjoin d new right vertices, each adjacent to every left vertex.
  let T (x : Fin n) : Finset (Fin n ⊕ Fin d) :=
    univ.filter (Sum.elim (R x) (fun _ => True))
  have hall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion T).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let B := univ.filter (fun y : Fin n => Sum.inl y ∉ A.biUnion T)
    have emptyRect : ∀ x ∈ A, ∀ y ∈ B, ¬ R x y := by
      intro x hx y hy hxy
      exact (mem_filter.mp hy).2 (mem_biUnion.mpr
        ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
    -- Every missing neighbor is an original vertex in B.
    have hsub : (A.biUnion T)ᶜ ⊆ B.image (Sum.inl : Fin n → Fin n ⊕ Fin d) := by
      intro y hy
      cases y with
      | inl y => exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, mem_compl.mp hy⟩, rfl⟩
      | inr y => exact False.elim ((mem_compl.mp hy) (mem_biUnion.mpr
          ⟨a, ha, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩))
    have hmissing := (card_le_card hsub).trans card_image_le
    have htotal := card_add_card_compl (A.biUnion T)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at htotal
    have hbound := h A B emptyRect
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  -- Discard only the left vertices whose match is new.
  let S := univ.filter (fun x => ∃ y, f x = Sum.inl y)
  refine ⟨S, ?_, ?_⟩
  · have hsub : Sᶜ.image f ⊆ univ.image (Sum.inr : Fin d → Fin n ⊕ Fin d) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      cases he : f x with
      | inl y => exact False.elim ((mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, y, he⟩))
      | inr y => exact mem_image.mpr ⟨y, mem_univ _, rfl⟩
    have hmissing := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hmissing
    have htotal := card_add_card_compl S
    rw [Fintype.card_fin] at htotal
    omega
  · have hs : ∀ x : ↥S, ∃ y, f x = Sum.inl y := fun x => (mem_filter.mp x.property).2
    choose g hg using hs
    have inj : Function.Injective g := by
      intro x y he
      exact Subtype.ext (hf ((hg x).trans ((congrArg Sum.inl he).trans (hg y).symm)))
    refine ⟨⟨g, inj⟩, ?_⟩
    intro x
    have hrel := (mem_filter.mp (hmem x)).2
    rw [hg x] at hrel
    exact hrel
