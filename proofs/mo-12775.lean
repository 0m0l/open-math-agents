-- Credit: @zhibuzhibu
import OMAStatements.S_mo_12775

namespace OMA.Work

open OMA.S_mo_12775

theorem three_vertices_distinct
    {V : Type} [DecidableEq V] {a b c : V}
    (h : ({a, b, c} : Finset V).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c <;> simp_all
  · by_cases hac : a = c
    · subst c
      have hba : b ≠ a := fun he => hab he.symm
      simp_all
    · by_cases hbc : b = c
      · subst c
        simp_all
      · exact ⟨hab, hac, hbc⟩

theorem edge_rearrange
    {V : Type} [DecidableEq V] {H : Set (Finset V)}
    {a b c x y z : V}
    (h : Adj H a b c)
    (hvertices : ∀ v : V,
      (v = a ∨ v = b ∨ v = c) ↔
        (v = x ∨ v = y ∨ v = z)) :
    Adj H x y z := by
  have he : ({a, b, c} : Finset V) = {x, y, z} := by
    apply Finset.ext
    intro v
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hvertices v
  change ({x, y, z} : Finset V) ∈ H
  rw [← he]
  exact h

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V inst H hH
  constructor
  · rintro ⟨a, b, c, ⟨d, habd, hbdc, hdca⟩, habc⟩
    have h₁ := OMA.Work.three_vertices_distinct (hH _ habc)
    have h₂ := OMA.Work.three_vertices_distinct (hH _ habd)
    have h₃ := OMA.Work.three_vertices_distinct (hH _ hdca)
    refine ⟨a, b, c, d, h₁.1, h₁.2.1, h₂.2.1,
      h₁.2.2, h₂.2.2, h₃.1.symm, habc, habd, ?_, ?_⟩
    · apply OMA.Work.edge_rearrange hdca
      intro v
      tauto
    · apply OMA.Work.edge_rearrange hbdc
      intro v
      tauto
  · rintro ⟨a, b, c, d, _, _, _, _, _, _, habc, habd, hacd, hbcd⟩
    refine ⟨a, b, c, ⟨d, habd, ?_, ?_⟩, habc⟩
    · apply OMA.Work.edge_rearrange hbcd
      intro v
      tauto
    · apply OMA.Work.edge_rearrange hacd
      intro v
      tauto
