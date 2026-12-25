import OMAStatements.S_mo_478117

open OMA.S_mo_478117

theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC iC iD gf hg tf tg th
  have bd : ∀ x y, coneCycle g (h + lC) tC x y →
      (coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range) := by
    intro x y cy
    constructor
    · rintro ⟨a, b, rfl, _⟩
      exact ⟨a, b, by abel⟩
    · rintro ⟨a, b, hb⟩
      have hx : x = f a + tB b := by rw [hb]; abel
      refine ⟨a, b, hx, iC ?_⟩
      have hy := cy.1
      rw [hx, map_add, gf, zero_add, tg] at hy
      rw [map_neg, AddMonoidHom.add_apply]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hy)
  refine ⟨?_, ?_, fun a => ⟨_, (tf a).symm⟩, fun b => ⟨_, (tg b).symm⟩, ?_, bd, ?_⟩
  · intro a
    apply iC
    rw [map_zero, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ← tg, ← tf, gf]
  · intro b
    apply iD
    rw [map_zero, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ← th, ← tg, hg]
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      have hz : (h + lC) c = 0 := by
        apply iD
        rw [map_zero, AddMonoidHom.add_apply, ← th, hc, hg]
      refine ⟨-c, ⟨by rw [map_neg, hc, add_neg_cancel], by rw [map_neg, hz, neg_zero]⟩, ?_⟩
      intro y cy
      apply iC
      rw [map_neg, hc]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact cy.1)
    · rintro ⟨y, cy, _⟩
      exact ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left cy.1).symm⟩
  · intro x y x' y' cy cy'
    apply bd
    constructor
    · rw [map_sub, map_sub, sub_add_sub_comm, cy.1, cy'.1, sub_zero]
    · rw [map_sub, cy.2, cy'.2, sub_zero]
