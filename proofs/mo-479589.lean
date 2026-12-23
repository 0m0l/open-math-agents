import OMAStatements.S_mo_479589
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _
    constructor
    · intro hinj g x hgx
      have := @hinj (g, x) (1, x) (by simp [hgx])
      exact (Prod.ext_iff.1 this).1
    · intro hfree p q hpq
      obtain ⟨g, x⟩ := p
      obtain ⟨h, y⟩ := q
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, rfl⟩ := hpq
      have : (h⁻¹ * g) • x = x := by rw [mul_smul, h1, inv_smul_smul]
      have := hfree _ _ this
      rw [inv_mul_eq_one] at this
      rw [this]
  · intro G _
    constructor
    · intro hinj
      refine ⟨fun a b => ?_⟩
      have := @hinj (a, PUnit.unit) (b, PUnit.unit) rfl
      exact (Prod.ext_iff.1 this).1
    · intro hs p q _
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
