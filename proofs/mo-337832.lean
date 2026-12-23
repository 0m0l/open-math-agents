import OMAStatements.S_mo_337832
import Mathlib

-- Set.Finite.induction_on over univ; the merged inverse b + c - b*a*c satisfies ab'-1 = -((ab-1)(ac-1)) and
-- b'a-1 = -((ba-1)(ca-1)), so simp_all with the two-sided ideal multiplication lemmas closes each step.
open TwoSidedIdeal in
theorem OMA.solution : type_of% @OMA.S_mo_337832.main := fun R _ S _ J a =>
  ⟨fun ⟨b, h⟩ k => ⟨b, h k⟩, fun h => (Set.finite_univ.induction_on _ (motive := fun s _ => ∃ b, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) (by simp) fun {k s} _ _ ⟨b, _⟩ =>
    let ⟨c, h⟩ := h k
    ⟨b + c - b * a * c, by simp_all [show a * (b + c - b * a * c) - 1 = -((a * b - 1) * (a * c - 1)) by noncomm_ring,
      show (b + c - b * a * c) * a - 1 = -((b * a - 1) * (c * a - 1)) by noncomm_ring, mul_mem_left, mul_mem_right]⟩).imp fun b h k => h k ⟨⟩⟩
