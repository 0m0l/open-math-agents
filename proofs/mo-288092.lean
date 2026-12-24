import OMAStatements.S_mo_288092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288092.main := by
  intro X _ _
  refine ⟨?_, ?_⟩
  · intro p q r s t
    constructor
    · intro h
      refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
      simp only [Module.finrank_prod]
      unfold OMA.S_mo_288092.number at h
      omega
    · rintro ⟨e⟩
      have h := e.finrank_eq
      simp only [Module.finrank_prod] at h
      unfold OMA.S_mo_288092.number
      omega
  · intro z
    have key : ∀ m : ℕ, ∃ p : OMA.S_mo_288092.Proj X, Module.finrank ℂ p.space = m := by
      intro m
      have hX : 0 < Fintype.card X := Fintype.card_pos
      have hm : m ≤ Module.finrank ℂ (Fin m × X → ℂ) := by
        rw [Module.finrank_pi]
        simp only [Fintype.card_prod, Fintype.card_fin]
        exact Nat.le_mul_of_pos_right m hX
      obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hm
      refine ⟨⟨m, Submodule.span ℂ (Set.range f)⟩, ?_⟩
      rw [finrank_span_eq_card hf, Fintype.card_fin]
    obtain ⟨p, hp⟩ := key z.toNat
    obtain ⟨q, hq⟩ := key (-z).toNat
    refine ⟨p, q, ?_⟩
    unfold OMA.S_mo_288092.number
    rw [hp, hq]
    omega
