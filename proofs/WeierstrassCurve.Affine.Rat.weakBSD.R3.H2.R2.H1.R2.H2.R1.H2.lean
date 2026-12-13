import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (A : Type) [AddCommGroup A] [Finite A], ∃ B : ℕ, ∀ n : ℕ, Nonempty ((A ⧸ (nsmulAddMonoidHom (α := A) (2^n)).range) ↪ Fin B)

/-- Every quotient of a finite group `A` has at most `Nat.card A` elements, so it embeds in
`Fin (Nat.card A)`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1.H2 := by
  intro A _ _
  refine ⟨Nat.card A, fun n => ?_⟩
  have : Fintype (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective
