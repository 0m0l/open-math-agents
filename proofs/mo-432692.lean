import OMAStatements.S_mo_432692

/-!
Source: https://mathoverflow.net/questions/432692
Credit: @Kay0k1

Equatorial split in every dimension: polynomial height interpolation stays inside the closed ball, fixes the rim and is injective on the lower hemisphere even at midpoint. Endpoint is reflection. Coordinate identities only, not general embeddings.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432692.main := by
  intro n q a b t ht hu
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; ring
  · intro h; rw [h]; ring
  · intro h
    have hp := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg a)
    nlinarith
  · intro ha hb h k
    nlinarith
