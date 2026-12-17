import OMAStatements.S_mo_380877

/-!
Proof for MathOverflow 380877: Maschke's theorem (`Mathlib.RepresentationTheory.Maschke`)
implies `IsSemisimpleRing (MonoidAlgebra F G)` whenever `(Fintype.card G : F) ≠ 0`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  intro F G _ _ _ hcard
  have : NeZero (Nat.card G : F) := ⟨by simpa [Nat.card_eq_fintype_card] using hcard⟩
  infer_instance
