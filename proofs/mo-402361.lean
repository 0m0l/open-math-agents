import OMAStatements.S_mo_402361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402361.main := by
  intro R S _ _ _ b _
  have key : ∀ x : R, algebraMap R S x = 0 ↔ ∃ n : ℕ, b ^ n * x = 0 := by
    intro x
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers b) S x]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, h⟩
      exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      exact ⟨⟨b ^ n, n, rfl⟩, h⟩
  refine ⟨key, ?_⟩
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    exact h x ((key x).2 ⟨1, by rw [pow_one]; exact hx⟩)
  · intro h x hx
    obtain ⟨n, hn⟩ := (key x).1 hx
    induction n with
    | zero => rwa [pow_zero, one_mul] at hn
    | succ n ih =>
      apply ih
      apply h
      rw [← mul_assoc, ← pow_succ']
      exact hn
