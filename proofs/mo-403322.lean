import OMAStatements.S_mo_403322
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403322.main := by
  intro K L _ _ _ _ _ _ _ _ _ f _ _ _ q a b P hdisc z hz
  obtain ⟨d, hd⟩ := hdisc
  have hq0 : q ≠ 0 := by
    simp only [q, ne_eq, Nat.cast_eq_zero]
    exact Fintype.card_ne_zero
  simp only [P, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast] at hz
  push_cast at hz
  have hd' : ((d : P.SplittingField)) ^ 2 =
      (a : P.SplittingField) ^ 2 - 4 * ((b : P.SplittingField) - 2 * (q : P.SplittingField)) := by
    exact_mod_cast congrArg (fun r : ℚ => (r : P.SplittingField)) hd
  have hQ : (q : P.SplittingField) ≠ 0 := by exact_mod_cast hq0
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact hq0 hz
  have hprod : (z ^ 2 - (((a + d) / 2 : ℚ) : P.SplittingField) * z + q) *
      (z ^ 2 - (((a - d) / 2 : ℚ) : P.SplittingField) * z + q) = 0 := by
    push_cast
    linear_combination hz - (z ^ 2 / 4) * hd'
  have key : ∃ c : ℚ, z ^ 2 - (c : P.SplittingField) * z + q = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨c, hc⟩ := key
  refine ⟨(q : P.SplittingField) / z, fun σ => ?_⟩
  have hs : (σ z) ^ 2 - (c : P.SplittingField) * σ z + q = 0 := by
    have := congrArg σ hc
    simpa only [map_sub, map_add, map_mul, map_pow, map_ratCast, map_zero] using this
  have hw : (q : P.SplittingField) / z = c - z := by
    field_simp
    linear_combination hc
  have h2 : (σ z - z) * (σ z - (q : P.SplittingField) / z) = 0 := by
    rw [hw]
    linear_combination hs - hc
  rcases mul_eq_zero.mp h2 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)
