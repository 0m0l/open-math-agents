import OMAStatements.S_mo_303864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303864.main := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · -- 1. A_2 intersection matrix det = 3 and negative definite
    intro A2
    refine ⟨by rw [Matrix.det_fin_two]; simp [A2], fun x y ↦ ?_⟩
    refine ⟨by ring, by nlinarith [sq_nonneg x, sq_nonneg (x - y), sq_nonneg y], ?_⟩
    constructor
    · intro h0
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg (x - y), sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg (x - y), sq_nonneg y]
      exact ⟨hx, hy⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · -- 3. Pullback of H^3 = 0 gives (f H)^3 = 0 and (f H)^4 = 0
    intro R _ f H hH3
    have h3 : (f H) ^ 3 = 0 := by rw [← map_pow, hH3, map_zero]
    exact ⟨h3, by rw [show 4 = 3 + 1 by norm_num, pow_add, h3, zero_mul]⟩
  · -- 4. A_n Cartan determinant recurrence gives det A_n = n + 1
    intro a h0 h1 hrec n
    induction n using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simpa using h0
      | 1 => simpa using h1
      | m + 2 =>
        have i1 := ih (m + 1) (by omega)
        have i0 := ih m (by omega)
        rw [hrec m, i1, i0]; push_cast; ring
