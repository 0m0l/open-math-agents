import OMAStatements.S_all_functions_f_from_the_natural_numbers_to_the_integers_wit_p_0064

-- Credit: @pankajarm
-- Problem from Diễn đàn Toán học, formalized by @SkylerIreland.
-- The argument 2 is never a square, a nonzero multiple of an output,
-- or a sum of an output and a natural number.
open OMA.S_all_functions_f_from_the_natural_numbers_to_the_integers_wit_p_0064

theorem OMA.disproof : ¬ (type_of% @OMA.S_all_functions_f_from_the_natural_numbers_to_the_integers_wit_p_0064.main) := by
  let f : ℕ → ℤ := fun n => if n = 2 then 5 else 4
  have sq (n : ℕ) : f (n ^ 2) = 4 := by
    have h : n ^ 2 ≠ 2 := by
      rcases le_or_gt n 1 with h | h <;> nlinarith
    exact if_neg h
  have hf : Satisfies f := by
    intro x y _
    have hy : 4 ≤ f y := by
      dsimp [f]
      split <;> norm_num
    have hsum : f ((x : ℤ) + f y).toNat = 4 := by
      apply if_neg
      omega
    have hmul : f (x * (f y).natAbs) = 4 := by
      apply if_neg
      by_cases hx : x = 0
      · simp [hx]
      · have hx' : 1 ≤ x := by omega
        have hy' : 4 ≤ (f y).natAbs := by omega
        have := Nat.mul_le_mul hx' hy'
        omega
    rw [hsum, sq, sq, hmul]
    norm_num
  intro h
  rcases (h f).mp hf with e | e | e <;>
    have he := congrFun e 2 <;> norm_num [f] at he
