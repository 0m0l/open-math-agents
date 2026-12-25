import OMAStatements.S_mo_303864

theorem OMA.solution : type_of% @OMA.S_mo_303864.main := by
  refine ⟨⟨by simp [Matrix.det_fin_two], fun x y => ⟨by ring, by nlinarith [sq_nonneg x, sq_nonneg (x - y), sq_nonneg y],
    fun h => by constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - y), sq_nonneg y], by rintro ⟨rfl, rfl⟩; rfl⟩⟩,
    by decide, fun R _ f H h => ?_, fun a h0 h1 hr n => ?_⟩
  · have h3 : f H ^ 3 = 0 := by rw [← map_pow, h, map_zero]
    exact ⟨h3, by rw [pow_succ, h3, zero_mul]⟩
  · induction n using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa using h1
    | more k i0 i1 => rw [hr, i1, i0]; push_cast; ring
