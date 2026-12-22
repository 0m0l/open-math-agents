import OMAStatements.S_mo_277570

/-!
Original solution: @Genbox (PRs 81733, 80052). Shorter version: the radial and angular parts
factor as r(1-r)(r-3) and r(2-r) with r = x^2 + y^2. If both vanish then r = 0, since
r = r(1-r)(r-3) - (r-2) r(2-r).
-/

open OMA.S_mo_277570
theorem OMA.solution : type_of% @OMA.S_mo_277570.main := by
  intro x y
  let r := x^2+y^2
  have hr : x * P x y + y * Q x y = r * (r-1) * (3-r) := by unfold P Q r; ring
  have ha : x * Q x y - y * P x y = r * (2-r) := by unfold P Q r; ring
  dsimp
  unfold r at hr ha
  rw [hr, ha]
  refine ⟨fun h => by simp [h], fun h => by norm_num [h], fun h1 h3 =>
     mul_pos (mul_pos (by linarith) (sub_pos.mpr h1)) (sub_pos.mpr h3),
    ⟨fun ⟨hp, hq⟩ => ?_, by rintro ⟨rfl, rfl⟩; norm_num [P, Q]⟩⟩
  rw [hp, hq] at hr ha
  exact mul_self_add_mul_self_eq_zero.1 (by linear_combination -hr + (x^2+y^2-2) * ha)
