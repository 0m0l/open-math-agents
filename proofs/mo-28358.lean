import OMAStatements.S_mo_28358

open OMA.S_mo_28358

theorem OMA.solution : type_of% @OMA.S_mo_28358.main := by
  intro n hn V hV
  let J : Matrix (Fin n) (Fin n) (ZMod 2) := fun _ _ => 1
  have hn0 : (n : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, Nat.cast_add, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hmap : V.map (fun x : ℤ => (x : ZMod 2)) = J + 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply]
    change (V i j : ZMod 2) = 1 + (if i = j then 1 else 0)
    by_cases hij : i = j
    · subst j
      rw [hV.1, if_pos rfl, Int.cast_zero]
      decide
    · rw [if_neg hij, add_zero]
      rcases hV.2.1 i j hij with hp | hm
      · rw [hp, Int.cast_one]
      · rw [hm]
        decide
  have hJ : J * J = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    change (∑ _ : Fin n, (1 : ZMod 2) * 1) = 0
    simp [hn0]
  have hJJ : J + J = 0 := by
    ext i j
    change (1 : ZMod 2) + 1 = 0
    decide
  have hsq : (J + 1) * (J + 1) = 1 := by
    rw [add_mul, mul_add, mul_add, hJ, mul_one, one_mul, one_mul,
      zero_add, ← add_assoc, hJJ, zero_add]
  have hd : (J + 1).det * (J + 1).det = 1 := by
    rw [← Matrix.det_mul, hsq, Matrix.det_one]
  have htwo : ∀ x : ZMod 2, x * x = 1 → x = 1 := by decide
  apply ZMod.intCast_eq_one_iff_odd.mp
  rw [Int.cast_det, hmap]
  exact htwo _ hd
