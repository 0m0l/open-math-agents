import OMAStatements.S_mo_207051

open OMA.S_mo_207051

theorem OMA.solution : type_of% @OMA.S_mo_207051.main := by
  intro R F M I r f0 a m fm rm st ne D U f g
  have mul (x y : Fˣ) : dl D (x*y) = dl D x + dl D y := by
    unfold dl
    rw [Units.val_mul, D.leibniz, smul_add, smul_smul, smul_smul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ x.ne_zero, mul_one,
      mul_right_comm, inv_mul_cancel₀ y.ne_zero, one_mul, add_comm]
  have diff (p : I → Fˣ) (i j : I) : cl D p i j = dl D (p i) - dl D (p j) := by
    apply eq_sub_iff_add_eq.mpr
    rw [cl, ← mul, div_mul_cancel]
  have add (i j : I) : cl D (f*g) i j = cl D f i j + cl D g i j := by
    simp only [diff, Pi.mul_apply, mul]
    abel
  refine ⟨?_, add, ?_, ?_⟩
  · intro i j k
    rw [diff, diff, diff, sub_add_sub_cancel]
  · intro h
    refine ⟨fun i => dl D (g i), h, fun i j => ?_⟩
    rw [add, add_sub_cancel_left, diff]
  · constructor
    · rintro ⟨s, hs, he⟩
      obtain ⟨j⟩ := ne
      refine ⟨dl D (f j) - dl D (g j) - s j, fun i => ?_⟩
      have e := he i j
      rw [diff, diff] at e
      convert hs i using 1
      calc
        _ = (dl D (f i) - dl D (f j) - (dl D (g i) - dl D (g j))) + s j := by abel
        _ = s i := by rw [e, sub_add_cancel]
    · rintro ⟨ω, h⟩
      refine ⟨_, h, fun i j => ?_⟩
      rw [diff, diff]
      abel
