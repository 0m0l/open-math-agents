import OMAStatements.S_arxiv_2305_12869

open OMA.S_arxiv_2305_12869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12869.main := by
  intro K A _ _ _ _ _ _ br halt _ htp a1 a2 a3 a4
  have anti : ∀ x y, br x y + br y x = 0 := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    rw [add_comm]
    exact h
  set D : A := br (a1 * a2) (a3 * a4) -
      (br (a1 * a2) a3 * a4 + br (a1 * a2) a4 * a3 + a1 * br a2 (a3 * a4) + a2 * br a1 (a3 * a4)
        - (a1 * a3) * br a2 a4 - (a2 * a3) * br a1 a4 - (a2 * a4) * br a1 a3
        - (a1 * a4) * br a2 a3) with hD
  have e1 := congrArg ((a3 * ·)) (htp a2 a4 a1)
  have e2 := htp a2 (a3 * a4) a1
  have e3 := congrArg ((a3 * ·)) (htp a4 a2 a1)
  have e4 := congrArg ((a2 * ·)) (htp a4 a3 a1)
  have e5 := htp a4 (a2 * a3) a1
  have e6 := htp (a3 * a4) a2 a1
  have e7 := congrArg ((a4 * ·)) (htp a1 a3 a2)
  have e8 := congrArg ((a3 * ·)) (htp a1 a4 a2)
  have e9 := htp a1 (a3 * a4) a2
  have e10 := congrArg ((a3 * ·)) (htp a4 a1 a2)
  have e11 := congrArg ((a1 * ·)) (htp a4 a3 a2)
  have e12 := htp (a3 * a4) a1 a2
  have e13 := congrArg ((a2 * ·)) (htp a4 a1 a3)
  have e14 := congrArg ((a1 * ·)) (htp a4 a2 a3)
  have e15 := htp a4 (a1 * a2) a3
  have e16 := congrArg ((a3 * ·)) (htp a1 a2 a4)
  have e17 := congrArg ((a2 * ·)) (htp a1 a3 a4)
  have e18 := htp a1 (a2 * a3) a4
  have e19 := congrArg ((a3 * ·)) (htp a2 a1 a4)
  have e20 := congrArg ((a1 * ·)) (htp a2 a3 a4)
  have e21 := htp a2 a4 (a1 * a3)
  have e22 := htp a4 a2 (a1 * a3)
  have e23 := htp a1 a4 (a2 * a3)
  have e24 := htp a4 a1 (a2 * a3)
  have e25 := htp a1 a2 (a3 * a4)
  have e26 : (a3 * a4) * (br a1 a2 + br a2 a1) = 0 := by rw [anti, mul_zero]
  have key : (4 : ℤ) • D = 0 := by
    simp only [D, two_nsmul, smul_sub, smul_add, mul_add, mul_assoc, mul_comm, mul_left_comm] at *
    linear_combination (norm := abel) (1 : ℤ) • e1 + (-1 : ℤ) • e2 + (3 : ℤ) • e3 + (2 : ℤ) • e4 + (-2 : ℤ) • e5 + (-1 : ℤ) • e6 + (4 : ℤ) • e7 + (3 : ℤ) • e8 + (-3 : ℤ) • e9 + (1 : ℤ) • e10 + (-2 : ℤ) • e11 + (-1 : ℤ) • e12 + (-2 : ℤ) • e13 + (-2 : ℤ) • e14 + (2 : ℤ) • e15 + (-3 : ℤ) • e16 + (-2 : ℤ) • e17 + (2 : ℤ) • e18 + (-1 : ℤ) • e19 + (2 : ℤ) • e20 + (1 : ℤ) • e21 + (-1 : ℤ) • e22 + (-1 : ℤ) • e23 + (1 : ℤ) • e24 + (2 : ℤ) • e25 + (2 : ℤ) • e26
  have k2 : ((4 : ℤ) : K) • D = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    simpa using key
  rcases smul_eq_zero.mp k2 with h | h
  · norm_num at h
  · exact sub_eq_zero.mp h
