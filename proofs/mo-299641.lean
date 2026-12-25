import OMAStatements.S_mo_299641

/-!
Source: https://mathoverflow.net/questions/299641
Credit: @Kay0k1

Kummer independence calculation for k = 0 on Y(2): given the two cusp orders of lambda and 1-lambda, their classes generate a free rank-two subgroup modulo m-th powers. Abstract unit group; no etale comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299641.main := by
  intro U _ x y v w hv hw vx vy wx wy a b m
  have pw (f : U → ℤ) (hf : ∀ z t, f (z*t) = f z + f t) (z : U) (n : ℕ) :
      f (z^n) = (n:ℤ)*f z := by
    induction n with
    | zero =>
      have h := hf 1 1
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ n ih => rw [pow_succ, hf, ih, Nat.cast_succ]; ring
  constructor
  · rintro ⟨z,h⟩
    have A := congrArg v h
    have B := congrArg w h
    simp only [hv, pw v hv, vx, vy, mul_one, mul_zero, add_zero] at A
    simp only [hw, pw w hw, wx, wy, mul_one, mul_zero, zero_add] at B
    exact ⟨Int.natCast_dvd_natCast.mp ⟨v z,A⟩, Int.natCast_dvd_natCast.mp ⟨w z,B⟩⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    exact ⟨x^i*y^j, by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i, Nat.mul_comm j]⟩
