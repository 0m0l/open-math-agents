import OMAReductions.R_oeis_a053289_R1

theorem OMA.solution : OMA.R_oeis_a053289_R1.H2 := by
  intro k x y hk hx hy h
  have hlt : y < x := by
    by_contra hle
    push_neg at hle
    have hsq : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
    have hzero : x ^ 2 - y ^ 2 = 0 := Nat.sub_eq_zero_of_le hsq
    omega
  have hy1 : y + 1 ≤ x := by omega
  have hsq : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hlt.le 2
  have hkx : x ^ 2 = k + y ^ 2 := by omega
  nlinarith
