import OMAReductions.R_oeis_a085068_R3_H1_R1

-- Credit: @pankajarm. Strict growth and an exponential upper bound.
-- Shorter proof by KoaOkano.

theorem OMA.solution : OMA.R_oeis_a085068_R3_H1_R1.H3 := by
  intro u b hu hb he
  constructor
  · have hpos (j : ℕ) : 0 < u j := by
      induction j with
      | zero => exact hu
      | succ j ih => have := he j; omega
    apply strictMono_nat_of_lt_succ
    intro j
    have := hpos j
    have := he j
    omega
  · intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h : 3 * (u (j+1) + 1) ≤ 4 * (u j + 1) := by
        have := he j
        have := hb j
        omega
      rw [pow_succ, mul_assoc, pow_succ' (4 : ℕ), mul_assoc]
      calc
        _ ≤ 3^j * (4 * (u j + 1)) := Nat.mul_le_mul_left _ h
        _ = 4 * (3^j * (u j + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih
