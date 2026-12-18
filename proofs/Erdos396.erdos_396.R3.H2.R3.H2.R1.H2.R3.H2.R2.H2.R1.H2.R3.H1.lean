import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R1.H2.R3.H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro m p hp hd hm
  letI : Fact p.Prime := ⟨hp⟩
  have hq : m / p ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    exact hm this.symm
  calc
    padicValNat p m = padicValNat p (p * (m / p)) := by rw [Nat.mul_div_cancel' hd]
    _ = _ := by rw [padicValNat.mul hp.ne_zero hq, padicValNat_self]; omega
