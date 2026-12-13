import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1.H3 := by
  intro n hn rough hcomp
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hcomp
  have heq : n = a * b := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  have hlt : n < a ^ 3 := rough a ha (Nat.minFac_dvd n)
  refine ⟨a, b, ha, ?_, hab, heq, hlt⟩
  by_contra hb
  have hb2 : 2 ≤ b := ha.two_le.trans hab
  have hd : b ∣ n := ⟨a, heq.trans (Nat.mul_comm a b)⟩
  have hmin : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans hd)
  have hsq : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  apply hlt.not_ge
  calc
    a ^ 3 = a * a ^ 2 := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a hsq
    _ = n := heq.symm
