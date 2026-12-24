import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3

open OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

private theorem proveH3 : H3 := by
  intro a g p q t ht htd hpq hid hcof
  have hred := hcof.of_dvd (dvd_mul_left (t - 1) t)
  have hN : Nat.ModEq (t - 1) (a * (p * q)) 1 := by
    have hmul := hred.mul_right t
    rw [mul_assoc, Nat.div_mul_cancel htd, one_mul, mul_comm (p * q) a] at hmul
    have htone : Nat.ModEq (t - 1) t 1 := by
      have hh : Nat.ModEq (t - 1) (t - 1) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      convert hh.add_right 1 using 1; omega
    exact hmul.trans htone
  have hs : Nat.ModEq (t - 1) (a * a * (p + q)) (a + g) := by
    have hh := (hN.mul_right g).add_right a
    rw [one_mul, add_comm g a] at hh
    have he : a * (p * q) * g + a = a * a * (p + q) := by
      calc
        _ = a * (p * q * g + 1) := by ring
        _ = _ := by rw [hid]; ring
    rwa [he] at hh
  let X := a * a * (q - p)
  have hdiff : (a * a * (p + q)) ^ 2 = X ^ 2 + 4 * a ^ 3 * (a * (p * q)) := by
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hpq
    dsimp only [X]
    rw [hf, Nat.add_sub_cancel_left]
    ring
  have hsq := (hs.pow 2).symm
  rw [hdiff] at hsq
  have hshift := (hN.mul_left (4 * a ^ 3)).add_left (X ^ 2)
  rw [mul_one] at hshift
  have hX : Nat.ModEq (t - 1) X (X % (t - 1)) := (Nat.mod_modEq _ _).symm
  exact ⟨X % (t - 1), Nat.mod_lt _ (by omega),
    (hsq.trans hshift).trans ((hX.pow 2).add_right _)⟩

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3.proveH3
