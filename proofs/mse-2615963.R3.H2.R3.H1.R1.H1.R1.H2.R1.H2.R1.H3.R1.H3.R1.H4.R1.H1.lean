import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

open OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

private theorem rootsSum {s z p q : ℕ} (hsq : (s ^ 2 - 4 * z).sqrt ^ 2 = s ^ 2 - 4 * z)
    (hp : (s - (s ^ 2 - 4 * z).sqrt) / 2 = p)
    (hq : (s + (s ^ 2 - 4 * z).sqrt) / 2 = q) (hpq : p < q) :
    p + q = s := by
  let t := (s ^ 2 - 4 * z).sqrt
  change t ^ 2 = s ^ 2 - 4 * z at hsq
  change (s - t) / 2 = p at hp
  change (s + t) / 2 = q at hq
  have hsub : 4 * z ≤ s ^ 2 := by
    by_contra! h
    have hz : t = 0 := by
      dsimp [t]
      rw [Nat.sub_eq_zero_of_le h.le, Nat.sqrt_zero]
    omega
  have hEq : t ^ 2 + 4 * z = s ^ 2 := by omega
  have hts : t ≤ s := by nlinarith
  have hm := congrArg (fun n : ℕ => n % 2) hEq
  change (t ^ 2 + 4 * z) % 2 = s ^ 2 % 2 at hm
  rw [Nat.add_mod, pow_two, pow_two, Nat.mul_mod t t 2, Nat.mul_mod s s 2] at hm
  have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
  have hz : 4 * z % 2 = 0 := by omega
  rw [hz] at hm
  rcases ht with ht | ht <;> rcases hs with hs | hs <;>
    norm_num [ht, hs] at hm <;> omega

private theorem proveH1 : H1 := by
  intro a g z p q ha hd hz hpq s delta hsq hp hq
  have hs : p + q = s := rootsSum hsq hp hq hpq
  rw [hz, hs]
  simpa only [mul_comm a s] using (Nat.div_mul_cancel hd).symm


end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1.proveH1
