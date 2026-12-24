import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro a d e g p q hda hd12 he12 hq12 hde hpg hqg hqd hg hp hpq
  obtain ⟨u, hu⟩ := hqd
  have hu12 := Nat.mul_mod (q - 1) u 12
  rw [← hu, hd12, show (q - 1) % 12 = 10 by omega] at hu12
  have hu6 : u % 6 = 4 := by omega
  have hu4 : 4 ≤ u := by omega
  have hqe : 4 * (q - 1) ≤ d := by
    rw [hu, mul_comm 4]
    exact Nat.mul_le_mul_left _ hu4
  have hdiv : 8 * (q - 1) ∣ a * a - g := by
    refine ⟨(u / 2) * (e / 4), ?_⟩
    conv_lhs => rw [← hde, hu, show u = 2 * (u / 2) by omega,
      show e = 4 * (e / 4) by omega]
    ring
  have hmul : p * (2 * u) ≤ 2 * d := by
    calc
      _ = 2 * (p * u) := by ring
      _ ≤ 2 * ((q - 1) * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 * d := by rw [← hu]
  have hub : 2 * u < g := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul (by omega))
  have hga : g < a := by
    have h : 2 * g ≤ p * g := Nat.mul_le_mul_right _ (by omega)
    omega
  have hfactor : a * a - g = u * ((q - 1) * e) := by rw [← hde, hu]; ring
  have hquot : (a * a - g) / u = (q - 1) * e := by
    rw [hfactor, Nat.mul_div_cancel_left _ (by omega : 0 < u)]
  have hb : g * (q - 1) = a - g + e := by
    have heq : (q - 1 + 1) * g = q * g := by congr 1; omega
    rw [add_mul, one_mul, hqg, mul_comm (q - 1) g] at heq
    omega
  have hsq : (a - g) ^ 2 + 4 * g * ((a * a - g) / u) =
      (g * (q - 1) + e) ^ 2 := by
    rw [hquot, show 4 * g * ((q - 1) * e) = 4 * (g * (q - 1)) * e by ring, hb]
    ring
  have hnum : a - g + (g * (q - 1) + e) = (q - 1) * (2 * g) := by
    calc
      _ = g * (q - 1) + g * (q - 1) := by omega
      _ = _ := by ring
  have hpos : 0 < d * e := Nat.mul_pos (by omega) (by omega)
  have hasq : a * a = d * e + g := by omega
  have heq : (a * q) * g = (p * e + 1) * g := by
    calc
      (a * q) * g = a * (q * g) := mul_assoc _ _ _
      _ = a * (a + e) := by rw [hqg]
      _ = (a + d) * e + g := by linear_combination hasq
      _ = (p * e + 1) * g := by rw [← hpg]; ring
  have hcancel := Nat.eq_of_mul_eq_mul_right hg heq
  refine ⟨u, hu, hu6, hub, ⟨_, hfactor⟩, by omega, hdiv, by omega, ?_, ?_⟩
  · rw [hsq, Nat.sqrt_eq']
  · rw [hsq, Nat.sqrt_eq', hnum, Nat.mul_div_cancel _ (by omega : 0 < 2 * g)]
    omega
