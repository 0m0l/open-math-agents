import OMAReductions.R_Erdos935_erdos_935_parts_i_R1_H2_R1

/-!
La borne en puissances entières de @Oceanswave implique la borne réelle
pour chaque exposant 2+ε. Le produit est celui de la partie (i) d'Erdős 935.
Source : https://www.erdosproblems.com/935
-/
open Filter

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1.H1 := by
  intro bounds ε hε ℓ hℓ
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hrpos : (0 : ℝ) < r := (div_pos one_pos hε).trans hr
  have hrnat : 1 ≤ r := by exact_mod_cast (show 0 < (r : ℝ) from hrpos)
  have hscale : 1 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr
  obtain ⟨N, hN⟩ := bounds r hrnat ℓ hℓ
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  let P := ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m
  change (P : ℝ) < (n : ℝ) ^ (2 + ε)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ((le_max_right N 1).trans hn)
  have hbound : (P : ℝ)^r < (n : ℝ)^(2*r+1) := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  by_contra! h
  have hle : (n : ℝ)^(2*r+1) ≤ (P : ℝ)^r := calc
    (n : ℝ)^(2*r+1) = (n : ℝ) ^ (2*(r:ℝ)+1 : ℝ) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ (n : ℝ)^((2+ε)*(r:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
    _ = ((n:ℝ)^(2+ε))^r := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ (P:ℝ)^r := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h _
  exact hbound.not_ge hle
