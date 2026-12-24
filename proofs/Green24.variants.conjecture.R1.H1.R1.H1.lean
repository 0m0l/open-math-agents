import OMAReductions.R_Green24_variants_conjecture_R1_H1_R1

open Filter

theorem OMA.solution :
    OMA.R_Green24_variants_conjecture_R1_H1_R1.H1 := by
  intro hcore
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ ε := by
    exact (div_le_iff₀ hm_pos).2 (by linarith [((div_lt_iff₀ hε).mp hm)])
  obtain ⟨N, hN⟩ := hcore m hm1
  have hev : ∀ᶠ n : ℕ in atTop,
      (Green24.max013AffineTranslates n : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / 3 + ε := by
    refine eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hsup_le : 3 * m * Green24.max013AffineTranslates n ≤ (m + 3) * n ^ 2 := by
      have hbd : Green24.max013AffineTranslates n ≤ ((m + 3) * n ^ 2) / (3 * m) := by
        unfold Green24.max013AffineTranslates
        apply csSup_le
        · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
            rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
        · rintro k ⟨A, hA, rfl⟩
          have hA_ge : N ≤ A.card := by omega
          have hk := hN A hA_ge
          rw [hA] at hk
          exact Nat.le_div_iff_mul_le (by omega : 0 < 3 * m) |>.mpr (by linarith)
      calc 3 * m * Green24.max013AffineTranslates n
          ≤ 3 * m * (((m + 3) * n ^ 2) / (3 * m)) := Nat.mul_le_mul_left _ hbd
        _ ≤ (m + 3) * n ^ 2 := Nat.mul_div_le _ _
    have hR : 3 * (m : ℝ) * (Green24.max013AffineTranslates n : ℝ) ≤
        ((m : ℝ) + 3) * (n : ℝ) ^ 2 := by
      exact_mod_cast hsup_le
    calc
      _ ≤ ((m : ℝ) + 3) / (3 * (m : ℝ)) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        linarith
      _ = 1 / 3 + 1 / (m : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ 1 / 3 + ε := by linarith
  unfold Green24.variants.gamma
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (fun _ => by positivity)) hev
