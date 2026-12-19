import OMAReductions.R_Erdos933_erdos_933_R2

-- Step Erdos933.erdos_933.R2.H2: hypothesis H2 of reduction Erdos933.erdos_933.R2
-- Credit: @sonyafarmer54-art
-- H2 := (∀ C : ℝ, ∃ᶠ n : ℕ in atTop, ∃ a b : ℕ, ((2 : ℕ) ^ a ∣ n ∨ (2 : ℕ) ^ a ∣ n + 1) ∧ ((3 : ℕ) ^ b ∣ n ∨ (3 : ℕ) ^ b ∣ n + 1) ∧ C * (n : ℝ) * Real.log (n : ℝ) < (((2 : ℕ) ^ a * (3 : ℕ) ^ b : ℕ) : ℝ)) → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, C * (n : ℝ) * Real.log (n : ℝ) < (((2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n : ℕ) : ℝ)

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2.H2 := by
  intro h C
  refine ((h C).and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨a, b, ha, hb, hlt⟩, hn⟩
  refine lt_of_lt_of_le hlt ?_
  have hpos : n * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have ha' : 2 ^ a ∣ n * (n + 1) :=
    ha.elim (fun h => Dvd.dvd.mul_right h _) (fun h => Dvd.dvd.mul_left h _)
  have hb' : 3 ^ b ∣ n * (n + 1) :=
    hb.elim (fun h => Dvd.dvd.mul_right h _) (fun h => Dvd.dvd.mul_left h _)
  have hak : a ≤ Erdos933.k n := by
    unfold Erdos933.k
    exact (padicValNat_dvd_iff_le hpos).1 ha'
  have hbl : b ≤ Erdos933.l n := by
    unfold Erdos933.l
    exact (padicValNat_dvd_iff_le hpos).1 hb'
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hak)
    (Nat.pow_le_pow_right (by norm_num) hbl)
