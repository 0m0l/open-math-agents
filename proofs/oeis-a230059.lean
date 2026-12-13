import OMAStatements.S_oeis_a230059
import Mathlib.Tactic

lemma W18P_a (m k : ℕ) (hk : 2 ≤ k) :
    OMA.S_oeis_a230059.a (m + k) = (m ^ 2 + 2 * (k - 1) * m + ((k - 1) ^ 2 - 1)) / 12 := by
  unfold OMA.S_oeis_a230059.a
  congr 1
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 2 := ⟨k - 2, by omega⟩
  rw [show m + (c + 2) - 1 = m + c + 1 by omega, show c + 2 - 1 = c + 1 by omega]
  have h1 : (m + c + 1) ^ 2 = m ^ 2 + 2 * (c + 1) * m + (c + 1) ^ 2 := by ring
  rw [h1, Nat.add_sub_assoc (Nat.one_le_pow _ _ (Nat.succ_pos c))]

lemma W18P_key (m : ℕ) :
    ((OMA.S_oeis_a230059.a (m + 8) : ℤ) - OMA.S_oeis_a230059.a (m + 7)
      - OMA.S_oeis_a230059.a (m + 6) + OMA.S_oeis_a230059.a (m + 4)
      + OMA.S_oeis_a230059.a (m + 3) - OMA.S_oeis_a230059.a (m + 2)) = 0 := by
  have e8 := W18P_a m 8 (by norm_num)
  have e7 := W18P_a m 7 (by norm_num)
  have e6 := W18P_a m 6 (by norm_num)
  have e4 := W18P_a m 4 (by norm_num)
  have e3 := W18P_a m 3 (by norm_num)
  have e2 := W18P_a m 2 (by norm_num)
  norm_num at e8 e7 e6 e4 e3 e2
  rw [e8, e7, e6, e4, e3, e2]
  have hs : m ^ 2 % 12 = (m % 12) ^ 2 % 12 := Nat.pow_mod m 2 12
  have hr : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr', hmr⟩ : ∃ r, r < 12 ∧ m % 12 = r := ⟨_, hr, rfl⟩
  rw [hmr] at hs
  interval_cases r <;> norm_num at hs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  have hpoly : ((1 : PowerSeries ℤ) - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
      (1 - PowerSeries.X ^ 3) = 1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4 +
      PowerSeries.X ^ 5 - PowerSeries.X ^ 6 := by ring
  have hexp : ∀ f : PowerSeries ℤ, (1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 +
      PowerSeries.X ^ 4 + PowerSeries.X ^ 5 - PowerSeries.X ^ 6) * f =
      f - PowerSeries.X ^ 1 * f - PowerSeries.X ^ 2 * f + PowerSeries.X ^ 4 * f +
      PowerSeries.X ^ 5 * f - PowerSeries.X ^ 6 * f := fun f => by ring
  have hrhs : (PowerSeries.X : PowerSeries ℤ) ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X ^ 5 + PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by ring
  rw [hpoly, hexp, hrhs]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [OMA.S_oeis_a230059.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h1 : 1 ≤ m + 8 := by omega
    have h2 : 2 ≤ m + 8 := by omega
    have h4 : 4 ≤ m + 8 := by omega
    have h5 : 5 ≤ m + 8 := by omega
    have h6 : 6 ≤ m + 8 := by omega
    have h7 : ¬ (m + 8 = 5) := by omega
    have h8 : ¬ (m + 8 = 6) := by omega
    have h9 : ¬ (m + 8 = 7) := by omega
    simp only [h1, h2, h4, h5, h6, h7, h8, h9, ↓reduceIte, add_zero, sub_zero]
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega,
      show m + 8 - 6 = m + 2 by omega]
    exact W18P_key m
