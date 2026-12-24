import OMAStatements.S_mse_1477788
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1477788.main) := by
  intro h
  have hrhs : (∃ x y : ℝ, OMA.S_mse_1477788.quadratic 0 6 0 (-2) (-3) 1 x y = 0) ∧
      ∀ m : ℕ, 0 < m → ∃ x y : ZMod m, OMA.S_mse_1477788.quadratic 0 6 0 (-2) (-3) 1 x y = 0 := by
    refine ⟨⟨1 / 2, 0, by unfold OMA.S_mse_1477788.quadratic; norm_num⟩, ?_⟩
    intro m hm
    obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    obtain ⟨t, rfl⟩ := hu
    obtain ⟨k, s, hks⟩ : ∃ k s : ℕ, 3 * s = k * 2 ^ a + 1 := by
      have h0 : 2 ^ a % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ 2 ^ a := Nat.dvd_of_mod_eq_zero h0
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
        omega
      have hlt := Nat.mod_lt (2 ^ a) (show 3 > 0 by norm_num)
      rcases (show 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 by omega) with h1 | h1
      · exact ⟨2, (2 * 2 ^ a + 1) / 3, by omega⟩
      · exact ⟨1, (2 ^ a + 1) / 3, by omega⟩
    refine ⟨((t + 1 : ℕ) : ZMod (2 ^ a * (2 * t + 1))), ((s : ℕ) : ZMod (2 ^ a * (2 * t + 1))), ?_⟩
    have hks' : (3 * (s : ℤ)) = (k : ℤ) * 2 ^ a + 1 := by exact_mod_cast hks
    have key : (2 * ((t : ℤ) + 1) - 1) * (3 * (s : ℤ) - 1) =
        ((k * (2 ^ a * (2 * t + 1)) : ℕ) : ℤ) := by
      push_cast
      linear_combination (2 * (t : ℤ) + 1) * hks'
    have hz : (((2 * ((t : ℤ) + 1) - 1) * (3 * (s : ℤ) - 1) : ℤ) : ZMod (2 ^ a * (2 * t + 1))) = 0 := by
      rw [key, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    unfold OMA.S_mse_1477788.quadratic
    push_cast at hz ⊢
    linear_combination hz
  obtain ⟨x, y, hxy⟩ := (h 0 6 0 (-2) (-3) 1 (by norm_num)).mpr hrhs
  unfold OMA.S_mse_1477788.quadratic at hxy
  push_cast at hxy
  have hprod : (2 * x - 1) * (3 * y - 1) = 0 := by linear_combination hxy
  rcases mul_eq_zero.mp hprod with h1 | h1 <;> omega
