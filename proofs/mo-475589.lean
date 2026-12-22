import OMAStatements.S_mo_475589
import Mathlib

open OMA.S_mo_475589

/-- Counterexample (as noted in a comment on the question): x = sqrt 2 and
R = {r : fract (r x) < 1/2}. Every three consecutive integers contain an element of R, so R has
lower density at least 1/6, but all points e^{2 pi i x r}, r in R, lie in the closed upper half
circle, so they are not dense. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475589.main) := by
  intro h
  have h1 : (1.41 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < (1.42 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  let R : Set ℕ := {n | ∃ k : ℤ, k ≤ n * √2 ∧ n * √2 < k + 1 / 2}
  have hw (n : ℕ) : ∃ j ≤ 2, ∃ k : ℤ, k ≤ ((n + j : ℕ) : ℝ) * √2 ∧ ((n + j : ℕ) : ℝ) * √2 < k + 1 / 2 := by
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, k ≤ n * √2 ∧ n * √2 < k + 1 := ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
    push_cast
    by_cases ha : n * √2 < k + 1 / 2
    · exact ⟨0, by norm_num, k, by simpa using hk, by simpa using ha⟩
    by_cases hb : k + 2 ≤ n * √2 + √2
    · exact ⟨1, by norm_num, k + 2, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨2, le_rfl, k + 3, by push_cast; linarith, by push_cast; linarith⟩
  have hden : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * n ≤ ((R ∩ Set.Icc 1 n).ncard : ℝ) := by
    refine ⟨1 / 6, by norm_num, 3, fun n hn => ?_⟩
    choose j hj hR using hw
    have := Set.ncard_le_ncard_of_injOn (s := (Finset.range (n / 3) : Set ℕ)) (t := R ∩ Set.Icc 1 n)
      (fun i => 3 * i + 1 + j (3 * i + 1)) (fun i hi => ⟨hR _, by have := hj (3 * i + 1); simp at hi ⊢; omega⟩)
      (fun a _ b _ h => by have := hj (3 * a + 1); have := hj (3 * b + 1); simp at h; omega)
      ((Set.finite_Icc 1 n).inter_of_right R)
    simp only [Set.ncard_coe_finset, Finset.card_range] at this
    have : (n : ℝ) ≤ 6 * (R ∩ Set.Icc 1 n).ncard := by exact_mod_cast (by omega : n ≤ 6 * _)
    linarith
  obtain ⟨w, hwU, r, ⟨k, hk, hk'⟩, rfl⟩ := (h R hden √2 irrational_sqrt_two).inter_open_nonempty
    {w : Circle | (w : ℂ).im < 0} (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val)
    continuous_const) ⟨Circle.exp (-(Real.pi / 2)), by simp [Circle.coe_exp]⟩
  simp only [Set.mem_ofPred_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hwU
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * (r * √2 - k))
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [show 2 * Real.pi * (r * √2 - k) = 2 * Real.pi * √2 * r + (-k : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi] at this
  linarith
