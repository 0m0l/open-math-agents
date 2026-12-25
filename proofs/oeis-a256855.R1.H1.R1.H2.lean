import OMAReductions.R_oeis_a256855_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- Zhi-Wei Sun's first representation in https://oeis.org/A256855.
-- Statement by @divmxnd0x, parent reduction by @kernl (#38013).
-- Complete the squares in the coordinates u = 3(x+y), V = 3(y-x)+1, W = 6z+1.
-- The upper bound on v ensures that both recovered indices are nonnegative.

private lemma square_three (a : ℤ) :
    (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 ≠ 0 ∧ a ^ 2 % 3 = 1) := by
  rw [pow_two, Int.mul_emod]
  rcases show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega with h | h | h <;>
    norm_num [h]

private lemma square_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases show a % 2 = 0 ∨ a % 2 = 1 by omega with h | h <;> norm_num [h]

private lemma six_lift (a : ℤ) (h2 : a % 2 = 0) (h3 : a % 3 = 0) :
    ∃ k : ℤ, a = 6 * k := by
  have h : a = 3 * (a / 3) := by omega
  have h' : a / 3 = 2 * (a / 3 / 2) := by omega
  exact ⟨a / 3 / 2, by omega⟩

private lemma exact_half (t s : ℤ) (hs : s % 2 = 1) :
    2 * (t * (3 * t + s) / 2) = t * (3 * t + s) := by
  have he : (t * (3 * t + s)) % 2 = 0 := by
    rw [Int.mul_emod]
    rcases show t % 2 = 0 ∨ t % 2 = 1 by omega with h | h
    · rw [h, zero_mul]
      decide
    · rw [h, one_mul, show (3 * t + s) % 2 = 0 by omega]
      decide
  omega

private lemma recover_indices (n u v w : ℤ)
    (he : 12 * n + 2 = u ^ 2 + v ^ 2 + w ^ 2) (hu : u % 3 = 0)
    (hw : w % 2 = 1) (_hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hle : v ≤ u + 1) :
    ∃ x y : ℕ, ∃ z : ℤ, n = (x : ℤ) * (3 * x - 1) / 2 +
      (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  have hres : v % 3 ≠ 0 ∧ w % 3 ≠ 0 := by
    have h₁ := square_three u
    have h₂ := square_three v
    have h₃ := square_three w
    omega
  -- At v = u+1 the positive sign is forced. Otherwise v ≠ u, so v ≤ u-1.
  obtain ⟨V, hv2, hv3, hvlo, hvhi⟩ :
      ∃ V : ℤ, V ^ 2 = v ^ 2 ∧ V % 3 = 1 ∧ 1 - u ≤ V ∧ V ≤ u + 1 := by
    by_cases h : v % 3 = 1
    · exact ⟨v, rfl, h, by omega, hle⟩
    · exact ⟨-v, neg_sq v, by omega, by omega, by omega⟩
  obtain ⟨W, hw2, hw3, hwodd⟩ :
      ∃ W : ℤ, W ^ 2 = w ^ 2 ∧ W % 3 = 1 ∧ W % 2 = 1 := by
    by_cases h : w % 3 = 1
    · exact ⟨w, rfl, h, hw⟩
    · exact ⟨-w, neg_sq w, by omega, by omega⟩
  rw [← hv2, ← hw2] at he
  have hop : (u + V) % 2 = 1 := by
    have h₁ := square_two u
    have h₂ := square_two V
    have h₃ := square_two W
    omega
  obtain ⟨x,hx⟩ := six_lift (u + 1 - V) (by omega) (by omega)
  obtain ⟨y,hy⟩ := six_lift (u + V - 1) (by omega) (by omega)
  obtain ⟨z,hz⟩ := six_lift (W - 1) (by omega) (by omega)
  refine ⟨x.toNat, y.toNat, z, ?_⟩
  rw [Int.toNat_of_nonneg (show 0 ≤ x by omega), Int.toNat_of_nonneg (show 0 ≤ y by omega)]
  rw [show u = 3 * (x + y) by omega, show V = 3 * (y - x) + 1 by omega,
      show W = 6 * z + 1 by omega] at he
  have hxm := exact_half x (-1) (by decide)
  rw [← sub_eq_add_neg] at hxm
  linarith only [he, hxm, exact_half y 1 (by decide)]

theorem OMA.solution : OMA.R_oeis_a256855_R1_H1_R1.H2 := by
  intro n u v w he hu hw hle
  exact recover_indices n u v w (by exact_mod_cast he) (by omega) (by omega)
    (by positivity) (by positivity) (by omega)
