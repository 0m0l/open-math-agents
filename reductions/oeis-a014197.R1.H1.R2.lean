import OMAReductions.R_oeis_a014197_R1
import Mathlib.Tactic

/-!
Reduction of step `oeis-a014197.R1.H1` (the `8 | x` case of the `1806^2 | x` preimage split of
A014197) at `5 | x`. The case `5 ∤ x` is proved outright in this file: the partner is `5x/4`,
because for `x = 8w` with `5 ∤ w` the totient identity `phi (8w) = phi (10w)` holds (the
Carmichael switch `phi(p c) = p phi c` when `p | c` and `(p-1) phi c` otherwise, applied to 2 and 5).
-/

namespace OMA.R_oeis_a014197_R1_H1_R2

/-- The case `5 ∤ x`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ 5 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- The remaining case `5 ∣ x`. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 5 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

lemma totient_eight_mul_ten_mul {w : ℕ} (h5 : ¬ 5 ∣ w) : (8 * w).totient = (10 * w).totient := by
  rcases Nat.even_or_odd w with hw | hw
  · obtain ⟨u, rfl⟩ : ∃ u, w = u + u := hw
    have h5' : ¬ 5 ∣ u + u := h5
    have h8 : (8 * (u + u)).totient = 4 * (2 * (u + u)).totient := by
      have e1 : 8 * (u + u) = 2 * (4 * (u + u)) := by ring
      have e2 : 4 * (u + u) = 2 * (2 * (u + u)) := by ring
      rw [e1, Nat.totient_two_mul_of_even (show Even (4 * (u + u)) from ⟨2 * (u + u), by ring⟩),
        e2, Nat.totient_two_mul_of_even (show Even (2 * (u + u)) from ⟨u + u, by ring⟩)]
      ring
    have h2 : (2 * (u + u)).totient = 2 * (u + u).totient :=
      Nat.totient_two_mul_of_even (show Even (u + u) from ⟨u, rfl⟩)
    have h5w : (5 * (u + u)).totient = 4 * (u + u).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := u + u) (by norm_num) h5']
    have h10 : (10 * (u + u)).totient = 2 * (5 * (u + u)).totient := by
      have e : 10 * (u + u) = 2 * (5 * (u + u)) := by ring
      rw [e, Nat.totient_two_mul_of_even (show Even (5 * (u + u)) from ⟨5 * u, by ring⟩)]
    rw [h8, h10, h2, h5w]
    ring
  · obtain ⟨u, rfl⟩ : ∃ u, w = 2 * u + 1 := hw
    have hodd : Odd (2 * u + 1) := ⟨u, rfl⟩
    have h5' : ¬ 5 ∣ 2 * u + 1 := h5
    have hcop8 : Nat.Coprime 8 (2 * u + 1) := by
      have h2 : Nat.Coprime 2 (2 * u + 1) := Nat.coprime_two_left.mpr hodd
      have h8' : Nat.Coprime (2 ^ 3) (2 * u + 1) := h2.pow_left 3
      simpa using h8'
    have hodd5 : Odd (5 * (2 * u + 1)) := Odd.mul ⟨2, by norm_num⟩ hodd
    have hcop2 : Nat.Coprime 2 (5 * (2 * u + 1)) := Nat.coprime_two_left.mpr hodd5
    have h8 : (8 * (2 * u + 1)).totient = 4 * (2 * u + 1).totient := by
      rw [Nat.totient_mul hcop8, show (8 : ℕ).totient = 4 from by decide]
    have h5w : (5 * (2 * u + 1)).totient = 4 * (2 * u + 1).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := 2 * u + 1) (by norm_num) h5']
    have h10 : (10 * (2 * u + 1)).totient = (5 * (2 * u + 1)).totient := by
      have e : 10 * (2 * u + 1) = 2 * (5 * (2 * u + 1)) := by ring
      rw [e, Nat.totient_mul hcop2, show (2 : ℕ).totient = 1 from by decide]
      ring
    rw [h8, h10, h5w]

theorem H1_proof : H1 := by
  intro x hx h1806 h8 h5
  obtain ⟨w, rfl⟩ : ∃ w, x = 8 * w := h8
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hx
      simp at hx
    · exact h
  have hw5 : ¬ 5 ∣ w := by
    intro h
    have h2 : (5 : ℕ) ∣ 2 * w := dvd_mul_of_dvd_right h 2
    have h4 : (5 : ℕ) ∣ 8 * w := by
      rw [show 8 * w = 4 * (2 * w) by ring]
      exact dvd_mul_of_dvd_right h2 4
    exact h5 h4
  refine ⟨5 * (2 * w), Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) hw), ?_, ?_⟩
  · rw [show 5 * (2 * w) = 10 * w by ring]
    exact ne_of_gt (Nat.mul_lt_mul_of_pos_right (by norm_num) hw)
  · rw [show 5 * (2 * w) = 10 * w by ring, ← totient_eight_mul_ten_mul hw5]

theorem main : H1 → H2 → OMA.R_oeis_a014197_R1.H1 := by
  intro h1 h2 x hx h1806 h8
  by_cases h5 : 5 ∣ x
  · exact h2 x hx h1806 h8 h5
  · exact h1 x hx h1806 h8 h5

end OMA.R_oeis_a014197_R1_H1_R2
