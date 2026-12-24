import OMAStatements.S_mo_513625
import Mathlib

/-!
MathOverflow 513625. For odd n ≥ 3 the numbers 3n - 2 and 3n + 2 are odd and prime to 3, so
3n - 2 = 1 and 3n + 2 = 5 modulo 6. A proper factorisation of such a number has both factors
equal to 1 or 5 modulo 6, and writing the factors as 6x ± 1, 6y ± 1 gives exactly the four forms
of the question; conversely each form exhibits a proper factorisation.
-/

open OMA.S_mo_513625 in
theorem OMA.solution : type_of% @OMA.S_mo_513625.main := by
  intro n ⟨t, ht⟩ hn
  have G : ∀ m : ℕ, m.Prime → ∀ a b : ℤ, 2 ≤ a → 2 ≤ b → (m : ℤ) = a * b → False :=
    fun m hm a b ha hb h =>
      Nat.not_prime_of_mul_eq (by rw [← Int.natAbs_mul, ← h]; rfl) (by omega) (by omega) hm
  have H : ∀ m : ℕ, ((m : ℤ) = 3 * n - 2 ∨ (m : ℤ) = 3 * n + 2) → ¬ m.Prime → IsForm n := by
    intro m hm hp
    obtain ⟨a, ⟨b, rfl⟩, h1, h2⟩ := Nat.exists_dvd_of_not_prime (by omega) hp
    have : b ≠ 1 := by rintro rfl; simp at h2
    have := (by decide : ∀ r < 6, ∀ s < 6, (r * s % 6 = 1 ∨ r * s % 6 = 5) →
      (r = 1 ∨ r = 5) ∧ (s = 1 ∨ s = 5)) (a % 6) (by omega) (b % 6) (by omega)
      (by rw [← Nat.mul_mod]; omega)
    obtain ⟨x, hx, ha⟩ : ∃ x : ℤ, 1 ≤ x ∧ ((a : ℤ) = 6 * x + 1 ∨ (a : ℤ) = 6 * x - 1) :=
      ⟨(a + 1) / 6, by omega, by omega⟩
    obtain ⟨y, hy, hb⟩ : ∃ y : ℤ, 1 ≤ y ∧ ((b : ℤ) = 6 * y + 1 ∨ (b : ℤ) = 6 * y - 1) :=
      ⟨(b + 1) / 6, by omega, by omega⟩
    refine ⟨x, y, hx, hy, ?_⟩
    push_cast at hm
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hm <;>
      ring_nf at hm ⊢ <;> omega
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨x, y, hx, hy, h | h | h | h⟩
    · exact G _ hp1 (6 * x - 1) (6 * y - 1) (by omega) (by omega) (by ring_nf at h ⊢; omega)
    · exact G _ hp1 (6 * x + 1) (6 * y + 1) (by omega) (by omega) (by ring_nf at h ⊢; omega)
    · exact G _ hp2 (6 * x - 1) (6 * y + 1) (by omega) (by omega) (by ring_nf at h ⊢; omega)
    · exact G _ hp2 (6 * x + 1) (6 * y - 1) (by omega) (by omega) (by ring_nf at h ⊢; omega)
  · exact fun h => ⟨by_contra fun hp => h (H _ (by omega) hp),
      by_contra fun hp => h (H _ (by omega) hp)⟩
