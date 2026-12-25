import OMAReductions.R_oeis_a282561_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

/-- Split the difference of squares at 2z + 181w into two even factors. -/
private theorem cone (z w : ℕ) : IsSquare (4 * z ^ 2 + 724 * z * w + w ^ 2) ↔
    ∃ u v : ℕ, u*v = 8190*w^2 ∧ u+v = 2*z + 181*w := by
  let a := 2*z + 181*w
  have he : a^2 = (4*z^2 + 724*z*w + w^2) + 4*(8190*w^2) := by
    unfold a
    ring
  constructor
  · rintro ⟨t, ht⟩
    rw [ht, ← sq] at he
    have hle : t ≤ a := by nlinarith
    have parity (b : ℕ) : b^2 % 2 = b % 2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h]
    let u := (a - t) / 2
    have hu : 2*u+t = a := by
      unfold u
      have ha := parity a
      have ht2 := parity t
      omega
    refine ⟨u, u+t, ?_, by change u + (u+t) = a; omega⟩
    rw [← hu] at he
    nlinarith only [he]
  · rintro ⟨u, v, hp, hs⟩
    change u+v = a at hs
    rw [← hs, ← hp] at he
    rcases le_total u v with huv | hvu
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
      exact ⟨t, by nlinarith only [he]⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hvu
      exact ⟨t, by nlinarith only [he]⟩

theorem OMA.solution : OMA.R_oeis_a282561_R1_H1_R1.H2 :=
  cone
