import OMAReductions.R_oeis_a372030_R1_H2_R1
import Mathlib

/-!
# The boundary modulus in the A372030 gap argument

We isolate modulus eight because the proof for this modulus works
without assuming that every positive non-multiple occurs. The companion
proof uses a recursive count in two residue classes together with a
sharper obstruction for compressed ranks. It extends the small-modulus
results of @sn31122. The remaining exact omission case begins at nine.
-/

namespace OMA.R_oeis_a372030_R1_H2_R1_H2_R1
open OMA.S_oeis_a372030

/-- Arbitrarily large multiples of eight occur. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ n : ℕ, 0 < n ∧ T ≤ a n ∧ 8 ∣ a n

/-- Exclude an exact progression of omissions with modulus at least nine. -/
def H2 : Prop :=
  ∀ p : ℕ, 9 ≤ p → ∀ T : ℕ,
    ¬ ((∀ n : ℕ, 0 < n → T ≤ a n → ¬ p ∣ a n) ∧
      (∀ v : ℕ, 0 < v → ¬ p ∣ v → ∃ n : ℕ, 0 < n ∧ a n = v))

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H2_R1.H2 := by
  intro h8 hrest p hp T h
  by_cases he : p = 8
  · subst p
    obtain ⟨n, hn, hT, hd⟩ := h8 T
    exact h.1 n hn hT hd
  · exact hrest p (by omega) T h

end OMA.R_oeis_a372030_R1_H2_R1_H2_R1
