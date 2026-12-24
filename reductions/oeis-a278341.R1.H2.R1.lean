import OMAReductions.R_oeis_a278341_R1
import Mathlib

/-!
Split tail 13982 < m at m = 14282.
-/

namespace OMA.R_oeis_a278341_R1_H2_R1

open Finset Set OMA.S_oeis_a278341

def H1 : Prop :=
  ∀ m : ℕ, 13982 < m → m ≤ 14282 → ∃ p : ℕ, 2 * p ≤ 2 * m ∧ InS p ∧ InS (2 * m - p) ∧ Close p (2 * m - p)

def H2 : Prop :=
  ∀ m : ℕ, 14282 < m → ∃ p : ℕ, 2 * p ≤ 2 * m ∧ InS p ∧ InS (2 * m - p) ∧ Close p (2 * m - p)

theorem main : H1 → H2 → OMA.R_oeis_a278341_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 14282
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a278341_R1_H2_R1
