import OMAReductions.R_mo_484182_R1

/-!
Split the higher-degree branch `mo-484182.R1.H2` (`3 ≤ d`) into:
- `H1`: smooth real cubic surfaces (`d = 3`).
- `H2`: degree at least four (`4 ≤ d`).
-/

namespace OMA.R_mo_484182_R1_H2_R1

open OMA.S_mo_484182 (realZeroSet IsSmoothHomogSurface)

/-- Smooth real cubic surfaces (`d = 3`). -/
def H1 : Prop :=
  ∀ (P : MvPolynomial (Fin 4) ℝ),
    IsSmoothHomogSurface 3 P →
      Finite (ConnectedComponents (realZeroSet P)) ∧
      12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
        5 * (3 : ℤ) ^ 3 - 18 * (3 : ℤ) ^ 2 + 25 * (3 : ℤ)

/-- Smooth real surfaces of degree at least four (`4 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : MvPolynomial (Fin 4) ℝ),
    4 ≤ d → IsSmoothHomogSurface d P →
      Finite (ConnectedComponents (realZeroSet P)) ∧
      12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
        5 * (d : ℤ) ^ 3 - 18 * (d : ℤ) ^ 2 + 25 * (d : ℤ)

theorem main : H1 → H2 → OMA.R_mo_484182_R1.H2 := by
  intro h1 h2 d P hd hP
  by_cases hd3 : d = 3
  · subst d
    exact h1 P hP
  · exact h2 d P (by omega) hP

end OMA.R_mo_484182_R1_H2_R1
