import OMAReductions.R_Superperfect_twoFivePerfect_R1_H3_R1

/-!
# Reduction Superperfect.twoFivePerfect.R1.H3.R1.H2.R1: exponent split

The parent is the coprime-interaction core for `p ≡ 2, 3 (mod 5)` with `4 ∣ e + 1`.
That forces `e = 3` or `e ≥ 7`.
-/

-- Credit: @josephabickel

namespace OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1

open ArithmeticFunction

/-- The special exponent `e = 3`. -/
def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) →
    sigma 1 ((sigma 1 (p ^ 3) / 5) * sigma 1 u) ≠ p ^ 3 * u

/-- Exponents `e ≥ 7` with `4 ∣ e + 1`. -/
def H2 : Prop :=
  ∀ p e u : ℕ, p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) → 7 ≤ e → 4 ∣ e + 1 →
    sigma 1 ((sigma 1 (p ^ e) / 5) * sigma 1 u) ≠ p ^ e * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H3_R1.H2 := by
  intro h1 h2 p e u hp hu hu1 hp23 h4
  have : e = 3 ∨ 7 ≤ e := by omega
  rcases this with he3 | hge7
  · subst he3
    exact h1 p u hp hu hu1 hp23
  · exact h2 p e u hp hu hu1 hp23 hge7 h4

end OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1
