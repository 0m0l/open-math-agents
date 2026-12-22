import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R1

/-!
# Reduction Superperfect.twoFivePerfect.R1.H2.R1.H2.R1: exponent split

The parent strips a local divisor sum prime to `p` in the residue class
`p ≡ 4 (mod 5)` with `2 ∣ e+1`. That forces `e = 1` or `e ≥ 3`.
-/

-- Credit: @josephabickel

namespace OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- The special exponent `e = 1`. -/
def H1 : Prop :=
  ∀ p u q : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 →
    let n := (sigma 1 p / 5) * sigma 1 u
    let a := n.factorization q
    let s := sigma 1 (q ^ a)
    q ∈ n.primeFactors → ¬ p ∣ s → s ∣ u →
    sigma 1 (n / q ^ a) ≠ p * (u / s)

/-- Odd exponents `e ≥ 3`. -/
def H2 : Prop :=
  ∀ p e u q : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 → 3 ≤ e → 2 ∣ e + 1 →
    let n := (sigma 1 (p ^ e) / 5) * sigma 1 u
    let a := n.factorization q
    let s := sigma 1 (q ^ a)
    q ∈ n.primeFactors → ¬ p ∣ s → s ∣ u →
    sigma 1 (n / q ^ a) ≠ p ^ e * (u / s)

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H2_R1.H2 := by
  intro h1 h2 p e u q hp hu hu0 hp4 h2e
  have : e = 1 ∨ 3 ≤ e := by omega
  rcases this with he1 | hge3
  · subst he1
    rw [pow_one]
    exact h1 p u q hp hu hu0 hp4
  · exact h2 p e u q hp hu hu0 hp4 hge3 h2e

end OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H2_R1
