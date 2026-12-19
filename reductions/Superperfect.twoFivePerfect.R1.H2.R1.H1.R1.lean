import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R1

/-!
# Reduction Superperfect.twoFivePerfect.R1.H2.R1.H1.R1: exponent split

The parent treats the residue class `p ≡ 4 (mod 5)` with `2 ∣ e+1` (so `e` is odd)
in the constrained radical case. That forces `e = 1` or `e ≥ 3`.
-/

-- Credit: @josephabickel

namespace OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- The special exponent `e = 1`. -/
def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 → u ≠ 1 →
    let n := (sigma 1 p / 5) * sigma 1 u
    (∀ q ∈ n.primeFactors, p ∣ sigma 1 (q ^ n.factorization q)) →
    (sigma 1 u : ZMod p) * ∏ q ∈ n.primeFactors, (q : ZMod p) = 5 →
    sigma 1 n ≠ p * u

/-- Odd exponents `e ≥ 3`. -/
def H2 : Prop :=
  ∀ p e u : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 → 3 ≤ e → 2 ∣ e + 1 →
    (e ≠ 1 ∨ u ≠ 1) →
    let n := (sigma 1 (p ^ e) / 5) * sigma 1 u
    (∀ q ∈ n.primeFactors, p ∣ sigma 1 (q ^ n.factorization q)) →
    (sigma 1 u : ZMod p) * ∏ q ∈ n.primeFactors, (q : ZMod p) = 5 →
    sigma 1 n ≠ p ^ e * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H2_R1.H1 := by
  intro h1 h2 p e u hp hu hu0 hp4 h2e hspec
  have : e = 1 ∨ 3 ≤ e := by omega
  rcases this with he1 | hge3
  · subst he1
    rw [pow_one]
    have hu1 : u ≠ 1 := by
      rcases hspec with h | h
      · exact (h rfl).elim
      · exact h
    exact h1 p u hp hu hu0 hp4 hu1
  · exact h2 p e u hp hu hu0 hp4 hge3 h2e hspec

end OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1
