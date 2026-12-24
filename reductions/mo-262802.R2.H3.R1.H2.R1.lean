import OMAReductions.R_mo_262802_R2_H3_R1
import Mathlib

/-!
# A finite test for each lower base in the nonprimitive branch

The common factor splits into an exact power after cancelling the gcd of
the exponents. This gives logarithmic bounds on the reduced exponents
and a quadratic bound in log x on the original exponents. The correction
term is smaller than the gap between consecutive c-th powers. Thus the
only upper base to test is one more than an integer root.

H1 gives the bounds and additional exclusions for squarefree gcd and
proportional bases. H2 asks for uniform exclusion of the remaining finite
lists as x varies. No computational cutoff on x is assumed.

Source: https://mathoverflow.net/questions/262802
-/

namespace OMA.R_mo_262802_R2_H3_R1_H2_R1

def H1 : Prop := ∀ x z b c : ℕ, 0 < x → x < z → 0 < b → b < c → ¬ x.Coprime z →
    x^(b+c) + (x+z)^b = z^c →
    let L := Nat.log 2 x
    b ≤ L^2 ∧ c ≤ max (Nat.log 2 (x+x^2)) (L*(L+1)) ∧
    z = Nat.nthRoot c (x^(b+c)) + 1 ∧
    (Squarefree (Nat.gcd x z) → b = 1) ∧
    (x ∣ z → 2 ≤ b → (c-b)*c < b^2 ∧ (2 ≤ Nat.gcd b c → 3*c < 4*b))

def H2 : Prop := ∀ x : ℕ, 0 < x →
    let L := Nat.log 2 x
    ∀ b ∈ Finset.Icc 1 (L^2), ∀ c ∈ Finset.Icc (b+1) (max (Nat.log 2 (x+x^2)) (L*(L+1))),
    let z := Nat.nthRoot c (x^(b+c)) + 1
    x < z → ¬ x.Coprime z → c-b < c / Nat.gcd b c →
    ¬ 3 ∣ Nat.gcd b c → ¬ 4 ∣ Nat.gcd b c → (b=1 → ¬ x ∣ z) → (b=2 → Odd c) →
    (Squarefree (Nat.gcd x z) → b=1) →
    (x ∣ z → 2 ≤ b → (c-b)*c < b^2 ∧ (2 ≤ Nat.gcd b c → 3*c < 4*b)) →
    x^(b+c) + (x+z)^b ≠ z^c

theorem main : H1 → H2 → OMA.R_mo_262802_R2_H3_R1.H2 := by
  intro bounds exclude x z b c hx xz hb bc nc gap h3 h4 h1 h2 _ eq
  obtain ⟨bl,cl,hz,sf,ratios⟩ := bounds x z b c hx xz hb bc nc eq
  subst z
  exact exclude x hx b (Finset.mem_Icc.mpr ⟨hb,bl⟩) c
    (Finset.mem_Icc.mpr ⟨bc,cl⟩) xz nc gap h3 h4 h1 h2 sf ratios eq

end OMA.R_mo_262802_R2_H3_R1_H2_R1
