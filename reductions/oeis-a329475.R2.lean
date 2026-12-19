import OMAStatements.S_oeis_a329475

/-!
# Reduction of OEIS A329475 to a weighted Franel sum

The first hypothesis is the combinatorial transformation in Sun, arXiv:1911.05456,
(2.19) and (2.21): after expanding the central trinomial coefficients and discarding
the upper-half tail modulo `p^2`, `S p` becomes the weighted Franel sum below.
The other three hypotheses evaluate that sum in the three residue classes occurring
in the original conjecture.  Thus the common combinatorial work is separated from
the three independent number-theoretic evaluations.
-/

namespace OMA.R_oeis_a329475_R2

open OMA.S_oeis_a329475

/-- Rewrite the original weighted sum as the weighted Franel sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    S p = ∑ n ∈ Finset.range p,
      (Nat.choose (2 * n) n : ZMod (p ^ 2)) *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod (p ^ 2)) ^ 3) *
        ((-16 : ZMod (p ^ 2)) ^ n)⁻¹

/-- The weighted Franel sum in the case `p ≡ 1 (mod 12)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 9 * y ^ 2 →
    (∑ n ∈ Finset.range p,
      (Nat.choose (2 * n) n : ZMod (p ^ 2)) *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod (p ^ 2)) ^ 3) *
        ((-16 : ZMod (p ^ 2)) ^ n)⁻¹) =
      ((4 * x ^ 2 - 2 * p : ℤ) : ZMod (p ^ 2))

/-- The weighted Franel sum in the case `p ≡ 5 (mod 12)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 5 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 →
    x ≡ y [ZMOD 3] →
    (∑ n ∈ Finset.range p,
      (Nat.choose (2 * n) n : ZMod (p ^ 2)) *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod (p ^ 2)) ^ 3) *
        ((-16 : ZMod (p ^ 2)) ^ n)⁻¹) =
      ((4 * x * y : ℤ) : ZMod (p ^ 2))

/-- The weighted Franel sum vanishes in the case `p ≡ 3 (mod 4)`. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    (∑ n ∈ Finset.range p,
      (Nat.choose (2 * n) n : ZMod (p ^ 2)) *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ZMod (p ^ 2)) ^ 3) *
        ((-16 : ZMod (p ^ 2)) ^ n)⁻¹) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a329475.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp12 x y hxy
    rw [h1 p hp]
    exact h2 p hp hp12 x y hxy
  · intro p hp hp12 x y hxy hxymod
    rw [h1 p hp]
    exact h3 p hp hp12 x y hxy hxymod
  · intro p hp hp4
    rw [h1 p hp]
    exact h4 p hp hp4

end OMA.R_oeis_a329475_R2
