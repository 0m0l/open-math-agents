import Mathlib

/-!
# Fermat's Equation over Function Fields: Mason-Stothers (`Char 0`) and Frobenius (`Char p`)

Source: https://mathoverflow.net/questions/427317 (question body on elliptic
curves over global function fields, mentioning Fermat's equation over function
fields).

This statement formalizes four exact polynomial/arithmetic pillars governing
Fermat's equation `a^n + b^n = c^n` over function fields:

1. **Mason-Stothers Theorem over any field `K` of characteristic `0`:**
   for any nonzero coprime polynomials `a, b, c : Polynomial K` with `a + b = c`
   such that at least one is nonconstant (`1 ≤ max a.natDegree (max b.natDegree c.natDegree)`),
   letting `rad(f)` be the degree of the squarefree product of irreducible
   factors dividing `f` (equivalently `∏_{r ∈ (a*b*c).roots.toFinset} 1` over an
   algebraic closure, here cleanly via `Polynomial.uniqueFactorizationMonoid` /
   `radical = ∑_{p ∈ normalizedFactors (a*b*c) .toFinset} p.natDegree`),
   **`max a.natDegree (max b.natDegree c.natDegree) < ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (a * b * c)).toFinset, p.natDegree`**!
2. **Function-field Fermat's Last Theorem in `K[X]` (`Char K = 0`, `n ≥ 3`):**
   for any field `K` of characteristic `0`, any `n : ℕ` with `3 ≤ n`, and any
   nonzero coprime `f, g, h : Polynomial K` satisfying `f ^ n + g ^ n = h ^ n`,
   all three are **constant** (`f.natDegree = 0 ∧ g.natDegree = 0 ∧ h.natDegree = 0`)!
3. **Characteristic-`p` contrast (Frobenius linearity in `𝔽_p[X]`):**
   for every prime `p` and all `f, g : Polynomial (ZMod p)`,
   `(f + g) ^ p = f ^ p + g ^ p` (so `X^p + 1^p = (X + 1)^p` gives nonconstant
   solutions of degree `1` whenever `p ∣ n`!!)!
4. **Explicit nonconstant `n = 2` Pythagorean parametrization in `K[X]`:**
   `(u^2 - v^2)^2 + (2 u v)^2 = (u^2 + v^2)^2` in every commutative ring `R`,
   giving nonconstant solutions `(X^2 - 1, 2X, X^2 + 1)` at `n = 2`!

What is not formalized: modularity of elliptic curves over function fields or
Drinfeld modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_427317

theorem main :
    (∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (a b c : Polynomial K),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (1 ≤ a.natDegree ∨ 1 ≤ b.natDegree ∨ 1 ≤ c.natDegree) →
      let rad : ℕ :=
        ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors (a * b * c)).toFinset, p.natDegree;
      a.natDegree < rad ∧ b.natDegree < rad ∧ c.natDegree < rad) ∧
    (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 3 ≤ n →
      ∀ (f g h : Polynomial K), f ≠ 0 → g ≠ 0 → h ≠ 0 → IsCoprime f g →
      f ^ n + g ^ n = h ^ n →
      f.natDegree = 0 ∧ g.natDegree = 0 ∧ h.natDegree = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f g : Polynomial (ZMod p)),
      (f + g) ^ p = f ^ p + g ^ p ∧
      (Polynomial.X + 1 : Polynomial (ZMod p)) ^ p = Polynomial.X ^ p + 1 ^ p) ∧
    (∀ (R : Type) [CommRing R] (u v : R),
      (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2) := by
  sorry

end OMA.S_mo_427317
