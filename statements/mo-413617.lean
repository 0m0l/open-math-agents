import Mathlib

/-!
Source: https://mathoverflow.net/questions/413617

Does Deuring's equation count extend to prime powers with the same right-hand side?
We formalize the direct, unrestricted substitution of `q` for `p` in the displayed
formula: over a finite field of cardinality `q` and characteristic greater than 3,
the number of nonsingular short Weierstrass equations with `N` rational points is
`(q - 1) / 2 · H((q + 1 - N)^2 - 4q)` when the discriminant is negative.
Here each coefficient pair is counted once, and the point at infinity is counted.
This tests the extension to all traces. The answer on MathOverflow treats ordinary traces.

We use the equivalent definition of the Hurwitz–Kronecker class number by reduced
positive definite integral binary quadratic forms, allowing imprimitive forms.
The boundary convention selects one reduced form per proper equivalence class.
The weights are half for multiples of the square form, a third for multiples
of the hexagonal form, and one otherwise.
-/

namespace OMA.S_mo_413617

/-- The reduced forms of discriminant `-m`, with the usual boundary convention.
For a reduced form, `m = 4ac - b² ≥ 3ac`, so the finite bounds include all forms. -/
noncomputable def reducedForms (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc 1 (m : ℤ)) ×ˢ (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc 1 (m : ℤ))).filter
    fun (a, b, c) =>
      -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧
      ((b = -a ∨ b = a ∨ a = c) → 0 ≤ b) ∧ 4 * a * c - b ^ 2 = m

def formWeight (form : ℤ × ℤ × ℤ) : ℚ :=
  let (a, b, c) := form
  if a = c then
    if b = 0 then 1 / 2 else if b = a then 1 / 3 else 1
  else 1

/-- The Hurwitz–Kronecker class number at negative discriminant `-m`. -/
noncomputable def hurwitz (m : ℕ) : ℚ :=
  ∑ form ∈ reducedForms m, formWeight form

/-- The number of affine solutions plus the single point at infinity. -/
def pointCount {F : Type} [CommRing F] [Fintype F] [DecidableEq F] (a b : F) : ℕ :=
  1 + (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card

/-- The coefficient pairs whose short Weierstrass equations are nonsingular
and have the indicated point count. -/
def equationCount (F : Type) [CommRing F] [Fintype F] [DecidableEq F] (N : ℕ) : ℕ :=
  (Finset.univ.filter fun ab : F × F =>
    4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ pointCount ab.1 ab.2 = N).card

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) (N : ℕ)
    (h : (Fintype.card F + 1 - (N : ℤ)) ^ 2 < 4 * Fintype.card F),
    (equationCount F N : ℚ) =
      ((Fintype.card F : ℚ) - 1) / 2 *
        hurwitz (4 * (Fintype.card F : ℤ) - (Fintype.card F + 1 - (N : ℤ)) ^ 2).toNat := by sorry

end OMA.S_mo_413617
