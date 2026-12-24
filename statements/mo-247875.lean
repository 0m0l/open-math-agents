import Mathlib

/-!
Compute André–Quillen cohomology of the non-lci closed point
A = ℚ[ε]/(ε²) → ℚ, with residue field coefficients. The nonzero kernel
consists of zero divisors so cannot start a regular sequence.

Use the characteristic-zero definition by a semifree commutative DG
algebra resolution. Adjoin u of degree 1, then v of degree 2, with
du = ε, dv = εu. The free graded commutative algebra has A-basis
e(2r) = v^r and e(2r+1) = u v^r. Its multiplication table is
e(i)e(j) = structureCoeff i j · e(i+j). Represent A by pairs (a,b)
for a+bε. In positive degrees d(a e(n)) = diff n a · e(n-1).
We verify the signed Leibniz identity on positive basis elements
(degree zero acts by A-linearity), d² = 0 and exactness in all degrees.

A relative derivation into the augmented coefficient field in degree p
has just one possible coordinate t, its value on e(p), since coefficients
act via augmentation. We impose the Leibniz relation, including on 1.
The sign in this relation is immaterial since a positive degree factor
acts by zero. We compute the entire cochain complex of derivations:
one copy of ℚ in degrees 1 and 2 only, with all differentials zero.
Thus cohomology is ℚ in degrees 1 and 2, zero otherwise.
-/
namespace OMA.S_mo_247875

abbrev A := ℚ × ℚ

def times (a b : A) : A := (a.1*b.1, a.1*b.2 + a.2*b.1)

def structureCoeff (i j : ℕ) : ℚ :=
  if i%2 = 1 ∧ j%2 = 1 then 0 else 1

def s (n : ℕ) : ℚ := if n%2 = 0 then ↑(n/2) else 1

def diff (n : ℕ) (a : A) : A := (0, s n * a.1)

def evalAt (p : ℕ) (t : ℚ) (i : ℕ) (a : A) : ℚ :=
  if i = p then a.1 * t else 0

def derivation (p : ℕ) (t : ℚ) : Prop :=
  ∀ i j : ℕ, structureCoeff i j * (if i+j = p then t else 0) =
    (if i = 0 then 1 else 0) * (if j = p then t else 0) +
    (if j = 0 then 1 else 0) * (if i = p then t else 0)

theorem main :
    ((∃ a : A, a ≠ 0 ∧ a.1 = 0) ∧
      ∀ a : A, a.1 = 0 → ∃ b : A, b ≠ 0 ∧ times a b = 0) ∧
    (∀ i j : ℕ, structureCoeff (i+1) (j+1) * s (i+1+(j+1)) =
      s (i+1) * structureCoeff i (j+1) +
      (if (i+1)%2 = 0 then 1 else -1) * s (j+1) * structureCoeff (i+1) j) ∧
    (∀ n a b, diff n (times a b) = times a (diff n b)) ∧
    (∀ n a, diff n (diff (n+1) a) = 0) ∧
    (∀ (n : ℕ) (a : A), (if n = 0 then a.1 = 0 else diff n a = 0) ↔
      ∃ b : A, diff (n+1) b = a) ∧
    (∀ p t, derivation p t ↔ (p = 1 ∨ p = 2 ∨ t = 0)) ∧
    (∀ p t a, evalAt p t p (diff (p+1) a) = 0) := by
  sorry
end OMA.S_mo_247875
