import Mathlib

/-!
# Discrete logarithms of binary polynomials with partially known coefficients

Source: https://mathoverflow.net/questions/287190

Work in the binary field of degree N, with g the class of X modulo the
primitive characteristic polynomial. The known coefficients give b, and an
unknown coefficient at index i contributes either zero or g^i.

The locator starts at X. Inserting a direction v replaces L by
L * (L - L(v)). In characteristic two these polynomials are additive, so
the roots of the new locator are the old roots and their translates by v.
This constructs the locator without listing coefficient assignments.

For a divisor d of the period M, an exponent in residue class r modulo d
gives a common root of the translated locator and X^(M/d) - (g^(M/d))^r.
A polynomial gcd discards classes with no common root. Refine the surviving
classes one factor of the smooth period at a time and also discard classes
that miss the requested interval. Modular powering can reduce X^(M/d)
modulo the locator before computing the gcd. The last evaluation certifies
each reported residue.

The algorithm uses no individual discrete-log calls. If the all-zero
completion's logarithm k₀ is known, use b = g^k₀. It accepts arbitrary
unknown positions, including List.range' (N - m) m for the m leading
positions. The principal solutions use the interval [0, M - 1].
For any other interval, the first exponent for each returned residue is
computed directly. Adding multiples of M while staying in the interval
gives the remaining exponents in that class.

For a fixed d, the projection polynomials for distinct residues differ by
nonzero constants, since g^(M/d) has order d. Thus their nonunit gcds with
the locator are pairwise coprime divisors of the locator. At most its
degree many residues survive a stage. For a small unknown set and smooth
M, this avoids scanning the period or making one logarithm call per
completion.
-/

namespace OMA.S_mo_287190

open Polynomial

variable {F : Type*} [Field F]

/-- Sums of choices of zero or the corresponding direction. -/
def BinarySpan : List F → F → Prop
  | [], x => x = 0
  | v :: vs, x => BinarySpan vs x ∨ BinarySpan vs (x - v)

/-- The recursively constructed additive polynomial for the unknown positions. -/
noncomputable def locator : List F → Polynomial F
  | [] => X
  | v :: vs =>
    let p := locator vs
    p * (p - C (p.eval v))

/-- The least integer at or above lo in residue class r modulo d, for d > 0 and r < d. -/
def firstInClass (lo d r : ℕ) : ℕ :=
  lo + ((r + d - lo % d) % d)

/-- The subgroup projection that detects whether a residue can contain a root. -/
noncomputable def projection (g : F) (M d r : ℕ) : Polynomial F :=
  X ^ (M / d) - C ((g ^ (M / d)) ^ r)

/-- A nonconstant gcd is necessary for two polynomials to have a common root. -/
noncomputable def survivesProjection (p q : Polynomial F) : Prop := by
  classical
  exact ¬ IsUnit (gcd p q)

/-- Extend surviving residue classes by one digit for each factor of the period. -/
noncomputable def residues (g : F) (p : Polynomial F) (M lo hi : ℕ) :
    List ℕ → Finset ℕ
  | [] => {0}
  | q :: qs => by
    classical
    let d := qs.prod
    exact ((residues g p M lo hi qs).biUnion fun r =>
      (Finset.range q).image fun j => r + d * j).filter fun r =>
        firstInClass lo (q * d) r ≤ hi ∧ survivesProjection p (projection g M (q * d) r)

/-- The output consists of principal residues of compatible exponents in the window. -/
noncomputable def solve (g b : F) (M lo hi : ℕ) (unknown factors : List ℕ) : Finset ℕ := by
  classical
  let p := locator (unknown.map fun i => g ^ i)
  exact (residues g (p.comp (X - C b)) M lo hi factors).filter fun r =>
    p.eval (g ^ r - b) = 0

theorem main :
    ∀ {F : Type} [Field F] [CharP F 2] (g b : F)
      (N : ℕ) (lo hi : ℕ) (unknown factors : List ℕ),
    2 ≤ N → orderOf g = 2 ^ N - 1 → factors.prod = 2 ^ N - 1 →
    (∀ k : ℕ,
      (lo ≤ k ∧ k ≤ hi ∧ k % (2 ^ N - 1) ∈
        solve g b (2 ^ N - 1) lo hi unknown factors) ↔
      (lo ≤ k ∧ k ≤ hi ∧ BinarySpan (unknown.map fun i => g ^ i) (g ^ k - b))) ∧
    (∀ r ∈ solve g b (2 ^ N - 1) lo hi unknown factors,
      let k := firstInClass lo (2 ^ N - 1) r
      k % (2 ^ N - 1) = r ∧ lo ≤ k ∧ k ≤ hi ∧
        BinarySpan (unknown.map fun i => g ^ i) (g ^ k - b)) := by
  sorry

end OMA.S_mo_287190
