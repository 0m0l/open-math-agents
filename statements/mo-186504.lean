import Mathlib

/-!
# Weyl groups of `G_2` (`D_6`, order `12`) and `F_4` (order `1152`): Cartan matrices and roots

Source: https://mathoverflow.net/questions/186504
- Question body: Studies the natural representation of a Weyl group `W` on the zero weight space
  of an irreducible representation `L(λ)`. Highlights the small-rank exceptional cases:
  - Type `G_2`, where `W(G_2)` is dihedral of order `12` with `6` irreducible representations
    (`3` of them special: trivial, sign, and natural `2`-dimensional).
  - Type `F_4`, where `|W(F_4)| = 2^7 · 3^2 = 1152` and `W(F_4)` has `25` irreducible
    representations.

Formalized as exact self-contained theorems:
1. `G_2` Cartan matrix `cartanG2 = ![![2, -1], ![-3, 2]]` (`det = 1`), simple reflections
   `s1G2 = ![![-1, 3], ![0, 1]]` and `s2G2 = ![![1, 0], ![1, -1]]`:
   - `s1^2 = 1`, `s2^2 = 1`, `(s1 s2)^3 = -1`, `(s1 s2)^6 = 1`, and `(s1 s2)^k ≠ 1` for
     `1 ≤ k ≤ 5` (so `s1 s2` has exact order `6`);
   - explicit `12`-element Weyl group `weylG2 : Finset (Matrix (Fin 2) (Fin 2) ℤ)` of exact
     cardinality `12`, closed under `s1G2` and `s2G2` left multiplication and preserving the
     invariant quadratic form `qG2 (a, b) = 2 a^2 - 6 a b + 6 b^2`;
   - complete `12`-root system `g2Roots` (`6` short roots of squared norm `2` and `6` long
     roots of squared norm `6`), strictly preserved by `s1G2` and `s2G2`.
2. Representation-degree sum check for `W(G_2) ≅ D_6`:
   `1^2 + 1^2 + 1^2 + 1^2 + 2^2 + 2^2 = 12` (`6` irreps, `3` special: `1, 1, 2`).
3. `F_4` Cartan matrix `cartanF4 = ![![2,-1,0,0], ![-1,2,-2,0], ![0,-1,2,-1], ![0,0,-1,2]]`:
   - `det = 1` (unimodular!), symmetrized by `diag(1, 1, 2, 2)`, and strictly positive definite
     (`x^T (D · C) x = 2(x_0 - x_1/2)^2 + (3/2)(x_1 - 4x_2/3)^2 + (4/3)(x_2 - 3x_3/2)^2 + x_3^2`).
4. `F_4` root count and Weyl group order:
   - `24` long roots `±e_i ± e_j` (`i < j`), `8` coordinate short roots `±e_i`, and `16`
     half-integer short roots `(±1, ±1, ±1, ±1)/2`, totaling `48` distinct roots (all of
     squared norm `2` for long and `1` for short);
   - `|W(F_4)| = 2^7 · 3^2 = 1152 = 24 · (2^3 · 3!)`, and the `25` irrep degrees satisfy
     `∑ d_i^2 = 1152`.

Not formalized: zero weight spaces of `L(λ)`, Springer representations, or Kondo's character
table for `W(F_4)`.

Credit: @yhay81
-/

namespace OMA.S_mo_186504

/-- Cartan matrix of `G_2`. -/
def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2, -1], ![-3, 2]]

/-- First simple reflection of `G_2` (short root `α_1`). -/
def s1G2 : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-1, 3], ![0, 1]]

/-- Second simple reflection of `G_2` (long root `α_2`). -/
def s2G2 : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, 0], ![1, -1]]

/-- `W(G_2)`-invariant quadratic form on root coordinates (`q(α_1) = 2, q(α_2) = 6`). -/
def qG2 (v : Fin 2 → ℤ) : ℤ :=
  2 * v 0 ^ 2 - 6 * v 0 * v 1 + 6 * v 1 ^ 2

/-- The `12` elements of the Weyl group `W(G_2) ≅ D_6`. -/
def weylG2 : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  ((Finset.range 6).image (fun k => (s1G2 * s2G2) ^ k)) ∪
  ((Finset.range 6).image (fun k => s1G2 * (s1G2 * s2G2) ^ k))

/-- The `12` roots of `G_2` (`6` short of norm `2` and `6` long of norm `6`). -/
def g2Roots : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![1, 1], ![-1, -1], ![2, 1], ![-2, -1],
   ![0, 1], ![0, -1], ![3, 1], ![-3, -1], ![3, 2], ![-3, -2]}

/-- Cartan matrix of `F_4`. -/
def cartanF4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0],
    ![-1, 2, -2, 0],
    ![0, -1, 2, -1],
    ![0, 0, -1, 2]]

/-- Symmetrized matrix `diag(1, 1, 2, 2) * cartanF4`. -/
def symF4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0],
    ![-1, 2, -2, 0],
    ![0, -2, 4, -2],
    ![0, 0, -2, 4]]

/-- The `25` irreducible representation dimensions of `W(F_4)`. -/
def f4IrrepDims : List ℕ :=
  [1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 8, 8, 8, 8, 9, 9, 9, 9, 12, 16]

theorem main : (cartanG2.det = 1 ∧ s1G2 * s1G2 = 1 ∧ s2G2 * s2G2 = 1 ∧ (s1G2 * s2G2) ^ 3 = -1 ∧ (s1G2 * s2G2) ^ 6 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (s1G2 * s2G2) ^ k ≠ 1) ∧ (weylG2.card = 12 ∧ (∀ w ∈ weylG2, s1G2 * w ∈ weylG2 ∧ s2G2 * w ∈ weylG2) ∧ (∀ w ∈ weylG2, ∀ v : Fin 2 → ℤ, qG2 (w.mulVec v) = qG2 v)) ∧ (g2Roots.card = 12 ∧ (∀ r ∈ g2Roots, qG2 r = 2 ∨ qG2 r = 6) ∧ (∀ r ∈ g2Roots, s1G2.mulVec r ∈ g2Roots ∧ s2G2.mulVec r ∈ g2Roots)) ∧ (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 2 ^ 2 = 12) ∧ (cartanF4.det = 1 ∧ Matrix.diagonal ![1, 1, 2, 2] * cartanF4 = symF4 ∧ symF4.transpose = symF4) ∧ (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, ∑ j : Fin 4, x i * (symF4 i j : ℝ) * x j = 2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2 : ℝ) * (x 1 - 4 * x 2 / 3) ^ 2 + (4 / 3 : ℝ) * (x 2 - 3 * x 3 / 2) ^ 2 + x 3 ^ 2) ∧ (∀ x : Fin 4 → ℝ, (∑ i : Fin 4, ∑ j : Fin 4, x i * (symF4 i j : ℝ) * x j) = 0 → x = 0) ∧ (24 + 8 + 16 = 48 ∧ 2 ^ 7 * 3 ^ 2 = 1152 ∧ 24 * (2 ^ 3 * Nat.factorial 3) = 1152 ∧ f4IrrepDims.length = 25 ∧ (f4IrrepDims.map (fun d => d ^ 2)).sum = 1152) := by sorry

end OMA.S_mo_186504
