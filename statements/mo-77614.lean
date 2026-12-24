import Mathlib.Algebra.Ring.Int.Defs

/-!
# Cohomological Interpretations of Quadratic Form Invariants Over Rings (MathOverflow 77614)

Formalization of four core theorems on quadratic form invariants over rings (`ℤ` vs `ℚ`):
1. **Discriminant Invariance & Parity**: For any binary quadratic form `Q(x, y) = a x² + b x y + c y²`
   over a commutative ring `R`, substitution by `M ∈ M₂(R)` scales the discriminant by `(det M)²`,
   so `GL₂(R)`-equivalence preserves the discriminant; over `ℤ`, `disc Q` is `0` or `1` mod `4`.
2. **Cohomological Invariants (`H¹` & `H²`)**: Given an abstract Hilbert/quaternion symbol
   `(·, ·) : R → R → Bool` on units (modeling `H²(F, ℤ/2ℤ)`), the Hasse–Witt invariant
   is invariant under scaling entries by squares `u²` and satisfies the hyperbolic-plane
   shift formula under `⊕ ⟨1, -1⟩`.
3. **Failure of `ℚ`-Invariants Over `ℤ` (Strict Separation Witness)**: The primitive binary
   forms `Q₁(x, y) = x² + 11 y²` and `Q₂(x, y) = 3 x² + 2 x y + 4 y²` have the same
   discriminant `-44` and are rationally isometric (`Q₁(3u - 10v, 3u + 2v) = 6² Q₂(u, v)`),
   yet `Q₁` represents `1` over `ℤ` while `Q₂` does not, so they are not `GL₂(ℤ)`-equivalent.
4. **`p`-Power Scaling Decomposition (Jordan Normal Form)**: For any `p > 1` and non-zero
   `n : ℤ`, `n` factors uniquely as `p^k * u` with `¬ (p ∣ u)`, giving the `p`-adic scaling
   levels of diagonal forms over `ℤ` (and for odd `p`, `p`-unimodular binary forms have
   discriminant coprime to `p`).
-/

namespace OMA.S_mo_77614

/-- A binary quadratic form `a x² + b x y + c y²` over a commutative ring `R`. -/
structure BinQuad (R : Type) [CommRing R] where
  a : R
  b : R
  c : R

/-- Evaluation of a binary quadratic form at `(x, y)`. -/
def BinQuad.eval {R : Type} [CommRing R] (Q : BinQuad R) (x y : R) : R :=
  Q.a * (x * x) + Q.b * (x * y) + Q.c * (y * y)

/-- Discriminant `b² - 4 a c` of a binary quadratic form. -/
def BinQuad.disc {R : Type} [CommRing R] (Q : BinQuad R) : R :=
  Q.b * Q.b - 4 * Q.a * Q.c

/-- A `2 × 2` matrix over `R`. -/
structure Mat2 (R : Type) [CommRing R] where
  m11 : R
  m12 : R
  m21 : R
  m22 : R

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det {R : Type} [CommRing R] (M : Mat2 R) : R :=
  M.m11 * M.m22 - M.m12 * M.m21

/-- Action of `M ∈ M₂(R)` on `Q` by linear substitution `(x, y) ↦ M (x, y)`. -/
def BinQuad.act {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) : BinQuad R where
  a := Q.a * (M.m11 * M.m11) + Q.b * (M.m11 * M.m21) + Q.c * (M.m21 * M.m21)
  b := 2 * Q.a * (M.m11 * M.m12) + Q.b * (M.m11 * M.m22 + M.m12 * M.m21) + 2 * Q.c * (M.m21 * M.m22)
  c := Q.a * (M.m12 * M.m12) + Q.b * (M.m12 * M.m22) + Q.c * (M.m22 * M.m22)

/-- `GL₂(R)`-equivalence of binary quadratic forms (`(det M)² = 1` covers `det M = ±1`). -/
def BinQuad.Equiv {R : Type} [CommRing R] (Q1 Q2 : BinQuad R) : Prop :=
  ∃ M : Mat2 R, M.det * M.det = 1 ∧ BinQuad.act M Q1 = Q2

/-- Abstract `ℤ/2ℤ`-valued Hilbert / quaternion symbol on units of `R` (modeling `H²(-, ℤ/2ℤ)`). -/
structure HilbertSymbol (R : Type) [CommRing R] where
  sym : R → R → Bool
  sym_comm : ∀ a b, sym a b = sym b a
  sym_mul_L : ∀ a1 a2 b, sym (a1 * a2) b = xor (sym a1 b) (sym a2 b)
  sym_one_L : ∀ b, sym 1 b = false

/-- Hasse–Witt invariant of a list of diagonal coefficients in `ℤ/2ℤ` (`Bool`). -/
def hasseWitt {R : Type} [CommRing R] (H : HilbertSymbol R) : List R → Bool
  | [] => false
  | a :: rest =>
      xor (rest.foldr (fun b acc => xor (H.sym a b) acc) false) (hasseWitt H rest)

/-- Main theorem for MathOverflow 77614:
    1. Discriminant scales by `(det M)²` under `Mat2` action, is `GL₂(R)`-invariant, and
       satisfies `disc Q % 4 = 0 ∨ disc Q % 4 = 1` over `ℤ`;
    2. Hasse–Witt invariant `hasseWitt H` is invariant under scaling an entry by `u * u`
       and satisfies the hyperbolic-plane (`[1, -1]`) shift identity;
    3. `Q₁ = x² + 11 y²` and `Q₂ = 3 x² + 2 x y + 4 y²` have the same discriminant `-44`
       and are rationally isometric (`Q₁(3u - 10v, 3u + 2v) = 36 * Q₂(u, v)`), yet
       `Q₁` represents `1` over `ℤ` while `Q₂` does not, so `¬ BinQuad.Equiv Q₁ Q₂`;
    4. Unique `p`-power scaling factorization `n = p^k * u` (`¬ (p ∣ u)`) for `p > 1` and
       `n ≠ 0` over `ℤ`. -/
theorem main :
    (∀ {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R),
      (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc) ∧
    (∀ {R : Type} [CommRing R] (Q1 Q2 : BinQuad R),
      BinQuad.Equiv Q1 Q2 → Q1.disc = Q2.disc) ∧
    (∀ Q : BinQuad Int, Q.disc % 4 = 0 ∨ Q.disc % 4 = 1) ∧
    (∀ {R : Type} [CommRing R] (H : HilbertSymbol R) (u a b : R),
      H.sym (u * u * a) b = H.sym a b ∧
      hasseWitt H [u * u * a, b] = hasseWitt H [a, b] ∧
      hasseWitt H [1, -1, a] = xor (H.sym (-1) a) (H.sym 1 (-1))) ∧
    (∃ (Q1 Q2 : BinQuad Int) (M : Mat2 Int) (c : Int),
      Q1.disc = Q2.disc ∧
      M.det ≠ 0 ∧
      c ≠ 0 ∧
      (∀ u v : Int, Q1.eval (M.m11 * u + M.m12 * v) (M.m21 * u + M.m22 * v) =
        (c * c) * Q2.eval u v) ∧
      (∃ x y : Int, Q1.eval x y = 1) ∧
      (¬ ∃ u v : Int, Q2.eval u v = 1) ∧
      ¬ BinQuad.Equiv Q1 Q2) ∧
    (∀ (p : Nat), 1 < p → ∀ n : Int, n ≠ 0 →
      ∃ (k : Nat) (u : Int), n = (Int.ofNat (p ^ k)) * u ∧ ¬ ((Int.ofNat p) ∣ u) ∧
        ∀ (k' : Nat) (u' : Int),
          n = (Int.ofNat (p ^ k')) * u' → ¬ ((Int.ofNat p) ∣ u') → k' = k ∧ u' = u) := by
  sorry

end OMA.S_mo_77614
