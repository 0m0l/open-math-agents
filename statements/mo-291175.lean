import Mathlib.Logic.Basic

/-!
# Problem mo-291175: Néron-Ogg-Shafarevich when `char(k) = ℓ`

When an elliptic curve `E` over `ℚ_p` has good reduction at `p`, the classical
Néron-Ogg-Shafarevich criterion holds for `T_ℓ(E)` with `ℓ ≠ p`, but **fails**
literally at `ℓ = p` because `T_p(E)` is never unramified (the right condition
at `ℓ = p` is Fontaine's **crystalline** condition, with ordinary vs.
supersingular inertia determined by the Frobenius polynomial modulo `p`).

We formalize this dichotomy from first principles:
1. **Cyclotomic Eisenstein ramification at `ℓ = p` vs. separability at `ℓ ≠ p`**:
   For every prime `p`, the shifted cyclotomic polynomial
   `Φ_p(X + 1) = ∑_{j=0}^{p-1} C(p, j + 1) X^j` is `p`-Eisenstein (leading
   coefficient `1`, all lower coefficients divisible by `p`, constant term `p`
   not divisible by `p²`), whereas for distinct primes `p ≠ ℓ`, `ℓ` is a unit
   modulo `p` so `X^ℓ - 1` is separable over `𝔽_p`.
2. **Weil-pairing determinant obstruction**: For every prime `p` and `n ≥ 1`
   with `p^n ≥ 3` (all `n ≥ 1` for odd `p`, all `n ≥ 2` for `p = 2`), the unit
   `-1 ∈ (ℤ/p^nℤ)ˣ` is nontrivial, and no `2×2` matrix with determinant
   `≡ -1 (mod p^n)` can be congruent to `I₂ (mod p^n)`. Thus `T_p(E)` (already
   at level `E[p]` for `p ≥ 3` and `E[4]` for `p = 2`) is never unramified.
3. **Good ordinary vs. good supersingular inertia actions on `E[p]`**:
   - Split ordinary inertia `diag(u, 1)` (`u ≢ 1 (mod p)`) has an exact
     1-dimensional fixed subspace `{(0, y)}` in `(ℤ/pℤ)²`.
   - Supersingular companion inertia `[[0, -b], [1, a]]` with `X² - aX + b`
     irreducible modulo `p` has **no** nonzero fixed vector in `(ℤ/pℤ)²`
     (with explicit realizations at `p = 3, 5, 7`).
4. **Frobenius polynomial slope dichotomy**: For every prime `p` and trace
   `a ∈ ℤ`, `P_p(X) = X² - aX + p ≡ X(X - a) (mod p)` has a unique nonzero unit
   root iff `p ∤ a` (ordinary), and only the root `0` iff `p ∣ a`
   (supersingular).
5. **Concrete good-reduction elliptic curve witnesses**: Direct affine point
   counting over `𝔽_p` for `y² = x³ - x` at `p = 3, 5, 7` (good supersingular
   at `3, 7`, good ordinary at `5`) and `y² = x³ + 1` at `p = 5, 7` (good
   supersingular at `5`, good ordinary at `7`).
-/

namespace OMA.S_mo_291175

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Coefficient of `X^j` in the shifted `p`-th cyclotomic polynomial
`Φ_p(X + 1) = ((X + 1)^p - 1) / X = ∑_{j=0}^{p-1} C(p, j + 1) X^j`. -/
def cyclotomicShiftCoeff (p j : Nat) : Nat := natChoose p (j + 1)

/-- Concrete `2×2` integer matrix `(a, b, c, d)` representing `[[a, b], [c, d]]`. -/
abbrev Mat2 := Int × Int × Int × Int

/-- Entrywise reduction of a `2×2` matrix modulo `m`. -/
def mat2Mod (m : Nat) (M : Mat2) : Mat2 :=
  (M.1 % (m : Int), M.2.1 % (m : Int), M.2.2.1 % (m : Int), M.2.2.2 % (m : Int))

/-- Identity matrix modulo `m`. -/
def mat2Id (m : Nat) : Mat2 := mat2Mod m (1, 0, 0, 1)

/-- Determinant modulo `m`. -/
def mat2Det (m : Nat) (M : Mat2) : Int :=
  (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) % (m : Int)

/-- Action of a `2×2` matrix on a column vector `(x, y) ∈ (ℤ/mℤ)²`. -/
def mat2Act (m : Nat) (M : Mat2) (v : Int × Int) : Int × Int :=
  ((M.1 * v.1 + M.2.1 * v.2) % (m : Int), (M.2.2.1 * v.1 + M.2.2.2 * v.2) % (m : Int))

/-- Good ordinary diagonal inertia matrix `[[u, 0], [0, 1]] (mod p)`. -/
def ordInertiaMat (p : Nat) (u : Int) : Mat2 := mat2Mod p (u, 0, 0, 1)

/-- Good supersingular companion inertia matrix `[[0, -b], [1, a]] (mod p)`. -/
def ssInertiaMat (p : Nat) (a b : Int) : Mat2 := mat2Mod p (0, -b, 1, a)

/-- Frobenius characteristic polynomial `P_p(x) = x² - a*x + p`. -/
def frobPoly (p : Nat) (a x : Int) : Int := x * x - a * x + (p : Int)

/-- Short Weierstrass discriminant core `4A³ + 27B²` of `y² = x³ + Ax + B`. -/
def weierstrassD (A B : Int) : Int := 4 * A * A * A + 27 * B * B

/-- Exact count of affine `𝔽_p`-points `(x, y) ∈ {0, ..., p - 1}²` satisfying
`y² ≡ x³ + Ax + B (mod p)`. -/
def ecAffPointCount (p : Nat) (A B : Int) : Nat :=
  (List.range p).foldl
    (fun acc (x : Nat) =>
      acc +
        (List.range p).foldl
          (fun acc2 (y : Nat) =>
            let xi : Int := Int.ofNat x
            let yi : Int := Int.ofNat y
            if (yi * yi - (xi * xi * xi + A * xi + B)) % (p : Int) = 0 then acc2 + 1 else acc2)
          0)
    0

/-- Frobenius trace `a_p = p + 1 - #E(𝔽_p)` of `y² = x³ + Ax + B` over `𝔽_p`. -/
def ecFrobTrace (p : Nat) (A B : Int) : Int :=
  (p : Int) + 1 - ((ecAffPointCount p A B + 1 : Nat) : Int)

theorem main :
    -- (1a) `Φ_p(X + 1)` is `p`-Eisenstein for every prime `p`.
    (∀ p : Nat, IsPrimeNat p →
      cyclotomicShiftCoeff p (p - 1) = 1 ∧
      (∀ j : Nat, j + 1 < p → p ∣ cyclotomicShiftCoeff p j) ∧
      cyclotomicShiftCoeff p 0 = p ∧
      ¬ (p * p ∣ cyclotomicShiftCoeff p 0)) ∧
    -- (1b) For distinct primes `p ≠ ℓ`, `ℓ` is invertible modulo `p` (`X^ℓ - 1` separable).
    (∀ p l : Nat, IsPrimeNat p → IsPrimeNat l → p ≠ l →
      ¬ (p ∣ l) ∧ ∃ u : Int, ((l : Int) * u) % (p : Int) = (1 : Int) % (p : Int)) ∧
    -- (2) Weil-pairing determinant obstruction: whenever `p^n ≥ 3`, `-1` is a
    -- nontrivial unit in `(ℤ/p^nℤ)ˣ` and no matrix of det `≡ -1 (mod p^n)` is `I₂`.
    (∀ p n : Nat, IsPrimeNat p → 1 ≤ n → 3 ≤ p ^ n →
      ((-1 : Int) * (-1 : Int)) % ((p ^ n : Nat) : Int) = (1 : Int) % ((p ^ n : Nat) : Int) ∧
      (-1 : Int) % ((p ^ n : Nat) : Int) ≠ (1 : Int) % ((p ^ n : Nat) : Int) ∧
      ∀ M : Mat2,
        mat2Det (p ^ n) M = (-1 : Int) % ((p ^ n : Nat) : Int) →
        mat2Mod (p ^ n) M ≠ mat2Id (p ^ n)) ∧
    -- (3a) Good ordinary inertia: 1-dimensional fixed subspace `p ∣ x`.
    (∀ p : Nat, IsPrimeNat p → 3 ≤ p → ∀ u : Int,
      u % (p : Int) ≠ (1 : Int) % (p : Int) →
      mat2Det p (ordInertiaMat p u) = u % (p : Int) ∧
      (∀ x y : Int,
        mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        (p : Int) ∣ x) ∧
      mat2Act p (ordInertiaMat p u) (0, 1) = ((0 : Int) % (p : Int), (1 : Int) % (p : Int)) ∧
      mat2Act p (ordInertiaMat p u) (1, 0) ≠ ((1 : Int) % (p : Int), (0 : Int) % (p : Int))) ∧
    -- (3b) Good supersingular inertia: irreducible companion matrix has zero
    -- nonzero fixed vectors in `(ℤ/pℤ)²`, realized at `p = 3, 5, 7`.
    (∀ p : Nat, IsPrimeNat p → ∀ a b : Int,
      (∀ t : Int, ¬ ((p : Int) ∣ t * t - a * t + b)) →
      mat2Det p (ssInertiaMat p a b) = b % (p : Int) ∧
      ∀ x y : Int,
        mat2Act p (ssInertiaMat p a b) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        ((p : Int) ∣ x ∧ (p : Int) ∣ y)) ∧
    ((∀ t : Int, ¬ ((3 : Int) ∣ t * t - 0 * t + 1)) ∧
     (∀ t : Int, ¬ ((5 : Int) ∣ t * t - 0 * t + 2)) ∧
     (∀ t : Int, ¬ ((7 : Int) ∣ t * t - 0 * t + 1))) ∧
    -- (4) Frobenius characteristic polynomial `X² - aX + p (mod p)` slope dichotomy.
    (∀ p : Nat, IsPrimeNat p → ∀ a : Int,
      (∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int)) ∧
      (¬ ((p : Int) ∣ a) →
        (p : Int) ∣ frobPoly p a 0 ∧ (p : Int) ∣ frobPoly p a a ∧
        a % (p : Int) ≠ (0 : Int) % (p : Int) ∧
        ∀ x : Int, (p : Int) ∣ frobPoly p a x →
          (p : Int) ∣ x ∨ (p : Int) ∣ (x - a)) ∧
      ((p : Int) ∣ a →
        ∀ x : Int, (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x)) ∧
    -- (5) Concrete good-reduction elliptic curve witnesses over `𝔽_3, 𝔽_5, 𝔽_7`.
    ((¬ ((3 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 3 (-1) 0 = 0) ∧
     (¬ ((5 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 5 (-1) 0 = -2) ∧
     (¬ ((7 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 7 (-1) 0 = 0) ∧
     (¬ ((5 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 5 0 1 = 0) ∧
     (¬ ((7 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 7 0 1 = -4)) := by
  sorry

end OMA.S_mo_291175
