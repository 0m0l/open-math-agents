import Mathlib.Logic.Basic

/-!
# Exact ramification index of the mod-p Galois representation of an elliptic curve (mo-268591)

First-principles formalization of Serre's and Tate's explicit ramification index formulas
for the mod-`p` Galois representation `ρ̄ : Gal(F̄/F) → GL₂(𝔽_p)` attached to a short
Weierstrass elliptic curve `E : y² = x³ + A x + B` at a prime `ℓ ∤ p`:

1. **Multiplicative reduction (`v_ℓ(j(E)) = -n < 0`, Tate curve `E_q`)**:
   On `SL₂(ℤ/pℤ)`, the unipotent inertia generator `U(n) = [[1, n], [0, 1]] mod p`
   satisfies `det(U(n)) = 1`, `U(n)^k = U(k n)`, and has exact order `1` (unramified)
   when `p ∣ n` and exact order `p` when `p ∤ n`.
2. **Minimal good-reduction extension index**:
   Under Weierstrass scaling `Δ' = u⁻¹² Δ`, `12 ∣ e · v ↔ (12 / gcd(12, v)) ∣ e` for all
   `v` and `e ≥ 1`, identifying `12 / gcd(12, v_ℓ(Δ))` as the exact minimal ramification
   index achieving good reduction.
3. **Potentially good reduction at `ℓ ≥ 5` (`v_ℓ(j(E)) ≥ 0`)**:
   For every prime `ℓ ≥ 5` and every short Weierstrass curve with `v_ℓ(4 A³ + 27 B²) = v`
   and `ℓ^v ∣ A³`, necessarily `2 ∣ v ∨ 3 ∣ v`, forcing `12 / gcd(12, v) ∈ {1, 2, 3, 4, 6}`
   (ruling out `e = 12`).
4. **Explicit `SL₂(ℤ/pℤ)` realization of all tame inertia orders `e ∈ {2, 3, 4, 6}`**:
   For every odd prime `p ≥ 3`, the companion matrices `M₂, M₃, M₄, M₆ ∈ SL₂(ℤ/pℤ)`
   each have determinant `1 mod p` and exact multiplicative orders `2, 3, 4, 6`.
5. **Concrete rational elliptic curve witnesses at `ℓ = 5`**:
   Multiplicative reduction `y² = x³ - 3 x + 127` (`v₅(j) = -3`: unramified mod `3`,
   ramification index `7` mod `7`), plus explicit potentially good additive curves realizing
   all four nontrivial tame ramification indices `e = 2, 3, 4, 6` (Kodaira types `I₀*, IV, III, II`).
-/

namespace OMA.S_mo_268591

/-- A `2 × 2` integer matrix `((a, b), (c, d))` represented as `(a, b, c, d)`. -/
abbrev Mat2 := Int × Int × Int × Int

/-- Entrywise reduction modulo `p`. -/
def mat2Mod (p : Nat) (M : Mat2) : Mat2 :=
  (M.1 % (p : Int), M.2.1 % (p : Int), M.2.2.1 % (p : Int), M.2.2.2 % (p : Int))

/-- Identity matrix in `GL₂(ℤ/pℤ)`. -/
def mat2Id (p : Nat) : Mat2 :=
  mat2Mod p (1, 0, 0, 1)

/-- Matrix multiplication in `GL₂(ℤ/pℤ)`. -/
def mat2Mul (p : Nat) (M N : Mat2) : Mat2 :=
  mat2Mod p
    (M.1 * N.1 + M.2.1 * N.2.2.1,
     M.1 * N.2.1 + M.2.1 * N.2.2.2,
     M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1,
     M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

/-- Non-negative matrix power `M^k` in `GL₂(ℤ/pℤ)`. -/
def mat2Pow (p : Nat) (M : Mat2) : Nat → Mat2
  | 0 => mat2Id p
  | k + 1 => mat2Mul p M (mat2Pow p M k)

/-- Determinant modulo `p`. -/
def mat2Det (p : Nat) (M : Mat2) : Int :=
  (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) % (p : Int)

/-- Exact multiplicative order `e` of a matrix `M` in `GL₂(ℤ/pℤ)`. -/
def HasExactOrder (p : Nat) (M : Mat2) (e : Nat) : Prop :=
  0 < e ∧ mat2Pow p M e = mat2Id p ∧
    ∀ k : Nat, 0 < k → k < e → mat2Pow p M k ≠ mat2Id p

/-- Unipotent Tate-curve inertia generator `U(n) = [[1, n], [0, 1]] mod p`. -/
def unipMat (p : Nat) (n : Int) : Mat2 :=
  mat2Mod p (1, n, 0, 1)

/-- Tame inertia generator `-I₂` of order `2` (Kodaira type `I₀*`). -/
def tameMat2 (p : Nat) : Mat2 :=
  mat2Mod p (-1, 0, 0, -1)

/-- Tame inertia generator `[[0, -1], [1, -1]]` of order `3` (Kodaira types `IV, IV*`). -/
def tameMat3 (p : Nat) : Mat2 :=
  mat2Mod p (0, -1, 1, -1)

/-- Tame inertia generator `[[0, -1], [1, 0]]` of order `4` (Kodaira types `III, III*`). -/
def tameMat4 (p : Nat) : Mat2 :=
  mat2Mod p (0, -1, 1, 0)

/-- Tame inertia generator `[[0, -1], [1, 1]]` of order `6` (Kodaira types `II, II*`). -/
def tameMat6 (p : Nat) : Mat2 :=
  mat2Mod p (0, -1, 1, 1)

/-- Primality of a natural number `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Core discriminant invariant `D(A, B) = 4 A³ + 27 B²` of `y² = x³ + A x + B` (`Δ = -16 D`). -/
def weierstrassD (A B : Int) : Int :=
  4 * A * A * A + 27 * B * B

/-- Exact `ℓ`-adic valuation `v_ℓ(x) = v` for a nonzero integer `x`. -/
def IsValAt (l v : Nat) (x : Int) : Prop :=
  x ≠ 0 ∧ ((l : Int) ^ v ∣ x) ∧ ¬ ((l : Int) ^ (v + 1) ∣ x)

/-- Minimal ramification index `e = 12 / gcd(12, v)` for good reduction under `Δ' = u⁻¹² Δ`. -/
def minGoodRedIndex (v : Nat) : Nat :=
  12 / Nat.gcd 12 v

/-- Main theorem for `mo-268591`: exact multiplicative-reduction inertia order dichotomy
on `SL₂(ℤ/pℤ)`, minimal good-reduction extension index formula, potentially good reduction
index restriction `{1, 2, 3, 4, 6}` at primes `ℓ ≥ 5`, explicit `SL₂(ℤ/pℤ)` realizations
of all tame inertia orders `2, 3, 4, 6`, and concrete elliptic curve witnesses at `ℓ = 5`. -/
theorem main :
    -- 1. Multiplicative reduction: unipotent inertia order is `1` iff `p ∣ n` and `p` iff `p ∤ n`
    (∀ (p : Nat) (n : Int), IsPrimeNat p →
      mat2Det p (unipMat p n) = 1 ∧
      (∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n)) ∧
      ((p : Int) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
      (¬ ((p : Int) ∣ n) → HasExactOrder p (unipMat p n) p)) ∧
    -- 2. Minimal ramification index achieving `12 ∣ e · v` is `12 / gcd(12, v)`
    (∀ (v e : Nat), 12 ∣ e * v ↔ minGoodRedIndex v ∣ e) ∧
    -- 3. Potentially good reduction at `ℓ ≥ 5`: `2 ∣ v ∨ 3 ∣ v`, so `e ∈ {1, 2, 3, 4, 6}`
    (∀ (l v : Nat) (A B : Int),
      IsPrimeNat l → 5 ≤ l →
      IsValAt l v (weierstrassD A B) →
      ((l : Int) ^ v ∣ A * A * A) →
      (2 ∣ v ∨ 3 ∣ v) ∧
      (minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨
       minGoodRedIndex v = 3 ∨ minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6)) ∧
    -- 4. Explicit `SL₂(ℤ/pℤ)` realizations of tame inertia orders `2, 3, 4, 6` for every odd prime `p`
    (∀ p : Nat, IsPrimeNat p → 3 ≤ p →
      (mat2Det p (tameMat2 p) = 1 ∧ HasExactOrder p (tameMat2 p) 2) ∧
      (mat2Det p (tameMat3 p) = 1 ∧ HasExactOrder p (tameMat3 p) 3) ∧
      (mat2Det p (tameMat4 p) = 1 ∧ HasExactOrder p (tameMat4 p) 4) ∧
      (mat2Det p (tameMat6 p) = 1 ∧ HasExactOrder p (tameMat6 p) 6)) ∧
    -- 5. Concrete elliptic curve witnesses at `ℓ = 5`
    (IsValAt 5 3 (weierstrassD (-3) 127) ∧ ¬ ((5 : Int) ∣ (-3 : Int)) ∧
     HasExactOrder 3 (unipMat 3 3) 1 ∧ HasExactOrder 7 (unipMat 7 3) 7 ∧
     IsValAt 5 6 (weierstrassD (-25) 0) ∧ minGoodRedIndex 6 = 2 ∧
     IsValAt 5 4 (weierstrassD 0 25) ∧ minGoodRedIndex 4 = 3 ∧
     IsValAt 5 3 (weierstrassD 5 0) ∧ minGoodRedIndex 3 = 4 ∧
     IsValAt 5 2 (weierstrassD 0 5) ∧ minGoodRedIndex 2 = 6) := by
  sorry

end OMA.S_mo_268591
