import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Defs

/-!
# MathOverflow 473774: The Discriminant of a Holomorphic Vector Bundle

We formalize from first principles the algebraic, characteristic-class, and Chern-Weil
properties that explain why the Bogomolov discriminant
`Δ(E) = c₂(End(E)) = 2 r c₂(E) - (r - 1) c₁(E)²`
is the canonical stability and projective-flatness invariant of a rank-`r` vector bundle:
1. Splitting-principle identities: `c₁(End(E)) = 0`, `c₂(End(E)) = Δ(E)`,
   `Δ(E) = -∑_{i < j} (x_i - x_j)²`, and `Δ(E) = c₁(E)² - r p₂(E)`.
2. Line-bundle twist invariance `Δ(E ⊗ L) = Δ(E)`, dual invariance `Δ(E*) = Δ(E)`,
   and uniqueness: for `r ≥ 2`, any twist-invariant quadratic Chern functional
   `A c₂ + B c₁²` satisfies `2 r B + (r - 1) A = 0` (uniquely proportional to `Δ`).
3. Direct-sum Bogomolov slope-defect formula and tensor-product additivity
   `Δ(E₁ ⊗ E₂) = r₂² Δ(E₁) + r₁² Δ(E₂)`.
4. Trace-free curvature / Bogomolov-Lübke identity: for the scaled trace-free part
   `B = r A - (tr A) I`, `tr(B) = 0`, `tr(B²) = r (r tr(A²) - (tr A)²) = -r Δ` on
   diagonal matrices, and for symmetric curvature matrices over a linearly ordered
   commutative ring, `tr(B²) ≥ 0` with equality iff `B = 0` (projectively flat curvature).
-/

namespace OMA.S_mo_473774

/-- First Chern class `c₁(E) = ∑ i, x i` in terms of Chern roots. -/
def chern1 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ i : Fin r, x i

/-- Second Chern class `c₂(E) = ∑_{i < j} x i * x j` in terms of Chern roots. -/
def chern2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j then x i * x j else 0

/-- Second power sum `p₂(E) = ∑ i, (x i)²` (equals `2 ch₂(E)`). -/
def powerSum2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ i : Fin r, x i ^ 2

/-- The Bogomolov discriminant `Δ(E) = 2 r c₂(E) - (r - 1) c₁(E)²`. -/
def bogomolovDisc {R : Type} [CommRing R] (r : ℕ) (c₁ c₂ : R) : R :=
  2 * (r : R) * c₂ - ((r : R) - 1) * c₁ ^ 2

/-- Chern roots `x_i - x_j` of the endomorphism bundle `End(E) = E* ⊗ E`. -/
def endRoots {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : Fin r × Fin r → R :=
  fun p => x p.1 - x p.2

/-- First Chern class `c₁(End(E)) = ∑_{i, j} (x_i - x_j)`. -/
def endChern1 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ p : Fin r × Fin r, endRoots x p

/-- Second Chern class `c₂(End(E))` over lexicographically ordered pairs `p <ₗ q`. -/
def endChern2 {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
    if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) then endRoots x p * endRoots x q else 0

/-- Chern roots `x_i + ℓ` of the twisted bundle `E ⊗ L`. -/
def twistRoots {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) : Fin r → R :=
  fun i => x i + ℓ

/-- Chern roots `-x_i` of the dual bundle `E*`. -/
def dualRoots {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) : Fin r → R :=
  fun i => -x i

/-- Chern roots of the direct sum `E₁ ⊕ E₂`. -/
def sumRoots {R : Type} [CommRing R] {r₁ r₂ : ℕ}
    (x : Fin r₁ → R) (y : Fin r₂ → R) : Fin (r₁ + r₂) → R :=
  Fin.append x y

/-- Chern roots `x_i + y_j` of the tensor product `E₁ ⊗ E₂`. -/
def tensorRoots {R : Type} [CommRing R] {r₁ r₂ : ℕ}
    (x : Fin r₁ → R) (y : Fin r₂ → R) : Fin (r₁ * r₂) → R :=
  match r₂ with
  | 0 => fun k => Fin.elim0 (by simpa using k)
  | m + 1 => fun k =>
    x ⟨k.val / (m + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ (m + 1)))⟩ +
    y ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Trace of an `r × r` matrix. -/
def matTrace {R : Type} [CommRing R] {r : ℕ} (A : Fin r → Fin r → R) : R :=
  ∑ i : Fin r, A i i

/-- Trace of `A²`: `∑_{i, j} A_{i j} A_{j i}`. -/
def matSqTrace {R : Type} [CommRing R] {r : ℕ} (A : Fin r → Fin r → R) : R :=
  ∑ i : Fin r, ∑ j : Fin r, A i j * A j i

/-- Scaled trace-free part `B = r A - (tr A) I` of an `r × r` curvature matrix `A`. -/
def traceFreeScaled {R : Type} [CommRing R] {r : ℕ} (A : Fin r → Fin r → R) :
    Fin r → Fin r → R :=
  fun i j => (r : R) * A i j - if i = j then matTrace A else 0

theorem main :
    -- Part 1: Endomorphism Chern classes and splitting-principle identities for Δ(E)
    (∀ (R : Type) [CommRing R] (r : ℕ) (x : Fin r → R),
      endChern1 x = 0 ∧
      endChern2 x = bogomolovDisc r (chern1 x) (chern2 x) ∧
      bogomolovDisc r (chern1 x) (chern2 x) =
        -(∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) ∧
      bogomolovDisc r (chern1 x) (chern2 x) = (chern1 x) ^ 2 - (r : R) * powerSum2 x) ∧
    -- Part 2: Twist invariance, dual invariance, and uniqueness of Δ
    (∀ (R : Type) [CommRing R] (r : ℕ),
      (∀ (x : Fin r → R) (ℓ : R),
        chern1 (twistRoots x ℓ) = chern1 x + (r : R) * ℓ ∧
        2 * chern2 (twistRoots x ℓ) =
          2 * chern2 x + 2 * ((r : R) - 1) * chern1 x * ℓ + (r : R) * ((r : R) - 1) * ℓ ^ 2 ∧
        bogomolovDisc r (chern1 (twistRoots x ℓ)) (chern2 (twistRoots x ℓ)) =
          bogomolovDisc r (chern1 x) (chern2 x) ∧
        bogomolovDisc r (chern1 (dualRoots x)) (chern2 (dualRoots x)) =
          bogomolovDisc r (chern1 x) (chern2 x)) ∧
      (2 ≤ r → ∀ (A B : R),
        (∀ (x : Fin r → R) (ℓ : R),
          A * chern2 (twistRoots x ℓ) + B * (chern1 (twistRoots x ℓ)) ^ 2 =
            A * chern2 x + B * (chern1 x) ^ 2) →
        2 * (r : R) * B + ((r : R) - 1) * A = 0 ∧
        ∀ x : Fin r → R,
          2 * (r : R) * (A * chern2 x + B * (chern1 x) ^ 2) =
            A * bogomolovDisc r (chern1 x) (chern2 x))) ∧
    -- Part 3: Direct-sum Bogomolov slope-defect formula and tensor-product additivity
    (∀ (R : Type) [CommRing R] (r₁ r₂ : ℕ) (x : Fin r₁ → R) (y : Fin r₂ → R),
      (r₁ : R) * (r₂ : R) *
          bogomolovDisc (r₁ + r₂) (chern1 (sumRoots x y)) (chern2 (sumRoots x y)) =
        (r₂ : R) * ((r₁ : R) + (r₂ : R)) * bogomolovDisc r₁ (chern1 x) (chern2 x) +
        (r₁ : R) * ((r₁ : R) + (r₂ : R)) * bogomolovDisc r₂ (chern1 y) (chern2 y) -
        ((r₂ : R) * chern1 x - (r₁ : R) * chern1 y) ^ 2 ∧
      bogomolovDisc (r₁ * r₂) (chern1 (tensorRoots x y)) (chern2 (tensorRoots x y)) =
        (r₂ : R) ^ 2 * bogomolovDisc r₁ (chern1 x) (chern2 x) +
        (r₁ : R) ^ 2 * bogomolovDisc r₂ (chern1 y) (chern2 y)) ∧
    -- Part 4: Chern-Weil trace-free curvature identity and Bogomolov-Lübke positivity
    ((∀ (R : Type) [CommRing R] (r : ℕ) (A : Fin r → Fin r → R),
        matTrace (traceFreeScaled A) = 0 ∧
        matSqTrace (traceFreeScaled A) =
          (r : R) * ((r : R) * matSqTrace A - (matTrace A) ^ 2)) ∧
      (∀ (R : Type) [CommRing R] (r : ℕ) (x : Fin r → R),
        matSqTrace (traceFreeScaled (fun i j => if i = j then x i else 0)) =
          -(r : R) * bogomolovDisc r (chern1 x) (chern2 x)) ∧
      (∀ (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
        (r : ℕ) (A : Fin r → Fin r → R),
        (∀ i j, A i j = A j i) →
        0 ≤ matSqTrace (traceFreeScaled A) ∧
        (matSqTrace (traceFreeScaled A) = 0 ↔
          ∀ i j, (r : R) * A i j = if i = j then matTrace A else 0))) := by
  sorry

end OMA.S_mo_473774
