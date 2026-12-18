import Mathlib.Init

namespace OMA.S_mo_162183

/-- An abstract incidence plane with points, lines, incidence, and parallelism. -/
structure IncPlane : Type 1 where
  Point : Type
  Line : Type
  onLine : Point → Line → Prop
  parallel : Line → Line → Prop

/-- An injective incidence-preserving embedding of affine planes preserving and reflecting parallelism. -/
structure PlaneEmbed (P₁ P₂ : IncPlane) : Type where
  mapPt : P₁.Point → P₂.Point
  mapLine : P₁.Line → P₂.Line
  injPt : ∀ p q : P₁.Point, mapPt p = mapPt q → p = q
  injLine : ∀ l₁ l₂ : P₁.Line, mapLine l₁ = mapLine l₂ → l₁ = l₂
  presOn : ∀ (p : P₁.Point) (l : P₁.Line), P₁.onLine p l → P₂.onLine (mapPt p) (mapLine l)
  presPar : ∀ l₁ l₂ : P₁.Line, P₁.parallel l₁ l₂ → P₂.parallel (mapLine l₁) (mapLine l₂)
  reflPar : ∀ l₁ l₂ : P₁.Line, P₂.parallel (mapLine l₁) (mapLine l₂) → P₁.parallel l₁ l₂

/--
The affine Desargues property (central perspectivity from a center `O` with parallel corresponding sides):
if two triangles `(A₁, B₁, C₁)` and `(A₂, B₂, C₂)` lie on three pairwise distinct rays `R₁, R₂, R₃`
through `O` (none at `O`), and the side-lines satisfy `A₁B₁ ∥ A₂B₂` and `B₁C₁ ∥ B₂C₂`,
then `A₁C₁ ∥ A₂C₂`.
-/
def SatisfiesAffineDesargues (P : IncPlane) : Prop :=
  ∀ (O A₁ B₁ C₁ A₂ B₂ C₂ : P.Point)
    (R₁ R₂ R₃ L_AB1 L_AB2 L_BC1 L_BC2 L_AC1 L_AC2 : P.Line),
    P.onLine O R₁ → P.onLine O R₂ → P.onLine O R₃ →
    R₁ ≠ R₂ → R₂ ≠ R₃ → R₁ ≠ R₃ →
    P.onLine A₁ R₁ → P.onLine A₂ R₁ →
    P.onLine B₁ R₂ → P.onLine B₂ R₂ →
    P.onLine C₁ R₃ → P.onLine C₂ R₃ →
    A₁ ≠ O → A₂ ≠ O → B₁ ≠ O → B₂ ≠ O → C₁ ≠ O → C₂ ≠ O →
    P.onLine A₁ L_AB1 → P.onLine B₁ L_AB1 →
    P.onLine A₂ L_AB2 → P.onLine B₂ L_AB2 →
    P.onLine B₁ L_BC1 → P.onLine C₁ L_BC1 →
    P.onLine B₂ L_BC2 → P.onLine C₂ L_BC2 →
    P.onLine A₁ L_AC1 → P.onLine C₁ L_AC1 →
    P.onLine A₂ L_AC2 → P.onLine C₂ L_AC2 →
    P.parallel L_AB1 L_AB2 → P.parallel L_BC1 L_BC2 →
    P.parallel L_AC1 L_AC2

/-- Operations of an algebra with zero, one, addition, negation, multiplication, and inversion. -/
structure AlgOps : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier

/-- Axioms of an alternative division algebra (coordinatizing Moufang projective planes). -/
def IsAltDivAlg (A : AlgOps) : Prop :=
  A.one ≠ A.zero ∧
  (∀ x y z : A.Carrier, A.add (A.add x y) z = A.add x (A.add y z)) ∧
  (∀ x y : A.Carrier, A.add x y = A.add y x) ∧
  (∀ x : A.Carrier, A.add x A.zero = x) ∧
  (∀ x : A.Carrier, A.add x (A.neg x) = A.zero) ∧
  (∀ x : A.Carrier, A.mul x A.one = x) ∧
  (∀ x : A.Carrier, A.mul A.one x = x) ∧
  (∀ x y z : A.Carrier, A.mul x (A.add y z) = A.add (A.mul x y) (A.mul x z)) ∧
  (∀ x y z : A.Carrier, A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z)) ∧
  (∀ x y : A.Carrier, A.mul x (A.mul x y) = A.mul (A.mul x x) y) ∧
  (∀ x y : A.Carrier, A.mul (A.mul x y) y = A.mul x (A.mul y y)) ∧
  (∀ x : A.Carrier, x ≠ A.zero → A.mul x (A.inv x) = A.one) ∧
  (∀ x : A.Carrier, x ≠ A.zero → A.mul (A.inv x) x = A.one) ∧
  (∀ x y : A.Carrier, x ≠ A.zero → A.mul x (A.mul (A.inv x) y) = y) ∧
  (∀ x y : A.Carrier, x ≠ A.zero → A.mul (A.mul y x) (A.inv x) = y)

/-- Associativity of multiplication in `AlgOps`. -/
def IsAssoc (A : AlgOps) : Prop :=
  ∀ x y z : A.Carrier, A.mul (A.mul x y) z = A.mul x (A.mul y z)

/-- Lines of the coordinate affine plane over `α`: vertical `x = c` or non-vertical `y = m·x + b`. -/
inductive AffLine (α : Type) : Type
  | vert : α → AffLine α
  | nonvert : α → α → AffLine α

/-- The coordinate affine plane over an algebra `A` (the affine chart of the Moufang plane `Aℙ²`). -/
def affPlane (A : AlgOps) : IncPlane where
  Point := A.Carrier × A.Carrier
  Line := AffLine A.Carrier
  onLine p l :=
    match l with
    | .vert c => p.1 = c
    | .nonvert m b => p.2 = A.add (A.mul m p.1) b
  parallel l₁ l₂ :=
    match l₁, l₂ with
    | .vert _, .vert _ => True
    | .nonvert m₁ _, .nonvert m₂ _ => m₁ = m₂
    | _, _ => False

/-- Rational octonions `𝕆_ℚ` represented by 8 rational coordinates `(c0, ..., c7)`. -/
structure OctQ : Type where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat
  c4 : Rat
  c5 : Rat
  c6 : Rat
  c7 : Rat

/-- Octonion zero. -/
def octZero : OctQ := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Octonion multiplicative identity `1`. -/
def octOne : OctQ := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Octonion addition. -/
def octAdd (x y : OctQ) : OctQ :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

/-- Octonion negation. -/
def octNeg (x : OctQ) : OctQ :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

/-- Octonion quadratic norm `N(x) = ∑ cᵢ²`. -/
def octNorm (x : OctQ) : Rat :=
  x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3 +
  x.c4 * x.c4 + x.c5 * x.c5 + x.c6 * x.c6 + x.c7 * x.c7

/-- Octonion multiplication via the Cayley-Dickson doubling `ℚ → ℂ_ℚ → ℍ_ℚ → 𝕆_ℚ`. -/
def octMul (x y : OctQ) : OctQ :=
  ⟨x.c0 * y.c0 - x.c1 * y.c1 - x.c2 * y.c2 - x.c3 * y.c3 - x.c4 * y.c4 - x.c5 * y.c5 - x.c6 * y.c6 - x.c7 * y.c7,
   x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2 + x.c4 * y.c5 - x.c5 * y.c4 - x.c6 * y.c7 + x.c7 * y.c6,
   x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + x.c3 * y.c1 + x.c4 * y.c6 + x.c5 * y.c7 - x.c6 * y.c4 - x.c7 * y.c5,
   x.c0 * y.c3 + x.c1 * y.c2 - x.c2 * y.c1 + x.c3 * y.c0 + x.c4 * y.c7 - x.c5 * y.c6 + x.c6 * y.c5 - x.c7 * y.c4,
   x.c0 * y.c4 - x.c1 * y.c5 - x.c2 * y.c6 - x.c3 * y.c7 + x.c4 * y.c0 + x.c5 * y.c1 + x.c6 * y.c2 + x.c7 * y.c3,
   x.c0 * y.c5 + x.c1 * y.c4 - x.c2 * y.c7 + x.c3 * y.c6 - x.c4 * y.c1 + x.c5 * y.c0 - x.c6 * y.c3 + x.c7 * y.c2,
   x.c0 * y.c6 + x.c1 * y.c7 + x.c2 * y.c4 - x.c3 * y.c5 - x.c4 * y.c2 + x.c5 * y.c3 + x.c6 * y.c0 - x.c7 * y.c1,
   x.c0 * y.c7 - x.c1 * y.c6 + x.c2 * y.c5 + x.c3 * y.c4 - x.c4 * y.c3 - x.c5 * y.c2 + x.c6 * y.c1 + x.c7 * y.c0⟩

/-- Octonion inverse `x⁻¹ = x̄ / N(x)` (and `0` at `0`). -/
def octInv (x : OctQ) : OctQ :=
  let n : Rat := octNorm x
  ⟨x.c0 / n, -x.c1 / n, -x.c2 / n, -x.c3 / n,
   -x.c4 / n, -x.c5 / n, -x.c6 / n, -x.c7 / n⟩

/-- The rational octonion algebra `𝕆_ℚ` packaged as `AlgOps`. -/
def octOps : AlgOps where
  Carrier := OctQ
  zero := octZero
  one := octOne
  add := octAdd
  neg := octNeg
  mul := octMul
  inv := octInv

/-- Finite sum of `m` rational numbers. -/
def finSum : {m : Nat} → (Fin m → Rat) → Rat
  | 0, _ => 0
  | m + 1, f => finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Linear independence of a `k`-tuple of vectors in `ℚ^m`. -/
def IsLinIndepFin (m k : Nat) (vs : Fin k → Fin m → Rat) : Prop :=
  ∀ c : Fin k → Rat,
    (∀ j : Fin m, finSum (fun i : Fin k => c i * vs i j) = 0) →
    ∀ i : Fin k, c i = 0

/-- A valid flag (nested chain of `r` proper nontrivial subspaces) in the type-`A_{dim-1}` building `ℙ(ℚ^{dim})`. -/
def IsTypeAFlag (dim r : Nat) (vs : Fin r → Fin dim → Rat) : Prop :=
  r + 1 ≤ dim ∧ IsLinIndepFin dim r vs

/-- Symmetric bilinear form of the split hyperbolic quadratic form `Q_D(v) = ∑_{i<n} v_{2i} v_{2i+1}` on `ℚ^{2n}`. -/
def bFormD (n : Nat) (u v : Fin (2 * n) → Rat) : Rat :=
  finSum (fun i : Fin n =>
    u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ +
    u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- A totally isotropic `k`-frame in the split type-`D_n` polar space `(ℚ^{2n}, Q_D)`. -/
def IsTotallyIsotropicD (n k : Nat) (vs : Fin k → Fin (2 * n) → Rat) : Prop :=
  IsLinIndepFin (2 * n) k vs ∧ ∀ i j : Fin k, bFormD n (vs i) (vs j) = 0

/-- Vectors in the infinite-dimensional quadratic space `V_{B_n} = H^n ⊕ ℚ^{(ℕ)}`. -/
structure BnVec (n : Nat) : Type where
  hyp : Fin (2 * n) → Rat
  aniso : List Rat

/-- Lookup of the `k`-th coordinate of a finitely supported rational sequence `List Rat`. -/
def listGet (l : List Rat) (k : Nat) : Rat :=
  l.getD k 0

/-- Standard Euclidean inner product on `ℚ^{(ℕ)}` represented by `List Rat`. -/
def listDot : List Rat → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + listDot as bs

/-- Bilinear form of `Q_{B_n}(h, w) = ∑_{i<n} h_{2i} h_{2i+1} + ∑_j w_j²` on `V_{B_n} = H^n ⊕ ℚ^{(ℕ)}`. -/
def bFormB (n : Nat) (u v : BnVec n) : Rat :=
  bFormD n u.hyp v.hyp + 2 * listDot u.aniso v.aniso

/-- Linear independence of a `k`-tuple of vectors in `V_{B_n} = H^n ⊕ ℚ^{(ℕ)}`. -/
def IsLinIndepB (n k : Nat) (vs : Fin k → BnVec n) : Prop :=
  ∀ c : Fin k → Rat,
    (∀ j : Fin (2 * n), finSum (fun i : Fin k => c i * (vs i).hyp j) = 0) →
    (∀ t : Nat, finSum (fun i : Fin k => c i * listGet (vs i).aniso t) = 0) →
    ∀ i : Fin k, c i = 0

/-- A totally isotropic `k`-frame in the type-`B_n` polar space `(V_{B_n}, Q_{B_n})`. -/
def IsTotallyIsotropicB (n k : Nat) (vs : Fin k → BnVec n) : Prop :=
  IsLinIndepB n k vs ∧ ∀ i j : Fin k, bFormB n (vs i) (vs j) = 0

/--
Main theorem for MO-162183 (Embedding spherical buildings of rank `≥ 3` into buildings of type `A_m`):
1. **Non-Desarguesian `F_4` / `B_3` obstruction**: The rational octonions `𝕆_ℚ` form a normed,
   alternative, non-associative division algebra whose Moufang affine plane `affPlane octOps`
   (the `A_2`-residue of the octonionic `F_4`-building) violates the affine Desargues property,
   whereas every associative division algebra `D` (coordinatizing every `A_2`-residue of a
   type-`A_m` building with `m ≥ 3`) satisfies `SatisfiesAffineDesargues (affPlane D)`.
   Consequently, no `PlaneEmbed (affPlane octOps) (affPlane D)` exists for any associative division algebra `D`.
2. **Type-`D_n` positive embedding into `A_{2n-1}`**: For every `n ≥ 1`, the split hyperbolic
   polar space `(ℚ^{2n}, Q_D)` has exact Witt index `n` (a totally isotropic `n`-frame exists and
   no totally isotropic `(n+1)`-frame exists), and every totally isotropic `k`-frame (`k ≤ n`)
   embeds directly as a valid type-`A_{2n-1}` flag of `ℙ(ℚ^{2n})`.
3. **Type-`B_n` infinite-rank obstruction**: For every `n ≥ 1` (in particular `n ≥ 4`), the
   quadratic space `V_{B_n} = H^n ⊕ ℚ^{(ℕ)}` has exact Witt index `n` (a thick rank-`n` spherical
   building of type `B_n`), yet for every finite `N : Nat` its isotropic cone contains `N + 2`
   linearly independent isotropic vectors whereas no `N + 2` vectors in `ℚ^{N+1}` can be linearly
   independent, obstructing any finite-rank linear embedding into `A_N = ℙ(ℚ^{N+1})`.
-/
theorem main :
    -- (1) Octonionic F_4 / B_3 non-Desarguesian obstruction
    (IsAltDivAlg octOps ∧
     (∀ x y : OctQ, octNorm (octMul x y) = octNorm x * octNorm y) ∧
     ¬ IsAssoc octOps ∧
     (∀ D : AlgOps, IsAltDivAlg D → IsAssoc D → SatisfiesAffineDesargues (affPlane D)) ∧
     ¬ SatisfiesAffineDesargues (affPlane octOps) ∧
     (∀ D : AlgOps, IsAltDivAlg D → IsAssoc D → PlaneEmbed (affPlane octOps) (affPlane D) → False)) ∧
    -- (2) Type-D_n positive embedding into A_{2n-1} with exact Witt index n
    (∀ n : Nat, 1 ≤ n →
      (∀ (k : Nat) (vs : Fin k → Fin (2 * n) → Rat),
        k ≤ n → IsTotallyIsotropicD n k vs → IsTypeAFlag (2 * n) k vs) ∧
      (∃ vs : Fin n → Fin (2 * n) → Rat, IsTotallyIsotropicD n n vs) ∧
      (∀ vs : Fin (n + 1) → Fin (2 * n) → Rat, ¬ IsTotallyIsotropicD n (n + 1) vs)) ∧
    -- (3) Type-B_n (including n ≥ 4) exact Witt index n & finite-rank A_N embedding obstruction
    (∀ n : Nat, 1 ≤ n →
      (∃ vs : Fin n → BnVec n, IsTotallyIsotropicB n n vs) ∧
      (∀ vs : Fin (n + 1) → BnVec n, ¬ IsTotallyIsotropicB n (n + 1) vs) ∧
      (∀ N : Nat,
        (∃ ps : Fin (N + 2) → BnVec n,
          IsLinIndepB n (N + 2) ps ∧ ∀ i : Fin (N + 2), bFormB n (ps i) (ps i) = 0) ∧
        (∀ ws : Fin (N + 2) → Fin (N + 1) → Rat, ¬ IsLinIndepFin (N + 1) (N + 2) ws))) := by
  sorry

end OMA.S_mo_162183
