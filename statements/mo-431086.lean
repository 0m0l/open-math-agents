import Mathlib.Algebra.Module.Defs

/-!
# Rational Homotopy Lie Algebras vs. Characteristic-p Formal Group Laws (mo-431086)

In chromatic homotopy theory, complex-oriented cohomology theories in characteristic `p > 0`
are governed by 1-dimensional commutative formal group laws (whose `p`-series and heights
yield rich non-trivial invariants), whereas over `ℚ` (characteristic `0`) every 1-dimensional
commutative formal group law collapses to the additive formal group law `Ĝ_a(X, Y) = X + Y`,
and the primary algebraic invariant of rational homotopy types and formal groups is instead
a Lie algebra (via the Whitehead/Samelson bracket and Baker–Campbell–Hausdorff).

We formalize these four structural theorems from first principles:
1. **Characteristic-0 Collapse of 1D Commutative Formal Group Laws**:
   Over any commutative ring `R` in which `2` and `3` are invertible (e.g., any `ℚ`-algebra),
   every 1-dimensional commutative formal group law 3-jet `F(X, Y) = X + Y + a XY + b(X²Y + XY²)`
   admits a unique strict logarithm `f(X) = X + λ₂ X² + λ₃ X³` linearizing `F` to `Ĝ_a`
   (`f(F(X, Y)) ≡ f(X) + f(Y) mod deg 4`).
2. **Characteristic-p Obstructions (`p = 2` and `p = 3`)**:
   - Over `𝔽₂`, the multiplicative formal group law `Ĝ_m(X, Y) = X + Y + XY` has non-trivial
     2-series `[2]_{Ĝ_m}(X) = X² ≠ 0 = [2]_{Ĝ_a}(X)` and admits no formal isomorphism
     `f(X) = u X + λ₂ X² + λ₃ X³` (`u ∈ 𝔽₂ˣ`) to `Ĝ_a`.
   - Over `𝔽₃`, the cubic commutative formal group law `F(X, Y) = X + Y + X²Y + XY²` has
     non-trivial 3-series `[3]_F(X) = 2 X³ ≠ 0 = [3]_{Ĝ_a}(X)` and admits no formal
     isomorphism (`u ∈ 𝔽₃ˣ`) to `Ĝ_a`.
3. **Formal Group Law → Lie Algebra (Lie's Theorem & Coordinate Invariance)**:
   For any (possibly non-commutative) formal group law 3-jet `F` on an abelian group `V`,
   its quadratic commutator `[x, y]_F = B(x, y) - B(y, x)` is biadditive, alternating,
   skew-symmetric, satisfies the Jacobi identity (derived from the `S₃`-alternation of
   associativity of `F`), and is strictly invariant under formal coordinate changes
   `B'(x, y) = B(x, y) + S(x, y)` by symmetric biadditive terms `S`.
4. **Baker–Campbell–Hausdorff Converse in Characteristic 0**:
   Over any commutative ring `R` where `2` and `3` are invertible, every `R`-Lie algebra `L`
   defines a formal group law 3-jet via the Baker–Campbell–Hausdorff formula whose extracted
   Lie bracket recovers `[x, y]` identically, and which collapses to the trivial additive law
   whenever `L` is abelian.
-/

namespace OMA.S_mo_431086

/-- A 1-dimensional commutative formal group law truncated at degree 3:
`F(X, Y) = X + Y + a XY + b X²Y + b XY² (mod deg 4)`. -/
structure CommFGL3 (R : Type) [CommRing R] where
  a : R
  b : R

/-- The additive formal group law `Ĝ_a(X, Y) = X + Y`. -/
def additiveFGL3 (R : Type) [CommRing R] : CommFGL3 R :=
  ⟨0, 0⟩

/-- The multiplicative formal group law `Ĝ_m(X, Y) = X + Y + XY`. -/
def multFGL3 (R : Type) [CommRing R] : CommFGL3 R :=
  ⟨1, 0⟩

/-- `f(X) = u X + λ₂ X² + λ₃ X³` is a formal isomorphism from `F` to `Ĝ_a` modulo degree 4
if `u` is a unit and `f(F(X, Y)) ≡ f(X) + f(Y) (mod deg 4)`. -/
def IsIsoToAdditive {R : Type} [CommRing R] (F : CommFGL3 R) (u l2 l3 : R) : Prop :=
  (∃ v : R, u * v = 1) ∧
  u * F.a + (2 : R) * l2 = 0 ∧
  u * F.b + (2 : R) * F.a * l2 + (3 : R) * l3 = 0

/-- Coefficients `(c₁, c₂, c₃)` of the 2-series `[2]_F(X) = F(X, X) (mod X⁴)`. -/
def doubleSeries {R : Type} [CommRing R] (F : CommFGL3 R) : R × R × R :=
  (2, F.a, (2 : R) * F.b)

/-- Coefficients `(c₁, c₂, c₃)` of the 3-series `[3]_F(X) = F(F(X, X), X) (mod X⁴)`. -/
def tripleSeries {R : Type} [CommRing R] (F : CommFGL3 R) : R × R × R :=
  (3, (3 : R) * F.a, F.a * F.a + (8 : R) * F.b)

/-- Finite field `𝔽₂`. -/
inductive F2 where
  | z0
  | z1
  deriving DecidableEq

/-- Addition on `𝔽₂`. -/
def F2.add : F2 → F2 → F2
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z0

/-- Multiplication on `𝔽₂`. -/
def F2.mul : F2 → F2 → F2
  | .z1, .z1 => .z1
  | _, _ => .z0

/-- `CommRing` instance on `𝔽₂`. -/
instance : CommRing F2 where
  add := F2.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .z0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := @nsmulRec F2 ⟨.z0⟩ ⟨F2.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg a := a
  zsmul := @zsmulRec F2 ⟨.z0⟩ ⟨F2.add⟩ ⟨id⟩ (@nsmulRec F2 ⟨.z0⟩ ⟨F2.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := F2.mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .z1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- Finite field `𝔽₃`. -/
inductive F3 where
  | z0
  | z1
  | z2
  deriving DecidableEq

/-- Addition on `𝔽₃`. -/
def F3.add : F3 → F3 → F3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

/-- Negation on `𝔽₃`. -/
def F3.neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

/-- Multiplication on `𝔽₃`. -/
def F3.mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, y => y
  | x, .z1 => x
  | .z2, .z2 => .z1

/-- `CommRing` instance on `𝔽₃`. -/
instance : CommRing F3 where
  add := F3.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .z0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := @nsmulRec F3 ⟨.z0⟩ ⟨F3.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := F3.neg
  zsmul := @zsmulRec F3 ⟨.z0⟩ ⟨F3.add⟩ ⟨F3.neg⟩ (@nsmulRec F3 ⟨.z0⟩ ⟨F3.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := F3.mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .z1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- The cubic commutative formal group law `F(X, Y) = X + Y + X²Y + XY²` over `𝔽₃`. -/
def cubicF3FGL3 : CommFGL3 F3 :=
  ⟨0, 1⟩

/-- A (possibly non-commutative) formal group law 3-jet on an abelian group `V`,
specified by its bilinear quadratic part `B` and the trilinear polarizations `P21`, `P12`
of its `(2,1)` and `(1,2)` cubic terms, satisfying the `(1,1,1)` associativity law
`B(B(x, y), z) - B(x, B(y, z)) = P12(x; y, z) - P21(x, y; z)`. -/
structure NonCommFGL3 (V : Type) [AddCommGroup V] where
  B : V → V → V
  B_add_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y
  B_add_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂
  P21 : V → V → V → V
  P21_symm : ∀ x₁ x₂ y, P21 x₁ x₂ y = P21 x₂ x₁ y
  P12 : V → V → V → V
  P12_symm : ∀ x y₁ y₂, P12 x y₁ y₂ = P12 x y₂ y₁
  assoc_111 : ∀ x y z, B (B x y) z - B x (B y z) = P12 x y z - P21 x y z

/-- The quadratic commutator bracket `[x, y]_F = B(x, y) - B(y, x)` of a formal group law. -/
def fglBracket {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y : V) : V :=
  F.B x y - F.B y x

/-- A Lie algebra structure over a commutative ring `R` on an `R`-module `L`. -/
structure LieAlg (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] where
  bracket : L → L → L
  add_left : ∀ x₁ x₂ y, bracket (x₁ + x₂) y = bracket x₁ y + bracket x₂ y
  add_right : ∀ x y₁ y₂, bracket x (y₁ + y₂) = bracket x y₁ + bracket x y₂
  smul_left : ∀ (r : R) (x y : L), bracket (r • x) y = r • bracket x y
  smul_right : ∀ (r : R) (x y : L), bracket x (r • y) = r • bracket x y
  alt : ∀ x, bracket x x = 0
  jacobi : ∀ x y z,
    bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y = 0

/-- Main theorem for `mo-431086`:
1. **Characteristic-0 Collapse**: Over any commutative ring `R` where `2` and `3` are invertible,
   every 1-dimensional commutative formal group law 3-jet `F` has a unique strict logarithm
   `(1, l₂, l₃)` satisfying `IsIsoToAdditive F 1 l₂ l₃`.
2. **Characteristic-p Obstructions**:
   - Over `𝔽₂`, `doubleSeries (multFGL3 F2) ≠ doubleSeries (additiveFGL3 F2)` and
     `¬ ∃ u l2 l3, IsIsoToAdditive (multFGL3 F2) u l2 l3`.
   - Over `𝔽₃`, `tripleSeries cubicF3FGL3 ≠ tripleSeries (additiveFGL3 F3)` and
     `¬ ∃ u l2 l3, IsIsoToAdditive cubicF3FGL3 u l2 l3`.
3. **Formal Group Law → Lie Algebra & Coordinate Invariance**:
   For any `F : NonCommFGL3 V`, `fglBracket F` is biadditive, alternating, skew-symmetric,
   satisfies the Jacobi identity, and equals `fglBracket G` whenever `G.B` differs from `F.B`
   by a symmetric map `S`.
4. **Baker–Campbell–Hausdorff Converse in Characteristic 0**:
   Over any commutative ring `R` with invertible `2` and `3`, every `R`-Lie algebra `L`
   admits a `NonCommFGL3 L` whose extracted bracket `fglBracket F` equals `L.bracket`,
   and whose quadratic and cubic polarizations all vanish when `L` is abelian. -/
theorem main :
    (∀ (R : Type) [CommRing R],
      (∃ inv2 : R, (2 : R) * inv2 = 1) →
      (∃ inv3 : R, (3 : R) * inv3 = 1) →
      ∀ F : CommFGL3 R,
        ∃ l2 l3 : R,
          IsIsoToAdditive F 1 l2 l3 ∧
          ∀ l2' l3' : R, IsIsoToAdditive F 1 l2' l3' → l2' = l2 ∧ l3' = l3) ∧
    ((doubleSeries (multFGL3 F2) ≠ doubleSeries (additiveFGL3 F2) ∧
      ¬ ∃ u l2 l3 : F2, IsIsoToAdditive (multFGL3 F2) u l2 l3) ∧
     (tripleSeries cubicF3FGL3 ≠ tripleSeries (additiveFGL3 F3) ∧
      ¬ ∃ u l2 l3 : F3, IsIsoToAdditive cubicF3FGL3 u l2 l3)) ∧
    (∀ (V : Type) [AddCommGroup V] (F : NonCommFGL3 V),
      (∀ x₁ x₂ y, fglBracket F (x₁ + x₂) y = fglBracket F x₁ y + fglBracket F x₂ y) ∧
      (∀ x y₁ y₂, fglBracket F x (y₁ + y₂) = fglBracket F x y₁ + fglBracket F x y₂) ∧
      (∀ x, fglBracket F x x = 0) ∧
      (∀ x y, fglBracket F x y + fglBracket F y x = 0) ∧
      (∀ x y z,
        fglBracket F (fglBracket F x y) z +
        fglBracket F (fglBracket F y z) x +
        fglBracket F (fglBracket F z x) y = 0) ∧
      (∀ (G : NonCommFGL3 V) (S : V → V → V),
        (∀ x y, S x y = S y x) →
        (∀ x y, G.B x y = F.B x y + S x y) →
        ∀ x y, fglBracket G x y = fglBracket F x y)) ∧
    (∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L],
      (∃ inv2 : R, (2 : R) * inv2 = 1) →
      (∃ inv3 : R, (3 : R) * inv3 = 1) →
      ∀ (A : LieAlg R L),
        ∃ F : NonCommFGL3 L,
          (∀ x y, fglBracket F x y = A.bracket x y) ∧
          ((∀ x y, A.bracket x y = 0) →
            (∀ x y, F.B x y = 0) ∧
            (∀ x₁ x₂ y, F.P21 x₁ x₂ y = 0) ∧
            (∀ x y₁ y₂, F.P12 x y₁ y₂ = 0))) := by
  sorry

end OMA.S_mo_431086
