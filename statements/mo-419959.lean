import Mathlib.Logic.Basic

/-!
# Positive vs negative Dehn twist monoids (MathOverflow 419959)

Why do positive and negative Dehn twist monoids in the mapping class group of an
oriented surface with boundary yield opposite contact-geometric conclusions
(tight vs. overtwisted contact structures on the associated open book 3-manifold),
given that positive and negative Dehn twists differ only by orientation?

We formalize both halves of the mathematical resolution:
1. **Algebraic isomorphism of the monoids**: In any mapping class group `G`
   equipped with an orientation-reversing involution `revConj` sending each
   positive Dehn twist `T c` to `(T (revCurve c))⁻¹`, `revConj` restricts to a
   genuine monoid isomorphism between the positive Dehn twist monoid `Dehn⁺` and
   the negative Dehn twist monoid `Dehn⁻` (and group inversion gives an
   anti-isomorphism). We also instantiate this concretely on the punctured-torus
   mapping class group `SL₂(ℤ)`, where `A = [[1,1],[0,1]]` and `B = [[1,0],[-1,1]]`
   satisfy the braid relation `ABA = BAB` and conjugation by `J = diag(1,-1)`
   (with `det J = -1`) maps `A ↦ A⁻¹` and `B ↦ B⁻¹`.
2. **Chirality of 3-manifold contact structures**: A contact structure `ξ = ker α`
   on an oriented 3-manifold is positive iff `α ∧ dα > 0`. Pullback of a 3-form
   by a diffeomorphism with Jacobian `P` scales the volume form by `det P`.
   Hence any orientation-reversing diffeomorphism (`det P = -1`), such as the
   3-manifold orientation reversal induced by `revConj` on an open book `(S, h)`,
   negates `α ∧ dα`, sending positive contact structures to negative ones. Thus
   contact structures are intrinsically handed, whereas the Dehn twist monoids
   themselves are algebraically isomorphic.
-/

namespace OMA.S_mo_419959

/-- A mapping class group `G` with positive Dehn twists indexed by `C` and an
orientation-reversing conjugation involution `revConj`. -/
structure MCGWithTwists (G C : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_inv_cancel : ∀ x, mul x (inv x) = one
  twist : C → G
  revCurve : C → C
  revConj : G → G
  revConj_one : revConj one = one
  revConj_mul : ∀ x y, revConj (mul x y) = mul (revConj x) (revConj y)
  revConj_invol : ∀ x, revConj (revConj x) = x
  revConj_twist : ∀ c, revConj (twist c) = inv (twist (revCurve c))
  revCurve_invol : ∀ c, revCurve (revCurve c) = c

/-- Membership in the positive Dehn twist submonoid `Dehn⁺`. -/
inductive InPosMonoid {G C : Type} (M : MCGWithTwists G C) : G → Prop
  | one : InPosMonoid M M.one
  | twist_mul (c : C) {g : G} : InPosMonoid M g → InPosMonoid M (M.mul (M.twist c) g)

/-- Membership in the negative Dehn twist submonoid `Dehn⁻`. -/
inductive InNegMonoid {G C : Type} (M : MCGWithTwists G C) : G → Prop
  | one : InNegMonoid M M.one
  | negTwist_mul (c : C) {g : G} : InNegMonoid M g → InNegMonoid M (M.mul (M.inv (M.twist c)) g)

/-- `2 × 2` integer matrix. -/
structure Mat2Z where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

/-- Matrix multiplication in `Mat2Z`. -/
def mat2Mul (A B : Mat2Z) : Mat2Z :=
  ⟨ A.a11 * B.a11 + A.a12 * B.a21
  , A.a11 * B.a12 + A.a12 * B.a22
  , A.a21 * B.a11 + A.a22 * B.a21
  , A.a21 * B.a12 + A.a22 * B.a22 ⟩

/-- Determinant of a `2 × 2` integer matrix. -/
def mat2Det (A : Mat2Z) : Int :=
  A.a11 * A.a22 - A.a12 * A.a21

/-- Orientation-reversing reflection `J = diag(1, -1)` with `det J = -1`. -/
def mat2Refl : Mat2Z := ⟨1, 0, 0, -1⟩

/-- The punctured-torus mapping class group `SL₂(ℤ)`. -/
def SL2Z : Type := { A : Mat2Z // mat2Det A = 1 }

/-- Standard positive Dehn twist `A = [[1, 1], [0, 1]]` in `SL₂(ℤ)`. -/
def sl2TwistA : SL2Z := ⟨⟨1, 1, 0, 1⟩, rfl⟩

/-- Standard positive Dehn twist `B = [[1, 0], [-1, 1]]` in `SL₂(ℤ)`. -/
def sl2TwistB : SL2Z := ⟨⟨1, 0, -1, 1⟩, rfl⟩

/-- `3`-vector over `ℤ` (tangent vector at a point of a 3-manifold). -/
structure Vec3Z where
  x : Int
  y : Int
  z : Int

/-- `3 × 3` integer matrix (Jacobian of a 3-manifold diffeomorphism). -/
structure Mat3Z where
  c1 : Vec3Z
  c2 : Vec3Z
  c3 : Vec3Z

/-- Determinant of three column vectors in `ℤ³`. -/
def det3 (u v w : Vec3Z) : Int :=
  u.x * (v.y * w.z - v.z * w.y)
  - v.x * (u.y * w.z - u.z * w.y)
  + w.x * (u.y * v.z - u.z * v.y)

/-- Determinant of a `3 × 3` matrix. -/
def mat3Det (P : Mat3Z) : Int :=
  det3 P.c1 P.c2 P.c3

/-- Action of a `3 × 3` matrix on a column vector. -/
def apply3 (P : Mat3Z) (u : Vec3Z) : Vec3Z :=
  ⟨ u.x * P.c1.x + u.y * P.c2.x + u.z * P.c3.x
  , u.x * P.c1.y + u.y * P.c2.y + u.z * P.c3.y
  , u.x * P.c1.z + u.y * P.c2.z + u.z * P.c3.z ⟩

/-- Contact volume form `ω = c · dx ∧ dy ∧ dz` evaluated on a 3-frame `(u, v, w)`.
A contact structure is positive iff `c > 0` and negative iff `c < 0`. -/
def contactFormEval (c : Int) (u v w : Vec3Z) : Int :=
  c * det3 u v w

/-- **Main Theorem (MO 419959)**:
1. For any mapping class group with orientation-reversing involution `M`,
   `revConj` induces a monoid isomorphism `Dehn⁺(M) ≃* Dehn⁻(M)` (bijective,
   preserving `1` and `mul`), and `inv` gives an anti-isomorphism `g ∈ Dehn⁺ ↔ g⁻¹ ∈ Dehn⁻`.
2. Concretely, `SL₂(ℤ)` carries an `MCGWithTwists SL2Z Bool` structure with
   `twist true = A`, `twist false = B`, `ABA = BAB`, and `revConj` given by
   conjugation by `J = diag(1, -1)` (`det J = -1`).
3. In 3D contact geometry, pulling back a positive contact volume form
   `ω = c · det3` (`c > 0`) by any orientation-reversing map `P` (`mat3Det P = -1`)
   yields `(-c) · det3` with `-c < 0`, so orientation reversal flips positive
   contact structures to negative ones. -/
theorem main :
    (∀ {G C : Type} (M : MCGWithTwists G C),
      (∃ (φ : { g : G // InPosMonoid M g } → { g : G // InNegMonoid M g })
         (ψ : { g : G // InNegMonoid M g } → { g : G // InPosMonoid M g }),
         (∀ x, ψ (φ x) = x) ∧
         (∀ y, φ (ψ y) = y) ∧
         (φ ⟨M.one, InPosMonoid.one⟩).1 = M.one ∧
         (∀ x y (hxy : InPosMonoid M (M.mul x.1 y.1)),
           (φ ⟨M.mul x.1 y.1, hxy⟩).1 = M.mul (φ x).1 (φ y).1)) ∧
      (∀ g : G, InPosMonoid M g ↔ InNegMonoid M (M.inv g))) ∧
    (∃ M : MCGWithTwists SL2Z Bool,
      M.twist true = sl2TwistA ∧
      M.twist false = sl2TwistB ∧
      M.mul (M.mul sl2TwistA sl2TwistB) sl2TwistA =
        M.mul (M.mul sl2TwistB sl2TwistA) sl2TwistB ∧
      mat2Det mat2Refl = -1 ∧
      ∀ X : SL2Z, (M.revConj X).1 = mat2Mul (mat2Mul mat2Refl X.1) mat2Refl) ∧
    (∀ (c : Int) (P : Mat3Z), c > 0 → mat3Det P = -1 →
      ∀ u v w : Vec3Z,
        contactFormEval c (apply3 P u) (apply3 P v) (apply3 P w) =
          contactFormEval (-c) u v w ∧ (-c) < 0) := by
  sorry

end OMA.S_mo_419959
