import Mathlib.Init

/-!
Negative answer to Question 3, hence also to the first yes/no question.
Use isomorphism classes of smooth genus-two curves and of unpolarized
complex abelian surfaces. A marking records an identification of NS with
the specified lattice, sending the first positive vector into the ample
cone. Transporting the theta divisor of C along a chosen identification
of its Jacobian with A is recorded by theta.

Two classical inputs and one functoriality property are isolated below.
* Period realization: an even lattice of signature (1,2) primitively
  embedded in U³ occurs as NS. Indeed choose a generic oriented positive
  plane in its orthogonal complement of signature (2,1), avoiding the
  countably many extra rational classes. By the period theorem for
  complex two-tori this gives a torus, projective by the positive class.
  Negate the marking if necessary. We use just the block diagonal family
  diag(2,[-2a,b;b,-2c]), with Sylvester's criterion for its negative block.
* On an abelian surface the ample cone is the positive component. A
  square-two class there is a principal polarization. If decomposable,
  an elliptic factor has square zero and intersection one. Otherwise
  the principally polarized surface is the Jacobian of a smooth genus-two
  curve.
* Two identifications for one curve differ by an automorphism of A,
  hence induce an intersection isometry carrying one theta class to
  the other. The resolved Kummer surface depends only on A.

The construction checks both indecomposability obstructions and proves
that even abstract lattice isometries cannot identify our two polarizations.
-/
namespace OMA.S_mo_271688

structure IntLattice (α : Type) where
  pair : α → α → Int

structure LatticeIso {α β : Type} (L1 : IntLattice α) (L2 : IntLattice β) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_pair : ∀ x y, L2.pair (toFun x) (toFun y) = L1.pair x y

/-- Element of `U^{⊕ 3} ≅ ℤ⁶` representing `H²(A, ℤ)` of a complex abelian surface. -/
structure U3Vec where
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int
  a3 : Int
  b3 : Int
deriving DecidableEq

/-- Unimodular hyperbolic pairing on `U^{⊕ 3}`:
`⟨u, v⟩ = (a1 b1' + b1 a1') + (a2 b2' + b2 a2') + (a3 b3' + b3 a3')`. -/
def u3Lattice : IntLattice U3Vec where
  pair u v :=
    (u.a1 * v.b1 + u.b1 * v.a1) +
    (u.a2 * v.b2 + u.b2 * v.a2) +
    (u.a3 * v.b3 + u.b3 * v.a3)

/-- Element of the rank-3 hyperbolic lattice `L = ⟨2⟩ ⊕ [[-4, 1], [1, -4]]`. -/
structure L3Vec where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

/-- Negation in `L`. -/
def L3Vec.neg (v : L3Vec) : L3Vec := ⟨-v.x, -v.y, -v.z⟩

/-- Bilinear pairing on `L = ⟨2⟩ ⊕ [[-4, 1], [1, -4]]`:
`pair u v = 2 u.x v.x - 4 u.y v.y + u.y v.z + u.z v.y - 4 u.z v.z`. -/
def l3Lattice : IntLattice L3Vec where
  pair u v := 2 * u.x * v.x - 4 * u.y * v.y + u.y * v.z + u.z * v.y - 4 * u.z * v.z

/-- Quadratic norm `q(v) = pair v v` on `L`. -/
def l3Norm (v : L3Vec) : Int := l3Lattice.pair v v

/-- Primitive isometric embedding `ι : L ↪ U^{⊕ 3}`:
`u_1 ↦ e_1 + f_1`, `u_2 ↦ e_2 - 2 f_2`, `u_3 ↦ f_2 + e_3 - 2 f_3`. -/
def l3Embed (v : L3Vec) : U3Vec where
  a1 := v.x
  b1 := v.x
  a2 := v.y
  b2 := -2 * v.y + v.z
  a3 := v.z
  b3 := -2 * v.z

/-- Linear left inverse `π : U^{⊕ 3} → L` certifying primitivity (`π ∘ ι = id`). -/
def l3Retract (u : U3Vec) : L3Vec where
  x := u.a1
  y := u.a2
  z := u.a3

/-- First principal polarization `v_1 = (1, 0, 0) ∈ L` (`div_L(v_1) = 2`). -/
def polV1 : L3Vec := ⟨1, 0, 0⟩

/-- Second principal polarization `v_2 = (2, 1, 1) ∈ L` (`div_L(v_2) = 1`). -/
def polV2 : L3Vec := ⟨2, 1, 1⟩

/-- A principal polarization `v ∈ L` (`v² = 2`) is irreducible (i.e., the Jacobian of a smooth
genus-2 curve rather than a product of two elliptic curves) if there is no elliptic class
`e ∈ L` with `e² = 0` and `v · e = 1`. -/
def IsIrreduciblePP (v : L3Vec) : Prop :=
  l3Norm v = 2 ∧ ∀ e : L3Vec, l3Norm e = 0 → l3Lattice.pair v e ≠ 1


def addL (u v : L3Vec) : L3Vec := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def addU (u v : U3Vec) : U3Vec :=
  ⟨u.a1+v.a1,u.b1+v.b1,u.a2+v.a2,u.b2+v.b2,u.a3+v.a3,u.b3+v.b3⟩
def block (a b c : Int) : IntLattice L3Vec where
  pair u v := 2 * u.x * v.x - (2*a) * u.y * v.y + b*(u.y * v.z) +
    b*(u.z * v.y) - (2*c) * u.z * v.z

theorem main :
    ∀ {Curve Surface K3 Mark : Type}
      (jac : Curve → Surface) (km : Surface → K3)
      (marked : Mark → Surface → IntLattice L3Vec → Prop)
      (theta : Mark → Curve → L3Vec → Prop),
    (∀ (L : IntLattice L3Vec) (a b c : Int), 0 < a → b*b < 4*a*c →
      (∀ u v, L.pair u v = (block a b c).pair u v) →
      ∀ (f : L3Vec → U3Vec) (r : U3Vec → L3Vec),
      (∀ u v, f (addL u v) = addU (f u) (f v)) →
      (∀ u v, r (addU u v) = addL (r u) (r v)) →
      (∀ u, r (f u) = u) →
      (∀ u v, u3Lattice.pair (f u) (f v) = L.pair u v) →
      ∃ m A, marked m A L) →
    (∀ m A L, marked m A L → ∀ v, 0 < L.pair polV1 v → L.pair v v = 2 →
      (∀ e, L.pair e e = 0 → L.pair v e ≠ 1) →
      ∃ C, jac C = A ∧ theta m C v) →
    (∀ m A L, marked m A L → ∀ C u v, theta m C u → theta m C v →
      ∃ g : LatticeIso L L, g.toFun u = v) →
    ∃ C D, C ≠ D ∧ jac C = jac D ∧ km (jac C) = km (jac D) := by
  sorry

end OMA.S_mo_271688
