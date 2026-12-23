import Mathlib

/-!
Source: https://mathoverflow.net/questions/368810

Take the affine nodal curve with coordinate ring
ℂ[t² − 1, t(t² − 1)] and the projective family consisting of its
product with the projective line. One cycle is the zero section. The
other is the generic graph of t. The graph extends to the closed
affine immersion given by adjoining t to the coordinate ring. Its
closure is still affine inside the projective line over the base:
the homogenized equation t² = x + 1 excludes every point at infinity.

The graph is integral, and x is nonzero on it, so its generic point
belongs to the generic fiber. This identifies the graph with the
closure of the generic cycle. The graph has finite fibers because
t satisfies the monic quadratic above. At the node, the two simple
roots t = ±1 contribute two points to the fiber cycle. On the open
set x ≠ 0, the equation xt = y makes the fiber one reduced point.
The two fiber cycles therefore agree modulo rational equivalence
on that open set, which can be strictly proper.
-/

noncomputable section

namespace OMA.S_mo_368810

open Polynomial

/-- The two generators defining the integral affine base. -/
def xPoly : ℂ[X] := X ^ 2 - 1
def yPoly : ℂ[X] := X * xPoly
abbrev Base := Algebra.adjoin ℂ ({xPoly, yPoly} : Set ℂ[X])

def x : Base := ⟨xPoly, Algebra.subset_adjoin (by simp)⟩
def y : Base := ⟨yPoly, Algebra.subset_adjoin (by simp)⟩

/-- The point of the base obtained by evaluating the normalization at one. -/
def node : Base →ₐ[ℂ] ℂ :=
  (Polynomial.aeval (1 : ℂ)).comp Base.val

/-- The generic point of the integral base in its function field. -/
def generic : Base →ₐ[ℂ] FractionRing Base :=
  IsScalarTower.toAlgHom ℂ Base (FractionRing Base)

/-- The affine graph map on coordinate rings. Its surjectivity gives a
closed immersion of the graph in the affine chart. -/
def graphChart : Base[X] →+* ℂ[X] :=
  Polynomial.eval₂RingHom Base.val.toRingHom X

/-- Points in a graph fiber are the values of the affine coordinate for
which polynomial evaluation extends the specified point of the base. -/
def GraphFiber {F : Type*} [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) (r : F) :
    Prop :=
  (Polynomial.aeval r).comp Base.val = b

/-- The two homogeneous equations satisfied by the graph. -/
def HomogeneousGraph {F : Type*} [Field F] [Algebra ℂ F]
    (b : Base →ₐ[ℂ] F) (u v : F) : Prop :=
  u ^ 2 = (b x + 1) * v ^ 2 ∧ b x * u = b y * v

/-- Affine closed points correspond to monic irreducible polynomials.
The point at infinity is the additional point of the projective line. -/
abbrev ClosedPoint (F : Type*) [Field F] :=
  Option {p : F[X] // p.Monic ∧ Irreducible p}

abbrev ZeroCycle (F : Type*) [Field F] := ClosedPoint F →₀ ℤ

noncomputable def pointCycle {F : Type*} [Field F] (p : ClosedPoint F) : ZeroCycle F :=
  Finsupp.single p 1

noncomputable def affinePoint {F : Type*} [Field F] (a : F) : ClosedPoint F :=
  some ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩

def pointDegree {F : Type*} [Field F] : ClosedPoint F → ℤ
  | none => 1
  | some p => p.val.natDegree

/-- A monic irreducible polynomial has a simple zero at its affine
closed point and a pole of order equal to its degree at infinity. -/
noncomputable def primeDivisor {F : Type*} [Field F]
    (p : {p : F[X] // p.Monic ∧ Irreducible p}) : ZeroCycle F :=
  pointCycle (some p) - pointDegree (some p) • pointCycle none

/-- The subgroup of principal divisors on the projective line. The
displayed divisors generate it by factorization of rational functions
over a field into powers of monic irreducible polynomials. -/
noncomputable def Principal (F : Type*) [Field F] : AddSubgroup (ZeroCycle F) :=
  AddSubgroup.closure (Set.range (primeDivisor (F := F)))

def RationallyEquivalent {F : Type*} [Field F] (z w : ZeroCycle F) : Prop :=
  z - w ∈ Principal F

/-- The quadratic relation belongs to the defining ideal of the graph.
It bounds the multiplicities of the graph fibers at the node. -/
def quadRelation : Base[X] := X ^ 2 - C (x + 1)

/-- The linear relation, whose leading coefficient is invertible on the
complement of the node, belongs to the same ideal. -/
def linearRelation : Base[X] := C x * X - C y

/-- The affine fiber ideal is obtained by base change from the
kernel of the coordinate-ring map of the closed immersion. -/
def fiberIdeal {F : Type*} [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) :
    Ideal F[X] :=
  (RingHom.ker graphChart).map (Polynomial.mapRingHom b.toRingHom)

theorem main :
    Function.Surjective graphChart ∧ generic x ≠ 0 ∧ node x = 0 ∧
    graphChart quadRelation = 0 ∧ graphChart linearRelation = 0 ∧
    (∀ (F : Type) [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) (u : F),
      HomogeneousGraph b u 0 → u = 0) ∧
    (∀ (F : Type) [Field F] [Algebra ℂ F] (b : Base →ₐ[ℂ] F) (hb : b x ≠ 0),
      (∀ r : F, GraphFiber b r ↔ r = b y / b x) ∧
      fiberIdeal b = Ideal.span {X - C (b y / b x)} ∧
      RationallyEquivalent (pointCycle (affinePoint (b y / b x)))
        (pointCycle (affinePoint 0))) ∧
    (∀ r : ℂ, GraphFiber node r ↔ r = 1 ∨ r = -1) ∧
    fiberIdeal node = Ideal.span {(X - C (1 : ℂ)) * (X - C (-1 : ℂ))} ∧
    ¬ RationallyEquivalent
      (pointCycle (affinePoint (1 : ℂ)) + pointCycle (affinePoint (-1 : ℂ)))
      (pointCycle (affinePoint 0)) := by sorry

end OMA.S_mo_368810
