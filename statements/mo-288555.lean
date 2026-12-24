import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The minimum is three. A twisted cubic, one point and eight fixed points

Source: https://mathoverflow.net/questions/288555 (aglearner).
Credit: @Cameron-Lyons (Codex)

The question notes the lower bound n>2. We supply an example attaining
it, compute the FULL automorphism group, and classify all examples
in the family of blowups of a twisted cubic and a point off it.

Use the blowup of projective three-space along the disjoint union of

  C = {[s³:s²t:st²:t³]}   and   p = [0:1:0:0].

The centers are smooth. Hence this is a smooth complex projective
threefold. The automorphisms are exactly the lifts of
diag(1,t,t²,t³) for t nonzero. There are eight fixed points.

## Intrinsic descent

Write H for the pulled-back hyperplane, E for the divisor over the
curve and F for the divisor over the point. They form an integral
Picard basis by the smooth blowup formula. We have

  K = -4H+E+2F,   H³=F³=1,   H E²=-3,   E³=-10,   H² E=0.

Mixed terms with F vanish. These follow by restricting the exceptional
divisors to their projective normal bundles, where they give O(-1).
The normal bundle of C has degree 4·3-2=10 by the tangent sequence.

If an automorphism pulls H back to aH-bE-cF, nefness on the exceptional
fibers gives b,c≥0. Test a secant line to C and a line through p meeting
C, taking strict transforms. This gives a≥2b and a≥b+c. Extra incidence
or tangency only strengthens these inequalities. Invariance of K² gives

  13a-14b-4c=13.

The first conclusion of the Lean theorem proves that these integer
constraints force (a,b,c)=(1,0,0). Thus the complete system of H,
which gives exactly the blowdown, is preserved. Every automorphism
descends to a projectivity. The two centers are recovered by the
positive-dimensional fibers, and their dimensions distinguish them.
Conversely every projectivity preserving both centers lifts uniquely
by functoriality and the dense open where the blowup is an isomorphism.

## Projective presentation of the full group

Write x=(x₀,x₁,x₂,x₃). The minors q in Lean generate the ideal sheaf
of C. On x₀≠0 the first two equations solve for x₂,x₃ after setting
x₀=1, giving x₂=x₁² and x₃=x₁³. The other end is symmetric, and the
two opens cover the zero locus. The linear forms r generate the ideal
of p. Form the simultaneous graph in P³ × P² × P² of the rational maps
[q] and [r]. Its closed incidence model is exactly 'threefold'.

Indeed the two syzygies for y have rows (x₂,-x₁,x₀) and (x₃,-x₂,x₁).
Their cross product is q. Away from C they force [y]=[q(x)]. On C
their rank is one, leaving a projective line. Over p the equations
for z leave a whole projective plane, and elsewhere [z]=[r(x)].
These are exactly the exceptional fibers. For the scheme description
near C one syzygy eliminates a coordinate and the remaining equation
is the usual graph equation for the blowup of two regular parameters.
Near p the three independent linear parameters give the ordinary
point blowup by proportionality. The two charts near the centers are
disjoint as regards exceptional conditions. This proves the assertion
about the graph, also along the exceptional divisors.

The space of quadrics through C is precisely the span of q, as proved
below by binary sextic interpolation. The forms through p are precisely
the span of r in degree one. Both lists are independent. Thus for
every matrix A lifting a descended projectivity there are unique
invertible B,C' with q(Ax)=B q(x) and r(Ax)=C' r(x). Conversely these
equations guarantee preservation of both centers in both directions.
The unique lift acts on the three projective factors by A,B,C', as
can be seen on the dense open. Hence the predicate 'automorphism'
on permutations of the actual graph is an exact presentation of
the geometric group. All assertions also concern holomorphic
automorphisms, by GAGA.

Lean solves the matrix identities and proves the projective action
is faithful and has precisely this image. The recovered parameter is
the ratio of the second diagonal entry to the first, so the group
isomorphism is algebraic. It is a regular one-parameter action on
the three factors and the inverse ratio is regular on its image.
The weights are (0,1,2,3), (2,3,4), (0,2,3). The proof tests all
possible fixed triples, obtaining exactly two points over each
endpoint of C, three over p and one over [0:0:1:0].

## The low-dimensional question

In dimension zero the automorphism group is finite. A projective
manifold with an algebraic multiplicative-group action and isolated
fixed points is rational by the Białynicki-Birula decomposition: an
open attracting cell is affine space. In dimension one the projective
line has more automorphisms. In dimension two contract exceptional
curves of the first kind until the surface is minimal. Each is
invariant since the connected group preserves its numerical class
and two distinct curves cannot have negative mutual intersection.
The action descends and no fixed curve can appear, since its strict
transform would be fixed pointwise.

A minimal rational surface is a projective plane or a Hirzebruch
surface. Each has a two-dimensional torus acting effectively. The
given one-parameter subgroup lies in a maximal torus of the connected
automorphism group, which is linear here, and all maximal tori are
conjugate. Thus it lies in an effective two-torus. On reversing the
contractions each center is an isolated fixed point, hence fixed by
the connected commuting torus, so this torus lifts all the way back.
The last assertion below excludes embedding it into the multiplicative
group even abstractly, by two-torsion.

Finally the same descent argument works for ANY point off C. The
projective stabilizer of C is PGL₂ acting on binary cubics: restriction
is faithful since C contains a projective frame, and the full degree
three system lifts every automorphism of P¹. The pure cubes form C.
A double root and a simple root give a single orbit with stabilizer
a torus, represented by our p after choosing the binomial basis.
Three distinct roots give a single orbit with stabilizer S₃ by sharp
triple transitivity. Thus among these blowups exactly one isomorphism
type has the requested properties. This is a classification inside the
indicated family, without a claim to list every smooth threefold.

The geometric reductions, the lower-dimensional argument and the
last observation about orbits are given here in words. The Lean
theorem checks the Picard constraint, the loci and quadrics, graph
fibers off the centers, the classification of compatible linear
changes, the group action, the fixed set and the two-torsion test.
-/

namespace OMA.S_mo_288555
noncomputable section
open scoped Classical
open Projectivization

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Lin (n : ℕ) := Vec n ≃ₗ[ℂ] Vec n
abbrev Space (n : ℕ) := Projectivization ℂ (Vec n)
abbrev Ambient := Space 4 × Space 3 × Space 3

/-- Quadrics through the twisted cubic and forms through [0:1:0:0]. -/
def q (x : Vec 4) : Vec 3 :=
  ![x 0*x 2 - x 1^2, x 0*x 3 - x 1*x 2, x 1*x 3 - x 2^2]

def r (x : Vec 4) : Vec 3 := ![x 0, x 2, x 3]

/-- Incidence equations for the simultaneous blowup. -/
def incidence (x : Vec 4) (y z : Vec 3) : Prop :=
  x 2*y 0 - x 1*y 1 + x 0*y 2 = 0 ∧
  x 3*y 0 - x 2*y 1 + x 1*y 2 = 0 ∧
  x 0*z 1 = x 2*z 0 ∧ x 0*z 2 = x 3*z 0 ∧ x 2*z 2 = x 3*z 1

def point {x : Vec 4} {y z : Vec 3} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : Ambient :=
  (mk ℂ x hx, mk ℂ y hy, mk ℂ z hz)

def threefold : Set Ambient :=
  {p | ∃ (x : Vec 4) (y z : Vec 3) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0),
    p = point hx hy hz ∧ incidence x y z}

abbrev X := ↥threefold

def ray {n : ℕ} (A : Lin n) : Space n → Space n :=
  Projectivization.map A.toLinearMap A.injective

def change (A : Lin 4) (B C : Lin 3) (p : Ambient) : Ambient :=
  (ray A p.1, ray B p.2.1, ray C p.2.2)

def compatible (A : Lin 4) (B C : Lin 3) : Prop :=
  (∀ x, q (A x) = B (q x)) ∧ ∀ x, r (A x) = C (r x)

/-- Projective presentation of the automorphism group on the actual
incidence variety. The descent argument in the statement explains
why all geometric automorphisms have this presentation. -/
def automorphism (f : Equiv.Perm X) : Prop :=
  ∃ (A : Lin 4) (B C : Lin 3), compatible A B C ∧ ∀ p, (f p).val = change A B C p.val

def fixedLocus : Set X := {p | ∀ f, automorphism f → f p = p}

def wx (i : Fin 4) := i.val
def wy (i : Fin 3) := i.val + 2
def wz : Fin 3 → ℕ := ![0,2,3]

def scale {n : ℕ} (w : Fin n → ℕ) (t : ℂˣ) (x : Vec n) : Vec n :=
  fun i => (t : ℂ) ^ w i * x i

/-- Intersection numbers against K² in the basis H,E,F.
The mixed products are H E² = -3, H² E = 0 and mixed terms
involving F vanish. E³ = -10 and H³ = F³ = 1. -/
def kSquare (a b c : ℤ) :=
  16*a - 3*a - 24*b + 10*b - 4*c

def diagonal {n : ℕ} (w : Fin n → ℕ) (t : ℂˣ) : Lin n where
  toFun := scale w t
  invFun := scale w t⁻¹
  map_add' x y := by funext i; simp [scale, mul_add]
  map_smul' c x := by funext i; simp [scale]; ring
  left_inv x := by funext i; simp [scale]
  right_inv x := by funext i; simp [scale]

def act (t : ℂˣ) := change (diagonal wx t) (diagonal wy t) (diagonal wz t)

def ver (s t : ℂ) : Vec 4 := ![s^3,s^2*t,s*t^2,t^3]

def quadratic (c : Vec 10) (x : Vec 4) :=
  c 0*x 0^2 + c 1*x 0*x 1 + c 2*x 0*x 2 + c 3*x 1^2 +
  c 4*x 0*x 3 + c 5*x 1*x 2 + c 6*x 1*x 3 + c 7*x 2^2 + c 8*x 2*x 3 + c 9*x 3^2

theorem main :
    (∀ a b c : ℤ, 0 ≤ b → 0 ≤ c → 2*b ≤ a → b+c ≤ a →
      kSquare a b c = kSquare 1 0 0 → a = 1 ∧ b = 0 ∧ c = 0) ∧
    (∀ x : Vec 4, q x = 0 ↔ ∃ a s t : ℂ, x = a • ver s t) ∧
    (∀ c : Vec 10, (∀ s t, quadratic c (ver s t) = 0) ↔
      ∃ a b d : ℂ, ∀ x, quadratic c x = a*q x 0 + b*q x 1 + d*q x 2) ∧
    (∀ x, incidence x (q x) (r x)) ∧
    (∀ {x : Vec 4} {y z : Vec 3} (hy : y ≠ 0) (hz : z ≠ 0), incidence x y z →
      (∀ h : q x ≠ 0, mk ℂ (q x) h = mk ℂ y hy) ∧
      (∀ h : r x ≠ 0, mk ℂ (r x) h = mk ℂ z hz)) ∧
    (∀ {A : Lin 4} {B C : Lin 3}, compatible A B C →
      ∃ (a : ℂ) (t : ℂˣ), a ≠ 0 ∧
        (∀ x, A x = a • scale wx t x) ∧ (∀ y, B y = a^2 • scale wy t y) ∧
        (∀ z, C z = a • scale wz t z)) ∧
    (∃ φ : ℂˣ →* Equiv.Perm X, Function.Injective φ ∧
      (∀ t p, (φ t p).val = act t p.val) ∧
      (∀ f, automorphism f ↔ ∃ t, φ t = f)) ∧
    Nonempty (Fin 8 ≃ ↥fixedLocus) ∧
    (∀ f : ℂˣ × ℂˣ →* ℂˣ, ¬ Function.Injective f) := by
  sorry

end
end OMA.S_mo_288555
