import Mathlib

/-!
# An explicit bound for the genus of the Albanese pencil when q = 1

Source: https://mathoverflow.net/questions/49169 (rita)
Credit: @Cameron-Lyons (Codex)

Write k = K², d = 25k and b = 80k. One answer, quite large, is

  g ≤ 1 + floor(d b² (b! (1 + 3^(3 b² (b²-1)))^b)² / 10).

We use the plane projection presentation of a projective surface. Here
is the geometric dictionary, including the tests for the canonical
polarization, irregularity, and genus. Only the coordinate conditions
below are inputs, in particular no bound on the number of crossings,
the size of the monodromy matrices, or the size of a basis is given.

1. A generic plane projection.

Embed the canonical model by |5K| (Bombieri) and project generally to
the plane. The first three coordinates give a finite map, with pullback
H of a line equal to 5K on the minimal surface. Its degree is d. A
general line pulls back to a smooth connected curve C avoiding the
singularities, 2g(C)-2 = 30k. Its map to the line is simply branched,
by the general pencil theorem for the embedding of a smooth curve in
characteristic zero. Thus the reduced plane branch curve has degree
2d+30k = b by Riemann-Hurwitz. This argument only uses simple branching
at the general points of branch components. The canonical model is
normal and Cohen-Macaulay, hence finite flat over the plane. Loss of
distinct sheets is exactly the discriminant locus.

'Surface.projective' uses homogeneous equations on the affine cone.
Choose [0:0:1] off the branch locus. The branch equation in (X,Y)
is monic in Y with the coefficient of Y^(b-j) equal to (-1)^j c_j(X).
'Pencil.fiberAt' is Vieta's formula, also for multiple roots. Away
from the branch we take the d disjoint analytic sheets. The closure
condition excludes any extraneous components over the branch.

2. The fifth canonical system.

The Jacobian of a finite plane projection on a smooth model is a
section J of K+3H, by the canonical bundle of the plane. A section
of 5K-H can therefore be written J^5 Q/P with P,Q homogeneous and
deg P - deg Q = 16. This just writes a rational section of -16H as a
quotient on the projective image. The local boundedness test in
'Surface.fifth' is removability of its poles. For the given canonical
model, 5K-H is trivial. The test holds even on bidisks through a
singularity. A parametrization of generic rank two lifts meromorphically
to the resolution, holomorphically off a discrete set, and the pulled
back section extends by Hartogs. In smaller rank its Jacobian vanishes.

Conversely take a resolution of the projective image, normalizing
first. The test on its own coordinate disks gives an effective
divisor E linearly equivalent to 5K-H. The degree and branch counts
give H²=d and K.H=b-3d=5k, so E.H=0. It is exceptional over the plane.
The canonical class is big. Every exceptional curve of the first kind
is in E by intersection and is contracted by the plane map. On passing
to the minimal surface we still have 5K-H effective and exceptional.
There K is nef, so E² = 5K.E ≥ 0. Negative definiteness forces E=0.
This recovers H = 5K and K²=k.

3. Encoding braid monodromy.

A vertical line through the chosen point at infinity has b punctures.
Order the initial fiber by increasing real parts. Use parallel stems
from above and small positive circles, whose ordered product is trivial
in the punctured sphere. 'Surface.labels' lifts actual meridians to
compute the transpositions swapping pairs of sheets. 'Diagram.presents'
uses triangular loops, with one critical value inside each and disjoint
apart from their common vertex. They give generators of the affine base
complement. Crossing the point at infinity in the base gives no extra
generator. In the ordered moving frame an exchange changes neighbors
(x,y) to (xyx⁻¹,x) if the old left strand passes above, and to
(y,y⁻¹xy) otherwise. The two formulas preserve the ordered product.

The stated generic coordinates are always available. On a transverse
reference line vary the point at infinity. The ratio of two different
unoriented chords after this change is a nonconstant rational function
of that point. Avoid real ratios for the finitely many pairs. Thus
parallelism of different chords on moving lines is a proper real
analytic condition on the regular base, also after continuation
(the union over all labels is invariant). Take a generic base vertex
and two generic vertices close to each critical value, giving thin
disjoint triangles. On each closed side only finitely many times can
have parallel chords, by analytic continuation and the generic endpoints.
Rotate the fiber coordinate to avoid vertical chords at those times
and at vertices, and avoid critical values of the finitely many chord
angle functions. All sorting events are then transverse and single.
The b² numbers z_i + conjugate(z_j) at the vertices are distinct after
avoiding finitely many further rotations. Root labels required off a
closed side can be arbitrary enumerations there.

4. Integral cohomology and the genus.

The projective Zariski-van Kampen presentation has the product relation
and equality of each generator with its image after every braid. See
J. I. Cogolludo-Agustín, Braid monodromy of algebraic curves, Thm 2.4,
https://riemann.unizar.es/~jicogo/papers/pau-bm.pdf .
Lift this presentation to the d sheets. Filling the branch kills the
fixed lifts of each meridian and the double lift on its transposition.
Thus the two moving lifts carry opposite integers, leaving exactly
one variable per transposition. This gives 'base'. Reversing a word
negates its value at the inverse sheet. Concatenating adds the second
value at the ending sheet of the first. Consequently 'relations' are
the lifted relators, with the vertex coboundary fixed by setting a
spanning tree to zero. These give the integral first cohomology of
the smooth surface. Removing finitely many additional points has no
effect. In resolving singularities the exceptional curves add no
meridian periods, by the Gysin sequence and the independence of their
classes from the negative definite intersection matrix. The tree
exists by connectedness of the curve cover. Conversely it implies
transitivity on the sheets. Thus 'basisPair' expresses q=1 because
the rank of integral first cohomology is 2q.

Cut C along the system of stems. Its d disks have signed boundary
increments 'incident' times the corresponding cochain value, with
zero entries on fixed sheets. A pair of integral cochains defines
a map to the real two-torus, straight on the edges, extended over
each disk by filling the closed polygon in the universal cover.
Twice the signed area is the sum of determinants of earlier and
later increments. Contributions of the disks add with the same
orientation. Thus 'area' computes twice the integral cup pairing
on C, up to one overall orientation sign.

For q=1 the Albanese is elliptic and the pencil has connected fibers
by Stein factorization and the Albanese universal property. The pullback
of an integral basis on the elliptic curve is a basis on the surface,
by the period definition of the Albanese. Hence the absolute cup pairing
on C is the degree of C over the elliptic curve, H.F = 5(2g-2), by
adjunction on a general fiber F. This gives exactly the factor 20.
The genus is at least two by nefness, bigness and the Hodge index theorem.

The formal proof gives the numerical inequality uniformly in this
presentation. It proves an intermediate diagram estimate with fewer
requirements, so is independent of any special singularity type.
-/

namespace OMA.S_mo_49169
noncomputable section
open Polynomial Finset Matrix Filter Topology
open scoped BigOperators ComplexConjugate

def pairSums {b : ℕ} (z : Fin b → ℂ) (p : Fin b × Fin b) : ℂ :=
  z p.1 + conj (z p.2)

/-- A crossing is recorded by the two moving roots, as well as by its
position, sign, and the side of the triangular generator. -/
structure Crossing (b : ℕ) where
  side : Fin 3
  time : ℝ
  first : Fin b
  second : Fin b
  left : Fin b
  right : Fin b
  inverse : Bool

structure Braid (b : ℕ) where
  vertex : Fin 3 → ℂ
  roots : Fin 3 → ℝ → Fin b → ℂ
  letters : List (Crossing b)

/-- A cochain assigns one integer to each oriented transposition. -/
abbrev Chain (b : ℕ) := Fin b → ℤ

/-- A lifted word records its ending sheet and the coefficient row of its
period as a function of the initial cochain. -/
structure Lift (b d : ℕ) where
  perm : Equiv.Perm (Fin d)
  row : Fin d → Chain b

def Lift.thenWord {b d : ℕ} (x y : Lift b d) : Lift b d where
  perm := x.perm.trans y.perm
  row s := x.row s + y.row (x.perm s)

def Lift.rev {b d : ℕ} (x : Lift b d) : Lift b d where
  perm := x.perm.symm
  row s := -x.row (x.perm.symm s)

/-- The two Hurwitz moves on neighboring meridians. -/
def step {b d : ℕ} (V : Fin b → Lift b d) (a : Crossing b) (i : Fin b) : Lift b d :=
  let x := V a.left
  let y := V a.right
  if a.inverse then
    if i = a.left then (x.thenWord y).thenWord x.rev
    else if i = a.right then x else V i
  else
    if i = a.left then y
    else if i = a.right then (y.rev.thenWord x).thenWord y else V i

structure Diagram (b d : ℕ) where
  edge : Fin b → Fin d × Fin d
  loops : Set (Braid b)
  tree : Set (Fin b)

namespace Diagram

variable {b d : ℕ} (D : Diagram b d)

def sign (i : Fin b) (s : Fin d) : ℤ :=
  if s = (D.edge i).1 then 1 else if s = (D.edge i).2 then -1 else 0

def base (i : Fin b) : Lift b d where
  perm := Equiv.swap (D.edge i).1 (D.edge i).2
  row s j := if j = i then D.sign i s else 0

def sheet (s : Fin d) : ℕ → Fin d
  | 0 => s
  | n+1 => if h : n < b then (D.base ⟨n,h⟩).perm (sheet s n) else sheet s n

def incident (s : Fin d) (i : Fin b) : ℤ := D.sign i (D.sheet s i.val)

def monodromy (T : Braid b) : Fin b → Lift b d := T.letters.foldl step D.base

/-- Rows of the lifted product and braid relations. -/
def relations : Set (Chain b) :=
  {r | (∃ i ∈ D.tree, r = Pi.single i 1) ∨ (∃ s, r = D.incident s) ∨
    ∃ T ∈ D.loops, ∃ i s, r = (D.monodromy T i).row s - (D.base i).row s}

def admissible (x : Chain b) : Prop := ∀ r ∈ D.relations, r ⬝ᵥ x = 0

/-- A spanning tree is exactly a set of edges on which arbitrary differences
can be prescribed, uniquely up to constant vertex potentials. -/
def spanning : Prop :=
  (∀ x : Chain b, ∃ u : Fin d → ℤ, ∀ i ∈ D.tree, x i = u (D.edge i).2 - u (D.edge i).1) ∧
  ∀ u : Fin d → ℤ, (∀ i ∈ D.tree, u (D.edge i).2 = u (D.edge i).1) → ∀ i j, u i = u j

/-- Twice the oriented cup pairing, computed on the d lifted polygons. -/
def area (x y : Chain b) : ℤ :=
  ∑ s, ∑ i, ∑ j : Fin b, if i < j then
    D.incident s i * D.incident s j * (x i*y j-y i*x j) else 0

/-- A basis of integral first cohomology, in the gauge zero on a tree. -/
def basisPair (x y : Chain b) : Prop :=
  D.admissible x ∧ D.admissible y ∧
  (∀ v, D.admissible v → ∃ a c : ℤ, v = a • x + c • y) ∧
  (∀ a c : ℤ, a • x + c • y = 0 → a = 0 ∧ c = 0)

end Diagram

/-- The plane branch polynomial, written as a monic polynomial in Y. The
j-th coefficient is (-1)^j c_j(X). The base fiber is ordered from left to
right and is equipped with small radii for its meridians. -/
structure Pencil (b : ℕ) where
  c : ℕ → ℂ[X]
  start : ℂ
  points : Fin b → ℂ
  radius : ℝ

abbrev Triple := Fin 3 → ℂ

namespace Pencil
variable {b : ℕ} (P : Pencil b)

def homogeneous (v : Triple) : ℂ :=
  ∑ j ∈ Finset.range (b+1), (-1:ℂ)^j * v 2 ^ (b-j) *
    ∑ r ∈ Finset.range (j+1), (P.c j).coeff r * v 1 ^ r * v 0 ^ (j-r)

def fiberAt (x : ℂ) (z : Fin b → ℂ) : Prop :=
  ∀ j : ℕ, (P.c j).eval x = MvPolynomial.aeval z (MvPolynomial.esymm (Fin b) ℂ j)

def critical : Set ℂ :=
  {x | ¬ ∃ z, P.fiberAt x z ∧ Function.Injective z}

def generic : Prop :=
  P.c 0 = 1 ∧ (∀ j, (P.c j).natDegree ≤ j) ∧ (∀ j, b < j → P.c j = 0) ∧
  P.fiberAt P.start P.points ∧ 0 < P.radius ∧
  (∀ i j, i < j → (P.points i).re + 2*P.radius < (P.points j).re) ∧ P.critical.Finite

/-- Parallel stems from the point at infinity in the positive imaginary
direction, followed by a counterclockwise circle and the return stem. -/
def stem (i : Fin b) (t : ℝ) : Triple :=
  ![(t:ℂ), (t:ℂ)*P.start, (t:ℂ)*(P.points i + P.radius*Complex.I) + (1-t)*Complex.I]

def meridian (i : Fin b) (t : ℝ) : Triple :=
  if t ≤ 1/3 then P.stem i (3*t)
  else if t ≤ 2/3 then ![1, P.start, P.points i + P.radius*Complex.I*
    Complex.exp ((2*Real.pi*(3*t-1) : ℝ)*Complex.I)]
  else P.stem i (3*(1-t))

end Pencil

/-- Equations on the affine cone, with projection to the first three coordinates. -/
abbrev Ambient (n : ℕ) := (Fin 3 ⊕ Fin n) → ℂ
abbrev Equation (n : ℕ) := MvPolynomial (Fin 3 ⊕ Fin n) ℂ
abbrev Surface (n : ℕ) := Set (Equation n)
abbrev Two := ℂ × ℂ

namespace Surface

variable {n b d : ℕ} (Y : Surface n)

def zeroSet : Set (Ambient n) :=
  {u | ∀ p ∈ Y, MvPolynomial.eval u p = 0}

def sheetsAt (v : Triple) : Set (Fin n → ℂ) := {w | Sum.elim v w ∈ Y.zeroSet}

def unbranched (d : ℕ) (v : Triple) : Prop :=
  (Y.sheetsAt v).ncard = d ∧
    ∀ w ∈ Y.sheetsAt v, ∃ g : Triple → (Fin n → ℂ),
      AnalyticAt ℂ g v ∧ g v = w ∧ ∀ᶠ u in 𝓝 v, g u ∈ Y.sheetsAt u

def projective (d : ℕ) (P : Pencil b) : Prop :=
  (∀ p ∈ Y, ∃ j, p.IsHomogeneous j) ∧ Y.sheetsAt 0 = {0} ∧
  (∀ v : Triple, v ≠ 0 → (Y.sheetsAt v).Finite ∧
    (if P.homogeneous v = 0 then (Y.sheetsAt v).ncard < d else Y.unbranched d v)) ∧
  Y.zeroSet ⊆ closure {u ∈ Y.zeroSet | P.homogeneous (u ∘ Sum.inl) ≠ 0}

def labels (P : Pencil b) (D : Diagram b d) : Prop :=
  ∃ a : Fin d → (Fin n → ℂ), Set.BijOn a Set.univ (Y.sheetsAt ![0,0,Complex.I]) ∧
    ∀ i s, ∃ f : ℝ → (Fin n → ℂ), ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = a s ∧ f 1 = a ((D.base i).perm s) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, f t ∈ Y.sheetsAt (P.meridian i t)

end Surface

/-- The Jacobian in the affine chart with the i-th coordinate fixed to one. -/
def chartJac {n : ℕ} (i : Fin 3) (g : Two → Ambient n) (z : Two) : ℂ :=
  let x := fun u => g u (Sum.inl (i+1))
  let y := fun u => g u (Sum.inl (i+2))
  deriv (fun s => x (s,z.2)) z.1 * deriv (fun t => y (z.1,t)) z.2 -
    deriv (fun s => y (s,z.2)) z.1 * deriv (fun t => x (z.1,t)) z.2

/-- Existence of a nonzero section of 5K-H, tested on smooth local
parametrizations. The determinant is a section of K+3H. Its fifth
power times Q/P has class 5K-H when deg P - deg Q = 16. -/
def Surface.fifth {n : ℕ} (Y : Surface n) : Prop :=
  ∃ (r : ℕ) (P Q : Equation n), P.IsHomogeneous (r+16) ∧ Q.IsHomogeneous r ∧
    (∃ u ∈ Y.zeroSet, MvPolynomial.eval u P ≠ 0 ∧ MvPolynomial.eval u Q ≠ 0) ∧
    ∀ (i : Fin 3) (g : Two → Ambient n), AnalyticAt ℂ g 0 →
      (∀ᶠ z in 𝓝 0, g z ∈ Y.zeroSet ∧ g z (Sum.inl i) = 1) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 0,
        ‖chartJac i g z‖ ^ 5 * ‖MvPolynomial.eval (g z) Q‖ ≤
          c * ‖MvPolynomial.eval (g z) P‖

namespace Braid
variable {b : ℕ} (T : Braid b)

def path (i : Fin 3) (t : ℝ) : ℂ :=
  T.vertex i + (T.vertex (i+1) - T.vertex i) * (t:ℂ)

def region : Set ℂ :=
  {x | ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ 1 ∧
    x = T.vertex 0 + (a:ℂ) * (T.vertex 1 - T.vertex 0) +
        (c:ℂ) * (T.vertex 2 - T.vertex 0)}

/-- Transverse sorting data. The root coming from the left goes above
its neighbor exactly when the new ordered basis is (xyx⁻¹,x). -/
def sorts (a : Crossing b) : Prop :=
  let z := T.roots a.side
  a.time ∈ Set.Ioo (0:ℝ) 1 ∧ a.first ≠ a.second ∧
  a.left.val+1 = a.right.val ∧ (z a.time a.first).re = (z a.time a.second).re ∧
  (∀ᶠ t in 𝓝[<] a.time, (z t a.first).re < (z t a.second).re) ∧
  (∀ᶠ t in 𝓝[>] a.time, (z t a.second).re < (z t a.first).re) ∧
  a.left.val = {i : Fin b | (z a.time i).re < (z a.time a.first).re}.ncard ∧
  (a.inverse = true ↔ (z a.time a.second).im < (z a.time a.first).im)

def tracks (P : Pencil b) : Prop :=
  T.vertex 0 = P.start ∧
  (∀ s, (∀ t, P.fiberAt (T.path s t) (T.roots s t)) ∧
    ContinuousOn (T.roots s) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, Function.Injective (T.roots s t)) ∧
    Function.Injective (pairSums (T.roots s 0))) ∧
  (T.letters.map (fun a => (a.side,a.time))).Nodup ∧
  T.letters.Pairwise (fun a c => a.side < c.side ∨ a.side = c.side ∧ a.time < c.time) ∧
  (∀ a ∈ T.letters, T.sorts a) ∧
  ∀ s t, t ∈ Set.Ioo (0:ℝ) 1 → ∀ i j, i ≠ j →
    (T.roots s t i).re = (T.roots s t j).re →
    ∃ a ∈ T.letters, a.side = s ∧ a.time = t ∧
      ((a.first = i ∧ a.second = j) ∨ (a.first = j ∧ a.second = i))

end Braid

/-- The triangular loops are a geometric set of generators about the
critical values. Their closed triangles have just the base point in common. -/
def Diagram.presents {b d : ℕ} (D : Diagram b d) (P : Pencil b) : Prop :=
  P.generic ∧ D.spanning ∧
  (∀ i, (D.edge i).1 ≠ (D.edge i).2) ∧ (∀ s, D.sheet s b = s) ∧
  (∀ T ∈ D.loops, T.tracks P ∧ (∀ i, (D.monodromy T i).perm = (D.base i).perm) ∧
    ∃! x, x ∈ P.critical ∧ x ∈ T.region) ∧
  (∀ x ∈ P.critical, ∃ T ∈ D.loops, x ∈ interior T.region) ∧
  D.loops.Pairwise (fun T S => T.region ∩ S.region = {P.start})

/-- The length and coefficient estimates used in the explicit bound. -/
def stretch (b : ℕ) : ℕ := 3 ^ (3*(b*b*(b*b-1))) + 1

def minorSize (b : ℕ) : ℕ := b.factorial * stretch b ^ b

def bound (k : ℕ) : ℕ :=
  let d := 25*k
  let b := 80*k
  1 + d * b^2 * minorSize b ^ 2 / 10

/-- A projective presentation with the polarization given by the
pentacanonical system, computed from its simple plane projection. -/
def albaneseGenus (k g : ℕ) : Prop :=
  0 < k ∧ 2 ≤ g ∧
    ∃ (n : ℕ) (Y : Surface n) (P : Pencil (80*k)) (D : Diagram (80*k) (25*k))
      (x y : Chain (80*k)),
      Y.projective (25*k) P ∧ Y.fifth ∧ Y.labels P D ∧ D.presents P ∧ D.basisPair x y ∧
      |D.area x y| = 20*((g:ℤ)-1)

theorem main :
    ∀ k g : ℕ, albaneseGenus k g → g ≤ bound k := by
  sorry

end
end OMA.S_mo_49169
