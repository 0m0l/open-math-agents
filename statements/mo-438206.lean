import Mathlib

/-!
# A simple four-polytope whose algebra cannot be a complex cohomology ring

Source: https://mathoverflow.net/questions/438206 (asv)
Credit: @Cameron-Lyons (Codex)

Yes. Even the multiplication H² × H² → H⁴ of the example has no rational
form after arbitrary complex changes of basis. By change of coefficients
every smooth projective complex manifold has such a form, namely the
rational cup product in rational bases. This extra constraint obstructs
even graded complex algebra isomorphism, without prescribing its effect
on any polarization, real structure or distinguished generators.

Use the combinatorial algebra of a simple polytope, as in Timorin,
https://doi.org/10.1070/rm1999v054n02ABEH000134 . Take t = √2 and
the four-polytope with the following inequalities in p,q,r,s:
  0 ≤ p ≤ 3/2 + r + s,      0 ≤ q ≤ 2−t + 2r + 2(t−1)s,
  0 ≤ r ≤ 1 + 2s,            0 ≤ s ≤ 1.
Widths are strictly positive throughout. Taking the fraction along each
interval, in reverse order, identifies its face incidences with the
four-cube. Every choice of endpoints gives a vertex, with independent
active normals by triangularity. Facets below checks the coordinate
parametrization, the opposite pairs and the support class.

For clarity, here is the identification with the standard face-ring
presentation modulo the linear relations of the normal fan. Use the
displayed normals without rescaling. If x,y,R,S denote the four upper
facets, the lower ones are x,y,R−x−2y,S−x−2(t−1)y−2R by the normals.
The only minimal nonfaces are opposite pairs. Put
  u = R − x/2 − y,        v = S − x − t y − u.
Their relations become exactly
  x²=y²=0,   u²=xy,   v²=(1+2t)xy + 2xu + 2t·yu.
Conversely these imply the original relations. The four successive
relations are monic quadratics in new variables. Division by them gives
the squarefree basis, with dimensions 1,4,6,4,1. The support class is
(3/2)x+(2−t)y+R+S=3x+3y+2u+v. Normalize the top monomial xyuv=xyRS
to integrate to 1, positive since the upper facets meet in a vertex.

Below is the complete multiplication in this basis. Degrees 0 and 4
are scalar, degrees 1 and 3 are four-tuples in mutually dual bases.
Degree 2 consists of six-tuples paired by complementary monomials.
The unit acts by scalars and products above degree four vanish. These
are all the positive products: cup, times, dot4 and pair, with reversed
products defined by symmetry. GradedLaws checks the nontrivial
associativity identities. We verify the three Hodge properties directly
without invoking a Hodge theorem for nonrational polytopes.

In these coordinates Duality is perfection of the two complementary
pairings. Lefschetz checks the maps out of degrees 0 and 1 by pairing
with the dual degrees. The degree 2 map is the identity. Relations tests
the signs on the real primitive spaces, equivalently the Hermitian
signs after complexification since the bigrading is diagonal. In degree
1 primitivity means annihilation by L³, and in degree 2 it means
annihilation by L, tested by pairing against degree 1.
-/

namespace OMA.S_mo_438206
noncomputable section
open Module
open scoped Classical

/-- Squarefree monomials in (x,y,u,v), in degrees 1 and 2.
A degree i here has bidegree (i,i) and total degree 2i. -/
abbrev D (K : Type) := K × K × K × K
abbrev T (K : Type) := K × K × K
abbrev E (K : Type) := T K × T K

variable {K : Type} [CommRing K]

def X : D K := (1,0,0,0)
def Y : D K := (0,1,0,0)
def U : D K := (0,0,1,0)
def V : D K := (0,0,0,1)

/-- Cup product in the ordered basis (xy,xu,yu,uv,yv,xv).
The squares are 0,0,xy,(1+2t)xy+2xu+2t·yu. -/
def cup (t : K) (a b : D K) : E K :=
  ((a.1*b.2.1+a.2.1*b.1+a.2.2.1*b.2.2.1+(1+2*t)*a.2.2.2*b.2.2.2,
    a.1*b.2.2.1+a.2.2.1*b.1+2*a.2.2.2*b.2.2.2,
    a.2.1*b.2.2.1+a.2.2.1*b.2.1+2*t*a.2.2.2*b.2.2.2),
   (a.2.2.1*b.2.2.2+a.2.2.2*b.2.2.1,
    a.2.1*b.2.2.2+a.2.2.2*b.2.1,a.1*b.2.2.2+a.2.2.2*b.1))

/-- Integration is coefficient of xyuv. -/
def dot3 (a b : T K) : K := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def pair (a b : E K) : K := dot3 a.1 b.2 + dot3 a.2 b.1

/-- Degree three is in the basis dual to (x,y,u,v). -/
def dot4 (a b : D K) : K :=
  a.1*b.1+a.2.1*b.2.1+a.2.2.1*b.2.2.1+a.2.2.2*b.2.2.2

def times (t : K) (a : D K) (z : E K) : D K :=
  (pair (cup t X a) z,pair (cup t Y a) z,pair (cup t U a) z,pair (cup t V a) z)

/-- These are all the nonconstant products through the top degree.
The other pieces are K in degrees 0 and 4 and zero elsewhere. -/
def GradedLaws (t : K) : Prop :=
  (∀ a b, cup t a b = cup t b a) ∧
  (∀ a b c, cup t (a+b) c = cup t a c + cup t b c) ∧
  (∀ (r : K) a b, cup t (r • a) b = r • cup t a b) ∧
  (∀ a b : E K, pair a b = pair b a) ∧
  (∀ a b c, times t a (cup t b c) = times t c (cup t a b)) ∧
  (∀ a b z, dot4 a (times t b z) = pair (cup t a b) z)

def Duality (K : Type) [CommRing K] : Prop :=
  (∀ a : D K, (∀ b, dot4 a b = 0) → a = 0) ∧
  (∀ a : E K, (∀ b, pair a b = 0) → a = 0)

/-- Support numbers in the shifted basis of the four-cube. -/
def L : D ℝ := (3,3,2,1)

def q (t : ℝ) (a b : D ℝ) : ℝ := pair (cup t L a) (cup t L b)

def Lefschetz (t : ℝ) : Prop :=
  q t L L ≠ 0 ∧ ∀ a, (∀ b, q t a b = 0) → a = 0

/-- Real primitive forms in degrees 0,1,2. All Hodge summands are diagonal. -/
def Relations (t : ℝ) : Prop :=
  0 < q t L L ∧
  (∀ a : D ℝ, q t a L = 0 → a ≠ 0 → q t a a < 0) ∧
  (∀ z : E ℝ, (∀ a, pair z (cup t L a) = 0) → z ≠ 0 → 0 < pair z z)

/-- Rational structure constants for the complex cup product in
arbitrary, independently chosen bases in total degrees two and four. -/
def RationalTable (t : ℂ) : Prop :=
  ∃ (e : D ℂ ≃ₗ[ℂ] (Fin 4 → ℂ)) (f : E ℂ ≃ₗ[ℂ] (Fin 6 → ℂ))
    (c : Fin 4 → Fin 4 → Fin 6 → ℚ), ∀ a b k,
      f (cup t a b) k = ∑ i, ∑ j, e a i * e b j * (c i j k : ℂ)

/-- Affine widths in the four ordinary coordinates p,q,r,s. -/
def widths (t : ℝ) (p : D ℝ) : D ℝ :=
  (3/2+p.2.2.1+p.2.2.2, 2-t+2*p.2.2.1+2*(t-1)*p.2.2.2, 1+2*p.2.2.2, 1)

def body (t : ℝ) := {p : D ℝ | 0 ≤ p ∧ p ≤ widths t p}

def chart (t : ℝ) (z : D ℝ) : D ℝ :=
  let r := z.2.2.1*(1+2*z.2.2.2)
  (z.1*(3/2+r+z.2.2.2),z.2.1*(2-t+2*r+2*(t-1)*z.2.2.2),r,z.2.2.2)

/-- Facet classes attached to the upper r and s inequalities.
The lower facets are obtained by the four normal relations. -/
def Rtop : D ℝ := U + ((1:ℝ)/2) • X + Y
def Stop (t : ℝ) : D ℝ := V + U + X + t • Y

/-- The normalized coordinates run over the closed cube, with precisely
the same endpoint incidences. The four pairs of opposite facets have
product zero, and the support vector has class L. -/
def Facets (t : ℝ) : Prop :=
  (∀ p ∈ body t, ∀ b : D ℝ, b * widths t p = 0 → b = 0) ∧
  (∀ z ∈ Set.Icc (0 : D ℝ) 1, chart t z ∈ body t ∧ chart t z = z * widths t (chart t z)) ∧
  (∀ p ∈ body t, ∃! z ∈ Set.Icc (0 : D ℝ) 1, chart t z = p) ∧
  cup t X X = 0 ∧ cup t Y Y = 0 ∧ cup t Rtop (Rtop-X-(2:ℝ) • Y) = 0 ∧
  cup t (Stop t) (Stop t-X-(2*(t-1)) • Y-(2:ℝ) • Rtop) = 0 ∧
  (3/2:ℝ) • X + (2-t) • Y + Rtop + Stop t = L

theorem main :
    ∃ t : ℝ, t = Real.sqrt 2 ∧ 1 < t ∧ t < 2 ∧
      Facets t ∧ GradedLaws t ∧ Duality ℝ ∧ GradedLaws (t : ℂ) ∧ Duality ℂ ∧
      Lefschetz t ∧ Relations t ∧ ¬ RationalTable (t : ℂ) := by
  sorry

end
end OMA.S_mo_438206
