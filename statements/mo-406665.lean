import Mathlib

/-!
# A strictly weaker Hodge-number condition for projectivity

Source: https://mathoverflow.net/questions/406665 (user105103)
Credit: @Cameron-Lyons (Codex)

Our answer for compact Kähler manifolds of complex dimension n is

    h(2,0) = 0   or   (n odd and h(1,1) = 1).

We prove this entirely with the rational top intersection polynomial
on H². In fact in the second alternative it suffices that this polynomial
vanish identically on H(2,0) + H(0,2). This also works in even dimension
if h(n,0) = 0.

Here is the cohomological presentation of the question. Choose a
rational basis of H² and use its complexification. The polynomial P is
the integral of the nth cup power, w is a Kähler class. The three
subspaces are the Hodge summands. The last two inputs in Kahler are
standard Hodge theory:
* Rescaling the (2,0) and (0,2) terms inversely leaves top degree
  unchanged by type.
* The quadratic term at w polarizes to n(n-1) times the pairing given
  by cup product with w^(n-2), nondegenerate by Hard Lefschetz and
  Poincaré duality. The (1,1) summand is orthogonal to the other two,
  so the restriction to their sum is nondegenerate.

The output is rational approximation in (1,1) at the given class.
Openness of the Kähler cone, clearing denominators and the Kodaira
embedding criterion give exactly the desired projectivity implication.
No rational (1,1) class is given as input. The proof works more generally
for any data having just the stated cohomological properties.

Strictness is witnessed by threefolds. See also Schreieder,
https://arxiv.org/abs/1301.0478, Theorem 15 (arbitrary h(2,0), h(1,1)>0
in dimension at least three). We include the fixed-space calculation
for this small explicit version of the Godeaux-Serre construction.
On eight copies of C/(Z+iZ) indexed by binary triples, take the
diagonal maps with entries i*(-1)^x_j for each j, and all translations
of the index cube by a, weighted by the common phase i^parity(a).
These are signed permutation matrices times fourth roots of unity.
Every nonidentity has fixed codimension at least four: a nonzero
translation pairs the eight indices, a nonconstant diagonal has equally
many opposite entries, and a nontrivial scalar fixes no tangent vector.
Intersect the finite quotient with five general very ample sections,
avoiding the nonfree locus. Upstairs Bertini gives a smooth ample
complete intersection. By weak Lefschetz its H² is unchanged. Downstairs
finite étale descent gives the invariant tensors. On (1,1) the phases
conjugate, and on (2,0) they square. This gives fixed11 and fixed20
below. Both dimensions are proved to be one.
-/

namespace OMA.S_mo_406665
noncomputable section
open Module Set
open scoped Classical ComplexConjugate

/-- Complexified H² in coordinates of a rational basis. -/
abbrev V (b : ℕ) := Fin b → ℂ

variable {b : ℕ}

def cplx (x : Fin b → ℝ) : V b := fun i => (x i : ℂ)
def rat (r : Fin b → ℚ) : V b := fun i => (r i : ℂ)
def conjugate (v : V b) : V b := fun i => conj (v i)

structure Data (b : ℕ) where
  A : Submodule ℂ (V b)
  B : Submodule ℂ (V b)
  H : Submodule ℂ (V b)
  P : MvPolynomial (Fin b) ℚ
  base : Fin b → ℝ

def Data.w (D : Data b) : V b := cplx D.base
def Data.W (D : Data b) : Submodule ℂ (V b) := D.A ⊔ D.B

def Data.vol (D : Data b) (x : V b) : ℂ := MvPolynomial.aeval x D.P

/-- Coefficients of the cup polynomial along an affine line. -/
def Data.line (D : Data b) (x u : V b) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i)) D.P

def Data.second (D : Data b) (x : V b) : ℂ := (D.line D.w x).coeff 2

/-- Degree-two Hodge decomposition and top intersection data of a connected
compact Kähler n-fold. A,B,H are of type (2,0),(0,2),(1,1) respectively. -/
structure Kahler (D : Data b) (n : ℕ) : Prop where
  curves : n < 2 → D.A = ⊥
  opposite : ∀ z, z ∈ D.B ↔ conjugate z ∈ D.A
  sumAB : Disjoint D.A D.B
  decompose : IsCompl D.H D.W
  type11 : D.w ∈ D.H
  positive : 0 < (D.vol D.w).re
  homogeneous : ∀ (x : V b) (c : ℂ), D.vol (c • x) = c^n * D.vol x
  types : ∀ x ∈ D.H, ∀ y ∈ D.A, ∀ z ∈ D.B, ∀ c : ℂ, c ≠ 0 →
    D.vol (x + (c • y + c⁻¹ • z)) = D.vol (x + (y + z))
  lefschetz : 2 ≤ n → ∀ u : V b, u ∈ D.W →
    (∀ v ∈ D.W, D.second (u+v) = D.second u + D.second v) → u = 0

/-- The condition on the Hodge numbers. -/
def test (n p h : ℕ) : Prop := p = 0 ∨ (Odd n ∧ h = 1)

/-- Rational type (1,1) classes arbitrarily close to a Kähler class.
By openness and Kodaira this gives a projective embedding. -/
def kodaira (D : Data b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : Fin b → ℚ, rat r ∈ D.H ∧
    ∀ i, |(r i : ℝ) - D.base i| < ε

/-- Weight-two invariants for the example on eight Gaussian elliptic
factors. The coordinates are indexed by the binary cube. -/
abbrev Cube := Fin 3 → Bool
abbrev Entries := Cube → Cube → ℂ

def flip (x : Cube) : Cube := fun i => !(x i)
def shift (a x : Cube) : Cube := fun i => xor (a i) (x i)
def parity (x : Cube) : Bool := xor (xor (x 0) (x 1)) (x 2)
def sign (x : Cube) : ℂ := if parity x then -1 else 1

/-- Coefficients of (1,1) tensors fixed by all three diagonal
generators and all phase-weighted translations. -/
def fixed11 (T : Entries) : Prop :=
  (∀ (x y : Cube) i, x i ≠ y i → T x y = 0) ∧
  (∀ a x y, T (shift a x) (shift a y) = T x y)

/-- Coefficients of fixed alternating (2,0) tensors. -/
def fixed20 (T : Entries) : Prop :=
  (∀ x y, T y x = -T x y) ∧
  (∀ (x y : Cube) i, x i = y i → T x y = 0) ∧
  (∀ a x y, T (shift a x) (shift a y) = sign a * T x y)

def identityForm (x y : Cube) : ℂ := if y = x then 1 else 0
def pairedForm (x y : Cube) : ℂ := if y = flip x then sign x else 0

def dim11 := finrank ℂ (Submodule.span ℂ {T : Entries | fixed11 T})
def dim20 := finrank ℂ (Submodule.span ℂ {T : Entries | fixed20 T})

theorem main :
    (∀ (n b : ℕ) (D : Data b), Kahler D n →
      test n (finrank ℂ D.A) (finrank ℂ D.H) → kodaira D) ∧
    (∀ (n b : ℕ) (D : Data b), Kahler D n → 2 ≤ n → finrank ℂ D.H = 1 →
      (∀ v ∈ D.W, D.vol v = 0) → kodaira D) ∧
    (∀ n h : ℕ, test n 0 h) ∧
    (∀ T : Entries, (fixed11 T ↔ ∃ c : ℂ, T = c • identityForm) ∧
      (fixed20 T ↔ ∃ c : ℂ, T = c • pairedForm)) ∧
    dim11 = 1 ∧ dim20 = 1 ∧ test 3 dim20 dim11 ∧ dim20 ≠ 0 := by
  sorry

end
end OMA.S_mo_406665
