import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Does the Albanese construction give a morphism on polarized moduli?

Source: https://mathoverflow.net/questions/446579 (divergent)
Credit: @Cameron-Lyons (Codex)

Over C the answer in general is no, even at the level of geometric
points. With fixed dimension of Pic⁰ and fixed type of the Lefschetz
pairing there is a natural positive answer. We give the explicit
coordinate, period and categorical formulation, including sufficient
hypotheses on a presentation of the coarse space.

1. The counterexamples use the tricanonical polarizations of products
of the smooth double covers Y_a in the charts below (a ≥ 1). The branch
points are the 2a+4 distinct roots of unity, so the covers are connected.
Under x ↦ 1/x the second coordinate changes by x^(-a-2). Thus the direct
image of the structure sheaf is O ⊕ O(-a-2), and the canonical bundle
is the pullback of O(a) by the double cover formula. Equivalently the
form dx/y has order a at each infinity and no other zero. This gives
the two monomial lists below. The two base charts are distinguished by
the pure powers in the homogeneous section coordinates. Recovery of x,y
in both charts gives a closed embedding by properness. The product map
uses Segre. By Künneth the section basis is a product and the basis of
one-forms a disjoint union. The latter counts the dimension of Alb by
Hodge theory. For any r we obtain r+1 different dimensions for one
Hilbert function. No single target A_{g,δ} can represent all of them.

2. Even on the fixed surface E × E a Hilbert function need not fix
the type. Take external products of O(aO), O(bO) on the elliptic curve
with the indicated Weierstrass equation. Sections are polynomials on
the affine complement of O, reduced to y-degree ≤ 1 with distinct pole
orders. Degrees ≥ 4 give embeddings. The Riemann form on Pic⁰ has
blocks b,a by the cup product formula. For a dividing b, the standard
dual type on Alb has blocks a,b. We prove pairwise nonisometry.

3. For a smooth projective complex variety of dimension n+1, the
integral form on H¹ given by integrating u ∧ v ∧ c₁(L)^n polarizes
Pic⁰ by hard Lefschetz and the Hodge–Riemann relations. It can also be
constructed using the pullbacks of the Jacobian polarizations of
complete intersections of n divisors in each of |kL| and |(k+1)L|.
Projection gives the two scalar multiples k^n and (k+1)^n. The third
clause recovers the form integrally from these two multiples.

4. Fix the type d of this form on the parameter space. In a basis of
elementary divisors, the Picard period plane is H^(1,0) and the dual
period plane is its annihilator. For d₁|...|d_g, take m=d₁d_g and
e_i=m/d_i in the corresponding blocks (reverse for increasing order).
See Birkenhake–Lange, https://arxiv.org/abs/math/0204260. The result
allows any positive integral m with e_i integral. It proves the
period-map construction, its compatibility with change of marking and
its descent to a unique morphism. It includes g=0 with m=1.

Here are sufficient geometric conditions for the categorical clause.
Use reduced complex varieties with O the complex point and a smooth
quasi-projective parameter atlas U carrying the polarized family, with
reduced isomorphism space R and coarse quotient π in the stated
universal sense. Equality of morphisms on R is detected on complex
points. Use analytic coordinate charts as tests. Polarized weight-one
variation gives locally lifted holomorphic Picard periods, related on
isomorphic fibers. For the Siegel modular variety A of the dual type,
classifies is Borel algebraicity of locally liftable holomorphic maps
from U into an arithmetic quotient of a bounded symmetric domain and
the usual period description of A(C). Those standard geometric inputs
are separate from the orbit calculation and descent proved here.
-/

namespace OMA.S_mo_446579
noncomputable section
open Set Module Filter
open scoped Classical ComplexConjugate Topology
open CategoryTheory

/-- The two base charts have coordinates (x,y) and (1/x, y/x^(a+2)).
The second equation also includes the two points above infinity. -/
def chart (a : ℕ) (infinity : Bool) (x y : ℂ) : Prop :=
  y^2 = if infinity then 1 - x^(2*a+4) else x^(2*a+4) - 1

/-- The two partial derivatives do not vanish together on either chart. -/
def smoothCharts (a : ℕ) : Prop :=
  ∀ (b : Bool) (x y : ℂ), chart a b x y →
    (2 : ℂ) * y ≠ 0 ∨ (↑(2*a+4) : ℂ) * x^(2*a+3) ≠ 0

/-- The even and odd monomials of a section of the pullback of O(k).
Use x^j for the first summand and y x^j for the second. -/
abbrev monomials (a k : ℕ) := Fin (k + 1) ⊕ Fin (k + 1 - (a + 2))

/-- Local sections on the respective base charts, after normalizing by
the nonvanishing pure power. -/
def sections (a k : ℕ) (x y : ℂ) : monomials a k → ℂ :=
  Sum.elim (fun j => x ^ j.val) (fun j => y * x ^ j.val)

/-- Values of the first derivatives on a tangent vector (u,v). -/
def jets (a k : ℕ) (x y u v : ℂ) : monomials a k → ℂ :=
  Sum.elim (fun j => j.val * x^(j.val-1) * u)
    (fun j => v * x^j.val + y * j.val * x^(j.val-1) * u)

/-- The tricanonical map recovers each pair of chart coordinates and
has injective differential, even before restricting to the curve. -/
def separates (a : ℕ) : Prop :=
  (∀ x y z w, sections a (3*a) x y = sections a (3*a) z w → x = z ∧ y = w) ∧
  (∀ x y u v, jets a (3*a) x y u v = 0 → u = 0 ∧ v = 0)

def productOK (p : ℕ × ℕ) : Prop :=
  ∀ a ∈ ({p.1, p.2} : Set ℕ), 0 < a ∧ smoothCharts a ∧ separates a

/-- Hilbert function of a tricanonically polarized product of two
double covers, and dimension of the Albanese from the one-forms. -/
def hilbert (p : ℕ × ℕ) (n : ℕ) : ℕ :=
  Fintype.card (monomials p.1 (3*p.1*n) × monomials p.2 (3*p.2*n))

def albDim (p : ℕ × ℕ) : ℕ :=
  Fintype.card (monomials p.1 p.1 ⊕ monomials p.2 p.2)

/-- On the elliptic curve y²=x³-x with origin O at infinity, pole orders
of x and y are 2 and 3. These are 1,x,... and y,xy,... of pole order ≤ k. -/
abbrev ellipticBasis (k : ℕ) := Fin (k / 2 + 1) ⊕ Fin ((k - 1) / 2)

def ellipticHilbert (p : ℕ × ℕ) (n : ℕ) : ℕ :=
  Fintype.card (ellipticBasis (p.1*n) × ellipticBasis (p.2*n))

variable {g : ℕ}

/-- Complexified lattice in an elementary-divisor basis. Each block
contains the two coordinates of a symplectic pair. -/
abbrev Space (g : ℕ) := Fin g → ℂ × ℂ

def integral (x : Space g) : Prop :=
  ∀ i, ∃ a b : ℤ, x i = ((a : ℂ), (b : ℂ))

def pairing (l x : Space g) : ℂ := ∑ i, ((l i).1 * (x i).1 + (l i).2 * (x i).2)

def pol (d : Fin g → ℕ) (x y : Space g) : ℂ :=
  ∑ i, (d i : ℂ) * ((x i).1 * (y i).2 - (x i).2 * (y i).1)

def bar (x : Space g) : Space g := fun i => (conj (x i).1, conj (x i).2)

/-- The polarized weight-one period domain. The first condition says
the plane is its own symplectic orthogonal, the second is positivity. -/
def riemann (d : Fin g → ℕ) (P : Submodule ℂ (Space g)) : Prop :=
  (∀ x, x ∈ P ↔ ∀ y ∈ P, pol d x y = 0) ∧
  (∀ x ∈ P, x ≠ 0 → 0 < (pol d (bar x) x).im)

abbrev Marked (d : Fin g → ℕ) := {P : Submodule ℂ (Space g) // riemann d P}

/-- A change of integral symplectic marking. -/
def related {d : Fin g → ℕ} (P Q : Marked d) : Prop :=
  ∃ U : Space g ≃ₗ[ℂ] Space g, (∀ x, integral x ↔ integral (U x)) ∧
    (∀ x y, pol d (U x) (U y) = pol d x y) ∧ (∀ x, x ∈ P.val ↔ U x ∈ Q.val)

abbrev Orbit (d : Fin g → ℕ) := Quot (related (d := d))

def forgetMark {d : Fin g → ℕ} (P : Marked d) : Orbit d := Quot.mk _ P

/-- Complex points of the dual abelian variety are described by the
annihilator of the period plane, in the dual integral basis. -/
def annihilator {d e : Fin g → ℕ} (P : Marked d) (Q : Marked e) : Prop :=
  ∀ l, l ∈ Q.val ↔ ∀ x ∈ P.val, pairing l x = 0

/-- Local analytic frames for a period map. W can be an analytic subset
of the coordinate space. The functions giving the frame extend locally. -/
def periodMap {d : Fin g → ℕ} {n : ℕ} (W : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → Orbit d) : Prop :=
  ∀ z ∈ W, ∃ b : (Fin n → ℂ) → Fin g → Space g,
    (∀ i, AnalyticAt ℂ (fun y => b y i) z) ∧
    ∀ᶠ y in 𝓝[W] z, ∃ P : Marked d, P.val = Submodule.span ℂ (range (b y)) ∧
      f y = forgetMark P

/-- Duality on the orbit spaces, including descent from arbitrary
presentations and preservation of locally lifted holomorphic families. -/
def realizesDual {d e : Fin g → ℕ} (D : Orbit d → Orbit e) : Prop :=
  (∀ P : Marked d, ∃ Q : Marked e, annihilator P Q ∧ D (forgetMark P) = forgetMark Q) ∧
  (∀ n (W : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → Orbit d),
    periodMap W f → periodMap W (D ∘ f)) ∧
  (∀ (T M : Type) (π : T → M) (p : T → Marked d), Function.Surjective π →
    (∀ x y, π x = π y → related (p x) (p y)) →
    ∃! F : M → Orbit e, ∀ x, F (π x) = D (forgetMark (p x)))

/-- An isometry between integral polarizations, even forgetting the
period plane. The blocks are the two elliptic factors of the Albanese. -/
def blocks (p : ℕ × ℕ) : Fin 2 → ℕ := fun i => if i = 0 then p.1 else p.2

def latticeIsometry (p q : ℕ × ℕ) : Prop :=
  ∃ U : Space 2 ≃ₗ[ℂ] Space 2, (∀ x, integral x ↔ integral (U x)) ∧
    ∀ x y, pol (blocks q) (U x) (U y) = pol (blocks p) x y

/-- The universal property of the coarse space for a presentation by
objects U and isomorphisms R. -/
def coarse {C : Type 1} [Category.{0} C] {U R M : C} (s t : R ⟶ U) (π : U ⟶ M) : Prop :=
  s ≫ π = t ≫ π ∧ ∀ (Y : C) (f : U ⟶ Y), s ≫ f = t ≫ f →
    ∃! F : M ⟶ Y, π ≫ F = f

/-- A collection of coordinate tests on the parameter space, with O
the complex point. -/
abbrev Charts {C : Type 1} [Category.{0} C] (O U : C) :=
  ∀ n : ℕ, Set (Set (Fin n → ℂ) × ((Fin n → ℂ) → (O ⟶ U)))

def locallyLifted {C : Type 1} [Category.{0} C] {O U : C} (c : Charts O U)
    {d : Fin g → ℕ} (f : (O ⟶ U) → Orbit d) : Prop :=
  ∀ n, ∀ w ∈ c n, periodMap w.1 (f ∘ w.2)

/-- Borel algebraicity for locally liftable period maps on the atlas U.
The complex points of A are identified via a. -/
def classifies {C : Type 1} [Category.{0} C] {O U A : C} (c : Charts O U)
    {e : Fin g → ℕ} (a : (O ⟶ A) → Orbit e) : Prop :=
  Function.Bijective a ∧ ∀ f : (O ⟶ U) → Orbit e, locallyLifted c f →
    ∃! φ : U ⟶ A, ∀ x, a (x ≫ φ) = f x

/-- Sufficient conditions in categorical form. A morphism out of the
coarse space is produced from the Picard periods on a parameter space. -/
def descends {d e : Fin g → ℕ} (D : Orbit d → Orbit e) : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (O U R M A : C) (s t : R ⟶ U) (π : U ⟶ M)
    (c : Charts O U) (a : (O ⟶ A) → Orbit e) (p : (O ⟶ U) → Marked d),
    coarse s t π → classifies c a →
    (∀ f h : R ⟶ A, (∀ x : O ⟶ R, x ≫ f = x ≫ h) → f = h) →
    (∀ x : O ⟶ R, related (p (x ≫ s)) (p (x ≫ t))) →
    locallyLifted c (forgetMark ∘ p) →
    ∃! F : M ⟶ A, ∀ x : O ⟶ U, a (x ≫ π ≫ F) = D (forgetMark (p x))

theorem main :
    (∀ r : ℕ, ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, productOK (p i)) ∧
      (∀ i n, hilbert (p i) n = if n = 0 then 1 else 2^(2*r) * (6*n-1)^2) ∧
      Function.Injective (fun i => albDim (p i))) ∧
    (∀ r : ℕ, ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, 4 ≤ (p i).1 ∧ 4 ≤ (p i).2 ∧ (p i).1 ∣ (p i).2) ∧
      (∀ i n, ellipticHilbert (p i) n = if n = 0 then 1 else 16 * 2^(2*r) * n^2) ∧
      (∀ i j, latticeIsometry (p i) (p j) → i = j)) ∧
    (∀ k n : ℕ, ∃ a b : ℤ, ∀ (G : Type) [AddCommGroup G] (l : G),
      a • ((k^n : ℕ) • l) + b • (((k+1)^n : ℕ) • l) = l) ∧
    (∀ (g : ℕ) (d e : Fin g → ℕ) (m : ℕ), 0 < m → (∀ i, d i * e i = m) →
      ∃ D : Orbit d ≃ Orbit e, realizesDual D ∧ realizesDual D.symm ∧ descends D) := by
  sorry

end
end OMA.S_mo_446579
