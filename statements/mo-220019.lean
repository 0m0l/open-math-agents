import Mathlib

/-!
# Gonality and Clifford dimension of curves on a K3 surface

Source: https://mathoverflow.net/questions/220019 (gradstudent)
Credit: @Cameron-Lyons (Codex)

A criterion on the polarized Picard lattice alone, with much smaller
tests for Kummer surfaces. Apply it to any smooth member C of |L| on a
complex K3 surface. Ampleness makes C connected. If there are no smooth
members the universal question is vacuous. The right side is independent
of C, so for a nonempty smooth locus one test decides the whole question.

Here is the geometric interface of the theorem. No equations for the
surface or for the members are needed. As in my MO 127538 solution, take
the algebraically closed ground field k and F the function field of C.
Use all its normalized places trivial on k and the spaces of functions
with bounded poles. One may use arbitrary divisors, since each class
with a section has an effective representative. Riemann-Roch gives
h¹(D)=ell(D)+g-1-deg(D). The degree of a minimal pencil is the least
degree admitting at least two sections. curveFacts records just standard
theorems for a curve of genus g ≥ 2, with the integer Brill-Noether
upper bound. See the convention in wanted for small genus.

Take α = Pic(X), with the intersection pairing and L² = 2g-2.
Choose independent ample classes spanning Pic(X) over Q (use openness
of the ample cone). Pairing against these gives injective integral
coordinates by the index theorem. In this description membership in the
image is an integer linear system. A class of nonnegative square and
positive L-degree is effective by K3 Riemann-Roch and duality, so all
its coordinates are nonnegative.

For each D choose any divisor r(D) representing D|C. Take h(D), j(D)
to be h⁰, h¹ on X. The inequalities in sequences come from
0 → O(D-L) → O(D) → O_C(D) → 0 and Serre duality. For lifting use
Martens and Knutsen, On kth order embeddings of K3 surfaces and
Enriques surfaces, proof of Lemma 8.3, https://arxiv.org/abs/math/0008169 .
Here |L| has no base points whenever it has a smooth member: the restriction
to C is the canonical system and H¹(O_X)=0.
Only the existence of a computing restriction with the two vanishings
is used. These classical geometric inputs are explicit hypotheses.
The test itself does not require h, j, r, or any cohomology of C.

For Km(A) with NS(A) of rank one and primitive polarization of square
2d, take H of square 4d perpendicular to the sixteen curves Eᵢ. Use
z(D) = (H.D)/(2d), a(D)ᵢ = D.Eᵢ. Then 2D = z(D)H - ∑ a(D)ᵢEᵢ.
See Garbagnati-Sarti https://arxiv.org/abs/1305.3514, Theorem 2.7.
The height is integral and positive on the forward cone. At height two
the entire negative-lattice search has only 8193 entries: 0, the
signed singletons and pairs, and signed half-sums on the 30 affine
hyperplanes in binary four-space. Indeed, twice the coefficients are
integers of squared norm at most eight, odd on the support of an
affine function. Nonempty such supports have size eight or sixteen.

When additionally L = H - ∑ bᵢEᵢ with integral b, just use wordTest.
Take W to be the 32 binary affine words translated by the glue word:
the plane {0,1,2,3} if d is even, the symmetric difference of that plane
and {0,4,8,12} if d is odd (in a marking as in Theorem 2.7, numbering
by four bits). These are precisely the possible parities at height one.
Check distances up to two, and the indicated inequality on sign choices.
No search depending on the size of d or the coefficients is needed.
-/

namespace OMA.S_mo_220019
noncomputable section
open Module Set
open scoped Classical

/-- Normalized orders at the geometric points of the smooth complete curve.
We store a dummy value zero at zero, and test it separately. -/
structure Place (k F : Type) [Field k] [Field F] [Algebra k F] where
  ord : F → ℤ
  atZero : ord 0 = 0
  trivial : ∀ a : k, a ≠ 0 → ord (algebraMap k F a) = 0
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  lower : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  normalized : ∃ f, f ≠ 0 ∧ ord f = 1
  residue : ∀ x y, x ≠ 0 → y ≠ 0 → ord x = ord y →
    ∃ c : k, x - c • y = 0 ∨ ord x < ord (x - c • y)

abbrev Div (k F : Type) [Field k] [Field F] [Algebra k F] := Place k F →₀ ℤ

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def deg : Div k F →+ ℤ where
  toFun D := D.sum fun _ n => n
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Finiteness and the product formula for the principal divisors. -/
def completeModel (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  Nonempty (Place k F) ∧
  ∀ f : F, f ≠ 0 → ∃ D : Div k F, deg D = 0 ∧ ∀ P, D P = P.ord f

def RR (D : Div k F) : Submodule k F where
  carrier := {x | x = 0 ∨ ∀ P, 0 ≤ P.ord x + D P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx'
    · simpa using hy
    rcases hy with rfl | hy'
    · rw [add_zero]; exact Or.inr hx'
    by_cases ha : x+y = 0
    · exact Or.inl ha
    right
    intro P
    by_cases he : x = 0
    · simpa [he] using hy' P
    by_cases hf : y = 0
    · simpa [hf] using hx' P
    have := P.lower x y he hf ha
    have := hx' P
    have := hy' P
    omega
  smul_mem' := by
    intro c x hx
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases he : x = 0
    · exact Or.inl (by simp [he])
    right
    intro P
    rw [Algebra.smul_def,P.mul _ _ ((map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr hc) he,
      P.trivial c hc, zero_add]
    exact hx.resolve_left he P

def ell (D : Div k F) : ℤ := finrank k (RR D)
def bound (g : ℤ) : ℤ := (g + 3) / 2

def contributes (g : ℤ) (D : Div k F) : Prop :=
  2 ≤ ell D ∧ deg D + 3 ≤ ell D + g

def value (D : Div k F) : ℤ := deg D - 2 * (ell D - 1)

def values (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℤ) : Set ℤ :=
  {c | ∃ D : Div k F, contributes g D ∧ c = value D}

/-- Linear series of dimension at least one. At the least possible degree
there are no base points, and two sections can be chosen without common zeros. -/
def degrees (k F : Type) [Field k] [Field F] [Algebra k F] : Set ℤ :=
  {n | ∃ D : Div k F, 2 ≤ ell D ∧ n = deg D}

/-- Use Clifford dimension one by convention when g ≤ 3 and no bundle
contributes. Otherwise require an actual complete pencil realizing the minimum. -/
def wanted (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℤ) : Prop :=
  IsLeast (degrees k F) (bound g) ∧
    ((g ≤ 3 ∧ values k F g = ∅) ∨
      ∃ D : Div k F, contributes g D ∧ ell D = 2 ∧ IsLeast (values k F g) (value D))

/-- Brill-Noether existence, absence of degree-one maps, and Clifford's inequality. -/
def curveFacts (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℤ) : Prop :=
  (∃ n ∈ degrees k F, n ≤ bound g) ∧ (∀ n ∈ degrees k F, 2 ≤ n) ∧
  (∀ c ∈ values k F g, 0 ≤ c)

variable {α : Type} [AddCommGroup α] {n : ℕ}

/-- Intersection form, polarization, and pairings with n independent ample classes. -/
structure Picard (α : Type) [AddCommGroup α] (n : ℕ) where
  B : α →ₗ[ℤ] α →ₗ[ℤ] ℤ
  L : α
  coord : α →+ (Fin n → ℤ)

def pos (P : Picard α n) (D : α) : Prop := 0 < P.B P.L D ∧ 0 ≤ P.B D D

/-- Only numerical properties of the intersection form are needed. -/
def lattice (P : Picard α n) (g : ℤ) : Prop :=
  (∀ D E, P.B D E = P.B E D) ∧ P.B P.L P.L = 2*g-2 ∧
  Function.Injective P.coord ∧ (∀ D, pos P D → 0 ≤ P.coord D)

def box (P : Picard α n) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc 0 (P.coord P.L i)

/-- Check the entries of the box that lie in the lattice. Injectivity ensures
there is at most one preimage per entry. -/
def finiteTest (P : Picard α n) (g : ℤ) : Prop :=
  ∀ a ∈ box P, ∀ D : α, P.coord D = a →
    pos P D → pos P (P.L-D) → bound g ≤ P.B D (P.L-D)

/-- h⁰ and h¹ on the surface, and a divisor on C in each restricted class. -/
structure Sections (k F α : Type) [Field k] [Field F] [Algebra k F] where
  h : α → ℤ
  j : α → ℤ
  r : α → Div k F

/-- Surface Riemann-Roch, duality, ampleness and the two ends of the exact
sequence for restriction to the given smooth member. -/
def sequences (P : Picard α n) (A : Sections k F α) : Prop :=
  ∀ D, 0 ≤ A.j D ∧
    2 * (A.h D - A.j D + A.h (-D)) = 4 + P.B D D ∧
    (P.B P.L D < 0 → A.h D = 0) ∧ deg (A.r D) = P.B P.L D ∧
    A.h D - A.h (D-P.L) ≤ ell (A.r D) ∧
    ell (A.r D) ≤ A.h D + A.j (P.L-D)

/-- The classical lifting lemma of Martens and Knutsen. We only use the
existence of a computing restriction with the two vanishings. -/
def lifting (P : Picard α n) (A : Sections k F α) (g : ℤ) : Prop :=
  ∀ c, IsLeast (values k F g) c → c < bound g - 2 →
    ∃ D, contributes g (A.r D) ∧ value (A.r D) = c ∧ A.j D = 0 ∧ A.j (P.L-D) = 0

/-- The height is the coefficient of H/2 on a rank-17 Kummer. It is positive
on the forward cone, with negative definite orthogonal complement. -/
def heightFacts (P : Picard α n) (z : α →+ ℤ) : Prop :=
  (∀ D, pos P D → 0 < z D) ∧ (∀ x, z x = 0 → P.B x x ≤ 0)

/-- At height two, enumerate vectors of square at least -4 in the negative
lattice. Test the one congruence and a pair of linear inequalities. -/
def shortTest (P : Picard α n) (z : α →+ ℤ) : Prop :=
  ∀ x, z x = 0 → -4 ≤ P.B x x → (∃ D, P.L + x = D + D) →
    P.B P.L P.L + P.B x x < 2 * |P.B P.L x|

abbrev Nodes := Fin 16 → ℤ

def parity (b : Nodes) : Nodes := fun i => b i % 2

def delta (b w : Nodes) : Finset (Fin 16) := Finset.univ.filter fun i => b i % 2 ≠ w i

def norm2 (u : Nodes) : ℤ := ∑ i, u i ^ 2

def dot (b u : Nodes) : ℤ := ∑ i, b i * u i

/-- In this coordinate test b is integral, L = H - ∑ bᵢ Eᵢ.
W is the translate of the affine code describing the half-classes.
The last equivalence specifies the full coset, independently of L or g. -/
def marked (P : Picard α n) (z : α →+ ℤ) (a : α →+ Nodes) (d : ℤ)
    (b : Nodes) (W : Finset Nodes) : Prop :=
  z P.L = 2 ∧ a P.L = b + b ∧
  (∀ D, 2 * P.B D D = 2*d*(z D)^2 - norm2 (a D)) ∧
  (∀ u, parity u ∈ W ↔ ∃ D, z D = 1 ∧ a D = u) ∧
  (∀ w ∈ W, parity w = w)

def signs (S J : Finset (Fin 16)) : Nodes :=
  fun i => if i ∈ S then (if i ∈ J then 1 else -1) else 0

/-- For the 32 words inspect at most four sign choices per word. -/
def wordTest (b : Nodes) (W : Finset Nodes) (g : ℤ) : Prop :=
  ∀ w ∈ W, (delta b w).card ≤ 2 → ∀ J ∈ (delta b w).powerset,
    g - 1 < ((delta b w).card : ℤ) + 2 * |dot b (signs (delta b w) J)|

theorem main :
    (∀ (k F : Type) [Field k] [Field F] [Algebra k F]
      (α : Type) [AddCommGroup α] (n : ℕ) (P : Picard α n) (A : Sections k F α) (g : ℤ),
      2 ≤ g → curveFacts k F g → lattice P g → sequences P A → lifting P A g →
        (wanted k F g ↔ finiteTest P g)) ∧
    (∀ (α : Type) [AddCommGroup α] (n : ℕ) (P : Picard α n) (g : ℤ) (z : α →+ ℤ),
      2 ≤ g → lattice P g → heightFacts P z →
      (z P.L = 1 → finiteTest P g) ∧
      (z P.L = 2 → (finiteTest P g ↔ shortTest P z)) ∧
      (∀ (a : α →+ Nodes) (d : ℤ) (b : Nodes) (W : Finset Nodes),
         marked P z a d b W → (finiteTest P g ↔ wordTest b W g))) := by
  sorry

end
end OMA.S_mo_220019
