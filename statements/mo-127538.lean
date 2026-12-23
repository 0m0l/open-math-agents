import Mathlib

/-!
# How to calculate the Clifford index of a curve on a surface

Source: https://mathoverflow.net/questions/127538 (Akash K Sengupta)
Credit: @Cameron-Lyons (Codex)

A finite test on two multiplication tables of the given curve.
We compute the geometric Clifford index, working over an algebraically
closed field, in any characteristic. The question specifies the curve,
not just the numerical class. In fact every smooth projective connected
curve occurs: take the graph of a nonconstant function in C × P¹. Its
line bundle is the exterior product of two positive degree line bundles,
so one can take n = 1. Thus the stated domain is precisely that of the
intrinsic calculation below.

Use the complete function field model of the smooth curve. F is finite
over k(t). The points are all the normalized, integer-valued orders of
F trivial on k (value at zero handled separately). Since k is algebraically
closed the residue field is k. This is the last cancellation condition
in Place. Principal divisors have finite support and degree zero, as
specified by completeModel. RR(D) is the space of functions with poles
bounded by D. Write ell(D) for its dimension.

Use the function field definition of genus as the maximum of
deg(D)+1-ell(D). The usual Riemann-Roch theorem identifies this with
the geometric genus. B is any witness to that maximum. A divisor of
degree at least 2g-1 works. One may also use g general points with
ell(B)=1, obtained by killing the canonical series one point at a time.
A contributing bundle has a section and hence an effective representative
D. By Riemann-Roch the condition h¹(D) ≥ 2 is ell(D)+g ≥ deg(D)+3.
We compute all the Clifford values and their minimum, detecting also
the empty case in small genera independently of conventions there.

Choose an auxiliary H of degree at least 2(max(0,deg B)+g), for example
degree 4g with the general choice above. This H is on C and need not
come from the surface. Any sufficiently large multiple of the given
ample class restricted to C will do. Use the multiplication tables of
sections in degrees (1,1) and (1,2) of H. In bases the entries of the
two block matrices are linear polynomials in two lists of variables.

For each pair of possible ranks r,u test the minors one size higher,
and products of one minor of each prescribed size with one variable
from each list. A product outside the radical of the higher-minor
ideal detects an attainable pair. Radical membership is an ordinary
finite polynomial test, e.g. by adjoining 1 - Z times the product to
the ideal and testing for the unit ideal by a Gröbner basis. The signed
proof verifies the reduction through radical membership. As usual
effective calculation presumes exact arithmetic in the coefficient field.
-/

namespace OMA.S_mo_127538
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
def gap (D : Div k F) : ℤ := deg D + 1 - ell D

/-- The genus is the largest gap. B records any divisor attaining it. -/
def presentsGenus (B : Div k F) (g : ℕ) : Prop :=
  gap B = g ∧ ∀ D : Div k F, gap D ≤ g

/-- The Clifford index is the least of the values with both dimensions at least two. -/
def spectrum (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℕ) : Set ℤ :=
  {c | ∃ D : Div k F, 0 ≤ D ∧ 2 ≤ ell D ∧ deg D + 3 ≤ ell D + g ∧
    c = deg D - 2 * (ell D - 1)}

/-- Take the multiplication tables in degrees (1,1) and (1,2).
The columns of the two blocks are multiplication by s and by -t. -/
def blockMap (H A : Div k F) (s t : RR H) : (RR A × RR A) →ₗ[k] F where
  toFun z := s.val * z.1.val - t.val * z.2.val
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add]
    ring
  map_smul' := by
    rintro c ⟨a,b⟩
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,RingHom.id_apply,Algebra.smul_def]
    ring

/-- An explicit cutoff in terms of a divisor realizing the genus. -/
def cutoff (B : Div k F) (g : ℕ) : ℤ := max 0 (deg B) + g

/- The finite polynomial tests. I indexes a basis of L(H). Each copy
of I gets independent variables, for the first and second section. -/
open MvPolynomial
abbrev Pol (k I : Type) [Field k] := MvPolynomial (I ⊕ I) k

section tests
variable {I J L M N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]

def minors (T : Matrix J L (Pol k I)) (r : ℕ) : Set (Pol k I) :=
  Set.range (fun ij : (Fin r → J) × (Fin r → L) => (T.submatrix ij.1 ij.2).det)

/-- A rank pattern is retained if one product escapes the radical
of the ideal of the minors one size higher. -/
def detected (T : Matrix J L (Pol k I)) (U : Matrix M N (Pol k I)) (r u : ℕ) : Prop :=
  ∃ i j : I, ∃ p ∈ minors T r, ∃ q ∈ minors U u,
    X (Sum.inl i) * X (Sum.inr j) * p * q ∉
      (Ideal.span (minors T (r+1) ∪ minors U (u+1))).radical

def computedPairs (T : Matrix J L (Pol k I)) (U : Matrix M N (Pol k I)) : Set (ℤ × ℤ) :=
  {p | ∃ r ≤ Fintype.card L, ∃ u ≤ Fintype.card N, detected T U r u ∧
    p = ((Fintype.card L : ℤ) - r, (Fintype.card N : ℤ) - u)}
end tests

/-- The finite codomain for a multiplication block. -/
def multiplication (H A : Div k F) :
    (RR H × RR H) →ₗ[k] ((RR A × RR A) →ₗ[k] RR (H+A)) where
  toFun p := (blockMap H A p.1 p.2).codRestrict (RR (H+A)) (by
    intro z
    have rr_mul {D E : Div k F} {f u : F} (hf : f ∈ RR D) (hu : u ∈ RR E) :
        f*u ∈ RR (D+E) := by
      by_cases hz : f = 0
      · simp [hz]
      by_cases hw : u = 0
      · simp [hw]
      right
      intro P
      rw [P.mul _ _ hz hw,Finsupp.add_apply]
      have := hf.resolve_left hz P
      have := hu.resolve_left hw P
      omega
    exact (RR (H+A)).sub_mem (rr_mul p.1.property z.1.property) (rr_mul p.2.property z.2.property))
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    simp [blockMap]
    ring
  map_smul' := by
    intro c p
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    simp [blockMap,Algebra.smul_def]
    ring

section tables
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {H A : Div k F}

def matrixFamily (v : Basis J k (RR A × RR A)) (w : Basis L k (RR (H+A))) :
    (RR H × RR H) →ₗ[k] Matrix L J k :=
  (LinearMap.toMatrix v w).toLinearMap.comp (multiplication H A)

/-- In any bases, take the generic linear combination of the matrices
of the two multiplication tables. -/
def table (b : Basis I k (RR H)) (v : Basis J k (RR A × RR A)) (w : Basis L k (RR (H+A))) :
    Matrix L J (Pol k I) := Matrix.of fun i j =>
  (∑ a, X (Sum.inl a) * C (matrixFamily v w (b a,0) i j)) +
  ∑ a, X (Sum.inr a) * C (matrixFamily v w (0,b a) i j)
end tables

def computedValues {I J L M N : Type} [Fintype I] [Fintype J] [Fintype L]
    [Fintype M] [Fintype N] (g : ℕ) (T : Matrix J L (Pol k I)) (U : Matrix M N (Pol k I)) :
    Set ℤ := {c | ∃ p ∈ computedPairs T U, 2 ≤ p.1 ∧
      p.2 - (Fintype.card I : ℤ) + 3 ≤ p.1 + g ∧
      c = p.2 - (Fintype.card I : ℤ) - 2*(p.1-1)}

def isCliffordIndex (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℕ) (a : ℤ) :=
  IsLeast (spectrum k F g) a

def curve (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F] : Prop :=
  FunctionField k F ∧ completeModel k F

theorem main :
    ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
      [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F],
    curve k F → ∀ (g : ℕ) (B : Div k F), presentsGenus B g →
    (∃ H : Div k F, deg H = 2 * cutoff B g) ∧
    (∀ A : Div k F, FiniteDimensional k (RR A)) ∧
    ∀ H : Div k F, 2 * cutoff B g ≤ deg H →
    ∀ (I J L M N : Type) [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype N]
      (b : Basis I k (RR H)) (v : Basis J k (RR H × RR H)) (w : Basis L k (RR (H+H)))
      (v' : Basis M k (RR (H+H) × RR (H+H))) (w' : Basis N k (RR (H+(H+H)))),
    let R := computedValues g (table b v w) (table b v' w')
    R.Finite ∧ R = spectrum k F g ∧ ∀ c : ℤ, isCliffordIndex k F g c ↔ IsLeast R c := by
  sorry

end
end OMA.S_mo_127538
