import Mathlib.Init

/-!
No. Write s=√2, t=3+s, t'=3−s. Take the smooth projective model
over ℚ of u²+2v²=x(x−1)(x−3), 2uv=−x(x−1). Over ℚ(s) this is
the fiber product of the Legendre curves at t and t', via y=u±sv.
The two radicands are independent modulo squares by their simple
zeros at t,t'. Hence the normalization is geometrically connected.
The degree-four V₄ cover of the line has five branch values 0,1,∞,t,t';
each inertia group has order two (tame and cyclic), giving genus two.
Projection to the first Legendre curve is nonconstant.

Background: big Picard extends a holomorphic map into a compact
hyperbolic curve over each cusp. A congruence subgroup contains Γ(N).
The matrix computation below shows z ↦ Nz gives a map from X₁(N²)
to the compactified modular curve at level N. Thus weak uniformization
would give a nonconstant map from X₁(N²) to the first elliptic curve.
Ribet's modular ⇒ ℚ-curve theorem forces it to be isogenous to its
conjugate (CM also poses no issue). Isogenous elliptic curves have
simultaneously integral j at each finite place by potential good
reduction. We exhibit failure at the prime (7,s+3), directly using
the local ring criterion for the Legendre j-invariants.
Curve indexes smooth connected projective curves over ℂ up to isomorphism,
overQ means admits a model over ℚ, maps means admits a nonconstant
holomorphic map, and weak is its analogue before cusp compactification.
The inputs isolate general geometric theorems. The V₄ construction uses
the normalization of a pair of conjugate double covers of the line.
The two exclusive branch points certify independence of the squareclasses.
Conjugation exchanges the factors, giving descent over ℚ. The genus formula
is tame Riemann–Hurwitz with inertia two at every branch in the union.
No genus, parametrization obstruction or specific curve is assumed.
-/
namespace OMA.S_mo_385734

abbrev Mat := Int × Int × Int × Int
def principal (N : Int) (A : Mat) :=
  ∃ a b c d : Int, A = (1+N*a,N*b,N*c,1+N*d)
def diagLeft (N : Int) (A : Mat) : Mat :=
  (N*A.1,N*A.2.1,A.2.2.1,A.2.2.2)
def diagRight (N : Int) (A : Mat) : Mat :=
  (N*A.1,A.2.1,N*A.2.2.1,A.2.2.2)
abbrev R := Int × Int
def mul (x y : R) : R := (x.1*y.1+2*x.2*y.2,x.1*y.2+x.2*y.1)
def sq (x : R) := mul x x
def num (x : R) :=
  let w := (1-x.1+(sq x).1,-x.2+(sq x).2)
  mul (256,0) (mul (sq w) w)
def den (x : R) := mul (sq x) (sq (1-x.1,-x.2))
def integralAt (x : R) :=
  ∃ a b : R, mul (num x) b = mul (den x) a ∧ (b.1-3*b.2)%7 ≠ 0


def bar (t : R) : R := (t.1,-t.2)
def valid (t : R) := t ≠ (0,0) ∧ t ≠ (1,0)
def branch (t : R) : List (Option R) := [none,some (0,0),some (1,0),some t]
def gammaOne (m : Int) (A : Mat) :=
  ∃ a b c d : Int, A = (1+m*a,b,m*c,1+m*d)
def congruence (G : Mat → Prop) :=
  ∃ n : Int, 0 < n ∧ ∀ Q, principal n Q → G Q

theorem main :
    ∀ {Curve : Type} (overQ : Curve → Prop) (genus : Curve → Int)
      (maps : Curve → Curve → Prop) (leg : R → Curve)
      (isog : Curve → Curve → Prop)
      (weak : (Mat → Prop) → Curve → Prop)
      (compact : (Mat → Prop) → Curve) (X₁ : Int → Curve),
    (∀ t, valid t → valid (bar t) →
      (∃ x, x ∈ branch t ∧ x ∉ branch (bar t)) →
      (∃ y, y ∈ branch (bar t) ∧ y ∉ branch t) →
      ∀ b : List (Option R), b.Nodup →
        (∀ x, x ∈ b ↔ x ∈ branch t ∨ x ∈ branch (bar t)) →
      ∃ X, overQ X ∧ maps X (leg t) ∧
        2 * genus X - 2 = 4 * (-2) + (b.length : Int) * 2) →
    (∀ X Y Z, maps X Y → maps Y Z → maps X Z) →
    (∀ G X, congruence G → 2 ≤ genus X → weak G X → maps (compact G) X) →
    (∀ G n m, congruence G → 0 < n → 0 < m →
      (∀ A, gammaOne m A → ∃ Q, G Q ∧ diagLeft n A = diagRight n Q) →
      maps (X₁ m) (compact G)) →
    (∀ m t, 0 < m → valid t → maps (X₁ m) (leg t) → isog (leg t) (leg (bar t))) →
    (∀ t u, valid t → valid u → isog (leg t) (leg u) → (integralAt t ↔ integralAt u)) →
    ∃ X, overQ X ∧ genus X = 2 ∧ ∀ G, congruence G → ¬ weak G X := by
  sorry

end OMA.S_mo_385734
