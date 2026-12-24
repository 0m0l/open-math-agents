import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Complex.Basic

/-!
# Torsion points on the Jacobian of a cyclic cover of CP^1

Source: https://mathoverflow.net/questions/87546 (Alex, including the comments)
Credit: @tangodelta217

We use the usual Fermat quotient presentation of **all** connected cyclic
three-point covers over ℂ. After a Möbius change the branch values are 0,1,∞.
The degree-n Kummer equation is yⁿ = tᵃ(1-t)ᵇ up to rescaling the generator,
since the orders at all other values are multiples of n. Thus the field lies
in ℂ(t)(t^(1/n),(1-t)^(1/n)), the field of the smooth Fermat curve
Uⁿ + Vⁿ + Wⁿ = 0 with t = -Uⁿ/Wⁿ. Its intermediate curves are precisely the
quotients by subgroups H of the deck group μₙ². We range over H with cyclic
quotient and nontrivial image of each of the three inertia groups. Allowing
n to be a multiple of the cover degree can give repeated presentations.

Points of the quotient are H-orbits of projective points. As in the example
in the comments, P and Q may be distinct points over the same base value.
We use representatives of the orbits. Torsion in Pic⁰ means some positive
multiple of the difference is principal. Below this is expressed in explicit
Cartier divisor coordinates on the Fermat presentation.
-/

namespace OMA.S_mo_87546

open MvPolynomial

abbrev Coord := Fin 3 → ℂ
abbrev Form := MvPolynomial (Fin 3) ℂ
abbrev Deck (n : ℕ) := rootsOfUnity n ℂ × rootsOfUnity n ℂ

/-- Nonzero homogeneous representatives on the Fermat curve. -/
def OnFermat (n : ℕ) (x : Coord) : Prop :=
  (∑ i, x i ^ n) = 0 ∧ ∃ i, x i ≠ 0

noncomputable def phase {n : ℕ} (g : Deck n) (i : Fin 3) : ℂ :=
  if i = 0 then g.1.val.val else if i = 1 then g.2.val.val else 1

noncomputable def act {n : ℕ} (g : Deck n) (x : Coord) : Coord :=
  fun i => phase g i * x i

/-- The inertia groups for U = 0, V = 0 and W = 0 are respectively the
first factor, the second factor and the diagonal. -/
def CyclicThreePoint {n : ℕ} (H : Subgroup (Deck n)) : Prop :=
  IsCyclic (Deck n ⧸ H) ∧
  (∃ z : rootsOfUnity n ℂ, (z, 1) ∉ H) ∧
  (∃ z : rootsOfUnity n ℂ, (1, z) ∉ H) ∧
  (∃ z : rootsOfUnity n ℂ, (z, z) ∉ H)

/-- The projective point [0 : a : 1] in the coordinate order σ.
These are exactly the lifts of ramification points for the covers above. -/
structure Cusp (n : ℕ) where
  σ : Equiv.Perm (Fin 3)
  a : ℂ
  eqn : a ^ n = -1

/-- Equality of projective points, for x on the curve. -/
def Represents {n : ℕ} (P : Cusp n) (x : Coord) : Prop :=
  x (P.σ 0) = 0 ∧ x (P.σ 1) = P.a * x (P.σ 2)

/-- Coefficient at x of the pullback of the quotient point represented by P.
It is zero off the orbit, and the stabilizer order (ramification index) on it. -/
noncomputable def multiplicity {n : ℕ} (H : Subgroup (Deck n)) (P : Cusp n) (x : Coord) : ℕ :=
  Nat.card {g : H // Represents P (act g.val x)}

/-- Equality up to a local unit at x on the nonzero affine cone.
The two auxiliary polynomials give the numerator and denominator of the unit. -/
def SameDivisorAt (n : ℕ) (x : Coord) (f g : Form) : Prop :=
  ∃ A B : Form, eval x A ≠ 0 ∧ eval x B ≠ 0 ∧
    ∀ y, OnFermat n y → eval y f * eval y A = eval y g * eval y B

/-- An H-invariant homogeneous fraction is a rational function on the quotient.
We compare its divisor with m(P-Q) after pullback, which detects equality.
At a cusp the vanishing coordinate is a local parameter after trivializing
by any nonzero coordinate. The same test works on the punctured cone since
locally it is the product of the projective curve and the nonzero scalars. -/
def PrincipalMultiple {n : ℕ} (H : Subgroup (Deck n)) (P Q : Cusp n) (m : ℕ) : Prop :=
  ∃ (F G : Form) (d : ℕ), F.IsHomogeneous d ∧ G.IsHomogeneous d ∧
    (∃ x, OnFermat n x ∧ eval x F ≠ 0 ∧ eval x G ≠ 0) ∧
    (∀ (h : H) (x : Coord), OnFermat n x →
      eval (act h.val x) F * eval x G = eval (act h.val x) G * eval x F) ∧
    ∀ x, OnFermat n x → SameDivisorAt n x
      (F * X (Q.σ 0) ^ (m * multiplicity H Q x))
      (G * X (P.σ 0) ^ (m * multiplicity H P x))

/-- The answer is always, including when neither point is totally ramified. -/
theorem main : ∀ (n : ℕ) [NeZero n] (H : Subgroup (Deck n)), CyclicThreePoint H →
    ∀ P Q : Cusp n, ∃ m : ℕ, 0 < m ∧ PrincipalMultiple H P Q m := by
  sorry

end OMA.S_mo_87546
