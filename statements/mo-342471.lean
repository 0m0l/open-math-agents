import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Log plurigenera and log Kodaira dimension of the affine Brieskorn variety

Source: https://mathoverflow.net/questions/342471 (ZZY).
Credit: @Cameron-Lyons (Codex)

Answer: yes. Write ρ=∑ 1/a_i, where i runs from 0 to d. In order of
decreasing ρ the logarithmic Kodaira dimension is

    -∞    if ρ > 1,
     0    if ρ = 1,
     d    if ρ < 1.

In fact increasing any of the exponents can only increase or preserve
EACH logarithmic plurigenus P_m. No divisibility or sorting is needed.
We work over ℂ and allow all a_i ≥ 2. For comparison, the equal-exponent
case occurs in Moreno and Zhou, A landscape of contact manifolds via
rational SFT, proof of Theorem 7.28.

## Identification of the graded pieces

Here are the geometric details relating the calculation in Lean to the
question. Put L=∏ a_i, w_i=L/a_i and B=L-∑ w_i. Use the graded ring

    ℂ[T,X₀,...,X_d] / (∑ X_i^a_i - T^L),

with weights 1,w₀,...,w_d. For m≥1 the degree mB piece (zero for
negative degree) is precisely the space of log m-canonical forms on
V: ∑ x_i^a_i=1. In Lean 'logSections' defines this piece by taking
the span of the images of all monomials of that grade in the actual
polynomial quotient. We justify the identification below without any
well-formedness condition on the weights.

For d≥1 take the smooth projective Fermat hypersurface Y: ∑ Y_i^L=Z^L.
Its divisor D: Z=0 is smooth and reduced, allowing several points for
curves. On the affine chart y_i=Y_i/Z the map π given by x_i=y_i^w_i
is finite and surjective onto V. The gradient test gives smoothness,
and Y is irreducible since it is a smooth projective hypersurface of
positive dimension. Thus V is irreducible too.

To test if a regular m-canonical form on V has logarithmic poles at
infinity, it suffices and is necessary that its pullback have at most
logarithmic poles along D. Indeed choose a smooth proper completion of
V with simple normal crossing boundary. A logarithmic form pulls back
logarithmically at every divisorial valuation with center on this
completion: locally it is a regular multiple of the m-th tensor power
of a top wedge of regular differentials and dt/t terms. At the valuation
write t as a unit times a power of a parameter. In the wedge at most
one copy of the parameter differential divided by the parameter can
occur. Centers exist by properness, so this gives necessity.

Conversely extend each boundary divisor valuation to the finite extension
of function fields and take its center on Y. The same wedge argument
applies to the extended valuation if the pullback is logarithmic along D.
At a ramification index e the order of the pulled-back m-canonical form
is e times the original order plus m(e-1). This follows by writing a
uniformizer as a unit times an e-th power and lifting a separating
transcendence basis of the residue field. We are in characteristic zero.
Thus order at least -m upstairs implies order at least -m downstairs.
On a smooth completion this codimension-one test suffices for sections
of the logarithmic pluricanonical line bundle.

Trivialize K_V by the residue ω of the coordinate volume form divided
by ∑ x_i^a_i-1. Then π*ω is the analogous affine Fermat residue times

    ∏ w_i y_i^(w_i-1).

The affine Fermat residue has order L-d-2 along D: homogenizing the
coordinate volume form contributes a pole of order d+2 and dividing
by the equation contributes Z^L. The projective residue is a local
generator in a trivialization, since the hypersurface is smooth. None
of the Y_i vanish identically on a component of D (in the curve case
both are nonzero at each point). Consequently the pulled-back ω has
order L-d-2-∑(w_i-1)=B-1 along every component.

Each regular m-canonical form is f ω^m. Use the unique polynomial
representative f of degree below a₀ in x₀ by monic division. If nonzero,
let t be its largest monomial weight. The pole order of f pulled back
to Y is at most t along D, and equals t on at least one component.
Indeed the top weighted part after substitution is a nonzero homogeneous
polynomial of degree t in the Y_i, of degree < L in Y₀. It cannot vanish
on the whole reduced divisor, whose homogeneous equation ∑ Y_i^L has
degree L in Y₀. Therefore the exact logarithmic test is t ≤ mB.

Homogenizing each allowed monomial with T gives the degree mB piece
above. Lean checks its basis, including independence in the quotient.
For d=0 the affine variety consists of a₀ distinct points, so P_m=a₀
for m≥1. The same basis gives this count as well. Grade zero in the
ring is by convention one-dimensional and only positive orders enter
the growth definition.

## Formula and growth

For any m≥1 count all nonnegative integer vectors u such that

    u₀ < a₀,    ∑ (m+u_i)/a_i ≤ m.

This gives P_m and already exhibits the termwise monotonicity. For B<0
there are no vectors. For B=0 only the zero vector occurs. When B>0,
the box u₀=0, 0≤u_i≤⌊m/L⌋ for i>0 lies inside. Each u_i is at most
mL, so P_m lies between m^d/L^d and a₀(mL+1)^d. The Lean definition
takes the greatest k for which P_m/m^k has positive limsup, with bottom
for no such k. We prove this greatest element exists, its value is the
one displayed above, and it is monotone.
-/

namespace OMA.S_mo_342471
noncomputable section
open scoped Classical
open MvPolynomial Module
variable {n : ℕ}

abbrev Powers (n : ℕ) := Fin (n+1) → ℕ
abbrev Vars (n : ℕ) := Option (Fin (n+1))
abbrev Exps (n : ℕ) := Vars n →₀ ℕ
abbrev Forms (n : ℕ) := MvPolynomial (Vars n) ℂ

def valid (a : Powers n) := ∀ i, 2 ≤ a i

def common (a : Powers n) := ∏ i, a i

def w (a : Powers n) (i : Fin (n+1)) := common a / a i

def s (a : Powers n) := ∑ i, w a i

def reciprocal (a : Powers n) : ℚ := ∑ i, (1 : ℚ) / a i

/-- None indexes the homogenizing parameter T of weight 1.
On T=1 we obtain exactly the hypersurface in the question. -/
def equation (a : Powers n) : Forms n :=
  (∑ i, X (some i) ^ a i) - X none ^ common a

abbrev coord (a : Powers n) :=
  Forms n ⧸ Ideal.span ({equation a} : Set (Forms n))

def project (a : Powers n) : Forms n →ₐ[ℂ] coord a :=
  Ideal.Quotient.mkₐ ℂ _

def wt (a : Powers n) (v : Exps n) := v none + ∑ i, w a i * v (some i)

def term (a : Powers n) (v : Exps n) : coord a := project a (monomial v 1)

/-- Degree m(L-Σw_i) in the quotient. The equality convention also
works for a negative twist, where there are no such monomials. -/
def logSections (a : Powers n) (m : ℕ) : Submodule ℂ (coord a) :=
  Submodule.span ℂ (term a '' {v | wt a v + m * s a = m * common a})

def pluri (a : Powers n) (m : ℕ) := finrank ℂ (logSections a m)

/-- Growth definition via the positive limsup test for each power. -/
def rates (a : Powers n) : Set (WithBot ℕ) :=
  {r | r = ⊥ ∨ ∃ k : ℕ, r = ↑k ∧ ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ,
    ∃ m : ℕ, N < m ∧ m^k ≤ C * pluri a m}

def logKodaira (a : Powers n) : WithBot ℕ := sSup (rates a)

/-- Nonnegative affine exponents. X₀ is the variable reduced by the equation. -/
def lattice (a : Powers n) (m : ℕ) : Set (Powers n) :=
  {u | u 0 < a 0 ∧ ∑ i, w a i * (m + u i) ≤ m * common a}

def homogenize (a : Powers n) (m : ℕ) (u : Powers n) : Exps n :=
  Finsupp.equivFunOnFinite.symm (fun
    | none => m * common a - ∑ i, w a i * (m + u i)
    | some i => u i)

def normalMonomial (a : Powers n) (m : ℕ) (u : ↥(lattice a m)) :=
  term a (homogenize a m u.val)

theorem main :
    (∀ (d : ℕ) (a : Powers d), valid a →
      (∀ x : Fin (d+1) → ℂ, MvPolynomial.eval (fun i => Option.elim i 1 x)
        (equation a) = (∑ i, x i ^ a i) - 1) ∧
      (∀ x : Vars d → ℂ, (∀ i, MvPolynomial.eval x (pderiv (some i) (equation a)) = 0) →
        MvPolynomial.eval x (equation a) = 0 → x = 0) ∧
      (∀ m : ℕ, Finite ↥(lattice a m) ∧
        (∀ u, u ∈ lattice a m ↔ u 0 < a 0 ∧ ∑ i, ((m : ℚ) + u i) / (a i : ℚ) ≤ m) ∧
        LinearIndependent ℂ (normalMonomial a m) ∧
        logSections a m = Submodule.span ℂ (Set.range (normalMonomial a m)) ∧
        pluri a m = Nat.card ↥(lattice a m) ∧
        pluri a m ≤ a 0 * (m * common a + 1)^d ∧
        (common a < s a → 0 < m → pluri a m = 0) ∧
        (s a = common a → pluri a m = 1) ∧
        (s a < common a → m^d ≤ common a ^ d * pluri a m)) ∧
      IsGreatest (rates a) (logKodaira a) ∧
      logKodaira a = if 1 < reciprocal a then ⊥ else
        if reciprocal a = 1 then (↑(0 : ℕ)) else (↑d)) ∧
    (∀ a : Powers 0, valid a → ∀ m, 0 < m → pluri a m = a 0) ∧
    (∀ (d : ℕ) (a b : Powers d), valid a → valid b → (∀ i, a i ≤ b i) →
      (∀ m, lattice a m ⊆ lattice b m ∧ pluri a m ≤ pluri b m) ∧
      logKodaira a ≤ logKodaira b) := by
  sorry

end
end OMA.S_mo_342471
