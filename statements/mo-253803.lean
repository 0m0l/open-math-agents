import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Top intersections on the Hilbert scheme of points of a surface

Source: https://mathoverflow.net/questions/253803 (Drew)
Credit: @Cameron-Lyons

We compute the products in the question by a numerical presentation of the
intersection numbers. The input for a diagonal power is x = L², y = K.L,
z = K², w = c₂(S), and the coefficient r of E = -B/2. For the mixed
product use the intersection matrix, the K-pairings and the r's. Nothing
here requires that the specified classes exhaust the Picard group.

Here is the geometric identification of the input and target. We use the
standard smooth projective complex surface setting of Ellingsrud, Göttsche
and Lehn, On the cobordism class of the Hilbert scheme of a surface
(https://arxiv.org/abs/math/9904095, Theorem 4.1 and start of §5).
Write F for the series of top powers divided by (2n)!. The class in
question is c₁(L^[n]) + (r-1)c₁(O^[n]) by the determinant formula in §5.
Thus each coefficient depends only on x,y,z,w and r by Theorem 4.1,
including for disjoint unions. At fixed r, disjoint union multiplies F,
by the decomposition into products of Hilbert schemes and the binomial
theorem. This explains the factorial normalization.

For the four pairs (P²,H),(P²,0),(P¹×P¹,F),(P¹×P¹,0), where H is the
hyperplane and F has bidegree (1,0), the rows of invariants are
(1,-3,9,3),(0,0,9,3),(0,-2,8,4),(0,0,8,4). Riemann-Roch gives 2 | y+3x
and 12 | z+w. The integral coordinates in this basis are given below.
Take the disjoint unions P and Q of the positive and negative parts. Then
S ⊔ Q and P have identical invariants. Equivalently one may interpolate
from the values on P ⊔ kQ at k = -1. The j-th forward difference at zero
is F(P)(F(Q)-1)^j. Its n-th coefficient vanishes for j > n. Hence the
finite Newton sum in diagonal is the normalized intersection number,
since substituting -1 gives F(P)/F(Q) = F(S) coefficientwise.

The four test surfaces are evaluated independently by torus localization.
At a vertex with tangent weights u,v, a basis monomial of the local
quotient with exponent (c,b) has weight -cu-bv. Thus each box contributes
the weight of the line bundle at this vertex minus r(cu+bv). For the
Euler factors we use the usual Hilbert scheme arm and leg formula
(see Göttsche and Mellit, https://arxiv.org/abs/2210.01059, §3.2 for both
the tangent and the tautological weights). We specialize
the two torus parameters to 1 and n+2 after localization. The weights of
the three homogeneous coordinates are 0,1,n+2 on the plane. On the
quadric use 0,1 and 0,n+2. Each tuple of diagrams of total size n occurs
once. All fit inside n by n boxes. The theorem includes nonvanishing of
the Euler factors. At n = 0 the Hilbert scheme is a point.

Finally polarize the normalized degree 2n polynomial by inclusion-exclusion.
Every word missing any label cancels. Each remaining word is a permutation,
so (2n)! copies occur, canceling the normalization exactly. This works
also for repeated inputs and for n = 0.

These standard geometric identifications explain the numerical model.
The formal theorem computes both intersection numbers in this model by
two triangular recurrences for every n. No Hilbert scheme,
intersection-number oracle or unspecified coefficients are parameters.
-/

namespace OMA.S_mo_253803
noncomputable section
open Finset PowerSeries
open scoped Classical

abbrev Axis := Fin 4

def coords (x y z w : ℤ) : Axis → ℤ :=
  let b := -(y + 3*x) / 2
  ![x, (z - 2*w) / 3 - x, b, (3*w - z) / 4 - b]

def invariants (a : Axis → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a 0, -3*a 0 - 2*a 2, 9*(a 0 + a 1) + 8*(a 2 + a 3),
    3*(a 0 + a 1) + 4*(a 2 + a 3))

abbrev Box (n : ℕ) := Fin n × Fin n
abbrev Diagram (n : ℕ) := Finset (Box n)

def sites (j : Axis) : ℕ := if j.val < 2 then 3 else 4

def diagrams (j : Axis) (n : ℕ) : Finset (Fin (sites j) → Diagram n) :=
  univ.filter fun A =>
    (∑ p, (A p).card) = n ∧
      ∀ p, ∀ b ∈ A p, ∀ c : Box n, c.1 ≤ b.1 → c.2 ≤ b.2 → c ∈ A p

/-- Tangent weights followed by the weight of the chosen line bundle. -/
def frame (j : Axis) (n p : ℕ) : ℤ × ℤ × ℤ :=
  let m : ℤ := n + 2
  if j.val < 2 then
    if p = 0 then (1, m, 0)
    else if p = 1 then (-1, m-1, if j.val = 0 then -1 else 0)
    else (-m, 1-m, if j.val = 0 then -m else 0)
  else
    (if p < 2 then 1 else -1, if p % 2 = 0 then m else -m,
      if j.val = 2 ∧ 2 ≤ p then -1 else 0)

def hook {n : ℕ} (j : Axis) (p : ℕ) (A : Diagram n) (b : Box n) : ℤ :=
  let a : ℤ := (A.filter fun c => c.1 > b.1 ∧ c.2 = b.2).card
  let l : ℤ := (A.filter fun c => c.2 > b.2 ∧ c.1 = b.1).card
  let t := frame j n p
  ((a+1)*t.1 - l*t.2.1) * ((l+1)*t.2.1 - a*t.1)

def weight {n : ℕ} (j : Axis) (p : ℕ) (r : ℤ) (b : Box n) : ℤ :=
  let t := frame j n p
  t.2.2 - r * (b.1.val * t.1 + b.2.val * t.2.1)

def test (r : ℤ) (j : Axis) (n : ℕ) : ℚ :=
  if n = 0 then 1 else
    (∑ A ∈ diagrams j n,
      ((∑ p, ∑ b ∈ A p, weight j p.val r b : ℤ) : ℚ) ^ (2*n) /
        ((∏ p, ∏ b ∈ A p, hook j p.val (A p) b : ℤ) : ℚ)) / (Nat.factorial (2*n) : ℚ)

def disjoint (r : ℤ) (d : Axis → ℕ) : PowerSeries ℚ :=
  ∏ j, (PowerSeries.mk (test r j)) ^ d j

/-- Newton extrapolation at -1 from the nonnegative disjoint unions. -/
def diagonal (n : ℕ) (r : ℤ) (a : Axis → ℤ) : ℚ :=
  let P := disjoint r fun j => (a j).toNat
  let Q := disjoint r fun j => (-(a j)).toNat
  coeff n (P * ∑ k ∈ range (n+1), (1-Q)^k)

/-- Compute the universal constants up to the required order only. -/
def constants (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  f (n+1) * (n+1 : ℚ) -
    ∑ i : Fin n, constants f i.val * f (n - i.val)
termination_by n
decreasing_by exact i.isLt

/-- Evaluate the triangular recurrence for the given surface data. -/
def evaluate (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (∑ i : Fin (n+1), evaluate c i.val * c (n - i.val)) / (n+1 : ℚ)
termination_by n => n
decreasing_by exact i.isLt

def algorithm (n : ℕ) (r : ℤ) (a : Axis → ℤ) : ℚ :=
  evaluate (fun k => ∑ j, (a j : ℚ) * constants (test r j) k) n

abbrev Labels (n : ℕ) := Fin (2*n)

def polarize (op : ℕ → ℤ → (Axis → ℤ) → ℚ) (n : ℕ)
    (g : Labels n → Labels n → ℤ) (h r : Labels n → ℤ) (z w : ℤ) : ℚ :=
  ∑ s ∈ (univ : Finset (Labels n)).powerset,
    (-1 : ℚ) ^ (2*n - s.card) *
      op n (∑ i ∈ s, r i) (coords (∑ i ∈ s, ∑ j ∈ s, g i j) (∑ i ∈ s, h i) z w)

theorem main :
    (∀ (x y z w : ℤ), 2 ∣ y + 3*x → 12 ∣ z+w →
      invariants (coords x y z w) = (x,y,z,w)) ∧
    (∀ (n : ℕ) (j : Axis) (p : ℕ) (A : Diagram n) (b : Box n),
      A.card ≤ n → hook j p A b ≠ 0) ∧
    (∀ (n : ℕ) (r x y z w : ℤ), (Nat.factorial (2*n) : ℚ) * diagonal n r (coords x y z w) =
      (Nat.factorial (2*n) : ℚ) * algorithm n r (coords x y z w)) ∧
    (∀ (d : ℕ) (R : Type) [CommRing R] (v : Fin d → R),
      (∑ s ∈ (univ : Finset (Fin d)).powerset, (-1 : R)^(d-s.card) * (∑ i ∈ s, v i)^d) =
        (Nat.factorial d : R) * ∏ i, v i) ∧
    (∀ (n : ℕ) (g : Labels n → Labels n → ℤ) (h r : Labels n → ℤ) (z w : ℤ),
      polarize diagonal n g h r z w = polarize algorithm n g h r z w) := by
  sorry

end
end OMA.S_mo_253803
