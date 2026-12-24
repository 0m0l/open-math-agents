import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Birational projections of a blown-up surface to three-space
Source: https://mathoverflow.net/questions/123580/blowing-up-a-projective-surface
Credit: @Cameron-Lyons

Use complex projective surfaces and the author's clarification that
the projection is birational onto its image. We give the answer in
intersection and Hilbert polynomial coordinates. We also allow a center
meeting the embedded surface, in which case the map can be rational.

Remove any fixed divisor, then resolve the remaining base points,
including infinitely near points. Over the original smooth degree d
surface X the moving class on this resolution is D minus the sum of
mᵢ Eᵢ in total transform coordinates (pullbacks suppressed).
Here a = H.D, s = D² and the mᵢ are nonnegative. Include the original
blowup, allowing multiplicity zero. The Hodge index inequality is
a² ≥ d s. Write e for the unknown degree of the image Z.

For the resolution f to Z, q is the Hilbert function of the quotient
f_*O/O_Z, supported in dimension at most one. Its second differences
eventually vanish. The length l of R¹f_*O enters by Leray. The two
polynomials below are twice the Euler characteristics from surface
Riemann-Roch and the hypersurface exact sequence. These conditions
apply to every such projection, with no genericity restriction.
We do not assume the degree formula or nonnegativity of the linear
coefficient of q.

An image with only ADE singularities is normal with rational
singularities, so q and l vanish. In the other direction the equality
case gives the original hyperplane system by Hodge index and the
absence of nontrivial numerically trivial line bundles on X. It gives
a smooth image. A center missing the blowup has l = 0 and positive
multiplicity on the exceptional divisor. Thus in this case the
theorem forces a curve of singularities. For unbounded examples use
the graph of projection from the blown-up point with polarization
(n-1,1), i.e. nH - E, and a general projection.
-/

namespace OMA.S_mo_123580

open Function Filter Set
open scoped Classical BigOperators

noncomputable section

structure DataSet (k : ℕ) where
  d : ℕ
  e : ℕ
  a : ℕ
  s : ℤ
  m : Fin k → ℕ
  l : ℕ
  q : ℕ → ℕ

def pg (d : ℕ) : ℤ := (d-1).choose 3

def hypersurface (d : ℕ) (t : ℤ) : ℤ :=
  2*(1+pg d) + (d : ℤ)*t^2 - ((d : ℤ)-4)*d*t

variable {k : ℕ} (P : DataSet k)

def movingSquare : ℤ := P.s - ∑ i, (P.m i : ℤ)^2

def canonicalDegree : ℤ := ((P.d : ℤ)-4)*P.a + ∑ i, (P.m i : ℤ)

def resolved (t : ℤ) : ℤ :=
  2*(1+pg P.d) + movingSquare P*t^2 - canonicalDegree P*t

def projectionData : Prop :=
  5 < P.d ∧ 0 < P.e ∧ 0 < P.a ∧ (P.d : ℤ)*P.s ≤ (P.a : ℤ)^2 ∧
  ∀ᶠ t : ℕ in atTop,
    hypersurface P.e t + 2*(P.q t : ℤ) = resolved P t + 2*(P.l : ℤ) ∧
    P.q (t+2) + P.q t = 2*P.q (t+1)

def original : Prop :=
  P.a = P.d ∧ P.s = P.d ∧ ∀ i, P.m i = 0

def zeroDefects : Prop := P.l = 0 ∧ ∀ᶠ t : ℕ in atTop, P.q t = 0

def classification : Prop :=
  (P.e : ℤ) = movingSquare P ∧ P.d ≤ P.e ∧
  (P.e = P.d ↔ original P) ∧
  (pg P.d = pg P.e ↔ original P) ∧
  (zeroDefects P → original P) ∧
  (∀ᶠ t : ℕ in atTop, 2*((P.q (t+1) : ℤ)-P.q t) =
    (P.e : ℤ)*((P.e : ℤ)-4)-canonicalDegree P) ∧
  ((∃ i, 0 < P.m i) → P.l = 0 → P.d < P.e ∧
    ∀ᶠ t : ℕ in atTop, P.q t < P.q (t+1))

def graphSystem (d n : ℕ) (B : DataSet 1) : Prop :=
  B.d = d ∧ B.a = d*n ∧ B.s = (d : ℤ)*n^2 ∧ B.m 0 = 1 ∧ B.l = 0

theorem main : (∀ k (B : DataSet k), projectionData B → classification B) ∧
    ∀ d : ℕ, 5 < d →
      (∃ B : DataSet 1, B.d = d ∧ projectionData B ∧ original B ∧ zeroDefects B) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ B : DataSet 1, projectionData B ∧ graphSystem d n B ∧
        B.e + 1 = d*n^2) ∧
      ∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧ ∃ B : DataSet 1,
        projectionData B ∧ graphSystem d n B ∧ N < B.e := by
  sorry

end

end OMA.S_mo_123580
