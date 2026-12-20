import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
A direct link to the local arithmetic meaning of "unramified", answering
the question about terminology in degree one and the follow-up about
étale cohomology. Take the rank of the MW residue, then reduce mod 2.
This is the residue on the Kummer square class. We prove it vanishes
exactly when adjoining a square root has ramification index one, at
any extension of the discrete valuation away from residue characteristic 2.

The three laws for R(x) = rank(∂^π [x]) below are the defining symbol
rules after applying rank: units have residue zero, [π] has residue 1,
and [xy] = [x] + [y] + η[x][y] becomes additive because residues
commute with η and rank kills η-multiples in degree zero. We derive
R(x)=v(x); neither a residue comparison nor a ramification test is assumed.
The mod 2 test is weaker than requiring the full MW residue to vanish.

Use integer valuations on nonzero elements (arbitrary at zero).
For L = K(√a), spanning by 1,r expresses generation when r² = a.
The proof works also in the split case L = K. We use the usual strict
triangle law for unequal values. The hard direction uses a uniformizer
of L and its quadratic norm, without assuming completeness or Hensel's lemma.
-/

namespace OMA.S_mo_435127

structure DVal (K : Type) [Field K] where
  val : K → ℤ
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  sub : ∀ x y, x ≠ 0 → y ≠ 0 → val x < val y → x - y ≠ 0 ∧ val (x - y) = val x
  uniformizer : ∃ b, b ≠ 0 ∧ val b = 1

theorem main :
    ∀ {K L : Type} [Field K] [Field L] [Algebra K L]
      (v : DVal K) (w : DVal L) (π : K) (R : K → ℤ),
    π ≠ 0 → v.val π = 1 → R π = 1 →
    (∀ u, u ≠ 0 → v.val u = 0 → R u = 0) →
    (∀ x y, x ≠ 0 → y ≠ 0 → R (x * y) = R x + R y) →
    ∀ (a : K), a ≠ 0 →
    R a = v.val a ∧ ∀ (r : L) (e : ℤ),
      r^2 = algebraMap K L a → (∀ b : L, ∃ x y : K, b = algebraMap K L x + algebraMap K L y * r) →
      (2 : L) ≠ 0 → w.val 2 = 0 → 0 < e →
      (∀ x : K, x ≠ 0 → w.val (algebraMap K L x) = e * v.val x) →
      (2 ∣ R a ↔ e = 1) := by
  sorry

end OMA.S_mo_435127
