import Mathlib

/-!
# Model theory of Banach algebras

Source: https://mathoverflow.net/questions/307026
Credit: @bufoproover

Let A be a complex Banach algebra, not assumed to have a unit. Suppose that
for every x, y in A and every real ε > 0 there is a real δ > 0 such that
every z in A with ‖z - x * y‖ < δ is exactly u * v for some u, v in A with
‖u - x‖ < ε and ‖v - y‖ < ε. The radius δ may depend on x, y, and ε.

Must some metric ultrapower of A satisfy the same formula? In the
nontrivial reading of the question, the ultrafilter is countably incomplete
on an arbitrary index set, so in particular a principal ultrafilter does
not count. The metric ultrapower consists of bounded families modulo
families whose norms tend to zero along the ultrafilter. Multiplication
is pointwise on representatives, and the quotient norm is the real
ultralimit of the coordinate norms. Thus exact equality of a product
with z in the ultrapower means that the norm of their difference has
ultralimit zero, not that the representatives agree pointwise.

The statement gives the negative answer: the existence of such an
ultrapower does not follow for every A satisfying the formula.
-/

namespace OMA.S_mo_307026

open Filter

def OpenMultiplication (A : Type*) [NonUnitalNormedRing A] : Prop :=
  ∀ (x y : A) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : A, ‖z - x * y‖ < δ →
        ∃ u v : A, ‖u - x‖ < ε ∧ ‖v - y‖ < ε ∧ z = u * v

abbrev BoundedFamily (ι A : Type*) [PseudoMetricSpace A] :=
  @BoundedContinuousFunction ι A (⊥ : TopologicalSpace ι) inferInstance

noncomputable def UltrapowerOpenMultiplication {ι A : Type*}
    [NonUnitalNormedRing A] (U : Ultrafilter ι) : Prop :=
  let L (f : ι → A) : ℝ := Filter.limUnder (U : Filter ι) (fun i => ‖f i‖)
  ∀ (x y : BoundedFamily ι A) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : BoundedFamily ι A, L (fun i => z i - x i * y i) < δ →
        ∃ u v : BoundedFamily ι A,
          L (fun i => u i - x i) < ε ∧
          L (fun i => v i - y i) < ε ∧
          L (fun i => z i - u i * v i) = 0

theorem main :
    ¬ (∀ (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
        [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A],
      OpenMultiplication A →
        ∃ (ι : Type*) (U : Ultrafilter ι),
          ¬ CountableInterFilter (U : Filter ι) ∧
            UltrapowerOpenMultiplication (A := A) U) := by
  sorry

end OMA.S_mo_307026
