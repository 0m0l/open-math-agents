import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair projections and gap certificates for Lipschitz least squares

Source: https://mathoverflow.net/questions/376349

The variables are vectors, with a square-loss objective and an upper bound
on the distance for each pair. The pair formula is the exact projection used
in cyclic Dykstra splitting. Updating the edge correction updates only the
pair and preserves the primal–dual iterate relation. The finite-edge
certificate is a dual lower bound with an additional squared-distance
term and an exact gap decomposition. A common shrink also turns
a point whose violations are bounded by a given tolerance into a feasible
point when all radii have a positive lower bound.

The constraint uses distances because for nonnegative radii it is equivalent
to the squared-distance constraint in the source. The objective here is half
of the source objective and has the same minimizer.
-/

namespace OMA.S_mo_376349

open scoped BigOperators InnerProductSpace

noncomputable def clip {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (d : V) : V :=
  if ‖d‖ ≤ R then d else (R/‖d‖) • d

noncomputable def correction {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (a b : V) : V := (1/2 : ℝ) • ((a-b)-clip R (a-b))

noncomputable def loss {I V : Type} [Fintype I] [NormedAddCommGroup V]
    (g z : I → V) : ℝ :=
  ∑ i, ‖z i-g i‖^2/2

noncomputable def adjoint {I E V : Type} [DecidableEq I] [Fintype E] [NormedAddCommGroup V]
    (l r : E → I) (p : E → V) (i : I) : V :=
  ∑ e, ((if l e = i then p e else 0) - (if r e = i then p e else 0))

noncomputable def dualPoint {I E V : Type} [DecidableEq I] [Fintype E] [NormedAddCommGroup V]
    (l r : E → I) (g : I → V) (p : E → V) : I → V :=
  fun i => g i-adjoint l r p i

noncomputable def pairSum {I E V : Type} [Fintype E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (l r : E → I) (p : E → V) (z : I → V) : ℝ :=
  ∑ e, ⟪p e, z (l e)-z (r e)⟫_ℝ

noncomputable def lowerBound {I E V : Type} [DecidableEq I] [Fintype I] [Fintype E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) : ℝ :=
  let a := dualPoint l r g p
  loss g a + pairSum l r p a - ∑ e, R e*‖p e‖

def feasible {I E V : Type} [NormedAddCommGroup V]
    (l r : E → I) (R : E → ℝ) (z : I → V) : Prop :=
  ∀ e, ‖z (l e)-z (r e)‖ ≤ R e

noncomputable def shrink {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V) (rho err : ℝ) (z : I → V) : I → V :=
  fun i => c+(rho/(rho+err)) • (z i-c)

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R : ℝ) (a b : V), 0 ≤ R →
      let c := correction R a b
      let p := a-c
      let q := b+c
      ‖p-q‖ ≤ R ∧ ∀ x y : V, ‖x-y‖ ≤ R →
        ‖p-a‖^2+‖q-b‖^2+‖x-p‖^2+‖y-q‖^2 ≤ ‖x-a‖^2+‖y-b‖^2) ∧
    (∀ (I E V : Type) [DecidableEq I] [Fintype I] [Fintype E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (z : I → V),
      (loss g z-lowerBound l r R g p = loss (dualPoint l r g p) z +
        (∑ e, (R e*‖p e‖-⟪p e,z (l e)-z (r e)⟫_ℝ))) ∧
      (feasible l r R z → lowerBound l r R g p + loss (dualPoint l r g p) z ≤ loss g z)) ∧
    (∀ (I E V : Type) [DecidableEq I] [DecidableEq E] [Fintype E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (l r : E → I) (R : E → ℝ) (g : I → V) (p : E → V) (e : E), l e ≠ r e →
      let z := dualPoint l r g p
      let yₗ := z (l e)+p e
      let yᵣ := z (r e)-p e
      let c := correction (R e) yₗ yᵣ
      let z' := dualPoint l r g (Function.update p e c)
      z' (l e) = yₗ-c ∧ z' (r e) = yᵣ+c ∧
      (∀ i, i ≠ l e → i ≠ r e → z' i = z i)) ∧
    (∀ (I E V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (l r : E → I) (R : E → ℝ) (c : V) (rho err : ℝ) (z : I → V),
      0 < rho → 0 ≤ err → (∀ e, rho ≤ R e) →
      (∀ e, ‖z (l e)-z (r e)‖ ≤ R e+err) →
      feasible l r R (shrink c rho err z) ∧
      loss z (shrink c rho err z) = (err/(rho+err))^2*loss (fun _ => c) z) := by
  sorry

end OMA.S_mo_376349
