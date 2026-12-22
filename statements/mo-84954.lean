import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
First question. Identify T* M and TM by the metric. The condition is flatness.
We work in arbitrary real charts and use the Nijenhuis integrability criterion
for a smooth almost complex structure. A pair (X,A) in the moving frame
means the horizontal lift of X plus the vertical lift of A. In coordinates
the second component is A - Γ(x)(X,v). The first component is constant,
so the bracket of these fields is vertical and has the same components
in either frame. We take actual directional derivatives to compute it,
without postulating any lift-bracket identity. Testing all pairs in this
frame tests the whole tensor at every point of every tangent fiber.
Γ can be any differentiable torsion-free connection, in particular Levi-Civita.
-/
namespace OMA.S_mo_84954
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Symbols (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] V

def J (p : E × E) : E × E := (-p.2,p.1)

noncomputable def variation (Γ : E → Symbols E) (x v : E) (p q : E × E) : E :=
  deriv (fun t : ℝ => q.2 - Γ (x + t • p.1) q.1 (v + t • (p.2 - Γ x p.1 v))) 0

noncomputable def bracket (Γ : E → Symbols E) (x v : E) (p q : E × E) : E × E :=
  (0, variation Γ x v p q - variation Γ x v q p)

noncomputable def nij (Γ : E → Symbols E) (x v : E) (p q : E × E) :=
  bracket Γ x v (J p) (J q) - bracket Γ x v p q -
  J (bracket Γ x v (J p) q) - J (bracket Γ x v p (J q))

noncomputable def curvature (Γ : E → Symbols E) (x X Y v : E) : E :=
  fderiv ℝ Γ x X Y v - fderiv ℝ Γ x Y X v +
    Γ x X (Γ x Y v) - Γ x Y (Γ x X v)

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → Symbols E) (x : E), DifferentiableAt ℝ Γ x →
    (∀ a b, Γ x a b = Γ x b a) →
    ((∀ v p q, nij Γ x v p q = 0) ↔ ∀ X Y v, curvature Γ x X Y v = 0) := by
  sorry
end OMA.S_mo_84954
