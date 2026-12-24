import Mathlib

/-!
The fixed weights do not even determine injectivity in degree one.
Compare the affine plane and the principal open xy ≠ 1, smooth
quasi-projective varieties with the same linear action of the torus
(t,t⁻¹), parametrized by t = exp z. They agree on an invariant
neighbourhood of their only fixed point, with weights +1 and -1.

Use the exponential description of integral H¹: on a paracompact
locally contractible space a class is a continuous nowhere-zero complex
function modulo exponentials of continuous functions. On a Borel space
E ×_T X these functions and logarithms are precisely the invariant ones
on E × X by the quotient topology. Use a usual contractible free E
(e.g. infinite-dimensional punctured complex Hilbert space). We need
only the simple connectivity and local path connectivity of E × ℂ²,
and continuity of orbit maps. This works for any such model of E.

On the plane every invariant unit has an invariant log. On the open,
1-xy restricts to 1 above the fixed point but has no log even before
taking the quotient, as witnessed by (1,1-exp z).
-/
namespace OMA.S_mo_134810
noncomputable section

open Complex
abbrev Plane := ℂ × ℂ
abbrev Cut := {p : Plane // 1 - p.1 * p.2 ≠ 0}

def movePt (z : ℂ) (p : Plane) : Plane := (exp z * p.1, exp (-z) * p.2)

def torusInv {E : Type} (a : ℂ → E → E) (f : E × Plane → ℂ) : Prop :=
  ∀ z e p, f (a z e, movePt z p) = f (e,p)

theorem main : ∀ (E : Type) [TopologicalSpace E] [Nonempty E]
    [SimplyConnectedSpace (E × Plane)] [LocallyPathConnectedSpace (E × Plane)]
    (a : ℂ → E → E), (∀ e, a 0 e = e) → (∀ e, Continuous fun z => a z e) →
    (∀ p : Plane, (∀ z, movePt z p = p) ↔ p = 0) ∧
    (∀ f : E × Plane → ℂ, Continuous f → (∀ x, f x ≠ 0) → torusInv a f →
      ∃ L : E × Plane → ℂ, Continuous L ∧ torusInv a L ∧ ∀ x, exp (L x) = f x) ∧
    ∃ F : E × Plane → ℂ, Continuous F ∧ torusInv a F ∧
      (∀ e, F (e,0) = 1) ∧ (∀ e, ∀ p : Cut, F (e,p.val) ≠ 0) ∧
      ¬ ∃ L : E × Cut → ℂ, Continuous L ∧ ∀ e p, exp (L (e,p)) = F (e,p.val) := by
  sorry

end
end OMA.S_mo_134810
