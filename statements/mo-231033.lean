import Mathlib

/-!
# The weak-star closure of closed left ideals corresponding to pure states

ABB, https://mathoverflow.net/questions/231033
Credit @evnsnclr

For a pure state on a complex C⋆-algebra, the left null ideal of its weak-star
continuous extension to the bidual equals the weak-star closure of its original
left null ideal under the canonical embedding.

The opening assumption lets A be a C⋆-algebra, so A may lack a unit. In the
question's assumption that φ is a pure state, a state is a norm-one complex
linear functional positive on every a⋆a, and purity means extremality over ℝ
in the state space. In the sentence specifying the weak-star continuous
extension to A**, the bidual has the first Arens product and canonical
involution, and the extension evaluates a bidual element at φ. In the
display defining the two null ideals, φ applied to x⋆x in A** denotes this
extension. The closure in Q uses the weak-star topology from A*.

Numerical controls used the second-coordinate state on ℂ² and the
first-coordinate vector state on M₂(ℂ). On 16 vectors and 256 matrices,
respectively, with entries in {0, 1, i, 1 − i}, the bidual formulas agreed
with conjugation and the original quadratic evaluation under the
finite-dimensional identification. The zero tests agreed with vanishing
of the second coordinate and vanishing of the first column, respectively.

Not stated here: the examples and speculation about non-pure states concern
the scope of the hypothesis. The projection formulation in ABB's comment
rephrases the equality in Q.
-/

namespace OMA.S_mo_231033

open scoped ComplexOrder

open ContinuousLinearMap

/-- The normed dual of the normed dual. -/
abbrev Bidual (A : Type*) [NonUnitalCStarAlgebra A] :=
  StrongDual ℂ (StrongDual ℂ A)

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The first Arens product, with pairing x(a ↦ y(b ↦ f(a * b))) against f. -/
noncomputable def bidualMul (x y : Bidual A) : Bidual A :=
  x.comp <| (compL ℂ A (StrongDual ℂ A) ℂ y).comp <|
    ((compL ℂ A A ℂ).flip.comp (mul ℂ A)).flip

/-- Conjugate a functional after applying the involution to its argument. -/
noncomputable def dualStar (f : StrongDual ℂ A) : StrongDual ℂ A :=
  (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
    (f.comp (starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap)

/-- The involution on the bidual, given by x⋆(f) = conj (x (f⋆)). -/
noncomputable def bidualStar (x : Bidual A) : Bidual A :=
  LinearMap.mkContinuous
    { toFun := fun f => star (x (dualStar f))
      map_add' := by
        intro f g
        have h : dualStar (f + g) = dualStar f + dualStar g := by
          ext a
          simp [dualStar]
        simp [h]
      map_smul' := by
        intro c f
        have h : dualStar (c • f) = star c • dualStar f := by
          ext a
          simp [dualStar, smul_eq_mul]
        simp [h] }
    ‖x‖ (by
      intro f
      change ‖star (x (dualStar f))‖ ≤ ‖x‖ * ‖f‖
      rw [norm_star]
      refine (x.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg x))
      exact opNorm_le_bound _ (norm_nonneg f) fun a => by
        change ‖star (f (star a))‖ ≤ _
        simpa using f.le_opNorm (star a))

/-- The states are the norm-one positive functionals. -/
def stateSpace : Set (StrongDual ℂ A) :=
  {φ | ‖φ‖ = 1 ∧ ∀ a : A, 0 ≤ φ (star a * a)}

/-- Closure in the weak-star topology of the bidual. -/
def weakStarClosure (s : Set (Bidual A)) : Set (Bidual A) :=
  @closure (Bidual A) (inferInstanceAs (TopologicalSpace (WeakDual ℂ (StrongDual ℂ A)))) s

theorem main :
    ∀ (φ : StrongDual ℂ A), φ ∈ (stateSpace (A := A)).extremePoints ℝ →
      {x : Bidual A | bidualMul (bidualStar x) x φ = 0} =
        weakStarClosure
          (NormedSpace.inclusionInDoubleDual ℂ A '' {a : A | φ (star a * a) = 0}) := by
  sorry

end OMA.S_mo_231033
