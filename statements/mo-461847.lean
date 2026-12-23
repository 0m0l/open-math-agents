import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Data.Real.Basic

/-!
# Failure of the algebraic tensor comparison for the forgetful functor

Source: https://mathoverflow.net/questions/461847

We answer the explicit forgetful-functor subquestion negatively. Take the
base algebra to be ℝ and the Hopf algebra to be ℝ[t] with primitive
generator t and antipode t ↦ −t. A finite-dimensional left module over
ℝ[t] is a finite-dimensional real vector space with a linear operator.
Its module homomorphisms are precisely the linear maps intertwining
these operators. Object and Intertwines below use these coordinates.

An element of the algebraic tensor product of End(U) with itself has a
finite presentation as a sum of pure tensors. The conclusion exhibits a
natural endomorphism of the two-variable tensor functor which has no
such presentation. The endomorphism projects onto the generalized null
space of the difference of the two t-actions.
-/

open scoped TensorProduct

namespace OMA.S_mo_461847

structure Object where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module ℝ carrier]
  [finite : Module.Finite ℝ carrier]
  action : carrier →ₗ[ℝ] carrier

instance : CoeSort Object Type := ⟨Object.carrier⟩
instance (V : Object) : AddCommGroup V := V.group
instance (V : Object) : Module ℝ V := V.module
instance (V : Object) : Module.Finite ℝ V := V.finite

def Intertwines {V W : Object} (f : V →ₗ[ℝ] W) : Prop :=
  f.comp V.action = W.action.comp f

structure Unary where
  atObject : (V : Object) → V →ₗ[ℝ] V
  natural : ∀ (V W : Object) (f : V →ₗ[ℝ] W), Intertwines f →
    f.comp (atObject V) = (atObject W).comp f

structure Binary where
  atPair : (V W : Object) → (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W)
  natural : ∀ (V W X Y : Object) (f : V →ₗ[ℝ] X) (g : W →ₗ[ℝ] Y),
    Intertwines f → Intertwines g →
    (TensorProduct.map f g).comp (atPair V W) =
      (atPair X Y).comp (TensorProduct.map f g)

theorem main :
    ∃ B : Binary, ¬ ∃ (n : ℕ) (L R : Fin n → Unary),
      ∀ V W, B.atPair V W =
        ∑ i, TensorProduct.map ((L i).atObject V) ((R i).atObject W) := by
  sorry

end OMA.S_mo_461847
