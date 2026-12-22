import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# When is it true that $Z(A)^{**} = Z(A^{**})$ for a C*-algebra $A$?

Source: https://mathoverflow.net/questions/395550

For every complex C*-algebra $A$, the canonical image of $Z(A)^{**}$ is
contained in $Z(A^{**})$. Equality holds exactly when the functionals in $A^*$
vanishing on $Z(A)$ are the operator-norm closed linear span of the functionals
$x \mapsto \varphi(ax-xa)$, with $a \in A$ and $\varphi \in A^*$.

The center of the enveloping von Neumann algebra is expressed by commutation
with the canonical copy of $A$. That copy is weak-* dense in $A^{**}$ and the
canonical product on $A^{**}$ is separately weak-* continuous. Pairing the
commutator with $\varphi$ gives precisely the test in `bidualCenter`.

For every complex Hilbert space $H$, the center of the Banach bidual of $B(H)$
consists of scalars precisely when $H$ is finite-dimensional. The canonical
image of $Z(B(H))^{**}$ consists of scalars in every dimension. Thus for nonzero
$H$, its bidual is a factor precisely when $H$ is finite-dimensional. The
center formulation also covers the zero Hilbert space.
-/

namespace OMA.S_mo_395550

noncomputable section

universe u v

abbrev Bidual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  StrongDual ℂ (StrongDual ℂ E)

open ContinuousLinearMap

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The center as a complex subspace of the algebra. -/
def algebraCenter : Submodule ℂ A := (NonUnitalSubalgebra.center ℂ A).toSubmodule

/-- The continuous dual map of the inclusion of the center in the algebra. -/
def restrictCenter : StrongDual ℂ A →L[ℂ] StrongDual ℂ (algebraCenter A) :=
  (compL ℂ (algebraCenter A) A ℂ).flip (algebraCenter A).subtypeL

/-- A functional obtained by pairing a commutator with a continuous linear functional. -/
def commutatorFunctional (a : A) (φ : StrongDual ℂ A) : StrongDual ℂ A :=
  φ.comp (mul ℂ A a - (mul ℂ A).flip a)

/-- The norm-closed linear span in the continuous dual of all commutator functionals. -/
def commutatorSpan : Submodule ℂ (StrongDual ℂ A) :=
  (Submodule.span ℂ {f | ∃ a φ, f = commutatorFunctional A a φ}).topologicalClosure

/-- The center of the bidual, tested against the canonical copy of the algebra. -/
def bidualCenter : Set (Bidual A) :=
  {x | ∀ a φ, x (commutatorFunctional A a φ) = 0}

/-- The image of the bidual of the center under the bidual of the inclusion. -/
def centerBidualImage : Set (Bidual A) :=
  Set.range fun x : Bidual (algebraCenter A) => x.comp (restrictCenter A)

/-- Scalar multiples of the canonical image of the identity operator. -/
def operatorScalars (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Set (Bidual (H →L[ℂ] H)) :=
  Set.range (fun c : ℂ => c • NormedSpace.inclusionInDoubleDual ℂ (H →L[ℂ] H) 1)

theorem main :
    (∀ (A : Type u) [NonUnitalCStarAlgebra A],
      centerBidualImage A ⊆ bidualCenter A ∧
        (centerBidualImage A = bidualCenter A ↔
          commutatorSpan A = (restrictCenter A).ker)) ∧
    (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      centerBidualImage (H →L[ℂ] H) = operatorScalars H ∧
        (bidualCenter (H →L[ℂ] H) = operatorScalars H ↔ FiniteDimensional ℂ H)) := by sorry

end

end OMA.S_mo_395550
