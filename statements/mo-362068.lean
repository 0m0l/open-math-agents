import Mathlib

/-!
# Qualitative characterization of the operators with positive essential lower bound

Source: https://mathoverflow.net/questions/362068

The essential norm is the norm of the class modulo the closed subspace of
compact operators, equivalently the operator-norm distance to that subspace.

For an operator T between real or complex Banach spaces, positivity of the
infimum in the question is equivalent to the following two qualitative tests
on every Banach domain W. Composition by T reflects compactness, and the sum
of the compact W-to-Y operators and the operators T ∘ S is norm-closed.
The bound in the first condition is uniform over all domains and maps.
-/

open scoped ENNReal

noncomputable section

namespace OMA.S_mo_362068

universe u

structure BanachSpace (𝕜 : Type) [RCLike 𝕜] where
  carrier : Type u
  [norm : NormedAddCommGroup carrier]
  [space : NormedSpace 𝕜 carrier]
  [complete : CompleteSpace carrier]

instance {𝕜 : Type} [RCLike 𝕜] (X : BanachSpace.{u} 𝕜) :
    NormedAddCommGroup X.carrier := X.norm

instance {𝕜 : Type} [RCLike 𝕜] (X : BanachSpace.{u} 𝕜) :
    NormedSpace 𝕜 X.carrier := X.space

instance {𝕜 : Type} [RCLike 𝕜] (X : BanachSpace.{u} 𝕜) :
    CompleteSpace X.carrier := X.complete

instance {𝕜 : Type} [RCLike 𝕜] : CoeSort (BanachSpace.{u} 𝕜) (Type u) := ⟨BanachSpace.carrier⟩

variable {𝕜 : Type} [RCLike 𝕜]

def compacts (W X : BanachSpace.{u} 𝕜) : Submodule 𝕜 (W →L[𝕜] X) :=
  compactOperator (RingHom.id 𝕜) W X

instance (W X : BanachSpace.{u} 𝕜) :
    IsClosed (compacts W X : Set (W →L[𝕜] X)) :=
  isClosed_setOfPred_isCompactOperator

abbrev OperatorQuotient (W X : BanachSpace.{u} 𝕜) := (W →L[𝕜] X) ⧸ compacts W X

def essentialNorm {W X : BanachSpace.{u} 𝕜} (S : W →L[𝕜] X) : ℝ :=
  ‖(compacts W X).mkQL S‖

def zeta {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y) : ℝ≥0∞ :=
  sInf {r | ∃ (W : BanachSpace.{u} 𝕜) (S : W →L[𝕜] X),
    ¬ IsCompactOperator S ∧ r = ENNReal.ofReal (essentialNorm (T.comp S) / essentialNorm S)}

def PositiveBound {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (W : BanachSpace.{u} 𝕜) (S : W →L[𝕜] X),
    essentialNorm S ≤ C * essentialNorm (T.comp S)

def HasClosedCompactSum {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y)
    (W : BanachSpace.{u} 𝕜) : Prop :=
  IsClosed {R : W →L[𝕜] Y | ∃ (S : W →L[𝕜] X) (K : W →L[𝕜] Y),
    IsCompactOperator K ∧ R = T.comp S + K}

def ReflectsCompactness {X Y : BanachSpace.{u} 𝕜} (T : X →L[𝕜] Y)
    (W : BanachSpace.{u} 𝕜) : Prop :=
  ∀ S : W →L[𝕜] X, IsCompactOperator (T.comp S) → IsCompactOperator S

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X Y : BanachSpace.{u} 𝕜) (T : X →L[𝕜] Y),
      0 < zeta T ↔
        ∀ W : BanachSpace.{u} 𝕜, ReflectsCompactness T W ∧ HasClosedCompactSum T W := by
  sorry

end OMA.S_mo_362068
