import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From the Dirac CAR to the single-particle CCR

Source: https://mathoverflow.net/questions/184333
Credit: @samuelkahessay

Smear the four components against a pair of two-component Schwartz functions.
The delta in the mixed CAR gives the L² pairing. We use the creation convention
for φ, writing C for φ and A for π. The upper doublet creates the Pauli sector.

We take the Pauli observables in the question in their position representation,
with normalization p = -∂. Specify their matrix elements by applying the conjugate
field to the output. The question is whether these prescriptions give well-defined
operators on the created states and yield the CCR there. This concerns the common
Schwartz domain. It assumes the indicated one-particle interpretation and makes
no assertion about convergence of a relativistic dynamics.
-/

namespace OMA.S_mo_184333
noncomputable section

open SchwartzMap MeasureTheory
open scoped SchwartzMap InnerProductSpace

abbrev Space := Fin 3 → ℝ
abbrev Spin := EuclideanSpace ℂ (Fin 2)
abbrev Pauli := 𝓢(Space, Spin)
abbrev Dirac := Pauli × Pauli

def L : Pauli →L[ℂ] Lp Spin 2 (volume : Measure Space) :=
  SchwartzMap.toLpCLM ℂ Spin 2 volume

def pairing (f g : Dirac) : ℂ := ⟪L f.1, L g.1⟫_ℂ + ⟪L f.2, L g.2⟫_ℂ

def coord (i : Fin 3) : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def position (i : Fin 3) : Module.End ℂ Pauli :=
  (SchwartzMap.smulLeftCLM Spin (coord i)).toLinearMap

def momentum (j : Fin 3) : Module.End ℂ Pauli :=
  -((SchwartzMap.evalCLM ℂ Space Spin (Pi.single j (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℂ Space Spin)).toLinearMap

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def createPlus (C : Dirac →ₗ[ℂ] Module.End ℂ V) (Ω : V) : Pauli →ₗ[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) (M₂ := V) Ω).comp (C.comp (LinearMap.inl ℂ Pauli Pauli))

def represents (A : Dirac → Module.End ℂ V) (Ω : V) (T : Pauli →ₗ[ℂ] V)
    (B : Module.End ℂ Pauli) (D : Module.End ℂ (LinearMap.range T)) : Prop :=
  ∀ f g : Pauli, A (f, 0) (D (T.rangeRestrict g)).val = ⟪L f, L (B g)⟫_ℂ • Ω

theorem main :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (C : Dirac →ₗ[ℂ] Module.End ℂ V) (A : Dirac → Module.End ℂ V)
    (Ω : V), Ω ≠ 0 → (∀ f, A f Ω = 0) →
    (∀ f g v, A f (C g v) + C g (A f v) = pairing f g • v) →
    let T := createPlus C Ω
    Function.Injective T ∧
    (∀ B : Module.End ℂ Pauli, ∃! D, represents A Ω T B D) ∧
    ∀ (i j : Fin 3) (X P : Module.End ℂ (LinearMap.range T)),
      represents A Ω T (position i) X → represents A Ω T (momentum j) P →
      ∀ v, X (P v) - P (X v) = if i = j then v else 0 := by
  sorry

end
end OMA.S_mo_184333
