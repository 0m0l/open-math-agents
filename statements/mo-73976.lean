import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Direct finite-dimensional approximation for surface groups
https://mathoverflow.net/questions/73976

We use the usual presentation of the closed orientable surface of genus k+1:
there are k pairs of generators, with product of commutators R, and one
more pair a,b. The surface relator Raba⁻¹b⁻¹ = 1 is written R a b = b a.
Unitary representations are therefore families of unitary operators satisfying
this equation. Elements can be tested using arbitrary free words on these
generators, since the equation holds exactly in both representations.

The conclusion is the finite matrix coefficient definition of weak containment.
For any finite family of unit vectors and finite set of words all their mixed
coefficients are approximated simultaneously by one finite-dimensional
representation. No factorization through finite groups is used.
-/
noncomputable section
namespace OMA.S_mo_73976
open scoped InnerProductSpace

abbrev Gen (k : ℕ) := Bool ⊕ (Fin k × Bool)
abbrev U (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H ≃ₗᵢ[ℂ] H

variable {k : ℕ} {K : Type} [Group K]
def pairComm (r : Gen k → K) (i : Fin k) : K :=
  let c := r (.inr (i,false))
  let d := r (.inr (i,true))
  c * d * c⁻¹ * d⁻¹

def R (r : Gen k → K) : K := (List.ofFn (pairComm r)).prod

def surface (r : Gen k → K) : Prop :=
  R r * r (.inl false) * r (.inl true) = r (.inl true) * r (.inl false)

theorem main : ∀ {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : Gen k → U H), surface r →
    ∀ (s : Finset H), (∀ x ∈ s, ‖x‖ = 1) → ∀ (F : Finset (FreeGroup (Gen k)))
    (ε : ℝ), 0 < ε → ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (u : Gen k → U V) (j : H → V), surface u ∧
    (∀ x ∈ s, ‖j x‖ = 1) ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ F,
      ‖⟪j x, FreeGroup.lift u w (j y)⟫_ℂ - ⟪x, FreeGroup.lift r w y⟫_ℂ‖ < ε := by
  sorry
end OMA.S_mo_73976
