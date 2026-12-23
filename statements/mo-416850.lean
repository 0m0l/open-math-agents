import Mathlib

/-!
# A ZFC space that is countably tight iff the Continuum Hypothesis holds
Source: https://mathoverflow.net/questions/416850
The asker wants a space defined in ZFC whose tightness is countable in some models of ZFC
and uncountable in others. Since models cannot be quantified over inside Lean, the claim is
the ZFC-provable form: there is an explicit Hausdorff space that is countably tight when
the continuum hypothesis holds and is not countably tight when it fails. Hence it is
countably tight exactly in the models of CH.
-/

namespace OMA.S_mo_416850

/-- Countable tightness: whenever `x` is in the closure of `A`, it is in the closure of
some countable subset of `A`. -/
def CountablyTight (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (x : X), x ∈ closure A → ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ x ∈ closure B

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    (Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 → CountablyTight X) ∧
    (Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1 → ¬ CountablyTight X) := by
  sorry

end OMA.S_mo_416850
