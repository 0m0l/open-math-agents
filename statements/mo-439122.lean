import Mathlib

/-!
# Weakly null tensors and strong convergence of operators and adjoints

Source: https://mathoverflow.net/questions/439122

This states Question 2 over the complex numbers. The completed projective
tensor product of a Banach space E with its dual is realized as the
norm-closed linear span of the elementary evaluations on B(E*).
In the canonical duality an elementary tensor x ⊗ f acts by
T ↦ (Tf)(x). The norm of a finite sum of these evaluations is
its projective norm, by the duality with bounded bilinear forms on
E × E*. Weak convergence is tested by every continuous linear
functional on this predual.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_439122

open Filter Topology

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

abbrev Operators (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Dual E →L[ℂ] Dual E

/-- Pair an elementary tensor with a bounded operator on the dual. -/
noncomputable def elementaryEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (f : Dual E) : Dual (Operators E) :=
  (ContinuousLinearMap.apply ℂ ℂ x).comp (ContinuousLinearMap.apply ℂ (Dual E) f)

/-- Concrete normed-space realization of the projective tensor product. -/
noncomputable def predual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Submodule ℂ (Dual (Operators E)) :=
  (Submodule.span ℂ {u | ∃ (x : E) (f : Dual E), u = elementaryEval x f}).topologicalClosure

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : ℕ → predual E) (T : ℕ → Operators E),
    (∀ φ : Dual (predual E), Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) →
    (∃ C : ℝ, ∀ n, ‖T n‖ ≤ C) →
    (∀ f : Dual E, Tendsto (fun n ↦ T n f) atTop (𝓝 0)) →
    (∀ g : Dual (Dual E), Tendsto (fun n ↦ g.comp (T n)) atTop (𝓝 0)) →
    Tendsto (fun n ↦ (u n : Dual (Operators E)) (T n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_439122
