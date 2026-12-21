import Mathlib.NumberTheory.Height.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Fintype.Prod

/-!
# Height counts need not determine the real topology
Jonah Sinick, https://mathoverflow.net/questions/108839
Credit: @PianothShaveck

This answers the broader question at the end, not the converse to
Bombieri–Lang. In every dimension d+2 take two smooth, geometrically
integral Zariski opens of the same affine space over Q. Use the same
ordinary multiplicative projective height [1:x:y:z₁:…:z_d] on both.
The result holds for all fields with admissible absolute values,
in particular for every number field, and for every cutoff.

On real points there is not even a continuous surjection from Y onto X.
Thus the arithmetic data fail to determine even this topological
distinction. The examples are birational. No projective or general-type
claim is made.
-/
namespace OMA.S_mo_108839
noncomputable section

abbrev Space (K : Type*) (d : ℕ) := K × K × (Fin d → K)

def X (K : Type*) [Zero K] [One K] (d : ℕ) : Set (Space K d) :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 1 ∧ (p.1 ≠ 1 ∨ p.2.1 ≠ 0)}

def Y (K : Type*) [Zero K] [One K] (d : ℕ) : Set (Space K d) :=
  {p | p.1 ≠ 0 ∧ p.1 ≠ 1}

def height {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {d : ℕ}
    (p : Space K d) : ℝ :=
  Height.mulHeight (Sum.elim ![1, p.1, p.2.1] p.2.2 : Fin 3 ⊕ Fin d → K)

theorem main : ∀ d : ℕ,
    (∀ (K : Type) [Field K] [Height.AdmissibleAbsValues K],
      (∃ e : X K d ≃ Y K d, ∀ p, height (e p).val = height p.val) ∧
      ∀ T : ℝ, Nonempty ({p : X K d // height p.val ≤ T} ≃
        {q : Y K d // height q.val ≤ T})) ∧
    ¬ ∃ f : Y ℝ d → X ℝ d, Continuous f ∧ Function.Surjective f := by
  sorry

end
end OMA.S_mo_108839
