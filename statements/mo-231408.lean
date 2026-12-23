import Mathlib

/-! # Finite dimensional subrepresentations in a Fréchet space
https://mathoverflow.net/questions/231408

Counterexample to the original invariant complement question: constants on the upper half
plane. The diagonal subgroup of PSL(2,ℝ) contains the dilation z ↦ 2z, so stability under
the simple group would in particular imply stability under this single pullback.
-/
namespace OMA.S_mo_231408
abbrev H := {p : ℝ × ℝ // 0 < p.2}
def Smooth (f : H → ℝ) : Prop := ∀ p : H, ∃ g : ℝ × ℝ → ℝ,
  ContDiffAt ℝ (⊤ : ℕ∞) g p.val ∧ (∀ᶠ q in nhds p, f q = g q.val)
def dil (p : H) : H := ⟨(2*p.val.1, 2*p.val.2), mul_pos (by norm_num) p.property⟩
theorem main : ¬ ∃ W : Submodule ℝ (H → ℝ),
  (∀ f ∈ W, Smooth f) ∧
  (∀ f ∈ W, f ∘ dil ∈ W) ∧
  (∀ c : ℝ, (fun _ : H => c) ∈ W → c = 0) ∧
  (∀ f, Smooth f → ∃ c : ℝ, ∃ w ∈ W, f = (fun _ => c) + w) := by sorry
end OMA.S_mo_231408
