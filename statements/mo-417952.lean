import Mathlib

/-!
# Are fibers in the corona of H^∞ separable?

Source: https://mathoverflow.net/questions/417952
Credit: Sudharsan Rajendiran

Let `M(H^∞)` be the maximal ideal space (character space with the Gelfand, i.e. weak-*,
topology) of the Banach algebra `H^∞` of bounded holomorphic functions on the open unit
disk `𝔻` with the sup norm, and for `z` in the closed disk let `M_z` be the fiber
`{φ ∈ M(H^∞) | φ(id) = z}`. For `z` on the unit circle the fiber `M_z` contains a copy of
`βℕ - ℕ`, which the asker says suggests that `M_z` is not separable; the asker asks
whether `M_z` is separable.

Formalisation conventions: `H^∞` is the subalgebra of bounded continuous functions on the
subtype `𝔻 = Metric.ball 0 1` (sup norm) consisting of restrictions of functions that are
complex differentiable on `𝔻`; its character space is Mathlib's
`WeakDual.characterSpace ℂ Hinf`. The coordinate function is passed as any element `ι`
of `Hinf` with `ι w = w` for all `w`. We state the direction suggested by the asker:
for every `z` with `‖z‖ = 1`, the fiber over `z` is NOT a separable space.
-/

namespace OMA.S_mo_417952

/-- The open unit disk, as a subtype of `ℂ`. -/
abbrev Disk : Type := Metric.ball (0 : ℂ) 1

/-- The Banach algebra `H^∞(𝔻)`: bounded continuous functions on the disk that are
restrictions of functions complex differentiable on the disk, with the sup norm. -/
def Hinf : Subalgebra ℂ (BoundedContinuousFunction Disk ℂ) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ w : Disk, f w = F w}
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F * G, hF.mul hG, fun w => by simp [hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F + G, hF.add hG, fun w => by simp [hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, differentiableOn_const c, fun w => by simp⟩

/-- The fiber of the maximal ideal space of `H^∞` over `z`, where `ι` is the
coordinate function. -/
def fiber (ι : Hinf) (z : ℂ) : Set (WeakDual.characterSpace ℂ Hinf) :=
  {φ | φ ι = z}

theorem main :
    ∀ (ι : Hinf), (∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ)) →
      ∀ z : ℂ, ‖z‖ = 1 → ¬ TopologicalSpace.SeparableSpace (fiber ι z) := by
  sorry

end OMA.S_mo_417952
