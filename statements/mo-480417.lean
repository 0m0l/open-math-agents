import Mathlib

/-!
# Iterating Amann's extrapolation step

Source: https://mathoverflow.net/questions/480417

In Section 6 of Amann's notes, put `R = (w + A_0)⁻¹`, viewed as an endomorphism
of `E_0`. It is bounded, injective, and has dense range `D(A_0)`. In coordinates
on `E_0`, every adjacent inclusion of the negative integer scale is `R`.
In particular, the original space maps to level `-n` by `R ^ n`, and completing
in the next inverse-resolvent norm always gives another copy of `E_0`.

A completion comes with an embedding, not a literal identification of its
elements with the old space. The first assertion identifies any chosen
completion uniquely, with its embedding fixed. The second realizes all levels
as nested images in a single algebraic inductive limit, as in Remark 6.1(a).
The shifted operators `w + A_{-n}` agree there: on level `-n` their domain
is the image of level `-(n-1)` and, in the coordinates, their action is the
identity from the preceding level to level `-n`. Subtracting `w` times the
inclusion gives the unshifted operators. Fractional levels in the notes are
inserted by applying the same interpolation functors to adjacent couples;
using the canonical identifications of the couples does not change those
interpolation spaces up to isomorphism.
-/

namespace OMA.S_mo_480417

noncomputable section

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The embedding from level `-i` to level `-j` in resolvent coordinates. -/
def step (R : X →L[𝕜] X) (i j : ℕ) (_ : i ≤ j) :
    (fun _ : ℕ => X) i →ₗ[𝕜] (fun _ : ℕ => X) j :=
  (R ^ (j - i)).toLinearMap

/-- A common ambient vector space, with no claim that it is Banach. -/
abbrev Ambient (R : X →L[𝕜] X) :=
  Module.DirectLimit (fun _ : ℕ => X) (step R)

def level (R : X →L[𝕜] X) (n : ℕ) : X →ₗ[𝕜] Ambient R :=
  Module.DirectLimit.of 𝕜 ℕ (fun _ : ℕ => X) (step R) n

universe v

theorem main :
    ∀ [CompleteSpace X] (R : X →L[𝕜] X), Function.Injective R → DenseRange R →
    (∀ n : ℕ, DenseRange (R ^ n : X →L[𝕜] X)) ∧
    (∀ (n : ℕ) (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      (e : X →L[𝕜] Y), DenseRange e → (∀ x, ‖e x‖ = ‖(R ^ n) x‖) →
      ∃! F : Y ≃ₗᵢ[𝕜] X, ∀ x, F (e x) = (R ^ n) x) ∧
    (∃ A : Ambient R ≃ₗ[𝕜] Ambient R,
      (∀ n, Function.Injective (level R n)) ∧
      (∀ n x, level R (n + 1) (R x) = level R n x) ∧
      (∀ n x, A (level R n x) = level R (n + 1) x) ∧
      (∀ n x, A (level R (n + 1) x) ∈ Set.range (level R (n + 1)) ↔
        x ∈ Set.range R) ∧
      (⋃ n, Set.range (level R n)) = Set.univ) := by sorry

end

end OMA.S_mo_480417
