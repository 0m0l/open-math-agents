import Mathlib

/-!
# Norm of projection onto functions of mean zero

Let `X` be a finite set and let `Y` be a (nontrivial) Banach space over `𝕜` (`ℝ` or `ℂ`).
On the space `ℓ²(X; Y)` of functions `ζ : X → Y` equipped with the `ℓ²` norm, consider the
linear projection `Q` onto the subspace of mean-zero functions:
`(Q ζ) x = ζ x - |X|⁻¹ • ∑ s, ζ s`.

When `|X| ≤ 1` (or `Y` is trivial), `Q = 0` has norm `0`. For `|X| = 2`, `Q` always has
operator norm `1` for every nontrivial Banach space `Y`. For `|X| ≥ 3`, `Q` has operator
norm `1` if and only if `Y` is a Hilbert space (i.e., its norm is induced by an inner
product over `𝕜`).

Source: https://mathoverflow.net/questions/243941
-/

namespace OMA.S_mo_243941

/-- The projection `Q` on `ℓ²(X; Y)` onto the subspace of mean-zero functions, given by
`(Q ζ) x = ζ x - |X|⁻¹ • ∑ s, ζ s`. -/
noncomputable def meanZeroProj (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    PiLp 2 (fun _ : X => Y) →L[𝕜] PiLp 2 (fun _ : X => Y) :=
  ContinuousLinearMap.id 𝕜 _ -
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : X => Y)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : X =>
        ((Fintype.card X : 𝕜)⁻¹) • ∑ s : X,
          (ContinuousLinearMap.proj (R := 𝕜) s).comp
            (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : X => Y)).toContinuousLinearMap)

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X]
      (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [Nontrivial Y],
      (Fintype.card X = 2 → ‖meanZeroProj 𝕜 X Y‖ = 1) ∧
      (3 ≤ Fintype.card X →
        (‖meanZeroProj 𝕜 X Y‖ = 1 ↔ Nonempty (InnerProductSpace 𝕜 Y))) := by
  sorry

end OMA.S_mo_243941
