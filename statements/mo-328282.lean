import Mathlib

/-!
# Iterating the subelliptic estimate for a sum of squares

MathOverflow 328282, Bazin's estimate for powers of the sum-of-squares operator.
https://mathoverflow.net/a/406907

On test functions supported in a fixed compact set, a one-step gain of δ
with lower-bound constant C uniform in the Sobolev order gives a gain of pδ
with constant C^p. The answer uses δ = 2/(k+1), as in its calculation for p = 2.
-/

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace OMA.S_mo_328282

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Test (K : Set E) := {u : 𝓢(E, ℂ) // tsupport (u : E → ℂ) ⊆ K}

noncomputable def fieldDeriv {K : Set E} (hK : IsCompact K) (X : E → E)
    (hX : ContDiff ℝ ∞ X) (u : Test K) : Test K := by
  let v : E → ℂ := fun x ↦ fderiv ℝ (u.1 : E → ℂ) x (X x)
  have hv : tsupport v ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hxK
    have hn : x ∉ tsupport (u.1 : E → ℂ) := fun hx' ↦ hxK (u.2 hx')
    exact hx (by simp [v, fderiv_of_notMem_tsupport ℝ hn])
  have hs : ContDiff ℝ ∞ v :=
    (u.1.smooth'.fderiv_right (by simp)).clm_apply hX
  have hc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hv
  exact ⟨hc.toSchwartzMap hs, hv⟩

noncomputable def sumSquares {K : Set E} (hK : IsCompact K) {m : ℕ}
    (X : Fin m → E → E) (hX : ∀ j, ContDiff ℝ ∞ (X j))
    (u : Test K) : Test K := by
  let v (j : Fin m) := fieldDeriv hK (X j) (hX j) (fieldDeriv hK (X j) (hX j) u)
  refine ⟨∑ j, (v j).1, closure_minimal (fun x hx ↦ ?_) hK.isClosed⟩
  by_contra hxK
  apply hx
  rw [sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Function.notMem_support.mp
    (fun hj ↦ hxK ((v j).2 (subset_tsupport _ hj)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def sobolevNorm (s : ℝ) (u : 𝓢(E, ℂ)) : ℝ :=
  ‖(SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2)) u).toLp
    2 (volume : Measure E)‖

theorem main :
    ∀ {K : Set E} (hK : IsCompact K) {m : ℕ}
      (X : Fin m → E → E) (hX : ∀ j, ContDiff ℝ ∞ (X j))
      (δ C : ℝ), 0 < δ → 0 < C →
      (∀ s (u : Test K), C * sobolevNorm (s + δ) u.1 ≤
        sobolevNorm s (sumSquares hK X hX u).1) →
      ∀ (p : ℕ) s (u : Test K), C ^ p * sobolevNorm (s + p * δ) u.1 ≤
        sobolevNorm s (((sumSquares hK X hX)^[p]) u).1 := by
  sorry

end OMA.S_mo_328282
