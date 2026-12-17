import Mathlib

/-!
# Sharp endpoint information for the Sobolev intersection estimate

Source: https://mathoverflow.net/questions/228946

The Sobolev space is represented by the graph of the three distributional
partial derivatives inside four copies of real L², with the Hilbert graph
norm. Testing against Schwartz functions is an equivalent definition of the
weak derivative for square-integrable functions and derivatives.

The original question uses the symbol M₂ both for the operator norm and for
an optimal intersection estimate at p = 2. We write the operator norm as
`‖T‖` and use `bestConstant` for the optimal intersection estimate, including
at p = 2. The endpoint p = 1 gives the supplied constant exactly. At every
1 < p ≤ 2, the supremum of the optimal intersection estimates among
operators with any prescribed positive constants a = M₁ < b = ‖T‖ is b.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace LineDeriv

noncomputable section

namespace OMA.S_mo_228946

abbrev Space := Fin 3 → ℝ
abbrev SquareIntegrable := Lp ℝ 2 (volume : Measure Space)
abbrev Graph := PiLp 2 (fun _ : Option (Fin 3) => SquareIntegrable)
abbrev Test := SchwartzMap Space ℝ

noncomputable def axis (i : Fin 3) : Space := Pi.single i 1

noncomputable def weakEquation (i : Fin 3) (φ : Test) : Graph →L[ℝ] ℝ :=
  (innerSL ℝ ((∂_{axis i} φ).toLp 2 volume)).comp
      (PiLp.proj 2 (fun _ : Option (Fin 3) => SquareIntegrable) none) +
  (innerSL ℝ (φ.toLp 2 volume)).comp
      (PiLp.proj 2 (fun _ : Option (Fin 3) => SquareIntegrable) (some i))

noncomputable def sobolev : Submodule ℝ Graph :=
  ⨅ i : Fin 3, ⨅ φ : Test, (weakEquation i φ).ker

abbrev HOne := sobolev

noncomputable def value (f : HOne) : Space → ℝ := (f.val none : SquareIntegrable)

noncomputable def lpNorm (p : ℝ≥0∞) (f : HOne) : ℝ :=
  (eLpNorm (value f) p volume).toReal

noncomputable def bestConstant (p : ℝ≥0∞) (T : HOne →L[ℝ] ℝ) : ℝ :=
  sSup {r | ∃ f : HOne, MemLp (value f) p volume ∧ r = ‖T f‖ / (‖f‖ + lpNorm p f)}

theorem main :
    (∀ (p : ℝ) (T : HOne →L[ℝ] ℝ), bestConstant (ENNReal.ofReal p) T ≤ ‖T‖) ∧
    (∀ (p a b c : ℝ), 1 < p → p ≤ 2 → 0 < a → a < b → c < b →
      ∃ T : HOne →L[ℝ] ℝ,
        ‖T‖ = b ∧ bestConstant 1 T = a ∧ c < bestConstant (ENNReal.ofReal p) T) := by sorry

end OMA.S_mo_228946
