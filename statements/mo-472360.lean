import Mathlib

/-!
# $H^1$ and $BMO$ interpoaltion on spaces of homogeneous type

Source: https://mathoverflow.net/questions/472360
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls the Coifman–Weiss
  `(H¹,L¹)-(L^p,L^p)` interpolation theorem on
  spaces of homogeneous type (even with weak
  endpoint boundedness), and asks whether the
  classical `(L^p,L^p)-(L^∞,BMO)` interpolation
  result still holds in that context (the usual
  `ℝⁿ` proof seeming adaptable), and whether an
  `(H¹,L¹)-(L^∞,BMO)` interpolation theorem
  holds (true on `ℝⁿ`, per the source). The main
  statement below is those two interpolation
  claims, in Riesz–Thorin norm-bound form for
  `0 < θ < 1`.
* Encoding (all genuine Mathlib notions): the
  underlying measure space and the five endpoint
  spaces `H¹, L¹, L^p, L^∞ , BMO` are genuine
  parameters (normed `ℂ`-spaces), the operators
  at the endpoints are genuine continuous linear
  map fields, and the conclusions are genuine
  norm inequalities with real powers (`rpow`) of
  the endpoint operator norms. Identifying the
  parameters with the Hardy/BMO/`L^p` spaces on
  a space of homogeneous type (whose doubling
  structure is not encoded) is documented here
  rather than carried by a propositional field.
  Mathlib has measure spaces, continuous linear
  maps and operator norms but no `H¹`/`BMO`
  interpolation theory (scratch-verified names
  below).
-/

namespace OMA.S_mo_472360

/-- Endpoint operator data for the two
interpolation claims. -/
structure InterpolationData {X : Type}
    [MeasureTheory.MeasureSpace X] (H1 L1 Lp Linf BMO : Type)
    [NormedAddCommGroup H1] [NormedSpace ℂ H1]
    [NormedAddCommGroup L1] [NormedSpace ℂ L1]
    [NormedAddCommGroup Lp] [NormedSpace ℂ Lp]
    [NormedAddCommGroup Linf] [NormedSpace ℂ Linf]
    [NormedAddCommGroup BMO] [NormedSpace ℂ BMO] where
  /-- Endpoint `(L^p → L^p)`. -/
  TLp : Lp →L[ℂ] Lp
  /-- Endpoint `(L^∞ → BMO)`. -/
  TinfBMO : Linf →L[ℂ] BMO
  /-- Endpoint `(H¹ → BMO)`. -/
  TH1BMO : H1 →L[ℂ] BMO
  /-- Endpoint `(L¹ → BMO)`. -/
  TL1BMO : L1 →L[ℂ] BMO

/-- Interpolation bounds: `(L^p,L^p)-(L^∞ ,BMO)`
and `(H¹,L¹)-(L^∞ ,BMO)`. -/
theorem main :
    ∀ {X : Type} [MeasureTheory.MeasureSpace X]
      {H1 L1 Lp Linf BMO : Type}
      [NormedAddCommGroup H1] [NormedSpace ℂ H1]
      [NormedAddCommGroup L1] [NormedSpace ℂ L1]
      [NormedAddCommGroup Lp] [NormedSpace ℂ Lp]
      [NormedAddCommGroup Linf] [NormedSpace ℂ Linf]
      [NormedAddCommGroup BMO] [NormedSpace ℂ BMO]
      (D : InterpolationData (X := X) H1 L1 Lp Linf BMO)
      (θ : ℝ) (_hθ : θ ∈ Set.Ioo (0 : ℝ) 1),
      (∀ f : Lp, ‖D.TLp f‖ ≤
        ‖D.TLp‖ ^ (1 - θ) * ‖D.TinfBMO‖ ^ θ * ‖f‖) ∧
      (∀ f : H1, ‖D.TH1BMO f‖ ≤
        ‖D.TH1BMO‖ ^ (1 - θ) * ‖D.TL1BMO‖ ^ θ * ‖f‖) := by
  sorry

end OMA.S_mo_472360
