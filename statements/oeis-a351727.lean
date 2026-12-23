import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace OMA.S_oeis_a351727

/-- Trappmann–Kouznetsov, equation (10) for b = e: the circular segment cut
by the vertical chord through L and its conjugate, with both endpoints removed. -/
def initialRegion (L : ℂ) : Set ℂ :=
  {z | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}

/-- The normalized Kneser Abel function, on a connected neighborhood of the
initial region and the real line. The injectivity and translation-cover conditions
are Criterion 1; the real restriction is the strictly increasing 4-logarithm. -/
def IsKneserAbel (α : ℂ → ℂ) (L : ℂ) : Prop :=
  0 < L.im ∧ Complex.log L = L ∧
  (∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ initialRegion L ⊆ U ∧
    (∀ x : ℝ, (x : ℂ) ∈ U) ∧ DifferentiableOn ℂ α U) ∧
  α 1 = 0 ∧
  (∀ z ∈ initialRegion L, Complex.exp z ∈ initialRegion L →
    α (Complex.exp z) = α z + 1) ∧
  Set.InjOn α (initialRegion L) ∧
  (∀ w : ℂ, ∃ z ∈ initialRegion L, ∃ k : ℤ, w = α z + (k : ℂ)) ∧
  (∀ x : ℝ, (α (x : ℂ)).im = 0 ∧ α ((Real.exp x : ℝ) : ℂ) = α (x : ℂ) + 1) ∧
  StrictMono (fun x : ℝ => (α (x : ℂ)).re)

/-- Integer formed from the proposed decimal prefix, with the decimal point removed. -/
def prefixInt : ℕ :=
  2075968335058065833574392795134533608218230677029314707635083348823037593106577919477912677373356093134821

/-- A351727: the proposed 102 fractional digits of e tetrated to height e.
The inverse Abel equation α(x) = e picks the real Kneser tetration value at e. -/
theorem main :
    ∃ (L : ℂ) (α : ℂ → ℂ) (x : ℝ), IsKneserAbel α L ∧
      α (x : ℂ) = ((Real.exp 1 : ℝ) : ℂ) ∧
      (prefixInt : ℝ) / (10 : ℝ)^102 ≤ x ∧
      x < ((prefixInt : ℝ) + 1) / (10 : ℝ)^102 := by
  sorry

end OMA.S_oeis_a351727
