import Mathlib

/-!
# Hajłasz–Sobolev functions lie in every fractional Sobolev space of lower order
Source: https://mathoverflow.net/questions/296645

The asker defines, for `α ∈ (0,1)` and `p > 1`, the fractional (Gagliardo) Sobolev space
`W^{α,p}(ℝⁿ)` (functions in `L^p` with finite Gagliardo double integral
`∫∫ |f(x)-f(y)|^p / |x-y|^{n+αp} dx dy`) and the Hajłasz–Sobolev space `M^{α,p}(ℝⁿ)`
(functions in `L^p` admitting a nonnegative `g ∈ L^p` with
`|f(x)-f(y)| ≤ |x-y|^α (g(x)+g(y))` for almost every `(x,y)`), and asks for relationships
between these spaces.

Claim proved here: for every `n ≥ 1`, `p > 1` and `0 < β < α < 1`,
`M^{α,p}(ℝⁿ) ⊆ W^{β,p}(ℝⁿ)`, i.e. every Hajłasz–Sobolev function of order `α` has finite
Gagliardo energy of every order `β < α`. (Proof: near the diagonal the Hajłasz inequality bounds
the integrand by `2^{p-1} |x-y|^{(α-β)p-n} (g(x)^p+g(y)^p)`, integrable since `(α-β)p > 0`;
off the diagonal `|f(x)-f(y)|^p ≤ 2^{p-1}(|f(x)|^p+|f(y)|^p)` and `|x-y|^{-n-βp}` is integrable
at infinity.) Both spaces are defined directly below, exactly as in the question; the
almost-everywhere clause is with respect to Lebesgue measure on `ℝⁿ × ℝⁿ`.
-/

namespace OMA.S_mo_296645

open MeasureTheory

/-- The Hajłasz–Sobolev space `M^{α,p}(ℝⁿ)` of the question. -/
def InHajlaszSobolev (n : ℕ) (α p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, MemLp g (ENNReal.ofReal p) ∧ (∀ x, 0 ≤ g x) ∧
      ∀ᵐ z ∂(volume.prod volume), |f z.1 - f z.2| ≤ ‖z.1 - z.2‖ ^ α * (g z.1 + g z.2)

/-- The fractional Sobolev space `W^{s,p}(ℝⁿ)` of the question (finite Gagliardo energy). -/
def InFracSobolev (n : ℕ) (s p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) ∧
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p / ‖x - y‖ ^ ((n : ℝ) + s * p)) < ⊤

theorem main : ∀ (n : ℕ) (α β p : ℝ), 0 < n → 0 < β → β < α → α < 1 → 1 < p →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, InHajlaszSobolev n α p f → InFracSobolev n β p f := by
  sorry

end OMA.S_mo_296645
