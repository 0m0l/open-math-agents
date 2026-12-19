import FormalConjectures.ErdosProblems.«1119»
import Mathlib.Algebra.Polynomial.Roots

/-! # A polynomial-family reduction for Erdős Problem 1119

Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos1119_erdos_1119_R2

open Cardinal Order
open scoped Cardinal

/-- Polynomial families, with no uniform degree bound. On the stratum of
functions represented by polynomials of degree at most `n`, evaluation at
`n + 1` distinct complex points is injective by the root bound for the
difference of two polynomials. The product of the value sets has cardinality
at most `m`; then so does the countable union of the strata. -/
def H1 : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → m < 𝔠 →
  ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, ∃ p : Polynomial ℂ, f = fun z => p.eval z) →
    (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) →
    #F ≤ m

/-- Families containing a non-polynomial in the strictly subcontinuum
successor case. This is covered by the classical easy case. -/
def H2 : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → succ m < 𝔠 →
  ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) →
    (∃ f ∈ F, ¬ ∃ p : Polynomial ℂ, f = fun z => p.eval z) →
    (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) →
    #F ≤ m

/-- Families containing a non-polynomial when the continuum is the successor
of the pointwise bound. This is the remainder where independence arises. -/
def H3 : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → m < 𝔠 → succ m = 𝔠 →
  ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) →
    (∃ f ∈ F, ¬ ∃ p : Polynomial ℂ, f = fun z => p.eval z) →
    (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) →
    #F ≤ m

theorem main : H1 → H2 → H3 → type_of% @Erdos1119.erdos_1119 := by
  classical
  intro h₁ h₂ h₃ m hm hmc F hF hval
  by_cases hpoly : ∀ f ∈ F, ∃ p : Polynomial ℂ, f = fun z => p.eval z
  · exact h₁ m hm hmc F hpoly hval
  · have hnon : ∃ f ∈ F, ¬ ∃ p : Polynomial ℂ, f = fun z => p.eval z := by
      by_contra hnone
      apply hpoly
      intro f hf
      by_contra hp
      exact hnone ⟨f, hf, hp⟩
    -- The successor is at most the continuum since `m < 𝔠`.
    rcases lt_or_eq_of_le (Order.succ_le_of_lt hmc) with hlt | heq
    · exact h₂ m hm hlt F hF hnon hval
    · exact h₃ m hm hmc heq F hF hnon hval

end OMA.R_Erdos1119_erdos_1119_R2
