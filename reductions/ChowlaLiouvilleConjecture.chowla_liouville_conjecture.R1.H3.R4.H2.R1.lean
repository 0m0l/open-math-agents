import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H2

/-!
# Prime-dilation reduction for scale invariance of Liouville Cesàro correlations

Reduces the composite scale-invariance step `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H2`
(comparing Cesàro averages at scales `h * N` and `N` for arbitrary `h ≥ 1`) to prime dilations `p`,
factoring out the general multiplicative telescoping lemma for asymptotic dilation invariance.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1

open Filter
open scoped Topology

/-- Multiplicative telescoping of asymptotic dilation invariance: if `f (p * N) - f N → 0` for
every prime `p`, then `f (h * N) - f N → 0` for every positive integer `h ≥ 1`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ),
    (∀ p : ℕ, p.Prime → Tendsto (fun N : ℕ => f (p * N) - f N) atTop (𝓝 0)) →
    ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ => f (h * N) - f N) atTop (𝓝 0)

/-- Prime-dilation scale invariance for Cesàro averages of even-length Liouville correlations. -/
def H2 : Prop :=
  ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ c p : ℕ, 1 ≤ c → p.Prime →
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 (p * N),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / ((p * N : ℕ) : ℝ) -
          (∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4.H2 := by
  intro htele hprime k hk g hmono hpos c h hc hh
  let f : ℕ → ℝ := fun M =>
    (∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (M : ℝ)
  exact htele f (fun p hp => hprime k hk g hmono hpos c p hc hp) h hh

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1
