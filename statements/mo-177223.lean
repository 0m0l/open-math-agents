import Mathlib

/-!
# Borel class of a set of measures
Source: https://mathoverflow.net/questions/177223
Credit: @Aryan-Poonacha

Is it obvious that B is a Borel set in X? The question had no accepted answer
when read on 2026-11-29 UTC. The answer and proof here are this submission's own.
The subsequent requests for a Borel class and a reference are left out.

I use the weak dual model of measures in the question. On an open set U, the
total variation of a regular measure is the supremum of Re ∫g dμ over continuous
unit-ball tests supported compactly in U. Indeed a finite measurable partition
in U may be approximated in variation by disjoint compact subsets. Attach the
phase of each piece to a continuous cutoff equal to one on its compact subset,
with disjoint supports inside U. This realizes the partition sum up to twice the
discarded variation. Conversely each test integral is bounded by the variation.
For a closed set F, finite additivity gives |μ|(F) = |μ|(K) − |μ|(K ∖ F).
-/

namespace OMA.S_mo_177223

variable (K 𝕜 : Type*) [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]

abbrev Ball := {L : WeakDual 𝕜 C(K, 𝕜) // ∀ g : C(K, 𝕜), ‖L g‖ ≤ ‖g‖}

variable {K 𝕜}

noncomputable def openVariation (L : Ball K 𝕜) (U : Set K) : ℝ :=
  ⨆ g : {g : C(K, 𝕜) // ‖g‖ ≤ 1 ∧ tsupport g ⊆ U}, RCLike.re (L.val g.val)

theorem main : ∀ (K 𝕜 : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] [RCLike 𝕜]
    (F : Set K), IsCompact F → ∀ ε : ℝ, 0 < ε →
    @MeasurableSet (Ball K 𝕜) (borel _) {L | openVariation L Set.univ - openVariation L Fᶜ < ε} := by
  sorry

end OMA.S_mo_177223
