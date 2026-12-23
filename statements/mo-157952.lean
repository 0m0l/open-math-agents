import Mathlib

/-!
# The Haar integral on uniform spaces

Source: https://mathoverflow.net/questions/157952
Credit: @vince-gonzalez

The post asks after the research status of Haar measure on *uniform spaces*, with a stated interest
in compact uniform spaces and their corresponding Haar probability, and lists the literature it is
working from (Loomis 1948, Lewin 1966, Christensen 1970, Howes 1995) together with a dispute over
whether Loomis's proofs are correct.

Formalized here is the classical group statement that this literature sets out to generalize, and
only that: for a second-countable topological group, with `K₀` a compact set of nonempty interior,
the Haar measure attached to `K₀` is left invariant, is normalized so that `K₀` has measure one, and
is pinned down by that normalization -- a sigma-finite left-invariant measure gives `K₀` measure one
exactly when it *is* that Haar measure. Taking `K₀` to be the whole group, in the compact case, this
is the Haar probability the post refers to. Nothing here concerns uniform spaces, which carry no
group structure, and nothing here settles the bibliographic question the post actually asks.
-/

namespace OMA.S_mo_157952

open MeasureTheory MeasureTheory.Measure TopologicalSpace

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (K₀ : PositiveCompacts G),
    (haarMeasure K₀).IsMulLeftInvariant ∧ haarMeasure K₀ K₀ = 1 ∧
      ∀ mu : Measure G, SigmaFinite mu → mu.IsMulLeftInvariant →
        (mu K₀ = 1 ↔ haarMeasure K₀ = mu) := by
  sorry

end OMA.S_mo_157952
