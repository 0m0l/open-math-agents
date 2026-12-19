import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1
import Mathlib

-- Reduction Erdos60.erdos_60.variants.two_copies.R1.H1.R1.H1.R1 of step Erdos60.erdos_60.variants.two_copies.R1.H1.R1.H1
-- Credit: @haiyu-nb

/-!
# Positivity versus uniqueness of the three-path set

The parent step (`R1.H1.R1.H1`) asks, for an extremal `C₄`-free graph `F` on
`Fin n` and a non-edge `uv`, that the set

`{p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v}`

of oriented three-edge paths from `u` to `v` has at least two elements.

The two halves of that conclusion have very different strength, so this
reduction separates them:

* `H1` — the set is **nonempty**: `1 ≤ ncard`.  This is the part that follows
  from extremality alone: if no oriented three-path joins `u` and `v`, then
  adding the missing edge `uv` creates no four-cycle, so `F + uv` is a
  `C₄`-free graph with `ex(n, C₄) + 1` edges, contradicting
  `card_edgeFinset_le_extremalNumber`.
* `H2` — the set does **not** have exactly one element: `ncard ≠ 1`.  This is
  the genuine combinatorial core (the doubling / edge-switch phenomenon), and
  it is where all the difficulty lives.

`main` records that `H1` together with `H2` yields the parent step by
`omega`; neither hypothesis restates the target, and neither depends on an
answer.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1

open SimpleGraph Filter Set

/-- Structural half, provable from extremality: at least one oriented
three-path between the endpoints of a missing edge. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
      1 ≤ ({p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v} :
        Set (Fin n × Fin n)).ncard

/-- Open core: the three-path set is never a singleton (doubling). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
      ({p : Fin n × Fin n | F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v} :
        Set (Fin n × Fin n)).ncard ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1.H1 := by
  intro hH1 hH2
  filter_upwards [hH1, hH2] with n hn1 hn2
  intro F inst hfree hedge u v huv hnon
  have hpos := hn1 F hfree hedge u v huv hnon
  have hne := hn2 F hfree hedge u v huv hnon
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1_H1_R1
