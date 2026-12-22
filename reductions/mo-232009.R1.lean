import OMAStatements.S_mo_232009
import Mathlib

/-!
# Reduction of MathOverflow 232009 (tree-chromatic number at most the Hadwiger number?)

If `K_(t+1)` is not a minor of `G` and `G` is `t`-colourable (that is, Hadwiger's conjecture holds
for `G` at `t`), the one-bag tree-decomposition (a single node whose bag is all of `V`) has
chromatic number `χ(G) ≤ t`, so `Υ(G) ≤ χ(G) ≤ t`. `H1` is this case.

`H2` is the remaining case: graphs with no `K_(t+1)` minor that are not `t`-colourable, that is,
counterexamples to Hadwiger's conjecture at `t`. Hadwiger's conjecture is known for `t ≤ 5`, so
`H2` is about `t ≥ 6`, and there the question (whether `Υ(G) ≤ η(G)` survives where `χ(G) ≤ η(G)`
might fail) is open.
-/

namespace OMA.R_mo_232009_R1

/-- The case where `G` is `t`-colourable (Hadwiger's conjecture holds for `G` at `t`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    ¬ OMA.S_mo_232009.HasCliqueMinor G (t + 1) → G.chromaticNumber ≤ t →
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
        OMA.S_mo_232009.IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

/-- The open case: graphs with no `K_(t+1)` minor that are not `t`-colourable. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    ¬ OMA.S_mo_232009.HasCliqueMinor G (t + 1) → ¬ G.chromaticNumber ≤ t →
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
        OMA.S_mo_232009.IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

theorem main : H1 → H2 → type_of% @OMA.S_mo_232009.main := by
  intro h1 h2 V _ G t hm
  by_cases h : G.chromaticNumber ≤ t
  · exact h1 V G t hm h
  · exact h2 V G t hm h

end OMA.R_mo_232009_R1
