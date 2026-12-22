import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Isotopy of one Antoine necklace in the complement of the other

Source: Daniel Asimov, https://mathoverflow.net/questions/492745 (CC BY-SA).
Credit: @NotAnonymous33

We use isotopy *of A in the complement of B* in the sense of a continuous
one-parameter family of embeddings, starting at the given inclusion.
An ambient isotopy would require homeomorphisms of the whole surrounding
space. The complement obstruction in Moishe Kohan's answer addresses that
stronger requirement. For wild Cantor sets isotopy extension cannot simply
be assumed. Here the intermediate embeddings may change ambient type.

We state the positive answer in greater generality. Both necklaces are
parametrized by Cantor space. The only property of their disjoint closed
zeroth-stage solid tori needed here is that the first necklace lies in
a compact path-connected set T missing the second. Thus the result
applies regardless of linking or subsequent stage choices.

Use product coordinates on real 3-space, with its ordinary topology.
The final closed ball is round, with strictly positive radius. Joint
continuity and injectivity at each time give embeddings by compactness,
also for the level-preserving map into space-time.
-/

namespace OMA.S_mo_492745

abbrev Dust := ℕ → Bool
abbrev Space := ℝ × ℝ × ℝ

def round (c : Space) (r : ℝ) : Set Space :=
  {z | (z.1 - c.1)^2 + (z.2.1 - c.2.1)^2 + (z.2.2 - c.2.2)^2 ≤ r^2}

theorem main :
    ∀ (a b : C(Dust, Space)) (T : Set Space),
      Function.Injective a → Function.Injective b →
      IsCompact T → IsPathConnected T → Set.range a ⊆ T → Disjoint T (Set.range b) →
      ∃ (H : Dust × unitInterval → Space) (c : Space) (r : ℝ),
        Continuous H ∧ (∀ x, H (x, 0) = a x) ∧
        (∀ t, Function.Injective (fun x => H (x, t))) ∧
        (∀ x t, H (x, t) ∉ Set.range b) ∧
        0 < r ∧ Disjoint (round c r) (Set.range b) ∧
        ∀ x, H (x, 1) ∈ round c r := by
  sorry

end OMA.S_mo_492745
