import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

/-!
# Invariant Ricci-flat Kähler metrics and averaging of Kähler classes

Source: https://mathoverflow.net/questions/117631 (the answer, and the first comment on the
answer).
Credit: @yhay81

The question asks why a holomorphic involution of a K3 surface is an isometry of a
Kähler-Einstein metric `g`. The answer argues: there is a unique Ricci-flat Kähler metric in
each Kähler class, so for a holomorphic automorphism `ι`, the metric `g` is `ι`-invariant if and
only if its Kähler class is. The first comment on the answer adds: averaging a Kähler form over
a finite group `G` acting holomorphically gives a `G`-invariant Kähler class.

Both steps are stated here in their abstract form, which is all the thread uses:

1. (answer) a group `G` acts on a set `K` of classes and on a set `M` of metrics, and
   `Φ : K → M` (the metric of a class) is `G`-equivariant and injective (one metric per class
   and distinct classes give distinct metrics). Then `Φ κ` is `g`-invariant if and only if `κ`
   is `g`-invariant.
2. (comment) a finite group `G` acts linearly on a real vector space `V` (the cohomology), and
   `C ⊆ V` (the Kähler cone) is convex and `G`-stable. Then for every `κ ∈ C` the average
   `(1/|G|) ∑_{g ∈ G} g • κ` lies in `C` and is fixed by every element of `G`.

Not stated here: the existence and uniqueness of Ricci-flat Kähler metrics (Yau's theorem),
which the answer quotes, and the second comment's remark that a given metric need not be
invariant.
-/

namespace OMA.S_mo_117631

theorem main :
    (∀ (G K M : Type) [Group G] [MulAction G K] [MulAction G M] (Φ : K → M),
        (∀ (g : G) (κ : K), Φ (g • κ) = g • Φ κ) → Function.Injective Φ →
          ∀ (g : G) (κ : K), g • Φ κ = Φ κ ↔ g • κ = κ) ∧
    (∀ (G V : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
        [DistribMulAction G V] [SMulCommClass G ℝ V] (C : Set V),
        Convex ℝ C → (∀ (g : G), ∀ v ∈ C, g • v ∈ C) → ∀ κ ∈ C,
          ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ) ∈ C ∧
            ∀ h : G, h • ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ) =
              (Fintype.card G : ℝ)⁻¹ • ∑ g : G, g • κ) := by
  sorry

end OMA.S_mo_117631
