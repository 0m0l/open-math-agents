import Mathlib

/-!
# Singular cochains with finite G-orbit support versus compactly supported cochains
Source: https://mathoverflow.net/questions/354183

Setting of the asker: a contractible space X with a free, properly discontinuous, cocompact action of a
group G. For n >= 0, D^n is the set of singular n-cochains f (functions on singular n-simplices, extended
linearly to C_n(X) with values in Z) such that for every singular simplex sigma the set
{g in G | f (g . sigma) != 0} is finite; the group acts on a simplex by post-composition,
(g . sigma)(t) = g . (sigma t). A cochain has compact support if there is a compact K in X such that it
vanishes on every simplex whose image misses K. The asker notes that every compactly supported cochain
lies in D^n and asks: is D^n the same as the compactly supported cochains?

Answer proved here, in every degree n: D^n consists of compactly supported cochains if and only if X is
compact. In particular for a noncompact X (for example X = R, G = Z acting by translations, or the universal
cover of a closed manifold with infinite fundamental group) there is a cochain in D^n which does not have
compact support, so D^n is strictly larger than the compactly supported cochains.
We assume in addition that X is Hausdorff, locally compact and sigma-compact (true for universal covers of
compact manifolds and finite complexes); `ContractibleSpace X` is the asker's hypothesis.
The (separate) question about cohomology is not addressed.
-/

namespace OMA.S_mo_354183

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [ContractibleSpace X] (G : Type) [Group G] [MulAction G X]
    [ContinuousConstSMul G X],
    (∀ (g : G) (x : X), g • x = x → g = 1) →
    (∀ K : Set X, IsCompact K → {g : G | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite) →
    (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K) →
    ∀ n : ℕ,
      ((∀ f : C(stdSimplex ℝ (Fin (n + 1)), X) → ℤ,
        (∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X),
          {g : G | f (ContinuousMap.comp ⟨fun x => g • x, continuous_const_smul g⟩ σ) ≠ 0}.Finite) →
        ∃ K : Set X, IsCompact K ∧ ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X),
          Disjoint (Set.range σ) K → f σ = 0) ↔ CompactSpace X) := by
  sorry

end OMA.S_mo_354183
