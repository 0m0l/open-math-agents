import Mathlib

/-!
# Fundamental groups of reduced subgroup lattices

Source: https://mathoverflow.net/questions/138111

For a group `G`, let `Σ' G` (`ReducedSubgroupPoset G`) denote the reduced subgroup poset of all
nontrivial proper subgroups of `G`, ordered by inclusion. Equipping `Σ' G` with its Alexandrov
(upper-set) topology `Topology.WithUpperSet (ReducedSubgroupPoset G)` — whose fundamental group is
canonically isomorphic to the fundamental group of the order complex `Δ(Σ' G)` — define
`L(G, H₀) := FundamentalGroup (Topology.WithUpperSet (ReducedSubgroupPoset G))
(Topology.WithUpperSet.toUpperSet H₀)` (`ReducedSubgroupPi1 G H₀`) for a basepoint `H₀ ∈ Σ' G`.

The MathOverflow post asks which groups `G` are fixed (up to isomorphism) by `L`, i.e., satisfy
`L(G) ≃* G`, and more generally what types of groups can arise as fundamental groups of reduced
subgroup lattices.

`theorem main` establishes four structural results answering these questions:
1. For every non-simple group `G` and every basepoint `H₀ ∈ Σ' G`, `L(G, H₀)` is a free group.
2. For every nontrivial free group `G`, and for every group `G` that is not 3-generated,
   `L(G, H₀)` is trivial for every basepoint `H₀ ∈ Σ' G`.
3. Consequently, every group `G` admitting a basepoint `H₀ ∈ Σ' G` with `L(G, H₀) ≃* G` must be
   a 3-generated non-abelian simple group (in particular, no non-simple group, no abelian group,
   and no group requiring more than 3 generators is fixed by `L`).
4. Trivial and nontrivial free groups arise as fundamental groups of reduced subgroup lattices of
   finite abelian groups: `FreeGroup (Fin 0)`, `FreeGroup (Fin 1)` (isomorphic to `ℤ`), and
   `FreeGroup (Fin p)` for every prime `p`.
-/

namespace OMA.S_mo_138111

universe u

/-- The reduced subgroup poset `Σ' G` of all nontrivial proper subgroups of `G`, ordered by
inclusion. -/
abbrev ReducedSubgroupPoset (G : Type u) [Group G] : Type u :=
  { H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤ }

/-- The fundamental group `π₁(Σ' G, H₀)` of the reduced subgroup poset equipped with the
Alexandrov (upper-set) topology. -/
abbrev ReducedSubgroupPi1 (G : Type u) [Group G] (H₀ : ReducedSubgroupPoset G) : Type u :=
  FundamentalGroup (Topology.WithUpperSet (ReducedSubgroupPoset G))
    (Topology.WithUpperSet.toUpperSet H₀)

theorem main :
    (∀ (G : Type u) [Group G], ¬ IsSimpleGroup G →
      ∀ H₀ : ReducedSubgroupPoset G,
        ∃ (S : Type u), Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup S)) ∧
    (∀ (S : Type u), Nonempty S →
      ∀ H₀ : ReducedSubgroupPoset (FreeGroup S),
        Subsingleton (ReducedSubgroupPi1 (FreeGroup S) H₀)) ∧
    (∀ (G : Type u) [Group G],
      (∀ x y z : G, Subgroup.closure ({x, y, z} : Set G) ≠ ⊤) →
      ∀ H₀ : ReducedSubgroupPoset G,
        Subsingleton (ReducedSubgroupPi1 G H₀)) ∧
    (∀ (G : Type u) [Group G] (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* G) →
        IsSimpleGroup G ∧
        (∃ x y : G, x * y ≠ y * x) ∧
        (∃ x y z : G, Subgroup.closure ({x, y, z} : Set G) = ⊤)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin 0))) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
      Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin 1))) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H₀ : ReducedSubgroupPoset G),
        Nonempty (ReducedSubgroupPi1 G H₀ ≃* FreeGroup (Fin p))) := by
  sorry

end OMA.S_mo_138111
