import Mathlib
/-! # Universal ZFC set theory?
Source: https://mathoverflow.net/questions/368848

The stronger obstruction for arbitrary first-order theories with an infinite model:
there is no set-sized model into which every model even injects. In particular this
rules out universality by isomorphisms to transitive subclasses for ZFC, independently
of any large cardinal assumptions. All models range over the same arbitrary universe.
-/
namespace OMA.S_mo_368848
universe u
theorem main : ∀ (L : FirstOrder.Language.{u,u}) (T : L.Theory),
    (∃ M : FirstOrder.Language.Theory.ModelType.{u,u,u} T, Infinite M) →
    ¬ ∃ M : FirstOrder.Language.Theory.ModelType.{u,u,u} T,
      ∀ N : FirstOrder.Language.Theory.ModelType.{u,u,u} T, Nonempty (N ↪ M) := by sorry
end OMA.S_mo_368848
