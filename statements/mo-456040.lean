import Mathlib

/-!
# The nerve and realization of a thin category

Source: https://mathoverflow.net/questions/456040
Credit: @marcusbuffett

A thin category is presented by its preorder of objects. Its nerve is
the simplicial set of weakly increasing chains, with simplex maps acting
by reindexing. Its geometric realization glues one Euclidean simplex
per chain along the reindexing maps, using the final topology of the
simplex charts. For a partial order, the nondegenerate simplices are the
strict chains of the order complex.
-/

namespace OMA.S_mo_456040

open CategoryTheory Simplicial Opposite

universe u

def chains (P : Type u) [Preorder P] : SSet.{u} where
  obj Δ := Fin (Δ.unop.len + 1) →o P
  map f := ↾fun x => x.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Barycentric (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

def pushWeights {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (a : Barycentric n) : Barycentric m :=
  ⟨fun j => ∑ i, if f i = j then a.1 i else 0, by
    constructor
    · intro j
      apply Finset.sum_nonneg
      intro i _
      split
      · exact a.2.1 i
      · exact le_rfl
    · rw [Finset.sum_comm]
      simpa using a.2.2⟩

abbrev Pieces (S : SSet.{u}) :=
  Σ n : ℕ, S.obj (op (SimplexCategory.mk n)) × Barycentric n

inductive Gluing (S : SSet.{u}) : Pieces S → Pieces S → Prop where
  | reindex (n m : ℕ) (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
      (c : S.obj (op (SimplexCategory.mk m))) (a : Barycentric n) :
      Gluing S ⟨n, S.map f.op c, a⟩ ⟨m, c, pushWeights f.toOrderHom a⟩

def Realization (S : SSet.{u}) := Quot (Gluing S)

def chart (S : SSet.{u}) (n : ℕ) (c : S.obj (op (SimplexCategory.mk n)))
    (a : Barycentric n) : Realization S :=
  Quot.mk _ ⟨n, c, a⟩

instance (S : SSet.{u}) : TopologicalSpace (Realization S) :=
  ⨆ n, ⨆ c : S.obj (op (SimplexCategory.mk n)),
    TopologicalSpace.coinduced (chart S n c) inferInstance

theorem main :
    (∀ (P : Type u) [Preorder P],
      Nonempty (nerve P ≅ chains P) ∧ Nonempty (Realization (nerve P) ≃ₜ Realization (chains P))) ∧
    (∀ (P : Type u) [PartialOrder P] (n : ℕ) (c : ComposableArrows P n),
      c ∈ (nerve P).nonDegenerate n ↔ StrictMono c.obj) := by
  sorry

end OMA.S_mo_456040
