import Mathlib

/-!
# Is there an interesting model structure on sSet whose fibered objects are exactly contractible Kan Complexes?

Source: https://mathoverflow.net/questions/426738
Credit: @bufoproover

The fibrant objects of the Kan–Quillen and Joyal model structures on simplicial
sets are the Kan complexes and the ∞-categories, respectively: the map to the
terminal simplicial set Δ⁰ is a Kan fibration or a Joyal fibration (isofibration),
respectively.

A simplicial set X is a contractible Kan complex exactly when X ⟶ Δ⁰ is a
trivial Kan fibration. This means that every commutative square with this
terminal map on the right and a boundary inclusion ∂Δⁿ ⟶ Δⁿ on the left
admits a diagonal filler making both triangles commute. Here [n] is the
ordered set {0, …, n}, and n runs over all natural numbers, including zero.
In the formal statement, the chosen terminal object represents Δ⁰.

The question asks for a model structure on sSet whose fibrant objects are
exactly the contractible Kan complexes. It sets aside the construction in
which the fibrations are the trivial Kan fibrations, the cofibrations are the
maps with the left lifting property against them, and every map is a weak
equivalence. Taking interesting to mean that at least one map is not a weak
equivalence, the negative answer is: in every model structure on sSet with
exactly these fibrant objects, every simplicial map is a weak equivalence.
No classification of the possible cofibrations is asserted.
-/

namespace OMA.S_mo_426738

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem main :
    ∀ (M : ModelCategory SSet),
      letI := M.categoryWithFibrations
      letI := M.categoryWithWeakEquivalences
      (∀ X : SSet, IsFibrant X ↔
        SSet.modelCategoryQuillen.I.rlp (terminal.from X)) →
      ∀ (X Y : SSet) (f : X ⟶ Y), WeakEquivalence f := by
  sorry

end OMA.S_mo_426738
