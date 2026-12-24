import Mathlib

/-!
# Graphs determined by monohedral, edge-to-edge tilings of the plane
Source: https://mathoverflow.net/questions/334453

A concrete obstruction answering the question: the graph obtained by joining
x and y when either is across the distinguished edge of the other cannot
contain a four-vertex clique. The statement abstracts only the fact that each
tile has one distinguished edge; geometric details are not needed for this
obstruction.
-/

namespace OMA.S_mo_334453

theorem main : ∀ {Tile : Type*} (across : Tile → Tile),
    ¬ ∃ v : Fin 4 → Tile, Function.Injective v ∧
      ∀ i j, i ≠ j → (across (v i) = v j ∨ across (v j) = v i) := by
  sorry

end OMA.S_mo_334453
