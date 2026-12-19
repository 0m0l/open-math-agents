import OMAStatements.S_arxiv_2606_12482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W hopen hcover g h F₀ F₁ c₀ c₁ hboundary haction hc
  rcases hc with ⟨hc1, hc2, hc3, hc4⟩
  constructor
  · intro i x hi
    dsimp
    simpa using congrArg F₀ (hc1 i x hi)
  constructor
  · intro i j k x hi hj hk
    dsimp
    simpa [map_mul, hboundary] using congrArg F₀ (hc2 i j k x hi hj hk)
  constructor
  · intro i j x hi hj
    constructor
    · dsimp
      simpa using congrArg F₁ (hc3 i j x hi hj).1
    · dsimp
      simpa using congrArg F₁ (hc3 i j x hi hj).2
  · intro i j k l x hi hj hk hl
    dsimp
    simpa [map_mul, haction] using congrArg F₁ (hc4 i j k l x hi hj hk hl)
