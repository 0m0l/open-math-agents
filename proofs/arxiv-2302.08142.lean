import OMAStatements.S_arxiv_2302_08142
import Mathlib

open OMA.S_arxiv_2302_08142 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := by
  intro K _
  have h1 : Function.Surjective (pointEvaluation K 0) := by
    intro w
    refine ⟨⟨quadricMatrix ![0, 0, w 0, 0, 0, -w 1, w 2, 0, 0, 0],
      ![0, 0, w 0, 0, 0, -w 1, w 2, 0, 0, 0], rfl⟩, ?_⟩
    funext i
    fin_cases i <;> simp [pointEvaluation, quadricMatrix]
  have h2 : Function.Surjective (pairEvaluation K) := by
    rintro ⟨w, u⟩
    refine ⟨⟨quadricMatrix ![0, -u 1, w 0, 0, -u 0, -w 1, w 2, 0, u 2, 0],
      ![0, -u 1, w 0, 0, -u 0, -w 1, w 2, 0, u 2, 0], rfl⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · funext i
      fin_cases i <;> simp [pairEvaluation, pointEvaluation, quadricMatrix]
    · funext i
      fin_cases i <;> simp [pairEvaluation, pointEvaluation, quadricMatrix]
  constructor
  · rw [LinearEquiv.finrank_eq ((pointEvaluation K 0).quotKerEquivOfSurjective h1)]
    simp
  · rw [LinearEquiv.finrank_eq ((pairEvaluation K).quotKerEquivOfSurjective h2)]
    rw [Module.finrank_prod]
    simp
