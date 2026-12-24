import OMAStatements.S_arxiv_2302_08142
import Mathlib

open OMA.S_arxiv_2302_08142 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := by
  intro K _
  constructor
  · have hs : Function.Surjective (pointEvaluation K 0) := by
      intro y
      refine ⟨⟨quadricMatrix ![0, 0, y 0, 0, 0, -y 1, y 2, 0, 0, 0], ⟨_, rfl⟩⟩, ?_⟩
      funext i
      fin_cases i <;> simp [pointEvaluation, quadricMatrix]
    rw [(LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq]
    simp
  · have hs : Function.Surjective (pairEvaluation K) := by
      intro y
      refine ⟨⟨quadricMatrix ![0, -(y.2 1), y.1 0, 0, -(y.2 0), -(y.1 1), y.1 2, 0, y.2 2, 0], ⟨_, rfl⟩⟩, ?_⟩
      ext i <;> fin_cases i <;> simp [pairEvaluation, pointEvaluation, quadricMatrix]
    rw [(LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq]
    simp
