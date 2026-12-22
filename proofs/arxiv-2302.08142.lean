import OMAStatements.S_arxiv_2302_08142
import Mathlib

namespace P11j0Z2302
open OMA.S_arxiv_2302_08142

theorem surj0 (K : Type) [Field K] : Function.Surjective (pointEvaluation K 0) := by
  intro f
  refine ⟨⟨quadricMatrixLinear K ![0, 0, f 0, 0, 0, -(f 1), f 2, 0, 0, 0], LinearMap.mem_range_self _ _⟩, ?_⟩
  funext i
  fin_cases i <;> simp [pointEvaluation, quadricMatrixLinear, quadricMatrix]

theorem surjP (K : Type) [Field K] : Function.Surjective (pairEvaluation K) := by
  intro fg
  obtain ⟨f, g⟩ := fg
  refine ⟨⟨quadricMatrixLinear K ![0, -(g 1), f 0, 0, -(g 0), -(f 1), f 2, 0, g 2, 0],
    LinearMap.mem_range_self _ _⟩, ?_⟩
  ext i <;> fin_cases i <;> simp [pairEvaluation, pointEvaluation, quadricMatrixLinear, quadricMatrix]

theorem mainP : ∀ (K : Type) [Field K],
    Module.finrank K (quadricLie K ⧸ (pointEvaluation K 0).ker) = 3 ∧
      Module.finrank K (quadricLie K ⧸ (pairEvaluation K).ker) = 6 := by
  intro K _
  constructor
  · rw [(LinearMap.quotKerEquivOfSurjective _ (surj0 K)).finrank_eq, Module.finrank_fin_fun]
  · rw [(LinearMap.quotKerEquivOfSurjective _ (surjP K)).finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun]
end P11j0Z2302

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08142.main := P11j0Z2302.mainP
