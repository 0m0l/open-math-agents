import OMAStatements.S_arxiv_2202_03361

open OMA.S_arxiv_2202_03361

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_03361.main := by
  intro m c r _hneg hinv
  intro d k l
  unfold mulQSeries
  apply congrArg (fun f : ℕ → ℂ => ∑' j, f j)
  funext j
  have hdegree :
      d - l * k + (m : ℤ) * l ^ 2 - (j : ℤ) =
        (d - (j : ℤ)) - l * k + (m : ℤ) * l ^ 2 := by ring
  rw [hdegree, hinv (d - (j : ℤ)) k l]
