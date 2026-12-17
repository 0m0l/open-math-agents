import OMAStatements.S_arxiv_2205_09213
import Mathlib

 theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hs : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) 1 := by
    simp [B, IsGreatest]
  have hb : IsGreatest (insert 0 {x : ℝ | ∃ i j : Fin 1, i ≠ j ∧ B i j = x}) 0 := by
    simp [B, IsGreatest]
  have hp := h 1 B 1 0 (by simp [B]) hs (by norm_num) hb
  have hz : ¬ (OMA.S_arxiv_2205_09213.Bplus 1 1 0 - B).PosDef := by
    intro hz
    have hh := hz.2 (x := Finsupp.single (0 : Fin 1) 1) (by simp)
    simpa [OMA.S_arxiv_2205_09213.Bplus, B] using hh
  exact hz hp.2.1
