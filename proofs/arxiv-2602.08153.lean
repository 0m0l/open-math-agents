import OMAStatements.S_arxiv_2602_08153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08153.main := by
  intro r c₁ c₂
  simp only [OMA.S_arxiv_2602_08153.contactOrder, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring
