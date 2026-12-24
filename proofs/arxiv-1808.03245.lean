import OMAStatements.S_arxiv_1808_03245
import Mathlib

-- ID: arxiv-1808.03245
-- UTC: 2026-12-22T15:25:23Z
-- Source: 965cb5371a6c31bd8a49194c037449b79ce1130a
-- Upstream: e29217e28bd16c23bc6bea72da010b84897f3eb9
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03245.main := by
  intro r n hr _ B _ hB c
  by_cases hc : c = 0
  · subst c
    simp [ZMod.card]
  rw [if_neg hc]
  let χ := ZMod.stdAddChar.compAddMonoidHom (B c).toAddMonoidHom
  change (∑ x, χ x) = 0
  apply AddChar.sum_eq_zero_of_ne_one
  intro h
  apply hc
  apply hB.1 c
  intro y
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  change χ y = 1
  rw [h, AddChar.one_apply]
