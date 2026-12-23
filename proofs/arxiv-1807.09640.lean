import OMAStatements.S_arxiv_1807_09640
import Mathlib

open OMA.S_arxiv_1807_09640

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  constructor
  · intro t
    refine Prod.ext rfl ?_
    simp only [baseChange, inverseBaseChange]
    ring
  · ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t.1 ^ 2 / 2 - 4 * t.2) (by norm_num : 0 < 2)
      obtain ⟨z1, hz1⟩ := IsAlgClosed.exists_pow_nat_eq ((t.1 + d) / 2) (by norm_num : 0 < 2)
      obtain ⟨z2, hz2⟩ := IsAlgClosed.exists_pow_nat_eq ((t.1 - d) / 2) (by norm_num : 0 < 2)
      refine ⟨(z1, z2), ?_⟩
      simp only [restrictedQuotient, baseChange, Prod.mk.injEq]
      rw [hz1, hz2]
      refine ⟨by ring, by linear_combination (-1 / 4 : ℂ) * hd,
        by linear_combination (t.1 / 24) * hd, trivial⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(z.1 ^ 2 + z.2 ^ 2, -(z.1 ^ 2 - z.2 ^ 2) ^ 2 / 4 + (z.1 ^ 2 + z.2 ^ 2) ^ 2 / 8), ?_⟩
      simp only [restrictedQuotient, baseChange, Prod.mk.injEq]
      refine ⟨trivial, by ring, by ring, trivial⟩
