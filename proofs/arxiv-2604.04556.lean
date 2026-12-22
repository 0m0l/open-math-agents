import OMAStatements.S_arxiv_2604_04556
import Mathlib
open Matrix Complex ZMod Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  rw [mem_unitaryGroup_iff]
  ext a c
  have hs : ((√ k : ℂ)) * (√ k : ℂ) = (k : ℂ) := by
    rw [← ofReal_mul, mul_self_sqrt (Nat.cast_nonneg k)]; simp
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  have key : ∀ b : ZMod k, OMA.S_arxiv_2604_04556.modularS k a b *
      star (OMA.S_arxiv_2604_04556.modularS k c b) = stdAddChar (b * (a - c)) / k := by
    intro b
    simp only [OMA.S_arxiv_2604_04556.modularS, star_div₀, star_def, conj_ofReal]
    rw [← AddChar.map_neg_eq_conj, div_mul_div_comm, hs, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [mul_apply, star_apply, key, ← Finset.sum_div]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar k), card, one_apply]
  by_cases h : a = c
  · subst h; simp [hk]
  · have h' : a - c ≠ 0 := sub_ne_zero.mpr h
    simp [h, h']
