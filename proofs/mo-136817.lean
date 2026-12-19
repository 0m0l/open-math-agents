import OMAStatements.S_mo_136817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136817.main := by
  refine ⟨fun p => |p.1 - p.2| + (p.1 + p.2)/2, ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), ?_⟩, ?_⟩
  · intro p _ q _ a b ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 : a * p.1 + b * q.1 - (a * p.2 + b * q.2) = a * (p.1 - p.2) + b * (q.1 - q.2) := by ring
    rw [h1]
    have := abs_add_le (a * (p.1 - p.2)) (b * (q.1 - q.2))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    nlinarith
  · intro t ht0 ht1
    refine ⟨fun u _ hu => ?_, fun v _ hv => ?_, ?_⟩
    · simp only [sub_self, abs_zero]
      rcases lt_or_gt_of_ne hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · simp only [sub_self, abs_zero]
      rcases lt_or_gt_of_ne hv with h | h
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · simp; linarith
