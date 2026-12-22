import OMAStatements.S_mo_248770
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨fun c => ?_, fun l hl => ⟨by positivity, by ring⟩⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · rw [hx.2, hy.2]
    ring
