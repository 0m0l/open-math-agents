import OMAStatements.S_mo_284437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  refine ⟨Empty, fun a b => a * b, fun p _ _ => p.elim, id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
    · intro a _ b _
      exact mul_comm a b
    · intro a ha b hb c hc d hd hac hbd
      exact mul_le_mul hac hbd hb.1 hc.1
    · intro a _ b _ c _
      exact (mul_assoc a b c).symm
    · intro a _
      exact mul_one a
  · exact (continuous_fst.mul continuous_snd).continuousOn
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      exact p.elim
    · intro p
      exact p.elim
    · intro p
      exact p.elim
    · intro p
      exact p.elim
    · intro p
      exact p.elim
  · intro u
    exact (u 0).elim
  · exact ⟨1 / 2, by norm_num, by norm_num, fun p => p.elim⟩
  · intro p
    exact p.elim
