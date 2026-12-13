import OMAStatements.S_mo_485328
import Mathlib

open OMA.S_mo_485328

namespace MO485328Aux

def G0 : Graph Unit := {((), ())}

lemma join_self : joinG G0 G0 = G0 := by
  classical
  unfold joinG
  simp

lemma gen_zero : gen ℝ G0 = 0 := by
  classical
  unfold gen
  have h : Finsupp.single G0 (1:ℝ) ∈ relations ℝ Unit := by
    have h2 : (Finsupp.single (joinG G0 G0) (1:ℝ) - Finsupp.single G0 1 - Finsupp.single G0 1)
        ∈ relations ℝ Unit := by
      unfold relations
      exact Submodule.subset_span ⟨G0, G0, rfl⟩
    rw [join_self] at h2
    have : (Finsupp.single G0 (1:ℝ) - Finsupp.single G0 1 - Finsupp.single G0 1)
        = -Finsupp.single G0 (1:ℝ) := by abel
    rw [this] at h2
    simpa using (Submodule.neg_mem_iff _).mp h2
  simpa using (Submodule.Quotient.mk_eq_zero _).mpr h

lemma weight_pos : weight (1:ℝ) G0 = 4 := by
  classical
  unfold weight deg G0
  simp
  norm_num

end MO485328Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  obtain ⟨N, _, hN⟩ := h ℝ Unit (1:ℝ) one_ne_zero
  have := hN MO485328Aux.G0
  rw [MO485328Aux.gen_zero, map_zero, MO485328Aux.weight_pos] at this
  norm_num at this
