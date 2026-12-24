import OMAReductions.R_oeis_a249949_R1_H1_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Credit: @charlesbreeze
namespace A249949First

open OMA.S_oeis_a249949

private instance (n : ℕ) : Decidable (IsSingle n) := by
  unfold IsSingle
  infer_instance

private lemma single7 : IsSingle 7 := by
  decide

private lemma count7 : Nat.count IsSingle 7 = 0 := by
  rw [Nat.count_eq_card_filter_range]
  decide

private lemma gens7 : gens 7 = 1 := by
  have hd : IsDouble (parent^[1] 7) := by
    change IsDouble (parent 7)
    unfold IsDouble
    decide
  have hm : (1 : ℕ) ∈ {d : ℕ | 1 ≤ d ∧ IsDouble (parent^[d] 7)} := ⟨le_rfl, hd⟩
  apply le_antisymm (Nat.sInf_le hm)
  exact (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ IsDouble (parent^[d] 7)}) ⟨1, hm⟩).1

end A249949First

theorem OMA.solution : OMA.R_oeis_a249949_R1_H1_R1.H1 := by
  intro k _ hk
  subst k
  refine ⟨1, le_rfl, ?_⟩
  change OMA.S_oeis_a249949.gens (Nat.nth OMA.S_oeis_a249949.IsSingle 0) = 1
  have h := Nat.nth_count A249949First.single7
  rw [A249949First.count7] at h
  rw [h]
  exact A249949First.gens7
