import OMAReductions.R_oeis_a324037_R1
import Mathlib

open OMA.S_oeis_a324037
namespace VaillantConjugacy
lemma step (m : ℕ) : fs (1+2*m) = 1+2*f m := by
  unfold fs f; split_ifs <;> omega
lemma iter (k m : ℕ) : fs^[k] (1+2*m) = 1+2*f^[k] m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step]
end VaillantConjugacy

theorem OMA.solution : OMA.R_oeis_a324037_R1.H3 := by
  intro n; unfold a b; congr 1; ext k
  simp only [Set.mem_setOf_eq, VaillantConjugacy.iter]; omega
