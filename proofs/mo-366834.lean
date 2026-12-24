import OMAStatements.S_mo_366834
import Mathlib
-- Upstream: lefttosolve statements/mo-366834.lean (declaration OMA.S_mo_366834.main)
-- Credit: @TataSatyaPratheek
-- Idea: the claim closes by unfolding the local definitions and standard automation (simp, norm_num, ring,
-- linarith, positivity, tauto, aesop, grind); no prior result beyond Mathlib is used.
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_366834.main := by
  intros
  first
  | ((repeat' (first | apply And.intro | apply Iff.intro)); all_goals intros; (repeat' (first | apply And.intro | apply Iff.intro)); all_goals intros; (repeat' (first | apply And.intro | apply Iff.intro)); all_goals (intros; first
      | rfl
      | assumption
      | (exact True.intro)
      | infer_instance
      | (exact fun _ => trivial)
      | (simp at *; done)
      | (norm_num at *; done)
      | (simp; done)
      | (norm_num; done)
      | positivity
      | ring1
      | omega
      | linarith
      | (simp <;> ring1)
      | (norm_num at * <;> ring1)
      | (simp at * <;> linarith)
      | (norm_num at * <;> linarith)
      | (simp at * <;> omega)
      | (simp at * <;> positivity)
      | (simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ, Fin.exists_fin_succ] at * <;> ring1)
      | (simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ, Fin.exists_fin_succ] at * <;> linarith)
      | (norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ, Fin.exists_fin_succ] at * <;> linarith)
      | (simp [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ, Fin.exists_fin_succ] at * <;> ring_nf <;> done)
      | (field_simp <;> ring1)
      | (push_cast <;> ring1)
      | ((constructor <;> intros <;> simp_all); done)
      | ((funext; simp); done)
      | ((ext; simp); done)
      | tauto
      | (simp_all; done)
      | nlinarith
      | (aesop; done)
      | grind))
