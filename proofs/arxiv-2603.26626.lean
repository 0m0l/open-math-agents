import OMAStatements.S_arxiv_2603_26626
import Mathlib

open OMA.S_arxiv_2603_26626

lemma comm_mul_aux {G : Type*} [Group G] (a b c : G) :
    gcomm (a * b) c = gconj a (gcomm b c) * gcomm a c := by
  simp only [gcomm, gconj]; group

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c _
  refine ⟨comm_mul_aux a b c, ?_⟩
  clear * -
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append, ← ih,
      pow_succ, comm_mul_aux]
    simp
