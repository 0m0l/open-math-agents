import OMAStatements.S_arxiv_2608_15860
import Mathlib

theorem Ygen (a b c d : Fin 6) (h : [a, b, c, d].Nodup) :
    OMA.S_arxiv_2608_15860.edgeChange a b c d ∈ OMA.S_arxiv_2608_15860.realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩

theorem YV : (Pi.single 0 2 : Fin 10 → ℤ) ∈ OMA.S_arxiv_2608_15860.realizable := by
  convert add_mem (add_mem (Ygen 0 1 3 4 (by decide)) (Ygen 0 2 3 5 (by decide)))
    (Ygen 1 5 2 4 (by decide)) using 1
  decide +kernel

theorem YD (s : Fin 10) :
    (Pi.single s 1 - Pi.single 0 1 : Fin 10 → ℤ) ∈ OMA.S_arxiv_2608_15860.realizable := by
  fin_cases s
  · convert zero_mem OMA.S_arxiv_2608_15860.realizable using 1; decide +kernel
  · convert sub_mem (Ygen 0 2 3 4 (by decide)) (Ygen 1 3 2 5 (by decide)) using 1; decide +kernel
  · convert Ygen 0 1 3 5 (by decide) using 1; decide +kernel
  · convert neg_mem (add_mem (Ygen 0 2 3 5 (by decide)) (Ygen 1 5 2 4 (by decide))) using 1
    decide +kernel
  · convert Ygen 0 2 4 5 (by decide) using 1; decide +kernel
  · convert neg_mem (add_mem (Ygen 0 1 3 4 (by decide)) (Ygen 1 5 2 4 (by decide))) using 1
    decide +kernel
  · convert Ygen 0 2 3 4 (by decide) using 1; decide +kernel
  · convert sub_mem (Ygen 0 1 3 5 (by decide)) (Ygen 0 4 2 5 (by decide)) using 1; decide +kernel
  · convert Ygen 1 2 3 5 (by decide) using 1; decide +kernel
  · convert neg_mem (add_mem (Ygen 0 1 3 4 (by decide)) (Ygen 0 5 2 3 (by decide))) using 1
    decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  have hf : f = (∑ s, f s • (Pi.single s 1 - Pi.single 0 1 : Fin 10 → ℤ)) +
      k • (Pi.single 0 2 : Fin 10 → ℤ) := by
    funext t
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases ht : t = 0
    · subst ht
      simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ]
      rw [hk]; ring
    · simp [ht]
  rw [hf]
  exact add_mem (AddSubgroup.sum_mem _ (fun s _ => AddSubgroup.zsmul_mem _ (YD s) _))
    (AddSubgroup.zsmul_mem _ YV _)
