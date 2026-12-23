import OMAStatements.S_arxiv_2401_13143
import Mathlib

open OMA.S_arxiv_2401_13143 Submodule

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_13143.main := by
  intro N n x
  have e (I : Finset (Fin N)) : intersectionSubspace x I = (span ℝ (x '' I))ᗮ := by simp [intersectionSubspace, Set.image_eq_iUnion, span_iUnion₂, ← iInf_orthogonal, iSup_eq_if, iInf_eq_if, apply_ite orthogonal]
  have S {I J : Finset (Fin N)} (h : span ℝ (x '' I) = span ℝ (x '' J)) (hJ : Resilient x J) : I ⊆ J := fun i hi => by_contra fun hiJ => hJ i hiJ (h ▸ subset_span ⟨i, hi, rfl⟩)
  refine Set.ncard_le_ncard_of_injOn _ (fun I _ => Set.mem_range_self I) fun I hI J hJ h => ?_
  have h2 := congrArg orthogonal ((e I).symm.trans (h.trans (e J)))
  rw [orthogonal_orthogonal, orthogonal_orthogonal] at h2
  exact (S h2 hJ).antisymm (S h2.symm hI)
