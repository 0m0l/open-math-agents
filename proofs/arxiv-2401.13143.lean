import OMAStatements.S_arxiv_2401_13143
import Mathlib

-- Lemma 2.3 of arXiv:2401.13143. The intersection subspace of I is the orthogonal complement of
-- the span of the x_i with i in I. In finite dimension equal complements give equal spans, and two
-- resilient sets with equal spans coincide, so I -> intersectionSubspace x I is injective on
-- resilient sets.

open OMA.S_arxiv_2401_13143 Submodule

theorem inter_eq {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n)) (I : Finset (Fin N)) :
    intersectionSubspace x I = (span ℝ (x '' (I : Set (Fin N))))ᗮ := by
  ext v
  simp only [intersectionSubspace, mem_iInf,
    mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro h
    rw [mem_orthogonal]
    intro u hu
    induction hu using span_induction with
    | mem u hu =>
      obtain ⟨j, hj, rfl⟩ := hu
      exact h j hj
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  · intro h j hj
    exact (mem_orthogonal _ _).1 h _ (subset_span ⟨j, hj, rfl⟩)

theorem sub_of_span {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n)) (I J : Finset (Fin N))
    (hJ : Resilient x J)
    (h : span ℝ (x '' (I : Set (Fin N))) = span ℝ (x '' (J : Set (Fin N)))) :
    I ⊆ J := by
  intro i hi
  by_contra hiJ
  apply hJ i hiJ
  rw [← h]
  exact subset_span ⟨i, hi, rfl⟩

open OMA.S_arxiv_2401_13143 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_13143.main := by
  intro N n x
  apply Set.ncard_le_ncard_of_injOn (intersectionSubspace x)
  · intro I _
    exact Set.mem_range_self I
  · intro I hI J hJ h
    rw [inter_eq, inter_eq] at h
    have h2 := congrArg orthogonal h
    rw [orthogonal_orthogonal, orthogonal_orthogonal] at h2
    exact Finset.Subset.antisymm (sub_of_span x I J hJ h2) (sub_of_span x J I hI h2.symm)

