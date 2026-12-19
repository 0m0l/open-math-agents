import OMAStatements.S_mo_222508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hv hle ht
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hS
  have hSne : (S.image t).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨t i, Finset.mem_image.2 ⟨i, by simp [hS, hi], rfl⟩⟩
  obtain ⟨x, hx, hmax⟩ := @Finset.exists_maximal _ P.toLE ⟨fun a b c => @le_trans _ P.toPreorder a b c⟩ (S.image t) hSne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  have hgj : g j ≠ 0 := by simpa [hS] using hj
  have key := congrFun hg (t j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at key
  rw [Finset.sum_eq_single j] at key
  · exact mul_ne_zero hgj (hv j) key
  · intro i _ hij
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hvi : v i (t j) = 0 := by
        by_contra h
        have h1 := hle i (t j) h
        have hiS : t i ∈ S.image t := Finset.mem_image.2 ⟨i, by simp [hS, hgi], rfl⟩
        exact hij (ht (@le_antisymm _ P _ _ (hmax hiS h1) h1))
      simp [hvi]
  · simp
