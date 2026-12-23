import OMAStatements.S_arxiv_2204_02069
import Mathlib

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_02069.main := by
  refine ⟨fun S _ _ g _ => inferInstance, ?_⟩
  intro k hk g hg
  have : NeZero k := ⟨hk.pos.ne'⟩
  have hu : ∀ a : ZMod k, a + a = 0 ↔ a = 0 := fun _ => ZMod.add_self_eq_zero_iff_eq_zero hk
  rcases g with i | i
  · -- a rotation r i with i ≠ 0
    have hi : i ≠ 0 := by
      rintro rfl
      exact hg rfl
    have hle : Subgroup.centralizer ({r i} : Set (DihedralGroup k)) ≤
        Subgroup.zpowers (r 1) := by
      intro x hx
      rw [Subgroup.mem_centralizer_singleton_iff] at hx
      rcases x with j | j
      · refine ⟨(j.val : ℤ), ?_⟩
        simp only [r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]
      · exfalso
        simp only [sr_mul_r, r_mul_sr, sr.injEq] at hx
        apply hi
        rw [← hu]
        have : j + i - (j - i) = 0 := by rw [hx, sub_self]
        rw [← this]
        ring
    exact Subgroup.isCyclic_of_le hle
  · -- a reflection sr i
    have hle : Subgroup.centralizer ({sr i} : Set (DihedralGroup k)) ≤
        Subgroup.zpowers (sr i) := by
      intro x hx
      rw [Subgroup.mem_centralizer_singleton_iff] at hx
      rcases x with j | j
      · simp only [sr_mul_r, r_mul_sr, sr.injEq] at hx
        have hj : j = 0 := by
          rw [← hu]
          have : i + j - (i - j) = 0 := by rw [← hx, sub_self]
          rw [← this]
          ring
        subst hj
        exact ⟨0, by simp⟩
      · simp only [sr_mul_sr, r.injEq] at hx
        have hj : j = i := by
          rw [← sub_eq_zero, ← hu]
          have : (j - i) - (i - j) = 0 := by rw [hx, sub_self]
          rw [← this]
          ring
        subst hj
        exact ⟨1, by simp⟩
    exact Subgroup.isCyclic_of_le hle
