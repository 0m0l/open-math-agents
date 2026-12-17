import OMAStatements.S_arxiv_2610_30415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415.main := by
  intro N n hN hn p s hp hs hsp
  intro k m Q
  have hk (i : Fin n) : 0 < k i := div_pos (sub_pos.mpr (hsp i)) (sub_pos.mpr (hp i))
  have hle (i : Fin n) : k i ≤ m := Finset.le_sup' k (Finset.mem_univ i)
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k
  have hm : 0 < m := (hk j).trans_le (hle j)
  have hid (i : Fin n) : m * Q i - N = (p i - 1) * (m - k i) := by
    dsimp only [Q, k]
    field_simp [hm.ne', (sub_pos.mpr (hp i)).ne']
    <;> ring
  have hzero (i : Fin n) : m * Q i - N = 0 ↔ k i = m := by
    rw [hid, mul_eq_zero, or_iff_right (sub_pos.mpr (hp i)).ne', sub_eq_zero, eq_comm]
  have heq (i : Fin n) : Q i = (N : ℝ) / m ↔ k i = m := by
    rw [eq_div_iff hm.ne', ← hzero, sub_eq_zero, mul_comm]
  have hpos (i : Fin n) : 0 ≤ m * Q i - N := by
    rw [hid]; exact mul_nonneg (sub_pos.mpr (hp i)).le (sub_nonneg.mpr (hle i))
  refine ⟨fun i => ⟨hid i, hpos i, hzero i⟩, ⟨⟨j, (heq j).2 he.symm⟩, ?_⟩, heq⟩
  rintro _ ⟨i, rfl⟩
  rw [div_le_iff₀ hm, mul_comm]
  exact sub_nonneg.mp (hpos i)
