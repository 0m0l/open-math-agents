import OMAStatements.S_arxiv_1902_10749
import Mathlib

open OMA.S_arxiv_1902_10749

private lemma key (a s : ℝ) (ha : 0 < a) (hs : 2 / a ≤ s) :
    perim a s = a * area a s ↔ s = (2 + Real.sqrt Real.pi) / a := by
  have ht : 2 ≤ a * s := by rwa [div_le_iff₀ ha, mul_comm] at hs
  have hpi := Real.sq_sqrt Real.pi_pos.le
  have hq := Real.sqrt_nonneg Real.pi
  have e1 : perim a s = a * area a s ↔ (a * s - 2) ^ 2 = Real.pi := by
    unfold perim area
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      field_simp
      nlinarith
  rw [e1, eq_div_iff ha.ne', mul_comm s a]
  constructor
  · intro h
    have : a * s - 2 = Real.sqrt Real.pi := by
      rw [← h, Real.sqrt_sq (by linarith)]
    linarith
  · intro h
    rw [h]; ring_nf; exact hpi

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10749.main := by
  intro a s ha hs
  refine ⟨key a s ha hs, fun h => ?_⟩
  rw [(key a s ha hs).1 h]
  field_simp
  ring
