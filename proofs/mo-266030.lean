import OMAStatements.S_mo_266030
import Mathlib

open OMA.S_mo_266030 in
theorem OMA.solution : type_of% @OMA.S_mo_266030.main := by
  intro V _ _ J hJ L v
  refine ⟨((1/2 : ℝ) • (v : V), -((1/2 : ℝ) • J v)), ⟨?_, ?_⟩, ?_⟩
  · simp [extJ, timesI, map_smul, hJ]
  · simp only [extJ, timesI, Prod.fst_sub, Prod.snd_sub, map_sub, map_smul, map_neg, hJ, Prod.neg_mk, Prod.mk_sub_mk]
    ext
    · simp; module
    · simp; module
  · rintro ⟨p1, p2⟩ ⟨h1, h2⟩
    simp only [extJ, timesI, Prod.mk.injEq] at h1
    simp only [extJ, timesI, Prod.fst_sub, Prod.snd_sub, Prod.neg_mk, Prod.mk.injEq, map_sub, map_zero, zero_sub, map_neg] at h2
    obtain ⟨e1, e2⟩ := h1
    obtain ⟨e3, e4⟩ := h2
    have hp1 : p1 = (1/2 : ℝ) • (v : V) := by
      have h4 : J p2 = (v : V) - p1 := neg_inj.1 e4
      rw [e2] at h4
      have h5 : p1 + p1 = (v : V) := by rw [eq_sub_iff_add_eq] at h4; exact h4
      rw [← h5, ← two_smul ℝ, smul_smul]; norm_num
    have hp2 : p2 = -((1/2 : ℝ) • J v) := by
      rw [← neg_eq_iff_eq_neg, ← e1, hp1, map_smul]
    rw [hp1, hp2]
