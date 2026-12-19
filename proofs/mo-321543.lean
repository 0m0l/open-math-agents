import OMAStatements.S_mo_321543
import Mathlib

-- Problem: mo-321543
-- Upstream: https://mathoverflow.net/questions/321543
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro h
  have hw : IsSuccLimit (ω : Ordinal.{0}) := by simp
  constructor
  · have hc := (h ℵ₀ le_rfl).mp isSuccLimit_aleph0
    have hl : ℵ₀ < (2 : Cardinal.{0}) ^ ℵ₀ := cantor _
    have hf : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
      lt_cof_ord_power le_rfl one_lt_two
    obtain ⟨o, ho⟩ := mem_range_aleph_iff.2 hl.le
    rw [← ho] at hc hl hf ⊢
    obtain rfl | ⟨a, rfl⟩ | he := zero_or_succ_or_isSuccLimit o
    · simp at hl
    · rw [succ_eq_add_one, ← succ_aleph] at hc
      exact False.elim ((hc.succ_lt (lt_succ _)).false)
    · apply aleph_lt_aleph.mpr
      refine (omega0_le_of_isSuccLimit he).lt_of_ne ?_
      rintro rfl
      simp at hf
  · have hb : (ℶ_ ω).ord.cof = ℵ₀ :=
      (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) hw).trans cof_omega0
    have hs : IsSingular (ℶ_ (ω : Ordinal.{0})) := by
      refine ⟨aleph0_le_beth _, ?_⟩
      rw [hb]
      exact ne_of_lt (by simpa using beth_strictMono hw.pos)
    exact ⟨_, isStrongLimit_beth.mpr hw.isSuccPrelimit, hs,
      ((h _ hs.aleph0_le).mp hs.isSuccLimit).succ_lt (cantor _)⟩
