import OMAStatements.S_mo_270815
import Mathlib
-- Credit: @pankajarm

open Metric Set Topology

namespace OMA.X270815

noncomputable def pc (a : OMA.S_mo_270815.Cylinder) : ↥OMA.S_mo_270815.Disk :=
  ⟨(a.2.val : ℂ) * a.1.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    have h1 : ‖(a.1.val : ℂ)‖ = 1 := by simpa using a.1.2
    rw [h1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a.2.2.1]
    exact a.2.2.2⟩

theorem pc_val (a : OMA.S_mo_270815.Cylinder) : (pc a).val = a.2.val • a.1.val := by
  simp [pc, Complex.real_smul]

theorem norm1 (a : OMA.S_mo_270815.Cylinder) : ‖(a.1.val : ℂ)‖ = 1 := by
  simpa using a.1.2

theorem pc_cont : Continuous pc := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_subtype_val.comp continuous_fst)

theorem pc_surj : Function.Surjective pc := by
  rintro ⟨z, hz⟩
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  by_cases h0 : z = 0
  · refine ⟨(⟨1, by simp⟩, ⟨0, by simp⟩), ?_⟩
    apply Subtype.ext
    simp [pc, h0]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨(⟨z / (‖z‖ : ℂ), by simp [norm_div, hn]⟩, ⟨‖z‖, norm_nonneg _, hz'⟩), ?_⟩
    apply Subtype.ext
    simp only [pc]
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem pc_val_eq_zero (a : OMA.S_mo_270815.Cylinder) : (pc a).val = 0 ↔ a.2.val = 0 := by
  rw [pc_val]
  constructor
  · intro h
    have := congrArg norm h
    rw [norm_smul, norm1, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at this
    exact this
  · intro h; rw [h, zero_smul]

theorem pc_eq (a b : OMA.S_mo_270815.Cylinder) :
    pc a = pc b ↔ a = b ∨ (a.2.val = 0 ∧ b.2.val = 0) := by
  constructor
  · intro h
    have hv : a.2.val • a.1.val = b.2.val • b.1.val := by
      rw [← pc_val, ← pc_val, h]
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, norm1, norm1, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg a.2.2.1, abs_of_nonneg b.2.2.1] at hn
    by_cases h0 : a.2.val = 0
    · right; exact ⟨h0, hn ▸ h0⟩
    · left
      have h2 : a.2 = b.2 := Subtype.ext hn
      have h1 : a.1.val = b.1.val := by
        rw [hn] at hv
        exact smul_right_injective ℂ (by rw [← hn]; exact h0) hv
      exact Prod.ext (Subtype.ext h1) h2
  · rintro (h | ⟨ha, hb⟩)
    · rw [h]
    · apply Subtype.ext
      rw [pc_val, pc_val, ha, hb, zero_smul, zero_smul]

end OMA.X270815

theorem OMA.solution : type_of% @OMA.S_mo_270815.main := by
  refine ⟨⟨inferInstance, inferInstance⟩, isOpen_compl_singleton, dense_compl_singleton 0,
    by simp, isCompact_sphere 0 1, closedBall_mem_nhds 0 one_pos,
    ⟨homeomorphUnitSphereProd ℂ⟩, ⟨OMA.X270815.pc, ?_, OMA.X270815.pc_val,
    OMA.X270815.pc_val_eq_zero, OMA.X270815.pc_eq⟩⟩
  exact (OMA.X270815.pc_cont.isClosedMap).isQuotientMap OMA.X270815.pc_cont OMA.X270815.pc_surj
