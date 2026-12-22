import OMAStatements.S_mo_280454
import Mathlib
open OMA.S_mo_280454

theorem OMA.solution : type_of% @OMA.S_mo_280454.main := by
  intro n ι F d hF
  convert ((Topology.IsInducing.subtypeVal.isCompact_preimage' ((isCompact_sphere (0 : V n) 1).inter_right (isClosed_iInter fun i => isClosed_eq (MvPolynomial.continuous_eval (F i)) (continuous_const (y := 0)))) ?_).image (continuous_quot_mk (r := rel n))) using 1
  · ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have := norm_ne_zero_iff.2 x.2
      exact ⟨⟨(‖x.1‖⁻¹ : ℂ) • x.1, smul_ne_zero (by simpa) x.2⟩, ⟨by simp [norm_smul, this], by simp at hx; simp [hF, hx]⟩, (Quot.sound ⟨_, by simpa, rfl⟩).symm⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨x, by simpa using h.2, rfl⟩
  · rintro x ⟨h, -⟩; exact ⟨⟨x, by rintro rfl; simp at h⟩, rfl⟩
