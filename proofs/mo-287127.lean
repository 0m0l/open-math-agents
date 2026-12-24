import OMAStatements.S_mo_287127
import Mathlib
-- Credit: @pankajarm

open Classical OMA.S_mo_287127 in
noncomputable def OMA.gl_tag : (ℂ ⊕ OnePoint ℂ) → ℕ
  | .inl z => if ‖z‖ < 1 then 0 else 1
  | .inr w => if ∃ z : ℂ, ‖z‖ < 1 ∧ w = (z : OnePoint ℂ) then 0 else 2

open OMA.S_mo_287127 in
theorem OMA.gl_ne : Quot.mk DiskIdentification (.inl (1 : ℂ)) ≠
    Quot.mk DiskIdentification (.inr ((1 : ℂ) : OnePoint ℂ)) := by
  intro h
  have := congrArg (Quot.lift OMA.gl_tag (by
    rintro a b ⟨z, hz⟩
    simp only [OMA.gl_tag, hz, if_true]
    rw [if_pos ⟨z, hz, rfl⟩])) h
  simp only [Quot.lift] at this
  simp only [OMA.gl_tag, norm_one, lt_irrefl, if_false] at this
  rw [if_neg] at this
  · omega
  · rintro ⟨z, hz, hz'⟩
    have := OnePoint.coe_injective hz'
    subst this
    simp at hz

open OMA.S_mo_287127 in
theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  intro hT
  obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := t2_separation OMA.gl_ne
  let fL : ℂ → GluedLine := fun z => Quot.mk _ (.inl z)
  let fR : ℂ → GluedLine := fun z => Quot.mk _ (.inr (z : OnePoint ℂ))
  have cL : Continuous fL := continuous_quot_mk.comp continuous_inl
  have cR : Continuous fR :=
    continuous_quot_mk.comp (continuous_inr.comp OnePoint.continuous_coe)
  have hW : IsOpen (fL ⁻¹' U ∩ fR ⁻¹' V) := (hU.preimage cL).inter (hV.preimage cR)
  have h1W : (1 : ℂ) ∈ fL ⁻¹' U ∩ fR ⁻¹' V := ⟨h1, h2⟩
  have hcl : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; simp
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ := (mem_closure_iff.mp hcl) _ hW h1W
  have hz' : ‖z‖ < 1 := by simpa using hz
  have heq : fL z = fR z := Quot.sound (DiskIdentification.identify z hz')
  exact Set.disjoint_left.mp hUV hzU (heq ▸ hzV)
