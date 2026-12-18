import OMAStatements.S_arxiv_2301_08681
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS h1 h3 h13 h31 hns
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨fun hz => h1.1 (IsZero.of_mono S.f hz), fun f => ?_⟩
  have ha0 : (S.f ≫ f) ≫ S.g = 0 := h13 _
  have hb0 : S.f ≫ (f ≫ S.g) = 0 := by rw [← Category.assoc]; exact h13 _
  set a := hS.exact.lift (S.f ≫ f) ha0 with ha
  set b := hS.exact.desc (f ≫ S.g) hb0 with hb
  have haf : a ≫ S.f = S.f ≫ f := hS.exact.lift_f _ _
  have hgb : S.g ≫ b = f ≫ S.g := hS.exact.g_desc _ _
  rcases h1.2 a with ha' | ha' <;> rcases h3.2 b with hb' | hb'
  · -- a = 0, b = 0
    left
    have hf0 : S.f ≫ f = 0 := by rw [← haf, ha', zero_comp]
    set h := hS.exact.desc f hf0
    have hgh : S.g ≫ h = f := hS.exact.g_desc _ _
    have hh0 : h ≫ S.g = 0 := by
      rw [← cancel_epi S.g, ← Category.assoc, hgh, ← hgb, hb', comp_zero]
    have hc := hS.exact.lift_f h hh0
    rw [h31 (hS.exact.lift h hh0), zero_comp] at hc
    rw [← hgh, ← hc, comp_zero]
  · -- a = 0, b iso
    exfalso
    have hf0 : S.f ≫ f = 0 := by rw [← haf, ha', zero_comp]
    set h := hS.exact.desc f hf0
    have hgh : S.g ≫ h = f := hS.exact.g_desc _ _
    have hhb : h ≫ S.g = b := by
      rw [← cancel_epi S.g, ← Category.assoc, hgh, ← hgb]
    apply hns
    refine ⟨inv b ≫ h, ?_⟩
    rw [Category.assoc, hhb, IsIso.inv_hom_id]
  · -- a iso, b = 0
    exfalso
    have hfg : f ≫ S.g = 0 := by rw [← hgb, hb', comp_zero]
    set c := hS.exact.lift f hfg
    have hcf : c ≫ S.f = f := hS.exact.lift_f _ _
    have hfc : S.f ≫ c = a := by
      rw [← cancel_mono S.f, Category.assoc, hcf, haf]
    let sp := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (c ≫ inv a)
      (by rw [← Category.assoc, hfc, IsIso.hom_inv_id]) hS.epi_g
    exact hns ⟨sp.s, sp.s_g⟩
  · -- both iso
    right
    let φ : S ⟶ S :=
      { τ₁ := a, τ₂ := f, τ₃ := b, comm₁₂ := haf, comm₂₃ := hgb.symm }
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hS hS ha' hb'
