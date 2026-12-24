import OMAStatements.S_mo_308744

open OMA.S_mo_308744

theorem OMA.solution : type_of% @OMA.S_mo_308744.main := by
  refine ⟨fun f hmono hbij => ⟨?_, ?_⟩,
    ⟨strictMono_id, continuous_id, Function.bijective_id⟩,
    fun f g hf hg => ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, hf.2.2.comp hg.2.2⟩,
    fun f hf => ?_⟩
  · obtain ⟨x, hx⟩ := hbij.2 0
    have h0le : (0 : unitInterval) ≤ x := unitInterval.nonneg'
    have hf0 : f 0 ≤ 0 := (hmono.monotone h0le).trans_eq hx
    exact le_antisymm hf0 unitInterval.nonneg'
  · obtain ⟨x, hx⟩ := hbij.2 1
    have hxle : x ≤ (1 : unitInterval) := unitInterval.le_one'
    have h1f : (1 : unitInterval) ≤ f 1 := hx.symm.trans_le (hmono.monotone hxle)
    exact le_antisymm unitInterval.le_one' h1f
  · let e : unitInterval ≃ unitInterval := Equiv.ofBijective f hf.2.2
    let h : unitInterval ≃ₜ unitInterval := Continuous.homeoOfEquivCompactToT2 (f := e) hf.2.1
    refine ⟨h.symm, ⟨?_, h.symm.continuous, h.symm.bijective⟩, h.left_inv, h.right_inv⟩
    intro a b hab
    by_contra hle
    push Not at hle
    have h1 : f (h.symm b) ≤ f (h.symm a) := hf.1.monotone hle
    have ha : f (h.symm a) = a := h.right_inv a
    have hb : f (h.symm b) = b := h.right_inv b
    rw [ha, hb] at h1
    exact not_le_of_gt hab h1
