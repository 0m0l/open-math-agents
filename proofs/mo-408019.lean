import OMAStatements.S_mo_408019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408019.main := by
  intro W H X Y _ _ _ _ α β f b hcomm
  have hc : ∀ w, β (f w) = b (α w) := fun w => by
    have := DFunLike.congr_fun hcomm w
    simpa using this
  constructor
  · rintro ⟨lift, hl1, hl2⟩
    have hl1' : ∀ w, lift (α w) = f w := fun w => by
      have := DFunLike.congr_fun hl1 w
      simpa using this
    have hl2' : ∀ h, β (lift h) = b h := fun h => by
      have := DFunLike.congr_fun hl2 h
      simpa using this
    refine ⟨fun h => ⟨lift h, hl2' h⟩, fun w hw => ?_, fun t ht1 ht2 => ?_⟩
    · rw [← hl1' w, hw, map_one]
    · refine ⟨fun h => ⟨lift h * (t h)⁻¹, by simp [MonoidHom.mem_ker, hl2', ht1]⟩, fun w => ?_, fun u v => ?_⟩
      · apply Subtype.ext
        simp [hl1', ht2]
      · simp only [map_mul]
        group
  · rintro ⟨hsurj, hker, hd⟩
    classical
    let t : H → X := fun h => if hh : h ∈ α.range then f (Classical.choose hh) else Classical.choose (hsurj h)
    have ht2 : ∀ w, t (α w) = f w := by
      intro w
      have hh : α w ∈ α.range := ⟨w, rfl⟩
      simp only [t, dif_pos hh]
      have hs : α (Classical.choose hh) = α w := Classical.choose_spec hh
      have h1 : α ((Classical.choose hh)⁻¹ * w) = 1 := by simp [hs]
      have h2 := hker _ h1
      rw [map_mul, map_inv] at h2
      have := congrArg (fun z => f (Classical.choose hh) * z) h2
      simpa using this.symm
    have ht1 : ∀ h, β (t h) = b h := by
      intro h
      by_cases hh : h ∈ α.range
      · simp only [t, dif_pos hh]
        rw [hc, Classical.choose_spec hh]
      · simp only [t, dif_neg hh]
        exact Classical.choose_spec (hsurj h)
    obtain ⟨d, hd1, hd2⟩ := hd t ht1 ht2
    let lift : H →* X := MonoidHom.mk' (fun h => (d h : X) * t h) (by
      intro u v
      have := hd2 u v
      rw [← this]
      group)
    refine ⟨lift, ?_, ?_⟩
    · ext w
      simp [lift, hd1, ht2]
    · ext h
      have hdk : β (d h : X) = 1 := (d h).2
      simp [lift, hdk, ht1]
