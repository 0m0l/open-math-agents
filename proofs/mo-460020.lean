import OMAStatements.S_mo_460020
import Mathlib

open OMA.S_mo_460020
open Set

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f inst
  classical
  have hopen : ∀ U : Set (Option Y), IsOpen U ↔
      (IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)) := fun U => Iff.rfl
  have htot : ∀ x, totalize D f x = if h : x ∈ D then some (f ⟨x, h⟩) else none := by
    intro x
    unfold totalize
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hc
    have hU : IsOpen (range (Option.some : Y → Option Y)) := by
      rw [hopen]
      refine ⟨by simp, fun h => ?_⟩
      simp at h
    have hD : totalize D f ⁻¹' range Option.some = D := by
      ext x
      rw [mem_preimage, htot]
      by_cases hx : x ∈ D <;> simp [hx]
    refine ⟨hD ▸ hU.preimage hc, ?_⟩
    rw [continuous_def]
    intro V hV
    have hW : IsOpen (Option.some '' V) := by
      rw [hopen]
      refine ⟨?_, fun h => ?_⟩
      · rw [preimage_image_eq _ (Option.some_injective _)]
        exact hV
      · simp at h
    have := (hW.preimage hc).preimage (continuous_subtype_val (p := fun x => x ∈ D))
    convert this using 1
    ext ⟨x, hx⟩
    simp [htot, hx]
  · rintro ⟨hD, hf⟩
    rw [continuous_def]
    intro U hU
    rw [hopen] at hU
    by_cases hn : none ∈ U
    · rw [hU.2 hn]
      simp
    · have hset : totalize D f ⁻¹' U = Subtype.val '' (f ⁻¹' (Option.some ⁻¹' U)) := by
        ext x
        simp only [mem_preimage, mem_image, htot]
        constructor
        · intro hx
          by_cases hxD : x ∈ D
          · rw [dif_pos hxD] at hx
            exact ⟨⟨x, hxD⟩, hx, rfl⟩
          · rw [dif_neg hxD] at hx
            exact absurd hx hn
        · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
          rw [dif_pos hy]
          exact hfy
      rw [hset]
      exact hD.isOpenMap_subtype_val _ (hU.1.preimage hf)
  · intro K _ U hU
    constructor
    · intro hsub
      by_cases hn : none ∈ U
      · exact Or.inl (((hopen U).mp hU).2 hn)
      · right
        intro x hx
        have hxU := hsub ⟨x, hx, rfl⟩
        rw [htot] at hxU
        by_cases hxD : x ∈ D
        · rw [dif_pos hxD] at hxU
          exact ⟨hxD, hxU⟩
        · rw [dif_neg hxD] at hxU
          exact absurd hxU hn
    · rintro (h | h)
      · rw [h]
        exact subset_univ _
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hxD, hfx⟩ := h x hx
        rw [htot, dif_pos hxD]
        exact hfx
