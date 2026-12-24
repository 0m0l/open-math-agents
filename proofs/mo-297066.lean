import OMAStatements.S_mo_297066
import Mathlib

open Set OMA.S_mo_297066 in
theorem OMA.solution : type_of% @OMA.S_mo_297066.main := by
  have hu : ({()} : Set Unit) = univ := by ext; simp
  refine ⟨{∅, {univ}}, {{∅, univ}}, {{∅}, {univ}}, ?_, ?_, ?_, ?_⟩
  · simp only [faceZeroTwo, faceOneTwo, image_insert_eq, image_singleton]
    simp [faceZeroOne]
  · simp only [faceZeroTwo, faceTwoTwo, image_insert_eq, image_singleton]
    ext a
    simp [faceOneOne, hu]
    tauto
  · simp only [faceTwoTwo, image_insert_eq, image_singleton]
    simp [faceOneOne, hu]
  · rintro ⟨t, h0, h2, h3⟩
    have hz : ({∅} : P₂) ∈ faceThreeThree t := by
      rw [h3]; simp
    obtain ⟨s, hs, hs2⟩ := hz
    have hy : faceOneTwo s ∈ faceTwoThree t := ⟨s, hs, rfl⟩
    rw [h2, mem_singleton_iff] at hy
    have hun : (univ : P₁) ∈ faceOneTwo s := by rw [hy]; simp
    obtain ⟨e, he, he2⟩ := hun
    have h4 : faceOneOne e ∈ faceTwoTwo s := ⟨e, he, rfl⟩
    rw [hs2, mem_singleton_iff] at h4
    have h5 : e = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hne
      have : () ∈ faceOneOne e := ⟨w, hw, rfl⟩
      rw [h4] at this
      exact this
    rw [h5] at he2
    simp [faceZeroOne] at he2
    exact Set.empty_ne_univ he2
