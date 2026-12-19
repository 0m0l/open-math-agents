import OMAStatements.S_mo_193736
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hOrb
  obtain ⟨u, hu, huniq⟩ := hπ.2 Z τ hτ.1
  obtain ⟨v, hv, hvuniq⟩ := hτ.2 Y π hπ.1
  have h1 : u ≫ v = 𝟙 Y := by
    obtain ⟨w, _, hw⟩ := hπ.2 Y π hπ.1
    have a : u ≫ v = w := hw _ (show π ≫ u ≫ v = π by rw [← Category.assoc, hu, hv])
    have b : 𝟙 Y = w := hw _ (show _ ≫ 𝟙 _ = _ by simp)
    rw [a, ← b]
  have h2 : v ≫ u = 𝟙 Z := by
    obtain ⟨w, _, hw⟩ := hτ.2 Z τ hτ.1
    have a : v ≫ u = w := hw _ (show τ ≫ v ≫ u = τ by rw [← Category.assoc, hv, hu])
    have b : 𝟙 Z = w := hw _ (show _ ≫ 𝟙 _ = _ by simp)
    rw [a, ← b]
  refine ⟨?_, ⟨⟨u, v, h1, h2⟩, hu, ?_⟩⟩
  · intro T hT x y
    rw [← hOrb T hT x y]
    constructor
    · intro h
      rw [← hu, ← Category.assoc, h, Category.assoc]
    · intro h
      rw [← hv, ← Category.assoc, h, Category.assoc]
  · intro e' he'
    exact Iso.ext (huniq _ he')
