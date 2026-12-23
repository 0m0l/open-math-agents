import OMAStatements.S_mo_500419
import Mathlib

-- Problem: cosets as nonempty subsets closed under x y⁻¹ z (MathOverflow 500419, comment)
-- Credit: @yhay81
-- For s ∈ S, H = {h | s h ∈ S} is a subgroup and S = s H; the smallest coset containing S is
-- s · closure {s⁻¹ x | x ∈ S}.

namespace OMA.S_mo_500419.Pf

open Pointwise

variable {G : Type} [Group G]

lemma mem_coset {g x : G} {H : Subgroup G} : x ∈ g • (H : Set G) ↔ g⁻¹ * x ∈ H := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro hx
    exact ⟨g⁻¹ * x, hx, by simp⟩

theorem part1 (S : Set G) : (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x * y⁻¹ * z ∈ S) ↔
    ∃ (H : Subgroup G) (g : G), S = g • (H : Set G) := by
  constructor
  · rintro ⟨⟨s, hs⟩, hc⟩
    let H : Subgroup G :=
      { carrier := {h | s * h ∈ S}
        one_mem' := by simpa using hs
        mul_mem' := by
          intro a b ha hb
          have := hc _ ha _ hs _ hb
          simp only [Set.mem_setOf_eq] at *
          simpa [mul_assoc] using this
        inv_mem' := by
          intro a ha
          have := hc _ hs _ ha _ hs
          simp only [Set.mem_setOf_eq] at *
          simpa [mul_assoc] using this }
    refine ⟨H, s, ?_⟩
    ext x
    rw [mem_coset]
    change x ∈ S ↔ s * (s⁻¹ * x) ∈ S
    simp
  · rintro ⟨H, g, rfl⟩
    refine ⟨⟨g, mem_coset.mpr (by simp)⟩, ?_⟩
    intro x hx y hy z hz
    rw [mem_coset] at *
    have := H.mul_mem (H.mul_mem hx (H.inv_mem hy)) hz
    simpa [mul_assoc] using this

theorem part2 (S : Set G) (hS : S.Nonempty) : ∃ (H : Subgroup G) (g : G), S ⊆ g • (H : Set G) ∧
    ∀ (H' : Subgroup G) (g' : G), S ⊆ g' • (H' : Set G) → g • (H : Set G) ⊆ g' • (H' : Set G) := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨Subgroup.closure ((fun x => s⁻¹ * x) '' S), s, ?_, ?_⟩
  · intro x hx
    rw [mem_coset]
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  · intro H' g' hsub y hy
    rw [mem_coset] at hy ⊢
    have hs' : g'⁻¹ * s ∈ H' := mem_coset.mp (hsub hs)
    have hle : Subgroup.closure ((fun x => s⁻¹ * x) '' S) ≤ H' := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : g'⁻¹ * x ∈ H' := mem_coset.mp (hsub hx)
      have := H'.mul_mem (H'.inv_mem hs') hx'
      simpa [mul_assoc] using this
    have := H'.mul_mem hs' (hle hy)
    simpa [mul_assoc] using this

end OMA.S_mo_500419.Pf

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_500419.main := fun _ _ =>
  ⟨OMA.S_mo_500419.Pf.part1, OMA.S_mo_500419.Pf.part2⟩
