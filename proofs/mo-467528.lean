import OMAStatements.S_mo_467528
import Mathlib

namespace OMA.P_mo_467528

lemma stab_sub {G K : Type} [Field K] {m : ℕ} (χ : Fin (m + 1) → G → K)
    (z₁ z₂ : Fin (m + 1) → K) (hs : ∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) :
    OMA.S_mo_467528.projStab χ z₁ ⊆ OMA.S_mo_467528.projStab χ z₂ := by
  rintro g ⟨c, hc, h⟩
  refine ⟨c, hc, fun i => ?_⟩
  by_cases hz : z₂ i = 0
  · simp [hz]
  · have h1 : z₁ i ≠ 0 := (hs i).2 hz
    rw [mul_right_cancel₀ h1 (h i)]

lemma stab_eq {G K : Type} [Field K] {m : ℕ} (χ : Fin (m + 1) → G → K)
    (z₁ z₂ : Fin (m + 1) → K) (hs : ∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) :
    OMA.S_mo_467528.projStab χ z₁ = OMA.S_mo_467528.projStab χ z₂ :=
  Set.Subset.antisymm (stab_sub χ z₁ z₂ hs) (stab_sub χ z₂ z₁ fun i => (hs i).symm)

end OMA.P_mo_467528

/-- The isotropy set depends only on the support, so every member of S is the isotropy set of the indicator vector of a nonempty subset of Fin (m+1); there are 2^(m+1) - 1 such subsets. -/
theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  classical
  intro G K _ m χ
  refine ⟨OMA.P_mo_467528.stab_eq χ, ?_⟩
  intro S hS
  have hsub : S ⊆ (Finset.univ.erase (∅ : Finset (Fin (m + 1)))).image
      (fun s => OMA.S_mo_467528.projStab χ (fun i => if i ∈ s then (1 : K) else 0)) := by
    intro H hH
    obtain ⟨z, hz, rfl⟩ := hS H hH
    rw [Finset.mem_image]
    refine ⟨Finset.univ.filter (fun i => z i ≠ 0), ?_, ?_⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro he
      apply hz
      funext i
      have h1 : i ∉ Finset.univ.filter (fun i => z i ≠ 0) := by
        rw [he]; exact Finset.notMem_empty i
      simpa using h1
    · apply OMA.P_mo_467528.stab_eq
      intro i
      simp
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at hc
  have h2 : 0 < 2 ^ (m + 1) := by positivity
  exact ⟨hc, by omega⟩
