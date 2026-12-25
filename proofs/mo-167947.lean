import OMAStatements.S_mo_167947
import Mathlib

open OMA.S_mo_167947

theorem OMA.solution : type_of% @OMA.S_mo_167947.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A M _ _ _ _ _ m1 m2
    exact TrivSqZeroExt.inr_mul_inr (R := A) (M := M) m1 m2
  · intro g d k d1 d2 hg h1 h2
    refine ⟨by linarith, by omega, by omega, fun hd => ⟨by omega, by omega⟩⟩
  · intro g k hg
    have hcard : (ribbonIndices g k).card = g - 1 := by
      unfold ribbonIndices
      have hsub : 2 * g - 2 = 2 * (g - 1) := by omega
      rw [hsub]
      by_cases hk : k % 2 = 0
      · have heq : ((Finset.range (2 * (g - 1))).filter fun d : ℕ => (d : ℤ) % 2 = k % 2) =
            (Finset.range (g - 1)).image (fun i : ℕ => 2 * i) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hk]
          constructor
          · rintro ⟨hlt, hmod⟩
            refine ⟨d / 2, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨by omega, by push_cast; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
      · have hk1 : k % 2 = 1 := by omega
        have heq : ((Finset.range (2 * (g - 1))).filter fun d : ℕ => (d : ℤ) % 2 = k % 2) =
            (Finset.range (g - 1)).image (fun i : ℕ => 2 * i + 1) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hk1]
          constructor
          · rintro ⟨hlt, hmod⟩
            refine ⟨d / 2, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨by omega, by push_cast; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    exact ⟨hcard, by omega⟩
  · intro g d hg hd
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro g; exact ⟨by ring, by ring⟩
