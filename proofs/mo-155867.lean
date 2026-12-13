import OMAStatements.S_mo_155867
import Mathlib

namespace OMA.H155867
open OMA.S_mo_155867

lemma peak_le (l : List E) (x : E) (c : ℝ) :
    peak l x ≤ c ↔ 0 ≤ c ∧ ∀ u ∈ l, |inner ℝ u x| ≤ c := by
  induction l with
  | nil => simp [peak]
  | cons a t ih =>
    simp only [peak, List.map_cons, List.foldr_cons] at ih ⊢
    rw [max_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

end OMA.H155867

open OMA.S_mo_155867 OMA.H155867 in
theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  have hpk0 : ∀ x, 0 ≤ peak (normals k) x := fun x => ((peak_le _ x _).1 le_rfl).1
  constructor
  · intro H x
    have key : ∀ t : ℝ, 0 < t → (p x ≤ t ↔ peak (normals k) (Q x) / r ≤ t) := by
      intro t ht
      have h1 : p x ≤ t ↔ p (t⁻¹ • x) ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht,
          mul_one]
      rw [h1, H, div_le_iff₀ hr, peak_le]
      simp only [map_smul, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 ht)]
      constructor
      · intro h
        refine ⟨by positivity, fun u hu => ?_⟩
        have := h u hu
        rw [inv_mul_le_iff₀ ht] at this
        linarith
      · rintro ⟨-, h⟩ u hu
        rw [inv_mul_le_iff₀ ht]
        have := h u hu
        linarith
    have hp0 : 0 ≤ p x := apply_nonneg p x
    have hP0 : 0 ≤ peak (normals k) (Q x) / r := div_nonneg (hpk0 _) hr.le
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      obtain ⟨t, htd⟩ : ∃ t, t = (peak (normals k) (Q x) / r + p x) / 2 := ⟨_, rfl⟩
      have ht : 0 < t := by rw [htd]; linarith
      have := (key t ht).2 (by rw [htd]; linarith)
      rw [htd] at this
      linarith
    · by_contra hlt
      push_neg at hlt
      obtain ⟨t, htd⟩ : ∃ t, t = (peak (normals k) (Q x) / r + p x) / 2 := ⟨_, rfl⟩
      have ht : 0 < t := by rw [htd]; linarith
      have := (key t ht).1 (by rw [htd]; linarith)
      rw [htd] at this
      linarith
  · intro H x
    rw [H x, div_le_iff₀ hr, one_mul, peak_le]
    exact ⟨fun h => h.2, fun h => ⟨hr.le, h⟩⟩
