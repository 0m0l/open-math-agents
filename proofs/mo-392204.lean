import OMAStatements.S_mo_392204
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_392204

theorem expo (d b γ M C : ℝ) (hM : 0 < M) (hC : 0 ≤ C)
    (h : ∀ lam : ℝ, 0 < lam → lam ^ d * M ≤ C * ((lam ^ (-b)) ^ (-γ))) : d - b * γ = 0 := by
  by_contra he
  set e := d - b * γ with he_def
  have hq : 0 < (C + 1) / M := by positivity
  set lam := ((C + 1) / M) ^ (1 / e) with hlam
  have hl : 0 < lam := Real.rpow_pos_of_pos hq _
  have h1 := h lam hl
  rw [← Real.rpow_mul hl.le, neg_mul_neg] at h1
  have hp : 0 < lam ^ (b * γ) := Real.rpow_pos_of_pos hl _
  have hsplit : lam ^ d = lam ^ e * lam ^ (b * γ) := by
    rw [← Real.rpow_add hl]
    congr 1
    rw [he_def]; ring
  have hle : lam ^ e = (C + 1) / M := by
    rw [hlam, ← Real.rpow_mul hq.le, one_div_mul_cancel he, Real.rpow_one]
  rw [hsplit, hle] at h1
  have h2 : (C + 1) / M * M = C + 1 := by field_simp
  have h3 : (C + 1) / M * lam ^ (b * γ) * M = (C + 1) * lam ^ (b * γ) := by
    rw [mul_comm ((C + 1) / M), mul_assoc, h2, mul_comm]
  rw [h3] at h1
  nlinarith

theorem res (d α : ℝ) (h0 : 0 < α) (h1 : α < d) :
      (∀ β : ℝ, (d + β = 2 * d + 2 - α ↔ β = d + 2 - α)) ∧
      0 < d + 2 - α ∧
      (∀ (M C γ : ℝ), 0 < M → 0 ≤ C →
        (∀ lam : ℝ, 0 < lam →
          lam ^ d * M ≤ C * ((lam ^ (-(d + 2 - α))) ^ (-γ))) →
        γ = d / (d + 2 - α)) ∧
      ((α = 2 → d / (d + 2 - α) = 1)) := by
  refine ⟨fun β => ⟨fun h => by linarith, fun h => by linarith⟩, by linarith, ?_, ?_⟩
  · intro M C γ hM hC h
    have := expo d (d + 2 - α) γ M C hM hC h
    have hb : d + 2 - α ≠ 0 := by linarith
    field_simp
    linarith
  · intro h
    subst h
    have : d ≠ 0 := by linarith
    rw [show d + 2 - 2 = d by ring, div_self this]

end OMA.X216w2_392204

theorem OMA.solution : type_of% @OMA.S_mo_392204.main :=
  fun d α h0 h1 => OMA.X216w2_392204.res d α h0 h1
