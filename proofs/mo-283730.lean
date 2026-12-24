import OMAStatements.S_mo_283730
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_283730_part1 {E : Type} [AddCommGroup E] [Module ℝ E]
      (S : Set E) (hS : Convex ℝ S) (c a : E →ₗ[ℝ] ℝ) (b : ℝ) (p : E)
      (hp : p ∈ S) (hmax : ∀ x ∈ S, c x ≤ c p) :
      (a p ≤ b → ∀ x ∈ S, a x ≤ b → c x ≤ c p) ∧
      (b < a p → ∀ x ∈ S, a x ≤ b →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          let z := (1 - t) • x + t • p
          z ∈ S ∧ a z = b ∧ c x ≤ c z) := by
  refine ⟨fun _ x hx _ => hmax x hx, fun hb x hx hxb => ?_⟩
  have hpos : 0 < a p - a x := by linarith
  refine ⟨(b - a x) / (a p - a x), div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).2 (by linarith), ?_⟩
  set t := (b - a x) / (a p - a x) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
  have key : t * (a p - a x) = b - a x := by rw [ht]; field_simp
  refine ⟨hS hx hp (by linarith) ht0 (by ring), ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    linarith
  · simp only [map_add, map_smul, smul_eq_mul]
    have := hmax x hx
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_283730.main := by
  refine ⟨fun S hS c a b p hp hmax => OMA.S_mo_283730_part1 S hS c a b p hp hmax, ?_⟩
  intro S c a p q d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S, p]
  · rintro x ⟨h1, h2, h3, h4⟩
    simp only [c, p]; linarith
  · simp only [a, p]; norm_num
  · simp only [S, q]; norm_num
  · simp only [a, q]; norm_num
  · intro x hx
    simp only [a] at hx
    simp only [d, q, p]
    nlinarith [sq_nonneg (x.1 - x.2)]
  · refine ⟨(1, 0), ?_, ?_, ?_⟩
    · simp [S]
    · simp [a]
    · simp only [c, q]; norm_num
