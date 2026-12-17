import OMAStatements.S_mo_370739
import Mathlib
open OMA.S_mo_370739 Submodule
theorem OMA.solution : type_of% @OMA.S_mo_370739.main := by
  rintro Γ _ _ p _ e ⟨-, he, hc, -⟩
  have gen (g : Γ) : e * .of ℚ Γ g ∈ projected p e := subset_span ⟨g, rfl⟩
  have hspan : span ℚ (projected p e : Set _) = (LinearMap.mulLeft ℚ e).range := by
    rw [projected, span_span_of_tower]
    refine le_antisymm (span_le.2 ?_) ?_
    · rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩
    rintro _ ⟨x, rfl⟩
    induction x using MonoidAlgebra.induction_on with
    | of g => exact subset_span ⟨g, rfl⟩
    | add => simp_all [mul_add, add_mem]
    | smul => simp_all [smul_mem]
  have ho : IsOrder p e (projected p e) := by
    refine ⟨by simpa [← MonoidAlgebra.one_def] using gen 1, fun x hx y hy => ?_, fg_span (Set.finite_range _), hspan⟩
    refine (?_ : projected p e * projected p e ≤ _) (mul_mem_mul hx hy)
    rw [projected, span_mul_span, span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    dsimp only
    rw [hc, mul_assoc, ← mul_assoc e, he, ← mul_assoc, ← hc, mul_assoc, ← map_mul]
    exact gen _
  refine ⟨ho, fun hn hm => hn ?_, by simp [IsMaxOrder, ho, lt_iff_le_not_ge]⟩
  obtain ⟨x, hx : e * x = 1⟩ := hspan ▸ subset_span hm.1.1
  rw [← mul_one e, ← hx, ← mul_assoc, he]
