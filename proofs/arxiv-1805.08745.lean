import OMAStatements.S_arxiv_1805_08745
import Mathlib

-- ID: arxiv-1805.08745
-- UTC: 2026-12-22T15:17:00Z
-- SHA: d268c57b9e450adfb3b0acda8f93a6fb8729da31
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_08745.main := by
  intro H G O _ _ _ _ _ _ f _ hf
  let K : Subgroup (Hᵐᵒᵖ × G) :=
    { carrier := {k | ∀ x, f (k * x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc, ha (b * x), hb x]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹ * x)).symm }
  refine ⟨K, fun k => k.property, ?_⟩
  intro x y h
  have hk : y * x⁻¹ ∈ K := by
    intro z
    rw [mul_assoc, hf y, ← h, ← hf x, mul_inv_cancel_left]
  refine ⟨⟨y * x⁻¹, hk⟩, inv_mul_cancel_right y x, ?_⟩
  intro k he
  exact Subtype.ext (eq_mul_inv_of_mul_eq he)
