import OMAStatements.S_arxiv_1805_08745

open OMA.S_arxiv_1805_08745

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_08745.main := by
  intro H G O _ _ _ _ _ _ f _ hequiv
  let K : Subgroup (Hᵐᵒᵖ × G) :=
    { carrier := {a | ∀ t, f (a * t) = f t}
      one_mem' := by
        intro t
        rw [one_mul]
      mul_mem' := by
        intro a b ha hb t
        change ∀ s, f (a * s) = f s at ha
        change ∀ s, f (b * s) = f s at hb
        change f ((a * b) * t) = f t
        rw [mul_assoc, ha, hb]
      inv_mem' := by
        intro a ha t
        change ∀ s, f (a * s) = f s at ha
        change f (a⁻¹ * t) = f t
        simpa using (ha (a⁻¹ * t)).symm }
  refine ⟨K, fun k => k.property, ?_⟩
  intro x y h
  have hmem : y * x⁻¹ ∈ K := by
    change ∀ t, f ((y * x⁻¹) * t) = f t
    intro t
    calc
      f ((y * x⁻¹) * t) = MulOpposite.op (x⁻¹ * t) • f y := by
        rw [mul_assoc, hequiv]
      _ = MulOpposite.op (x⁻¹ * t) • f x := by rw [h]
      _ = f (x * (x⁻¹ * t)) := (hequiv x _).symm
      _ = f t := by simp
  have hmul : (y * x⁻¹) * x = y := by simp [mul_assoc]
  refine ⟨⟨y * x⁻¹, hmem⟩, hmul, ?_⟩
  intro k hk
  apply Subtype.ext
  exact mul_right_cancel (hk.trans hmul.symm)
