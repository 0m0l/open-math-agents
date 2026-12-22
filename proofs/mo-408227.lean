import OMAStatements.S_mo_408227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  have h1b : ∀ (R : Type) [Ring R] (B : Set R),
      (∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
        ∀ r x : R, x ∈ AddSubgroup.closure B →
          r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
    intro R _ B hB r x hx
    induction hx using AddSubgroup.closure_induction with
    | mem b hb =>
      exact ⟨AddSubgroup.subset_closure (hB r b hb).1,
        AddSubgroup.subset_closure (hB r b hb).2⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [mul_add, add_mul]
      exact ⟨add_mem ihx.1 ihy.1, add_mem ihx.2 ihy.2⟩
    | neg x _ ih =>
      rw [mul_neg, neg_mul]
      exact ⟨neg_mem ih.1, neg_mem ih.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R _ B
    refine ⟨⟨?_, ?_⟩, h1b R B⟩
    · intro hB
      refine ⟨B, ?_⟩
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        exact ⟨x, hx, 1, 1, by simp⟩
      · rintro ⟨b, hb, r, s, rfl⟩
        exact (hB s (r * b) (hB r b hb).1).2
    · rintro ⟨C, rfl⟩ r b hb
      simp only [Set.mem_iUnion, exists_prop] at hb ⊢
      obtain ⟨c, hc, r', s', rfl⟩ := hb
      exact ⟨⟨c, hc, r * r', s', by simp [mul_assoc]⟩,
        ⟨c, hc, r', s' * r, by simp [mul_assoc]⟩⟩
  · intro K R _ _ _ B hB
    ext x
    simp only [SetLike.mem_coe]
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact AddSubgroup.subset_closure hx
      | zero => exact zero_mem _
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | smul k x _ ih =>
        rw [Algebra.smul_def]
        exact (h1b R B hB _ x ih).1
    · intro hx
      have hle : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr Submodule.subset_span
      exact hle hx
  · refine ⟨{p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · rintro ⟨r1, r2⟩ ⟨b1, b2⟩ hb
      simp only [Set.mem_setOf_eq, Prod.mk_mul_mk] at hb ⊢
      rcases hb with h | h <;> simp [h]
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      have hab : ((a, b) : ℚ × ℚ) = (a, 0) + (0, b) := by simp
      rw [hab]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
    · intro h
      have h11 : ((1 : ℚ), (1 : ℚ)) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        h ▸ Set.mem_univ _
      simp at h11
