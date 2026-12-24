import OMAStatements.S_mo_490371

open OMA.S_mo_490371

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_490371.main := by
  intro E V _ _ _ a q bound
  suffices h : ∀ v, Irreducible (frob (a v) (q v)) ↔ a v ^ 2 < 4 * q v by
    refine ⟨h, ?_⟩
    rintro ⟨v, hv⟩
    exact ⟨v, (h v).mpr ((bound v).lt_of_ne fun he =>
      hv ⟨a v / 2, by nlinarith⟩)⟩
  intro v
  have hd : (frob (a v) (q v)).natDegree = 2 := by
    unfold frob
    compute_degree!
  constructor
  · intro h
    apply (bound v).lt_of_ne
    intro he
    have hn : frob (a v) (q v) ≠ 0 := h.ne_zero
    have hr : a v / 2 ∈ (frob (a v) (q v)).roots := by
      rw [mem_roots hn]
      simp only [IsRoot, frob, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      nlinarith
    rw [(irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega)).mp h] at hr
    simp at hr
  · intro h
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
    intro x hx
    simp only [IsRoot, frob, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hx
    nlinarith [sq_nonneg (2 * x - a v)]
