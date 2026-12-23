import OMAStatements.S_mo_425858

-- Problem: classes of square 4 on a K3 double cover (MathOverflow 425858)
-- Upstream: formal-conjectures statements/mo-425858.lean (declaration OMA.S_mo_425858.main)
-- Credit: @yhay81
-- (a) k ↦ (2k² + 2k + 1, 2k + 1, 2k² + 2k + 2); (b) z ≥ x + y + 1 gives z² - x² - y² > 2xy ≥ 2.

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective fun k : ℕ =>
        ((2 * (k : ℤ) ^ 2 + 2 * k + 1, 2 * (k : ℤ) + 1, 2 * (k : ℤ) ^ 2 + 2 * k + 2) :
          ℤ × ℤ × ℤ) := by
      intro a b h
      have := congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h
      simp only at this
      omega
    refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
    simp only [Set.mem_setOf_eq]
    ring
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    have hz' : x + y + 1 ≤ z := hz
    nlinarith [mul_pos hx hy]
