import OMAStatements.S_mo_377119

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  have act (g : G) (s : MulAction.stabilizer A x) :
      ((g : A) * (s : A)) • x = (g : A) • x := by
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.property]
  have factor (a : A) (g : G) (h : (g : A) • x = a • x) :
      ∃ s : MulAction.stabilizer A x, (g : A) * (s : A) = a := by
    have hs : (g : A)⁻¹ * a ∈ MulAction.stabilizer A x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
    exact ⟨⟨_, hs⟩, mul_inv_cancel_left _ _⟩
  constructor
  · rintro ⟨hinj, hsurj⟩ y
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨⟨g, s⟩, rfl⟩ := hsurj a
    refine ⟨g, (act g s).symm, ?_⟩
    intro k hk
    obtain ⟨t, ht⟩ := factor _ k hk
    exact congrArg Prod.fst (hinj (a₁ := (k, t)) (a₂ := (g, s)) ht)
  · intro h
    constructor
    · rintro ⟨g, s⟩ ⟨k, t⟩ he
      change (g : A) * (s : A) = (k : A) * (t : A) at he
      have hg : g = k := (h ((k : A) • x)).unique
        (by rw [← act g s, he, act k t]) rfl
      subst k
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro a
      obtain ⟨g, hg, _⟩ := h (a • x)
      obtain ⟨s, hs⟩ := factor a g hg
      exact ⟨(g, s), hs⟩
