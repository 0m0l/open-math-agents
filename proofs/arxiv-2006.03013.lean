import OMAStatements.S_arxiv_2006_03013

open OMA.S_arxiv_2006_03013

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  let eMem : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩
  have he_smul : e • eMem = eMem := by
    ext
    exact he
  have hmem_range : ∀ (z : (rightMul e).range), z = (z : H) • eMem := by
    rintro ⟨z, h, rfl⟩
    ext
    change h * e = (h * e) * e
    rw [mul_assoc, he]
  have hmem_idem : ∀ (y : idemImage e), e • (Subtype.val y : M) = (Subtype.val y : M) := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    change e • x = (Subtype.val y : M) at hx
    rw [← hx, ← mul_smul, he]
  refine ⟨{
    toFun := fun g => ⟨g eMem, g eMem, by
      change e • g eMem = g eMem
      rw [← map_smul, he_smul]⟩
    map_add' := fun g₁ g₂ => by ext; rfl
    map_smul' := fun r g => by ext; rfl
    invFun := fun y => {
      toFun := fun z => (z : H) • (Subtype.val y : M)
      map_add' := fun z₁ z₂ => add_smul _ _ _
      map_smul' := fun r z => mul_smul _ _ _
    }
    left_inv := fun g => by
      ext z
      calc ((z : H) • g eMem) = g ((z : H) • eMem) := (g.map_smul (z : H) eMem).symm
        _ = g z := by rw [← hmem_range z]
    right_inv := fun y => by
      ext
      exact hmem_idem y
  }, fun g => rfl⟩
