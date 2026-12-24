import OMAStatements.S_mo_141515

/-!
Source: https://mathoverflow.net/questions/141515
Credit: @Kay0k1

Geometric fiber of the atlas of a finite constant group quotient stack. For any action, lifts of an orbit point with a chosen arrow to x are in bijection with the group, even at stabilizers. No Zariski local existence claim for arbitrary stacks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141515.main := by
  intro G X _ _ _ x
  refine ⟨⟨⟨fun p => p.val.2, fun g => ⟨(g⁻¹ • x, g), by simp⟩, ?_, fun g => rfl⟩⟩,
    ⟨(x, 1), by simp⟩⟩
  rintro ⟨⟨y,g⟩,h⟩
  change g • y = x at h
  subst x
  apply Subtype.ext
  simp
