import OMAStatements.S_mo_197825

/-!
Source: https://mathoverflow.net/questions/197825
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Set-theoretic core of the affirmative answer (free actions give algebraic-space quotients because the quotient stack has trivial inertia). Proved: a group action is free iff the action map (g,x) -> (g.x, x) is injective, and then any two points are joined by at most one group element, so the action groupoid is a setoid. Scope: abstract groups acting on sets; no schemes, elliptic curves or fppf descent (Artin representability is not formalized).
-/

theorem OMA.solution : type_of% @OMA.S_mo_197825.main := by
  intro G X _ _
  have key : (∀ (g : G) (x : X), g • x = x → g = 1) →
      ∀ (x y : X) (g h : G), g • x = y → h • x = y → g = h := by
    intro hf x y g h hg hh
    have : (h⁻¹ * g) • x = x := by
      rw [mul_smul, hg, ← hh, inv_smul_smul]
    have := hf _ _ this
    exact (inv_mul_eq_one.mp this).symm
  refine ⟨⟨?_, ?_⟩, key⟩
  · rintro hf ⟨g, x⟩ ⟨h, y⟩ hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨h1, rfl⟩ := hp
    rw [key hf x _ g h h1 rfl]
  · intro hinj g x hx
    have := @hinj (g, x) (1, x) (by simp [hx])
    exact (Prod.mk.inj this).1
