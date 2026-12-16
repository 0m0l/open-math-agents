import OMAStatements.S_mo_511407

/-!
# Proof of twisted bimodule laws and short exact sequence for L = R ⊕ R ξ

Each bimodule axiom follows directly from the Leibniz rule `N (a * b) = a * N b + b * N a`,
`N 1 = 0`, additivity of `N`, and ring identities in `R`. Exactness of `0 → R → R × R → R → 0`
is immediate from the definitions of `ι r = (r, 0)` and `π (r₁, r₂) = r₂`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_511407.main := by
  intro R _ N
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r₁, r₂⟩ a b
    apply Prod.ext
    · change (r₁ * a + r₂ * N a) * b + (r₂ * a) * N b = r₁ * (a * b) + r₂ * N (a * b)
      rw [N.leibniz a b, smul_eq_mul, smul_eq_mul]
      ring
    · change (r₂ * a) * b = r₂ * (a * b)
      ring
  · rintro ⟨r₁, r₂⟩
    apply Prod.ext
    · change r₁ * 1 + r₂ * N 1 = r₁
      rw [N.map_one_eq_zero]
      ring
    · change r₂ * 1 = r₂
      ring
  · rintro ⟨r₁, r₂⟩ ⟨s₁, s₂⟩ a
    apply Prod.ext
    · change (r₁ + s₁) * a + (r₂ + s₂) * N a = (r₁ * a + r₂ * N a) + (s₁ * a + s₂ * N a)
      ring
    · change (r₂ + s₂) * a = r₂ * a + s₂ * a
      ring
  · rintro ⟨r₁, r₂⟩ a b
    apply Prod.ext
    · change r₁ * (a + b) + r₂ * N (a + b) = (r₁ * a + r₂ * N a) + (r₁ * b + r₂ * N b)
      rw [map_add]
      ring
    · change r₂ * (a + b) = r₂ * a + r₂ * b
      ring
  · rintro a b ⟨r₁, r₂⟩
    apply Prod.ext
    · change (a * r₁) * b + (a * r₂) * N b = a * (r₁ * b + r₂ * N b)
      ring
    · change (a * r₂) * b = a * (r₂ * b)
      ring
  · intro r a
    refine ⟨Prod.ext rfl (mul_zero a), Prod.ext ?_ (zero_mul a)⟩
    change r * a + 0 * N a = r * a
    ring
  · rintro ⟨r₁, r₂⟩ a
    exact ⟨rfl, rfl⟩
  · intro r₁ r₂ h
    exact congrArg Prod.fst h
  · intro r
    exact ⟨(0, r), rfl⟩
  · rintro ⟨r₁, r₂⟩
    constructor
    · intro h
      dsimp only at h
      subst h
      exact ⟨r₁, rfl⟩
    · rintro ⟨r, hr⟩
      exact (congrArg Prod.snd hr).symm
