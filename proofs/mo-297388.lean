import OMAStatements.S_mo_297388

/-!
# Proof of Cartan dual Lie subalgebra properties

For the eigenspace decomposition, write `x = (1/2) • (x + θ x) + (1/2) • (x - θ x)`.
Uniqueness follows from `θ (a + b) = a - b`, which determines `2 • a = x + θ x` and
`2 • b = x - θ x`. Closure of the Cartan dual under `0`, `+`, `ℝ`-scaling, and
`complexBracket` follows directly from `θ` being an `ℝ`-linear Lie homomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297388.main := by
  intro L _ _ θ hinv
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let a : L := (2 : ℝ)⁻¹ • (x + θ x)
    let b : L := (2 : ℝ)⁻¹ • (x - θ x)
    have ha : θ a = a := by
      dsimp only [a]
      rw [map_smul, map_add, hinv, add_comm]
    have hb : θ b = -b := by
      dsimp only [b]
      rw [map_smul, map_sub, hinv, ← smul_neg, neg_sub]
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
    · dsimp only [a, b]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul, inv_mul_cancel₀ h2, one_smul]
    · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hsum
      dsimp only at hsum
      have hθx : θ x = a' - b' := by
        rw [hsum, map_add, ha', hb', sub_eq_add_neg]
      have ha_eq : a' = a := by
        dsimp only [a]
        have h1 : x + θ x = (2 : ℝ) • a' := by
          rw [hθx, hsum, add_add_sub_cancel, two_smul]
        rw [h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
      have hb_eq : b' = b := by
        dsimp only [b]
        have h1 : x - θ x = (2 : ℝ) • b' := by
          rw [hθx, hsum, add_sub_sub_cancel, two_smul]
        rw [h1, smul_smul, inv_mul_cancel₀ h2, one_smul]
      exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)
  · exact ⟨by simp, by simp⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    exact ⟨by simp [hx₁, hx₂], by simp [hy₁, hy₂, add_comm]⟩
  · rintro c ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨by simp [hx], by simp [hy]⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    refine ⟨?_, ?_⟩
    · change θ (⁅x₁, x₂⁆ - ⁅y₁, y₂⁆) = ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆
      rw [map_sub, LieEquiv.map_lie, LieEquiv.map_lie, hx₁, hx₂, hy₁, hy₂, lie_neg, neg_lie, neg_neg]
    · change θ (⁅x₁, y₂⁆ + ⁅y₁, x₂⁆) = -(⁅x₁, y₂⁆ + ⁅y₁, x₂⁆)
      rw [map_add, LieEquiv.map_lie, LieEquiv.map_lie, hx₁, hx₂, hy₁, hy₂, lie_neg, neg_lie, neg_add]
