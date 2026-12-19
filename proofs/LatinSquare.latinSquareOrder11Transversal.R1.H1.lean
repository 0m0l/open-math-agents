import OMAReductions.R_LatinSquare_latinSquareOrder11Transversal_R1

/-! Group-based Latin squares of order 11 have a transversal. -/

open LatinSquare

/-- For `L i j = γ (α i * β j)` take the column selector `σ i = β⁻¹ (α i)`: the selected symbols are
`γ ((α i)²)`, and squaring is injective in a group of odd order `11`, since `g = (g²)⁶` when
`g¹¹ = 1`. -/
theorem OMA.solution : OMA.R_LatinSquare_latinSquareOrder11Transversal_R1.H1 := by
  rintro L ⟨G, _, α, β, γ, hL⟩
  have hcard : Nat.card G = 11 := by
    rw [← Nat.card_congr α]
    simp
  have hpow : ∀ g : G, g ^ 11 = 1 := by
    intro g
    rw [← hcard]
    exact pow_card_eq_one'
  have hroot : ∀ g : G, g = (g * g) ^ 6 := by
    intro g
    have e1 : (g * g) ^ 6 = g ^ 12 := by rw [← pow_two, ← pow_mul]
    have e2 : g ^ 12 = g ^ 11 * g := pow_succ g 11
    rw [e1, e2, hpow, one_mul]
  have hsq : ∀ g h : G, g * g = h * h → g = h := by
    intro g h hgh
    rw [hroot g, hroot h, hgh]
  refine ⟨fun i => β.symm (α i), β.symm.injective.comp α.injective, ?_⟩
  intro i j hij
  simp only [hL, Equiv.apply_symm_apply] at hij
  exact α.injective (hsq _ _ (γ.injective hij))
