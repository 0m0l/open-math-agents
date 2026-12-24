import OMAStatements.S_mo_360489

open OMA.S_mo_360489

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360489.main) := by
  intro h
  let V := Fin 2 → ZMod 2
  let p : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  let r : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 1
  let Q : QuadraticForm (ZMod 2) V := QuadraticMap.linMulLin p r
  let l : Module.Dual (ZMod 2) V := p + r
  have hQ (x : V) : Q x = x 0 * x 1 := rfl
  have hl (x : V) : l x = x 0 + x 1 := rfl
  have hz (x : V) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      funext i
      fin_cases i
      · exact ha
      · exact hb
  have hp (x y : V) :
      QuadraticMap.polarBilin Q x y = x 0 * y 1 + y 0 * x 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    simp only [hQ]
    change (x 0 + y 0) * (x 1 + y 1) - x 0 * x 1 - y 0 * y 1 = _
    ring
  have hn : (QuadraticMap.polarBilin Q).Nondegenerate := by
    constructor
    · intro x hx
      apply (hz x).2
      constructor
      · simpa [hp] using hx (![0, 1] : V)
      · simpa [hp] using hx (![1, 0] : V)
    · intro y hy
      apply (hz y).2
      constructor
      · simpa [hp] using hy (![0, 1] : V)
      · simpa [hp] using hy (![1, 0] : V)
  have hc : ∀ a b c d : ZMod 2,
      ((a = 0 ∧ b = 0) ↔ (c = 0 ∧ d = 0)) →
      a * b = c * d → a + b = c + d := by decide
  have hi : ∀ (f : Q.IsometryEquiv Q) (x : V), l (f x) = l x := by
    intro f x
    rw [hl, hl]
    apply hc
    · rw [← hz, ← hz]
      exact f.toLinearEquiv.map_eq_zero_iff
    · simpa only [hQ] using f.map_app x
  have he : l = 0 := h 1 (by decide) Q hn l hi
  have hv := DFunLike.congr_fun he (![1, 0] : V)
  rw [hl] at hv
  norm_num at hv
