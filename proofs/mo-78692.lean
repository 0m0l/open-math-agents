import OMAStatements.S_mo_78692
import Mathlib

/-! Disproof for `d = 3`, `n = 2`. Whatever the generic points `p 0`, `p 1` are, the reducible
cubic `F = (X - a Z)² (X - b Z)` with `a = (p 0) 0`, `b = (p 1) 0` passes through both, and in the
chart `Z = 1` it is singular along the whole line `x = a`, so its singular points there are not
isolated, while `Listed` demands an isolated singularity. -/

open MvPolynomial Filter Topology

open OMA.S_mo_78692 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78692.main) := by
  intro h
  obtain ⟨H, ⟨p, hp⟩, hall⟩ := h 3 2 (by norm_num)
  set a : ℂ := p 0 0
  set b : ℂ := p 1 0
  let F : Ternary := (X 0 - C a * X 2) ^ 2 * (X 0 - C b * X 2)
  have hchart : chart 2 F = (X 0 - C a) ^ 2 * (X 0 - C b) := by
    have h0 : (2 : Fin 3).insertNth (α := fun _ => Poly) 1 X 0 = X 0 := rfl
    simp [chart, F, h0]
  have hlin : ∀ c : ℂ, (X 0 - C c * X 2 : Ternary).IsHomogeneous 1 :=
    fun c => (isHomogeneous_X ℂ 0).sub (isHomogeneous_C_mul_X c 2)
  have hhom : F.IsHomogeneous 3 := ((hlin a).pow 2).mul (hlin b)
  have hF0 : F ≠ 0 := by
    intro h0
    have := congrArg (eval ![1, 0, 0]) h0
    simp [F] at this
  have hvan : ∀ i, eval (p i) (chart 2 F) = 0 := by
    intro i
    rw [hchart]
    fin_cases i
    · simp [a]
    · simp [b]
  have hsing : ∀ r : Fin 2 → ℂ, r 0 = a → Singular (chart 2 F) r := by
    intro r hr
    rw [hchart]
    refine ⟨by simp [hr], fun i => ?_⟩
    simp [Derivation.leibniz, Derivation.leibniz_pow, hr]
  have hL := (hall p hp F hhom hF0 hvan 2 ![a, 0] (hsing _ (by simp))).1
  have ht : Tendsto (fun ε : ℂ => (![a, ε] : Fin 2 → ℂ)) (𝓝[≠] 0) (𝓝 ![a, 0]) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous (fun ε : ℂ => (![a, ε] : Fin 2 → ℂ)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    simpa using hc.tendsto 0
  have h1 := ht.eventually hL
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ≠ 0 := self_mem_nhdsWithin
  obtain ⟨ε, he1, he2⟩ := (h1.and h2).exists
  have := congrFun (he1 (hsing _ (by simp))) 1
  simp at this
  exact he2 this
