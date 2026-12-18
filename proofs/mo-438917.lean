import OMAStatements.S_mo_438917
import Mathlib

/-!
Proof for mo-438917: every real 2 x 2 matrix `G` with positive determinant is
`exp(B) * exp((1/2) (B^T - B))` for some real `B`.

Write `B = a I + S0 - T` with `S0 = [[α, β], [β, -α]]` and `T = τ K`, `K = [[0, -1], [1, 0]]`.
With `ν ^ 2 = τ ^ 2 - α ^ 2 - β ^ 2 > 0` the matrix `(S0 - T) / ν` squares to `-1`, so
`exp(B) = e^a (cos ν + (sin ν / ν) (S0 - T))` and `exp(T) = cos τ + sin τ K` (both through the
algebra map from the complex numbers, `expLift`). This gives the product explicitly (`keyA`).
Solving for the parameters (`keyB`) reduces to an angle equation, which is solved by the
intermediate value theorem on an interval inside `(0, π)` (`keyC1`), or explicitly with `ν = π`
when `G` is a multiple of a rotation (`keyC0`).
-/

namespace Mo438917

section MatrixPart

open Matrix NormedSpace

open scoped Matrix.Norms.Operator in
theorem expLift (I' : Matrix (Fin 2) (Fin 2) ℝ) (h : I' * I' = -1) (a x : ℝ) :
    exp (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + x • I') =
      (Real.exp a * Real.cos x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.exp a * Real.sin x) • I' := by
  have hc : Continuous (Complex.liftAux I' h) :=
    LinearMap.continuous_of_finiteDimensional (Complex.liftAux I' h).toLinearMap
  have := map_exp (Complex.liftAux I' h) hc (⟨a, x⟩ : ℂ)
  rw [← Complex.exp_eq_exp_ℂ, Complex.liftAux_apply, Complex.liftAux_apply] at this
  simp only [Algebra.algebraMap_eq_smul_one, Complex.exp_re, Complex.exp_im] at this
  exact this.symm

theorem keyA (G : Matrix (Fin 2) (Fin 2) ℝ) (a α β τ ν : ℝ) (hν : ν ≠ 0)
    (h : ν ^ 2 = τ ^ 2 - α ^ 2 - β ^ 2)
    (h00 : G 0 0 = Real.exp a * ((Real.cos ν * Real.cos τ + Real.sin ν / ν * τ * Real.sin τ)
      + Real.sin ν / ν * (α * Real.cos τ + β * Real.sin τ)))
    (h01 : G 0 1 = Real.exp a * (-(Real.cos ν * Real.sin τ - Real.sin ν / ν * τ * Real.cos τ)
      + Real.sin ν / ν * (β * Real.cos τ - α * Real.sin τ)))
    (h10 : G 1 0 = Real.exp a * ((Real.cos ν * Real.sin τ - Real.sin ν / ν * τ * Real.cos τ)
      + Real.sin ν / ν * (β * Real.cos τ - α * Real.sin τ)))
    (h11 : G 1 1 = Real.exp a * ((Real.cos ν * Real.cos τ + Real.sin ν / ν * τ * Real.sin τ)
      - Real.sin ν / ν * (α * Real.cos τ + β * Real.sin τ))) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, G = exp B * exp ((1 / 2 : ℝ) • (Bᵀ - B)) := by
  refine ⟨!![a + α, β + τ; β - τ, a - α], ?_⟩
  have hK : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hI : ((1 / ν) • !![α, β + τ; β - τ, -α] : Matrix (Fin 2) (Fin 2) ℝ) *
      ((1 / ν) • !![α, β + τ; β - τ, -α]) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith
  have e1 : (!![a + α, β + τ; β - τ, a - α] : Matrix (Fin 2) (Fin 2) ℝ) =
      a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ν • ((1 / ν) • !![α, β + τ; β - τ, -α]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have e2 : (1 / 2 : ℝ) • ((!![a + α, β + τ; β - τ, a - α] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ -
      !![a + α, β + τ; β - τ, a - α]) =
      (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + τ • !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e2, expLift _ hK, e1, expLift _ hI]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11] <;> field_simp <;> ring

end MatrixPart

section RealPart

open Real

theorem alg1 (ρ c W s σ cφ sφ : ℝ) (hρ : ρ ≠ 0) (h1 : ρ ^ 2 = 1 + σ ^ 2)
    (h2 : W ^ 2 = s ^ 2 + σ ^ 2) (h3 : s ^ 2 + c ^ 2 = 1) :
    ρ * cφ = c * (cφ * (c / ρ) - sφ * (W / ρ)) + W * (sφ * (c / ρ) + cφ * (W / ρ)) := by
  field_simp
  linear_combination cφ * h1 - cφ * h2 - cφ * h3

theorem alg2 (ρ c W s σ cφ sφ : ℝ) (hρ : ρ ≠ 0) (h1 : ρ ^ 2 = 1 + σ ^ 2)
    (h2 : W ^ 2 = s ^ 2 + σ ^ 2) (h3 : s ^ 2 + c ^ 2 = 1) :
    ρ * sφ = c * (sφ * (c / ρ) + cφ * (W / ρ)) - W * (cφ * (c / ρ) - sφ * (W / ρ)) := by
  field_simp
  linear_combination sφ * h1 - sφ * h2 - sφ * h3

theorem polar (x y : ℝ) : ∃ φ : ℝ, x = √(x ^ 2 + y ^ 2) * cos φ ∧ y = √(x ^ 2 + y ^ 2) * sin φ := by
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg ⟨x, y⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    exact this.symm
  · have := Complex.norm_mul_sin_arg ⟨x, y⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq] at this
    exact this.symm

/-- The case of a multiple of a rotation. -/
theorem keyC0 (φ : ℝ) : ∃ τ ν : ℝ, ν ≠ 0 ∧ ν ^ 2 ≤ τ ^ 2 ∧
    cos φ = cos ν * cos τ + sin ν / ν * τ * sin τ ∧
    sin φ = cos ν * sin τ - sin ν / ν * τ * cos τ ∧
    (sin ν / ν) ^ 2 * (τ ^ 2 - ν ^ 2) = 0 := by
  have hpi := pi_pos
  set N : ℤ := ⌈-φ / (2 * π)⌉ with hN
  have h0 : 0 ≤ φ + N * (2 * π) := by
    have h := Int.le_ceil (-φ / (2 * π))
    rw [← hN, div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨φ + π + N * (2 * π), π, hpi.ne', ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : cos (φ + π + N * (2 * π)) = - cos φ := by
      rw [cos_add_int_mul_two_pi, cos_add_pi]
    rw [this]; simp
  · have : sin (φ + π + N * (2 * π)) = - sin φ := by
      rw [sin_add_int_mul_two_pi, sin_add_pi]
    rw [this]; simp
  · simp

theorem keyC1 (σ φ : ℝ) (hσ : 0 < σ) : ∃ τ ν : ℝ, ν ≠ 0 ∧ ν ^ 2 ≤ τ ^ 2 ∧
    √(1 + σ ^ 2) * cos φ = cos ν * cos τ + sin ν / ν * τ * sin τ ∧
    √(1 + σ ^ 2) * sin φ = cos ν * sin τ - sin ν / ν * τ * cos τ ∧
    (sin ν / ν) ^ 2 * (τ ^ 2 - ν ^ 2) = σ ^ 2 := by
  have hpi := pi_pos
  set ρ := √(1 + σ ^ 2) with hρ
  have hρ2 : ρ ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hρ0 : ρ ≠ 0 := by linarith
  set h : ℝ → ℝ := fun ν => √(ν ^ 2 + (σ * ν / sin ν) ^ 2) - arccos (cos ν / ρ) with hh
  have hbound : ∀ ν, σ * ν / sin ν - π ≤ h ν := by
    intro ν
    have h1 : |σ * ν / sin ν| ≤ √(ν ^ 2 + (σ * ν / sin ν) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg ν])
    have h2 := le_abs_self (σ * ν / sin ν)
    have h3 := arccos_le_pi (cos ν / ρ)
    simp only [hh]; linarith
  set N : ℤ := ⌈(h (π / 2) - φ) / (2 * π)⌉ with hN
  set φ' : ℝ := φ + N * (2 * π) with hφ'
  have hlow : h (π / 2) ≤ φ' := by
    have h := Int.le_ceil ((h (π / 2) - φ) / (2 * π))
    rw [← hN, div_le_iff₀ (by positivity)] at h
    linarith
  have hφ'pos : 0 < φ' + π + 1 := by
    have := hbound (π / 2)
    rw [sin_pi_div_two] at this
    have : 0 ≤ σ * (π / 2) / 1 := by positivity
    linarith
  set s : ℝ := min 1 (σ * (π / 2) / (φ' + π + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : φ' + π + 1 ≤ σ * (π / 2) / s := by
    rw [le_div_iff₀ hs0]
    have : s ≤ σ * (π / 2) / (φ' + π + 1) := min_le_right _ _
    rw [le_div_iff₀ hφ'pos] at this
    linarith
  set ν2 : ℝ := π - arcsin s with hν2
  have ha0 : 0 < arcsin s := arcsin_pos.mpr hs0
  have ha1 := arcsin_le_pi_div_two s
  have hsin2 : sin ν2 = s := by
    rw [hν2, sin_pi_sub, sin_arcsin (by linarith) hs1]
  have hhigh : φ' ≤ h ν2 := by
    have := hbound ν2
    rw [hsin2] at this
    have h4 : σ * (π / 2) / s ≤ σ * ν2 / s := by
      apply div_le_div_of_nonneg_right _ hs0.le
      apply mul_le_mul_of_nonneg_left _ hσ.le
      linarith
    linarith
  have hle : π / 2 ≤ ν2 := by linarith
  have hcont : ContinuousOn h (Set.Icc (π / 2) ν2) := by
    have hne : ∀ x ∈ Set.Icc (π / 2) ν2, sin x ≠ 0 := by
      intro x hx
      exact (sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
    apply ContinuousOn.sub
    · apply Real.continuous_sqrt.comp_continuousOn
      exact (continuousOn_id.pow 2).add
        (((continuousOn_const.mul continuousOn_id).div continuous_sin.continuousOn hne).pow 2)
    · apply Real.continuous_arccos.comp_continuousOn
      exact (continuous_cos.div_const ρ).continuousOn
  obtain ⟨ν, ⟨hν1, hν2'⟩, hνeq⟩ := intermediate_value_Icc hle hcont ⟨hlow, hhigh⟩
  have hν0 : 0 < ν := by linarith
  have hνpi : ν < π := by linarith
  have hsin : 0 < sin ν := sin_pos_of_pos_of_lt_pi hν0 hνpi
  set τ : ℝ := √(ν ^ 2 + (σ * ν / sin ν) ^ 2) with hτ
  have hτ2 : τ ^ 2 = ν ^ 2 + (σ * ν / sin ν) ^ 2 := Real.sq_sqrt (by positivity)
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  set ψ : ℝ := arccos (cos ν / ρ) with hψ
  have hνeq' : τ = φ + ψ + N * (2 * π) := by
    simp only [hh] at hνeq
    rw [hφ'] at hνeq
    linarith
  have hsc := sin_sq_add_cos_sq ν
  have hW : (sin ν / ν * τ) ^ 2 = sin ν ^ 2 + σ ^ 2 := by
    rw [mul_pow, hτ2]; field_simp
  have hW0 : 0 ≤ sin ν / ν * τ := by positivity
  have hcψ : cos ψ = cos ν / ρ := by
    have hc1 := neg_one_le_cos ν
    have hc2 := cos_le_one ν
    apply cos_arccos
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have hsψ : sin ψ = sin ν / ν * τ / ρ := by
    rw [hψ, sin_arccos]
    have : 1 - (cos ν / ρ) ^ 2 = (sin ν / ν * τ / ρ) ^ 2 := by
      rw [div_pow, div_pow _ ρ, hW, hρ2]
      field_simp
      linarith
    rw [this, Real.sqrt_sq (by positivity)]
  have hC : cos τ = cos φ * (cos ν / ρ) - sin φ * (sin ν / ν * τ / ρ) := by
    have hC' : cos τ = cos (φ + ψ) := by rw [hνeq', cos_add_int_mul_two_pi]
    rw [hC', cos_add, hcψ, hsψ]
  have hS : sin τ = sin φ * (cos ν / ρ) + cos φ * (sin ν / ν * τ / ρ) := by
    have hS' : sin τ = sin (φ + ψ) := by rw [hνeq', sin_add_int_mul_two_pi]
    rw [hS', sin_add, hcψ, hsψ]
  refine ⟨τ, ν, hν0.ne', ?_, ?_, ?_, ?_⟩
  · rw [hτ2]; nlinarith [sq_nonneg (σ * ν / sin ν)]
  · rw [hC, hS]
    exact alg1 ρ (cos ν) (sin ν / ν * τ) (sin ν) σ (cos φ) (sin φ) hρ0 hρ2 hW hsc
  · rw [hC, hS]
    exact alg2 ρ (cos ν) (sin ν / ν * τ) (sin ν) σ (cos φ) (sin φ) hρ0 hρ2 hW hsc
  · rw [hτ2]; field_simp; ring

theorem keyC (σ φ : ℝ) (hσ : 0 ≤ σ) : ∃ τ ν : ℝ, ν ≠ 0 ∧ ν ^ 2 ≤ τ ^ 2 ∧
    √(1 + σ ^ 2) * cos φ = cos ν * cos τ + sin ν / ν * τ * sin τ ∧
    √(1 + σ ^ 2) * sin φ = cos ν * sin τ - sin ν / ν * τ * cos τ ∧
    (sin ν / ν) ^ 2 * (τ ^ 2 - ν ^ 2) = σ ^ 2 := by
  rcases hσ.eq_or_lt with h | h
  · subst h
    simpa using keyC0 φ
  · exact keyC1 σ φ h

theorem keyB (x y m n : ℝ) (hΔ : 0 < x ^ 2 + y ^ 2 - m ^ 2 - n ^ 2) :
    ∃ a α β τ ν : ℝ, ν ≠ 0 ∧ ν ^ 2 = τ ^ 2 - α ^ 2 - β ^ 2 ∧
      x = exp a * (cos ν * cos τ + sin ν / ν * τ * sin τ) ∧
      y = exp a * (cos ν * sin τ - sin ν / ν * τ * cos τ) ∧
      m = exp a * (sin ν / ν * (α * cos τ + β * sin τ)) ∧
      n = exp a * (sin ν / ν * (β * cos τ - α * sin τ)) := by
  set Δ := x ^ 2 + y ^ 2 - m ^ 2 - n ^ 2 with hΔdef
  set E := √Δ with hE
  have hE0 : 0 < E := Real.sqrt_pos.mpr hΔ
  have hE2 : E ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hexp : exp (log Δ / 2) = E := by rw [exp_half, exp_log hΔ]
  set σ := √(m ^ 2 + n ^ 2) / E with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ2 : σ ^ 2 * E ^ 2 = m ^ 2 + n ^ 2 := by
    rw [hσ, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hr : √(x ^ 2 + y ^ 2) = E * √(1 + σ ^ 2) := by
    have hρ2 : √(1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
    rw [show x ^ 2 + y ^ 2 = (E * √(1 + σ ^ 2)) ^ 2 by
      rw [mul_pow, hρ2]
      linear_combination -hE2 - hσ2 - hΔdef]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨φ, hx, hy⟩ := polar x y
  obtain ⟨τ, ν, hν, hle, h1, h2, h3⟩ := keyC σ φ hσ0
  rw [hr] at hx hy
  set k := sin ν / ν with hk
  have hxe : x = E * (cos ν * cos τ + k * τ * sin τ) := by rw [← h1, hx]; ring
  have hye : y = E * (cos ν * sin τ - k * τ * cos τ) := by rw [← h2, hy]; ring
  by_cases hk0 : k = 0
  · have hσz : σ ^ 2 = 0 := by rw [← h3, hk0]; ring
    have hmn : m ^ 2 + n ^ 2 = 0 := by rw [← hσ2, hσz]; ring
    have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hn : n = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    refine ⟨log Δ / 2, √(τ ^ 2 - ν ^ 2), 0, τ, ν, hν, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt (by linarith)]; ring
    · rw [hexp]; exact hxe
    · rw [hexp]; exact hye
    · rw [← hk, hk0, hm]; ring
    · rw [← hk, hk0, hn]; ring
  · have hcs : (m * cos τ - n * sin τ) ^ 2 + (m * sin τ + n * cos τ) ^ 2 = m ^ 2 + n ^ 2 := by
      linear_combination (m ^ 2 + n ^ 2) * sin_sq_add_cos_sq τ
    refine ⟨log Δ / 2, (m * cos τ - n * sin τ) / (E * k), (m * sin τ + n * cos τ) / (E * k),
      τ, ν, hν, ?_, ?_, ?_, ?_, ?_⟩
    · have : ((m * cos τ - n * sin τ) / (E * k)) ^ 2 + ((m * sin τ + n * cos τ) / (E * k)) ^ 2
          = τ ^ 2 - ν ^ 2 := by
        rw [div_pow, div_pow, ← add_div, hcs, ← hσ2, ← h3]
        field_simp
      linarith
    · rw [hexp]; exact hxe
    · rw [hexp]; exact hye
    · rw [hexp, ← hk]; field_simp
      linear_combination (-m) * sin_sq_add_cos_sq τ
    · rw [hexp, ← hk]; field_simp
      linear_combination (-n) * sin_sq_add_cos_sq τ

end RealPart

end Mo438917

theorem OMA.solution : type_of% @OMA.S_mo_438917.main := by
  intro G hG
  rw [Matrix.det_fin_two] at hG
  obtain ⟨a, α, β, τ, ν, hν, h, hx, hy, hm, hn⟩ :=
    Mo438917.keyB ((G 0 0 + G 1 1) / 2) ((G 1 0 - G 0 1) / 2) ((G 0 0 - G 1 1) / 2)
      ((G 0 1 + G 1 0) / 2) (by nlinarith)
  exact Mo438917.keyA G a α β τ ν hν h
    (by rw [mul_add, ← hx, ← hm]; ring)
    (by rw [mul_add, mul_neg, ← hy, ← hn]; ring)
    (by rw [mul_add, ← hy, ← hn]; ring)
    (by rw [mul_sub, ← hx, ← hm]; ring)
