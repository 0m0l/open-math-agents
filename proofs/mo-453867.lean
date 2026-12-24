import OMAStatements.S_mo_453867
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Proof of the 1D Dirichlet Green function for `Δ + λ` on `(0, L)` and non-existence at `λ = (π/L)²`:
1. For `0 < λ < (π/L)²` and `k = √λ`, we have `0 < k * L < π`, hence `sin (k * L) > 0`.
   Boundary conditions, piecewise formulas, continuity at `y = x`, and ODE derivatives follow from
   `Real.hasDerivAt_sin` / `Real.hasDerivAt_cos` and `k² = λ`. The jump `GR' x - GL' x = 1`
   follows from `Real.sin_add (k * x) (k * (L - x))`.
2. At `λ = (π/L)²`, testing against `φ₁(y) = sin (π * y / L)` gives `φ₁'' + λ φ₁ = 0` everywhere,
   so the integral is `0`, while `φ₁(x) = sin (π * x / L) > 0` for `x ∈ (0, L)`, contradiction.
-/

open OMA.S_mo_453867

theorem OMA.solution : type_of% @OMA.S_mo_453867.main := by
  refine ⟨?_, ?_⟩
  · intro L lam x hL hlam hlam_lt hx0 hxL
    dsimp only
    let k : ℝ := Real.sqrt lam
    have hk_pos : 0 < k := Real.sqrt_pos.mpr hlam
    have hk_ne : k ≠ 0 := ne_of_gt hk_pos
    have hk_sq : k ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    have hkL_pos : 0 < k * L := mul_pos hk_pos hL
    have hkL_lt_pi : k * L < Real.pi := by
      have h1 : k < Real.pi / L := by
        have hsq := Real.sqrt_lt_sqrt (le_of_lt hlam) hlam_lt
        rwa [Real.sqrt_sq (div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hL))] at hsq
      exact (lt_div_iff₀ hL).mp h1
    have hsin_pos : 0 < Real.sin (k * L) := Real.sin_pos_of_pos_of_lt_pi hkL_pos hkL_lt_pi
    have hsin_ne : Real.sin (k * L) ≠ 0 := ne_of_gt hsin_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [green1D, min_eq_right (le_of_lt hx0)]
    · simp [green1D, max_eq_right (le_of_lt hxL)]
    · intro y hy
      simp [green1D, min_eq_right hy, max_eq_left hy]
    · intro y hy
      simp [green1D, min_eq_left hy, max_eq_right hy]
    · rfl
    · intro y
      have h1 : HasDerivAt (fun t => Real.sin (k * t)) (Real.cos (k * y) * k) y :=
        (Real.hasDerivAt_sin (k * y)).comp y (by simpa using (hasDerivAt_id y).const_mul k)
      have h2 := ((h1.mul_const (Real.sin (k * (L - x)))).neg).div_const (k * Real.sin (k * L))
      have heq : -(Real.cos (k * y) * k * Real.sin (k * (L - x))) / (k * Real.sin (k * L)) =
          -(Real.cos (k * y) * Real.sin (k * (L - x))) / Real.sin (k * L) := by
        field_simp [hk_ne, hsin_ne]
      rwa [heq] at h2
    · intro y
      have h1 : HasDerivAt (fun t => Real.cos (k * t)) (-Real.sin (k * y) * k) y :=
        (Real.hasDerivAt_cos (k * y)).comp y (by simpa using (hasDerivAt_id y).const_mul k)
      have h2 := ((h1.mul_const (Real.sin (k * (L - x)))).neg).div_const (Real.sin (k * L))
      have heq : -(-Real.sin (k * y) * k * Real.sin (k * (L - x))) / Real.sin (k * L) =
          -lam * (-(Real.sin (k * y) * Real.sin (k * (L - x))) / (k * Real.sin (k * L))) := by
        rw [← hk_sq]
        field_simp [hk_ne, hsin_ne]
      rwa [heq] at h2
    · intro y
      have hlin : HasDerivAt (fun t => k * (L - t)) (-k) y := by
        have h := ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul k
        simpa using h
      have h1 : HasDerivAt (fun t => Real.sin (k * (L - t))) (Real.cos (k * (L - y)) * (-k)) y :=
        hlin.sin
      have h2 := ((h1.const_mul (Real.sin (k * x))).neg).div_const (k * Real.sin (k * L))
      have heq : -(Real.sin (k * x) * (Real.cos (k * (L - y)) * -k)) / (k * Real.sin (k * L)) =
          Real.sin (k * x) * Real.cos (k * (L - y)) / Real.sin (k * L) := by
        field_simp [hk_ne, hsin_ne]
      rwa [heq] at h2
    · intro y
      have hlin : HasDerivAt (fun t => k * (L - t)) (-k) y := by
        have h := ((hasDerivAt_const y L).sub (hasDerivAt_id y)).const_mul k
        simpa using h
      have h1 : HasDerivAt (fun t => Real.cos (k * (L - t))) (-Real.sin (k * (L - y)) * (-k)) y :=
        hlin.cos
      have h2 := (h1.const_mul (Real.sin (k * x))).div_const (Real.sin (k * L))
      have heq : Real.sin (k * x) * (-Real.sin (k * (L - y)) * -k) / Real.sin (k * L) =
          -lam * (-(Real.sin (k * x) * Real.sin (k * (L - y))) / (k * Real.sin (k * L))) := by
        rw [← hk_sq]
        field_simp [hk_ne, hsin_ne]
      rwa [heq] at h2
    · have hadd : Real.sin (k * x) * Real.cos (k * (L - x)) +
          Real.cos (k * x) * Real.sin (k * (L - x)) = Real.sin (k * L) := by
        rw [← Real.sin_add]
        congr 1
        ring
      have heq : Real.sin (k * x) * Real.cos (k * (L - x)) / Real.sin (k * L) -
          -(Real.cos (k * x) * Real.sin (k * (L - x))) / Real.sin (k * L) =
          (Real.sin (k * x) * Real.cos (k * (L - x)) +
            Real.cos (k * x) * Real.sin (k * (L - x))) / Real.sin (k * L) := by
        ring
      rw [heq, hadd, div_self hsin_ne]
  · intro L x hL hx0 hxL ⟨g, hg⟩
    let c : ℝ := Real.pi / L
    let φ : ℝ → ℝ := fun y => Real.sin (c * y)
    let φ' : ℝ → ℝ := fun y => c * Real.cos (c * y)
    let φ'' : ℝ → ℝ := fun y => -(c ^ 2 * Real.sin (c * y))
    have hφ : ∀ y, HasDerivAt φ (φ' y) y := by
      intro y
      have hlin : HasDerivAt (fun t => c * t) c y := by
        simpa using (hasDerivAt_id y).const_mul c
      have h1 : HasDerivAt φ (Real.cos (c * y) * c) y := hlin.sin
      rwa [mul_comm] at h1
    have hφ' : ∀ y, HasDerivAt φ' (φ'' y) y := by
      intro y
      have h1 := ((Real.hasDerivAt_cos (c * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul c)).const_mul c
      have heq : c * (-Real.sin (c * y) * c) = -(c ^ 2 * Real.sin (c * y)) := by ring
      rwa [heq] at h1
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφL : φ L = 0 := by
      simp only [φ, c, div_mul_cancel₀ _ (ne_of_gt hL), Real.sin_pi]
    have hspec := hg φ φ' φ'' hφ hφ' hφ0 hφL
    have hzero : (∫ y in (0 : ℝ)..L, g y * (φ'' y + (Real.pi / L) ^ 2 * φ y)) = 0 := by
      have hfun : (fun y => g y * (φ'' y + (Real.pi / L) ^ 2 * φ y)) = fun _ => 0 := by
        ext y
        simp only [φ, φ'', c]
        ring
      rw [hfun, intervalIntegral.integral_zero]
    rw [hzero] at hspec
    have hpos : 0 < φ x := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos (div_pos Real.pi_pos hL) hx0
      · dsimp only [c]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
        nlinarith [Real.pi_pos]
    linarith
