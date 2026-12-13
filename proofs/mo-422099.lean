import OMAStatements.S_mo_422099
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_422099.main := by
  intro ε δ hε hεδ Ω _ P _ ⟨X, hX, hK⟩
  have hδ : 0 < δ := lt_trans hε hεδ
  have hc : 0 < Real.log (δ / ε) := Real.log_pos ((one_lt_div hε).mpr hεδ)
  -- (a) close points have covariance c
  have hKa : ∀ s t : Set.Ici (0 : ℝ), |(t : ℝ) - (s : ℝ)| ≤ ε →
      ∫ ω, X s ω * X t ω ∂P = Real.log (δ / ε) := by
    intro s t hst
    rw [hK s t, min_eq_left (le_trans hst hεδ.le), max_eq_left hst]
  -- (b) far points have covariance 0
  have hKb : ∀ s t : Set.Ici (0 : ℝ), δ ≤ |(t : ℝ) - (s : ℝ)| →
      ∫ ω, X s ω * X t ω ∂P = 0 := by
    intro s t hst
    rw [hK s t, min_eq_right hst, max_eq_right hεδ.le, div_self hδ.ne', Real.log_one]
  -- (c) integrability of products
  have hint : ∀ s t : Set.Ici (0 : ℝ), Integrable (fun ω => X s ω * X t ω) P := by
    intro s t
    exact MeasureTheory.MemLp.integrable_mul (hX s) (hX t)
  -- (d) close points give a.e. equal variables
  have hae : ∀ s t : Set.Ici (0 : ℝ), |(t : ℝ) - (s : ℝ)| ≤ ε → X s =ᵐ[P] X t := by
    intro s t hst
    have heq : (fun ω => (X s ω - X t ω) ^ 2) =
        fun ω => X s ω * X s ω - 2 * (X s ω * X t ω) + X t ω * X t ω := by
      funext ω; ring
    have hint2 : Integrable (fun ω => (X s ω - X t ω) ^ 2) P := by
      rw [heq]
      exact ((hint s s).sub ((hint s t).const_mul 2)).add (hint t t)
    have h1 : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = 0 := by
      have ha : ∫ ω, X s ω * X s ω - 2 * (X s ω * X t ω) + X t ω * X t ω ∂P =
          (∫ ω, X s ω * X s ω - 2 * (X s ω * X t ω) ∂P) + ∫ ω, X t ω * X t ω ∂P :=
        integral_add ((hint s s).sub ((hint s t).const_mul 2)) (hint t t)
      have hb : ∫ ω, X s ω * X s ω - 2 * (X s ω * X t ω) ∂P =
          (∫ ω, X s ω * X s ω ∂P) - ∫ ω, 2 * (X s ω * X t ω) ∂P :=
        integral_sub (hint s s) ((hint s t).const_mul 2)
      rw [heq, ha, hb, integral_const_mul,
        hKa s t hst, hKa s s (by simp [hε.le]), hKa t t (by simp [hε.le])]
      ring
    have hnn : 0 ≤ᵐ[P] fun ω => (X s ω - X t ω) ^ 2 :=
      Filter.Eventually.of_forall (fun ω => sq_nonneg _)
    have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn hint2).mp h1
    filter_upwards [h2] with ω hω
    have h3 : (X s ω - X t ω) ^ 2 = 0 := hω
    have h4 : X s ω - X t ω = 0 := by
      rcases pow_eq_zero_iff (two_ne_zero) |>.mp h3 with h
      exact h
    linarith
  -- (e) the chain of points k * ε
  have hpt : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) * ε := fun k => mul_nonneg (Nat.cast_nonneg k) hε.le
  have hind : ∀ k : ℕ,
      ∫ ω, X ⟨(0 : ℕ) * ε, hpt 0⟩ ω * X ⟨(k : ℝ) * ε, hpt k⟩ ω ∂P = Real.log (δ / ε) := by
    intro k
    induction k with
    | zero => exact hKa _ _ (by simp [hε.le])
    | succ k ih =>
      have h := hae ⟨(k : ℝ) * ε, hpt k⟩ ⟨((k + 1 : ℕ) : ℝ) * ε, hpt (k + 1)⟩ (by
        show |((k + 1 : ℕ) : ℝ) * ε - (k : ℝ) * ε| ≤ ε
        have h5 : ((k + 1 : ℕ) : ℝ) * ε - (k : ℝ) * ε = ε := by push_cast; ring
        rw [h5, abs_of_pos hε])
      rw [← ih]
      apply integral_congr_ae
      filter_upwards [h] with ω hω
      rw [hω]
  -- (f) contradiction far away
  obtain ⟨k, hk⟩ := exists_nat_ge (δ / ε)
  have hk' : δ ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk
  have h0 := hKb ⟨(0 : ℕ) * ε, hpt 0⟩ ⟨(k : ℝ) * ε, hpt k⟩ (by
    show δ ≤ |(k : ℝ) * ε - ((0 : ℕ) : ℝ) * ε|
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg (hpt k)]
    exact hk')
  rw [hind k] at h0
  linarith
