import OMAStatements.S_mo_436282
import Mathlib

namespace OMA_H_S

lemma holder2 (m : ℕ) (x y : Fin m → ℝ) (θ : ℝ) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h0 : 0 < θ) (h1 : θ < 1) :
    ∑ k, x k ^ (1 - θ) * y k ^ θ ≤ (∑ k, x k) ^ (1 - θ) * (∑ k, y k) ^ θ := by
  have hp : (1 - θ)⁻¹.HolderConjugate θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
    · field_simp; ring
  have := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin m))
    (f := fun k => x k ^ (1 - θ)) (g := fun k => y k ^ θ) hp
    (fun k _ => Real.rpow_nonneg (hx k) _) (fun k _ => Real.rpow_nonneg (hy k) _)
  have e1 : ∀ k, (x k ^ (1 - θ)) ^ (1 - θ)⁻¹ = x k := by
    intro k
    rw [← Real.rpow_mul (hx k)]
    have : (1 - θ) * (1 - θ)⁻¹ = 1 := by field_simp [show (1 - θ) ≠ 0 by linarith]
    rw [this, Real.rpow_one]
  have e2 : ∀ k, (y k ^ θ) ^ θ⁻¹ = y k := by
    intro k
    rw [← Real.rpow_mul (hy k)]
    have : θ * θ⁻¹ = 1 := by field_simp
    rw [this, Real.rpow_one]
  simp only [e1, e2, one_div, inv_inv] at this
  exact this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_436282.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n s₀ s₁ θ ξ
    unfold OMA.S_mo_436282.besselWt
    have hb : 0 < 1 + ∑ i : Fin n, (ξ i) ^ 2 := by positivity
    rw [← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    congr 1; ring
  · intro m w a s₀ s₁ θ hw h0 h1
    have key : ∀ k, w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2
        = (w k ^ s₀ * (a k) ^ 2) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2) ^ θ := by
      intro k
      have hwk := hw k
      have ha : 0 ≤ (a k) ^ 2 := sq_nonneg _
      rw [Real.mul_rpow (Real.rpow_nonneg hwk.le _) ha, Real.mul_rpow (Real.rpow_nonneg hwk.le _) ha,
        ← Real.rpow_mul hwk.le, ← Real.rpow_mul hwk.le, Real.rpow_add hwk]
      have : ((a k) ^ 2) ^ (1 - θ) * ((a k) ^ 2) ^ θ = (a k) ^ 2 := by
        rw [← Real.rpow_add' ha (by linarith)]; simp
      calc _ = (w k ^ (s₀ * (1 - θ)) * w k ^ (s₁ * θ)) * (a k) ^ 2 := by
            rw [mul_comm s₀, mul_comm s₁]
        _ = (w k ^ (s₀ * (1 - θ)) * w k ^ (s₁ * θ)) * (((a k) ^ 2) ^ (1 - θ) * ((a k) ^ 2) ^ θ) := by
            rw [this]
        _ = _ := by ring
    simp only [key]
    exact OMA_H_S.holder2 m _ _ θ (fun k => by have := hw k; positivity)
      (fun k => by have := hw k; positivity) h0 h1
  · intro m a M θ ha haM hM h0 h1
    have hθ : 0 < 1 / θ - 1 := by
      have : 1 < 1 / θ := by rw [lt_div_iff₀ h0]; linarith
      linarith
    have h1' : ∑ k : Fin m, (a k) ^ (1 / θ) ≤ M ^ (1 / θ - 1) * ∑ k : Fin m, a k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have : (a k) ^ (1 / θ) = (a k) ^ (1 / θ - 1) * a k := by
        rw [← Real.rpow_add_one' (ha k) (by linarith)]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha k) (haM k) hθ.le) (ha k)
    refine ⟨h1', ?_⟩
    have hs : 0 ≤ ∑ k : Fin m, a k := Finset.sum_nonneg (fun k _ => ha k)
    calc (∑ k : Fin m, (a k) ^ (1 / θ)) ^ θ ≤ (M ^ (1 / θ - 1) * ∑ k : Fin m, a k) ^ θ :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (ha k) _)) h1' h0.le
      _ = (∑ k : Fin m, a k) ^ θ * M ^ (1 - θ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM _) hs, ← Real.rpow_mul hM]
          have : (1 / θ - 1) * θ = 1 - θ := by field_simp
          rw [this, mul_comm]
  · intro n m s₀ s₁ ξ w a h hw
    constructor
    · unfold OMA.S_mo_436282.besselWt
      apply Real.rpow_le_rpow_of_exponent_le
      · have : 0 ≤ ∑ i : Fin n, (ξ i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        linarith
      · linarith
    · apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hw k) h) (sq_nonneg _)
