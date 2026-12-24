import OMAStatements.S_mo_142323
import Mathlib

-- Problem: Ricci curvature of Markov chains (MathOverflow 142323)
-- With ε = (1 - κ) M / 2, the kernel m x = δ_ε if x = ε, δ_0 otherwise: W₁(δ_p, δ_q) = |p - q| ≤ ε,
-- so the curvature bound holds for dist ≥ M, while δ_0 and δ_ε are distinct invariant measures.

namespace OMA.P142323

open OMA.S_mo_142323 MeasureTheory

theorem W1_dirac (p q : ℝ) : W1 (Measure.dirac p) (Measure.dirac q) = |p - q| := by
  unfold W1
  have hset : ∀ r ∈ {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂(Measure.dirac p)) - (∫ z, g z ∂(Measure.dirac q))|}, r ≤ |p - q| := by
    rintro r ⟨g, hg, rfl⟩
    rw [integral_dirac, integral_dirac]
    have := hg.dist_le_mul p q
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact this
  have hmem : |p - q| ∈ {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ z, g z ∂(Measure.dirac p)) - (∫ z, g z ∂(Measure.dirac q))|} :=
    ⟨id, LipschitzWith.id, by rw [integral_dirac, integral_dirac]; rfl⟩
  apply le_antisymm
  · exact csSup_le ⟨_, hmem⟩ hset
  · exact le_csSup ⟨_, hset⟩ hmem

end OMA.P142323

open OMA.S_mo_142323 OMA.P142323 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_142323.main := by
  intro M κ hM hκ0 hκ1
  set ε : ℝ := (1 - κ) * M / 2 with hε
  have hεpos : 0 < ε := by
    have : 0 < 1 - κ := by linarith
    positivity
  classical
  let m : ℝ → Measure ℝ := fun x => if x = ε then Measure.dirac ε else Measure.dirac 0
  have hm : ∀ x, ∃ p, (p = 0 ∨ p = ε) ∧ m x = Measure.dirac p := by
    intro x
    by_cases hx : x = ε
    · exact ⟨ε, Or.inr rfl, by simp [m, hx]⟩
    · exact ⟨0, Or.inl rfl, by simp [m, hx]⟩
  refine ⟨m, fun x => ?_, fun x y hxy => ?_, Measure.dirac 0, Measure.dirac ε, inferInstance,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, -, hp⟩ := hm x
    rw [hp]
    infer_instance
  · obtain ⟨p, hp, hpx⟩ := hm x
    obtain ⟨q, hq, hqy⟩ := hm y
    rw [hpx, hqy, W1_dirac]
    have hW : |p - q| ≤ ε := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [abs_of_pos hεpos, hεpos.le]
    have hd : 0 < dist x y := lt_of_lt_of_le hM hxy
    have : |p - q| / dist x y ≤ 1 - κ := by
      rw [div_le_iff₀ hd]
      have : (1 - κ) * M ≤ (1 - κ) * dist x y :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      have : ε ≤ (1 - κ) * M := by rw [hε]; linarith [mul_pos (by linarith : (0:ℝ) < 1 - κ) hM]
      linarith
    linarith
  · intro A hA
    rw [lintegral_dirac]
    simp [m, hεpos.ne]
  · intro A hA
    rw [lintegral_dirac]
    simp [m]
  · intro h
    have := congrArg (fun μ : Measure ℝ => μ {0}) h
    simp [hεpos.ne] at this
  · rw [W1_dirac]
    simp [abs_of_pos hεpos, hεpos]
