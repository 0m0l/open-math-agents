import OMAStatements.S_mse_3527765_conditional_correlation
import Mathlib

namespace OMA.MSE3527765CONDITIONALCORRELATION

open OMA.S_mse_3527765_conditional_correlation

open OMA.S_mse_3527765_conditional_correlation

open MeasureTheory ProbabilityTheory

theorem num0 (α β P Q c C : ℝ) (hα : 0 < α) (hβ : 0 < β) (hP : 0 < P) (hQ : 0 < Q)
    (h1 : c ^ 2 ≤ α ^ 2 * β ^ 2)
    (h2 : α ^ 2 + c ≤ α * P) (h3 : β ^ 2 + c ≤ β * Q)
    (hs : 0 < α ^ 2 + β ^ 2 + 2 * c)
    (h4 : ((α ^ 2 + β ^ 2 + 2 * c) * C - P ^ 2 * Q ^ 2) ^ 2 ≤
      P ^ 2 * Q ^ 2 * ((α ^ 2 + β ^ 2 + 2 * c) - P ^ 2) * ((α ^ 2 + β ^ 2 + 2 * c) - Q ^ 2)) :
    c / (α * β) ≤ C / (P * Q) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = α ^ 2 + β ^ 2 + 2 * c := ⟨_, rfl⟩
  rw [← hσ] at hs h4
  have hδ : 0 ≤ α * P - (α ^ 2 + c) := by linarith
  have hε : 0 ≤ β * Q - (β ^ 2 + c) := by linarith
  have hab : 0 ≤ α ^ 2 * β ^ 2 - c ^ 2 := by linarith
  have hb : 0 < β ^ 2 := by positivity
  have hpsd : 0 ≤ β ^ 2 * (α * P - (α ^ 2 + c)) ^ 2 + α ^ 2 * (β * Q - (β ^ 2 + c)) ^ 2
      - 2 * c * (α * P - (α ^ 2 + c)) * (β * Q - (β ^ 2 + c)) := by
    have e : β ^ 2 * (β ^ 2 * (α * P - (α ^ 2 + c)) ^ 2 + α ^ 2 * (β * Q - (β ^ 2 + c)) ^ 2
        - 2 * c * (α * P - (α ^ 2 + c)) * (β * Q - (β ^ 2 + c)))
        = (β ^ 2 * (α * P - (α ^ 2 + c)) - c * (β * Q - (β ^ 2 + c))) ^ 2
          + (α ^ 2 * β ^ 2 - c ^ 2) * (β * Q - (β ^ 2 + c)) ^ 2 := by ring
    have h5 : 0 ≤ β ^ 2 * (β ^ 2 * (α * P - (α ^ 2 + c)) ^ 2
        + α ^ 2 * (β * Q - (β ^ 2 + c)) ^ 2
        - 2 * c * (α * P - (α ^ 2 + c)) * (β * Q - (β ^ 2 + c))) := by
      rw [e]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hab (sq_nonneg _))
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h5) hb
  have hD : 0 ≤ α * β * (P * Q) - σ * c := by
    rcases le_or_gt c 0 with hc | hc
    · have h5 : 0 ≤ α * β * (P * Q) := by positivity
      have h6 : 0 ≤ σ * (-c) := mul_nonneg hs.le (by linarith)
      linarith
    · have h5 : (α ^ 2 + c) * (β ^ 2 + c) ≤ (α * P) * (β * Q) :=
        mul_le_mul h2 h3 (add_pos (by positivity) hc).le (by positivity)
      rw [hσ]
      linarith
  have hkey : α ^ 2 * β ^ 2 * ((σ - P ^ 2) * (σ - Q ^ 2)) ≤ (α * β * (P * Q) - σ * c) ^ 2 := by
    have e : (α * β * (P * Q) - σ * c) ^ 2 - α ^ 2 * β ^ 2 * ((σ - P ^ 2) * (σ - Q ^ 2))
        = σ * (2 * (α ^ 2 * β ^ 2 - c ^ 2) * ((α * P - (α ^ 2 + c)) + (β * Q - (β ^ 2 + c)))
          + (β ^ 2 * (α * P - (α ^ 2 + c)) ^ 2 + α ^ 2 * (β * Q - (β ^ 2 + c)) ^ 2
          - 2 * c * (α * P - (α ^ 2 + c)) * (β * Q - (β ^ 2 + c)))) := by
      rw [hσ]
      ring
    have h5 : 0 ≤ σ * (2 * (α ^ 2 * β ^ 2 - c ^ 2) * ((α * P - (α ^ 2 + c))
          + (β * Q - (β ^ 2 + c)))
          + (β ^ 2 * (α * P - (α ^ 2 + c)) ^ 2 + α ^ 2 * (β * Q - (β ^ 2 + c)) ^ 2
          - 2 * c * (α * P - (α ^ 2 + c)) * (β * Q - (β ^ 2 + c)))) :=
      mul_nonneg hs.le (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hab) (add_nonneg hδ hε)) hpsd)
    linarith
  have h6 : (α * β * (σ * C - P ^ 2 * Q ^ 2)) ^ 2 ≤ (P * Q * (α * β * (P * Q) - σ * c)) ^ 2 := by
    have h7 : α ^ 2 * β ^ 2 * (σ * C - P ^ 2 * Q ^ 2) ^ 2 ≤
        α ^ 2 * β ^ 2 * (P ^ 2 * Q ^ 2 * (σ - P ^ 2) * (σ - Q ^ 2)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : P ^ 2 * Q ^ 2 * (α ^ 2 * β ^ 2 * ((σ - P ^ 2) * (σ - Q ^ 2))) ≤
        P ^ 2 * Q ^ 2 * (α * β * (P * Q) - σ * c) ^ 2 :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    linarith
  have h9 : 0 ≤ P * Q * (α * β * (P * Q) - σ * c) := mul_nonneg (by positivity) hD
  have h10 := (abs_le_of_sq_le_sq' h6 h9).1
  rw [div_le_div_iff₀ (mul_pos hα hβ) (mul_pos hP hQ)]
  by_contra hn
  rw [not_le] at hn
  have h11 : 0 < σ * (c * (P * Q) - C * (α * β)) := mul_pos hs (by linarith)
  linarith

theorem num (a b A B c C : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (h1 : c ^ 2 ≤ a * b) (h2 : (a + c) ^ 2 ≤ a * A) (h3 : (b + c) ^ 2 ≤ b * B)
    (hs : 0 < a + b + 2 * c)
    (h4 : ((a + b + 2 * c) * C - A * B) ^ 2 ≤
      A * B * ((a + b + 2 * c) - A) * ((a + b + 2 * c) - B)) :
    c / (Real.sqrt a * Real.sqrt b) ≤ C / (Real.sqrt A * Real.sqrt B) := by
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  have eA := Real.sq_sqrt hA.le
  have eB := Real.sq_sqrt hB.le
  have h2' : a + c ≤ Real.sqrt a * Real.sqrt A := by
    rw [← Real.sqrt_mul ha.le]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
  have h3' : b + c ≤ Real.sqrt b * Real.sqrt B := by
    rw [← Real.sqrt_mul hb.le]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
  apply num0 (Real.sqrt a) (Real.sqrt b) (Real.sqrt A) (Real.sqrt B) c C
    (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
  · rw [ea, eb]
    exact h1
  · rw [ea]
    exact h2'
  · rw [eb]
    exact h3'
  · rw [ea, eb]
    exact hs
  · rw [ea, eb, eA, eB]
    exact h4

theorem cs {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z W : Ω → ℝ} (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) :
    covariance Z W μ ^ 2 ≤ variance Z μ * variance W μ := by
  have h : ∀ t : ℝ, 0 ≤ variance W μ * (t * t) + 2 * covariance Z W μ * t + variance Z μ := by
    intro t
    have h1 := variance_nonneg (Z + t • W) μ
    rw [variance_add hZ (hW.const_smul t), covariance_smul_right, variance_smul] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

theorem covlin {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z1 Z2 W1 W2 : Ω → ℝ} (h1 : MemLp Z1 2 μ) (h2 : MemLp Z2 2 μ) (h3 : MemLp W1 2 μ)
    (h4 : MemLp W2 2 μ) (p q r s : ℝ) :
    covariance (p • Z1 + q • Z2) (r • W1 + s • W2) μ =
      p * r * covariance Z1 W1 μ + p * s * covariance Z1 W2 μ + q * r * covariance Z2 W1 μ
        + q * s * covariance Z2 W2 μ := by
  rw [covariance_add_left (h1.const_smul p) (h2.const_smul q)
      ((h3.const_smul r).add (h4.const_smul s)),
    covariance_add_right (h1.const_smul p) (h3.const_smul r) (h4.const_smul s),
    covariance_add_right (h2.const_smul q) (h3.const_smul r) (h4.const_smul s)]
  simp only [covariance_smul_left, covariance_smul_right]
  ring

theorem gram {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V S : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hS : MemLp S 2 μ)
    (hUS : covariance U S μ = variance U μ) (hVS : covariance V S μ = variance V μ)
    (hσ : 0 < variance S μ) :
    (variance S μ * covariance U V μ - variance U μ * variance V μ) ^ 2 ≤
      variance U μ * variance V μ * (variance S μ - variance U μ)
        * (variance S μ - variance V μ) := by
  have hSU : covariance S U μ = variance U μ := by rw [covariance_comm, hUS]
  have hSV : covariance S V μ = variance V μ := by rw [covariance_comm, hVS]
  have hUU : covariance U U μ = variance U μ := covariance_self hU.aemeasurable
  have hVV : covariance V V μ = variance V μ := covariance_self hV.aemeasurable
  have hSS : covariance S S μ = variance S μ := covariance_self hS.aemeasurable
  have hZ : MemLp (variance S μ • U + (-variance U μ) • S) 2 μ :=
    (hU.const_smul _).add (hS.const_smul _)
  have hW : MemLp (variance S μ • V + (-variance V μ) • S) 2 μ :=
    (hV.const_smul _).add (hS.const_smul _)
  have h := cs μ hZ hW
  rw [← covariance_self hZ.aemeasurable, ← covariance_self hW.aemeasurable,
    covlin μ hU hS hV hS, covlin μ hU hS hU hS, covlin μ hV hS hV hS,
    hUS, hSV, hSU, hVS, hUU, hVV, hSS] at h
  have h' : variance S μ ^ 2
      * (variance S μ * covariance U V μ - variance U μ * variance V μ) ^ 2 ≤
      variance S μ ^ 2 * (variance U μ * variance V μ * (variance S μ - variance U μ)
        * (variance S μ - variance V μ)) := by
    linarith
  exact le_of_mul_le_mul_left h' (pow_pos hσ 2)

theorem orth {Ω : Type*} {m m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m0) {Z Y : Ω → ℝ} (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z 2 μ)
    (hY : MemLp Y 2 μ) :
    covariance Z (μ[Y | m]) μ = covariance Z Y μ := by
  have hE : MemLp (μ[Y | m]) 2 μ := hY.condExp (by norm_num)
  have e1 : ∫ x, (μ[Y | m]) x ∂μ = ∫ x, Y x ∂μ := integral_condExp hm
  have e2 : ∫ x, (Z * μ[Y | m]) x ∂μ = ∫ x, (Z * Y) x ∂μ := by
    have h1 : μ[Z * Y | m] =ᵐ[μ] Z * μ[Y | m] :=
      condExp_mul_of_stronglyMeasurable_left hZm (hZ.integrable_mul hY)
        (hY.integrable (by norm_num))
    exact (integral_congr_ae h1).symm.trans (integral_condExp hm)
  rw [covariance_eq_sub hZ hE, covariance_eq_sub hZ hY, e1, e2]

theorem core {Ω : Type*} {m1 m2 m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm1 : m1 ≤ m0) (hm2 : m2 ≤ m0) (X Y : Ω → ℝ)
    (hXs : StronglyMeasurable[m1] X) (hYs : StronglyMeasurable[m2] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (ha : 0 < variance X μ) (hb : 0 < variance Y μ)
    (hA : 0 < variance (X + μ[Y | m1]) μ) (hB : 0 < variance (Y + μ[X | m2]) μ) :
    covariance X Y μ / (Real.sqrt (variance X μ) * Real.sqrt (variance Y μ)) ≤
      covariance (X + μ[Y | m1]) (Y + μ[X | m2]) μ /
        (Real.sqrt (variance (X + μ[Y | m1]) μ) * Real.sqrt (variance (Y + μ[X | m2]) μ)) := by
  have hE1 : MemLp (μ[Y | m1]) 2 μ := hY.condExp (by norm_num)
  have hE2 : MemLp (μ[X | m2]) 2 μ := hX.condExp (by norm_num)
  obtain ⟨U, hUd⟩ : ∃ U : Ω → ℝ, U = X + μ[Y | m1] := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : Ω → ℝ, V = Y + μ[X | m2] := ⟨_, rfl⟩
  rw [← hUd] at hA
  rw [← hVd] at hB
  rw [← hUd, ← hVd]
  have hU : MemLp U 2 μ := by
    rw [hUd]
    exact hX.add hE1
  have hV : MemLp V 2 μ := by
    rw [hVd]
    exact hY.add hE2
  have hUs : StronglyMeasurable[m1] U := by
    rw [hUd]
    exact hXs.add stronglyMeasurable_condExp
  have hVs : StronglyMeasurable[m2] V := by
    rw [hVd]
    exact hYs.add stronglyMeasurable_condExp
  have hS : MemLp (X + Y) 2 μ := hX.add hY
  have c1 : covariance X U μ = variance X μ + covariance X Y μ := by
    rw [hUd, covariance_add_right hX hX hE1, covariance_self hX.aemeasurable,
      orth μ hm1 hXs hX hY]
  have c2 : covariance Y V μ = variance Y μ + covariance X Y μ := by
    rw [hVd, covariance_add_right hY hY hE2, covariance_self hY.aemeasurable,
      orth μ hm2 hYs hY hX, covariance_comm Y X]
  have c3 : covariance U (X + Y) μ = variance U μ := by
    have h : covariance U (X + μ[Y | m1]) μ = covariance U X μ + covariance U Y μ := by
      rw [covariance_add_right hU hX hE1, orth μ hm1 hUs hU hY]
    have h' : covariance U U μ = covariance U X μ + covariance U Y μ := by
      rw [← h, ← hUd]
    rw [covariance_add_right hU hX hY, ← covariance_self hU.aemeasurable, h']
  have c4 : covariance V (X + Y) μ = variance V μ := by
    have h : covariance V (Y + μ[X | m2]) μ = covariance V Y μ + covariance V X μ := by
      rw [covariance_add_right hV hY hE2, orth μ hm2 hVs hV hX]
    have h' : covariance V V μ = covariance V Y μ + covariance V X μ := by
      rw [← h, ← hVd]
    rw [covariance_add_right hV hX hY, ← covariance_self hV.aemeasurable, h']
    ring
  have c5 : variance (X + Y) μ = variance X μ + variance Y μ + 2 * covariance X Y μ := by
    rw [variance_add hX hY]
    ring
  have k1 := cs μ hX hY
  have k2 := cs μ hX hU
  have k3 := cs μ hY hV
  have k5 := cs μ hU hS
  rw [c1] at k2
  rw [c2] at k3
  rw [c3] at k5
  have hσ : 0 < variance (X + Y) μ := by
    by_contra hn
    rw [not_lt] at hn
    have h6 : 0 ≤ variance U μ * (-variance (X + Y) μ) := mul_nonneg hA.le (by linarith)
    have h7 : 0 < variance U μ ^ 2 := pow_pos hA 2
    linarith
  have k4 := gram μ hU hV hS c3 c4 hσ
  rw [c5] at k4 hσ
  exact num _ _ _ _ _ _ ha hb hA hB k1 k2 k3 hσ k4

theorem main' : 
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℝ), Measurable X → Measurable Y → MemLp X 2 μ → MemLp Y 2 μ →
      let U := X + μ[Y | MeasurableSpace.comap X Real.measurableSpace]
      let V := Y + μ[X | MeasurableSpace.comap Y Real.measurableSpace]
      0 < variance X μ → 0 < variance Y μ → 0 < variance U μ → 0 < variance V μ →
      pearsonCorr X Y μ ≤ pearsonCorr U V μ
    := by
  intro Ω _ μ _ X Y hXm hYm hX hY U V ha hb hA hB
  exact core μ hXm.comap_le hYm.comap_le X Y (comap_measurable X).stronglyMeasurable
    (comap_measurable Y).stronglyMeasurable hX hY ha hb hA hB

end OMA.MSE3527765CONDITIONALCORRELATION

theorem OMA.solution : type_of% @OMA.S_mse_3527765_conditional_correlation.main := by
  exact OMA.MSE3527765CONDITIONALCORRELATION.main'
