import OMAStatements.S_mo_381493
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_381493

theorem OMA.solution : type_of% @OMA.S_mo_381493.main := by
  intro Ω _ P _ Y V vy vv vx hvy hvv hvx hY hV hYV
  dsimp only
  have hv (X : Ω → ℝ) (v) (h : HasLaw X (gaussianReal 0 v) P) : Var[X; P] = v := by
    rw [h.variance_eq, variance_id_gaussianReal]
  have hy : (0 : ℝ) < vy := hvy
  have hs : (0 : ℝ) < vy + vv := by positivity
  have hY2 := hY.hasGaussianLaw.memLp_two
  have hV2 := hV.hasGaussianLaw.memLp_two
  have hZ2 := hY2.add hV2
  have hc0 := hYV.covariance_eq_zero hY2 hV2
  have hZ : HasLaw (Y + V) (gaussianReal 0 (vy + vv)) P :=
    ⟨hY.aemeasurable.add hV.aemeasurable, by
      simpa using gaussianReal_add_gaussianReal_of_indepFun hYV hY.map_eq hV.map_eq⟩
  have hX : HasLaw (fun ω => optimalDesign vx vy vv (Y ω + V ω)) (gaussianReal 0 vx) P := by
    refine ⟨hZ.aemeasurable.const_mul _, ?_⟩
    rw [show (fun ω => optimalDesign vx vy vv (Y ω + V ω)) = (fun z => optimalScale vx vy vv * z) ∘ (Y + V)
      from rfl, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [optimalScale]
      field_simp
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hcY : cov[Y, Y + V; P] = vy := by
    rw [covariance_add_right hY2 hY2 hV2, covariance_self hY.aemeasurable, hc0, add_zero, hv Y vy hY]
  have hXY : cov[fun ω => optimalDesign vx vy vv (Y ω + V ω), Y; P] = optimalScale vx vy vv * vy := by
    simp only [optimalDesign]; rw [covariance_const_mul_left, covariance_comm]; exact congrArg _ hcY
  have hcorr : corr (fun ω => optimalDesign vx vy vv (Y ω + V ω)) Y P = √(vy / (vy + vv)) := by
    rw [corr, hXY, hv _ _ hX, hv Y vy hY, optimalScale, Real.sqrt_div' _ hs.le, Real.sqrt_div' _ hs.le]
    field_simp
    rw [Real.sq_sqrt hy.le]
  refine ⟨hX, hXY, hcorr, fun g hg hgZ hgv => ?_⟩
  rw [hcorr]
  simp only [← Pi.add_apply Y V] at hgZ hgv ⊢
  set α : ℝ := vy / (vy + vv)
  have hW2 : MemLp (fun ω => Y ω - α * (Y + V) ω) 2 P := hY2.sub (hZ2.const_mul α)
  have hWZ : HasGaussianLaw (fun ω => (Y ω - α * (Y + V) ω, (Y + V) ω)) P := by
    rw [show (fun ω => (Y ω - α * (Y + V) ω, (Y + V) ω)) =
      (((1 - α) • ContinuousLinearMap.fst ℝ ℝ ℝ - α • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) ∘ fun ω => (Y ω, V ω) by
      ext <;> simp; ring]
    exact (hYV.hasGaussianLaw hY.hasGaussianLaw hV.hasGaussianLaw).map _
  have hgW : cov[fun ω => g ((Y + V) ω), fun ω => Y ω - α * (Y + V) ω; P] = 0 :=
    ((hWZ.indepFun_of_covariance_eq_zero (by
    show cov[fun ω => Y ω - α * (Y + V) ω, Y + V; P] = 0
    rw [covariance_fun_sub_left hY2 (hZ2.const_mul α) hZ2, covariance_const_mul_left,
      covariance_self hZ.aemeasurable, hv _ _ hZ, hcY]
    simp [α]; field_simp; ring)).symm.comp hg measurable_id).covariance_eq_zero hgZ hW2
  have e : Y = (fun ω => α * (Y + V) ω) + fun ω => Y ω - α * (Y + V) ω := by ext; simp
  rw [corr, hv Y vy hY, show cov[fun ω => g ((Y + V) ω), Y; P] = cov[fun ω => g ((Y + V) ω),
    (fun ω => α * (Y + V) ω) + fun ω => Y ω - α * (Y + V) ω; P] by rw [← e],
    covariance_add_right hgZ (hZ2.const_mul α) hW2, covariance_const_mul_right, hgW, add_zero]
  have hcs := variance_nonneg (fun ω => g ((Y + V) ω) - cov[fun ω => g ((Y + V) ω), Y + V; P] / (vy + vv) * (Y + V) ω) P
  rw [variance_fun_sub hgZ (hZ2.const_mul _), variance_const_mul, covariance_const_mul_right, hv _ _ hZ] at hcs
  have h2 : cov[fun ω => g ((Y + V) ω), Y + V; P] ^ 2 ≤ Var[fun ω => g ((Y + V) ω); P] * (vy + vv) := by
    push_cast at hcs; field_simp at hcs; nlinarith
  apply Real.abs_le_sqrt
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hgv.le, Real.sq_sqrt hy.le, div_le_iff₀ (by positivity)]
  have : α * (vy + vv) = vy := by simp [α]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg α), congrArg (α * Var[fun ω => g ((Y + V) ω); P] * ·) this]
