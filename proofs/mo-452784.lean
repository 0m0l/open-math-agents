import OMAStatements.S_mo_452784

open OMA.S_mo_452784 Set Filter Topology

namespace OMA.P_mo_452784

noncomputable def a : ℝ := 1023 / 65528
noncomputable def b : ℝ := -3584 / 73719
noncomputable def F (t : ℝ) := a * t ^ (4 : ℤ) + b * t ^ (-9 : ℤ)
noncomputable def G (t : ℝ) := 4 * a * t ^ (3 : ℤ) - 9 * b * t ^ (-10 : ℤ)
noncomputable def H (t : ℝ) := a / 5 * t ^ (5 : ℤ) - b / 8 * t ^ (-8 : ℤ)

lemma smooth (n : ℤ) : ContDiffOn ℝ ⊤ (fun t : ℝ => t ^ n) (Ioi 0) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow n).contDiffOn
  | negSucc n =>
    rw [show (fun t : ℝ => t ^ Int.negSucc n) = fun t => (t ^ (n+1))⁻¹ by
      funext t
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
    exact (contDiff_id.pow (n+1)).contDiffOn.inv (fun t ht => pow_ne_zero _ (ne_of_gt ht))

lemma dF {t : ℝ} (ht : 0 < t) : HasDerivAt F (G t) t := by
  have h := ((hasDerivAt_zpow 4 t (Or.inl (ne_of_gt ht))).const_mul a).add
    ((hasDerivAt_zpow (-9) t (Or.inl (ne_of_gt ht))).const_mul b)
  convert h using 1 <;> first | rfl | (norm_num [G]; ring) | (funext x; rfl)

lemma dG {t : ℝ} (ht : 0 < t) : HasDerivAt G
    (12 * a * t ^ (2 : ℤ) + 90 * b * t ^ (-11 : ℤ)) t := by
  have h := ((hasDerivAt_zpow 3 t (Or.inl (ne_of_gt ht))).const_mul (4*a)).sub
    ((hasDerivAt_zpow (-10) t (Or.inl (ne_of_gt ht))).const_mul (9*b))
  convert h using 1 <;> first | rfl | (norm_num [G]; ring) | (funext x; rfl)

lemma dH {t : ℝ} (ht : 0 < t) : HasDerivAt H (F t) t := by
  have h := ((hasDerivAt_zpow 5 t (Or.inl (ne_of_gt ht))).const_mul (a/5)).sub
    ((hasDerivAt_zpow (-8) t (Or.inl (ne_of_gt ht))).const_mul (b/8))
  convert h using 1 <;> first | rfl | (norm_num [F]; ring) | (funext x; rfl)

lemma ddF {t : ℝ} (ht : 0 < t) : deriv (deriv F) t =
    12 * a * t ^ (2 : ℤ) + 90 * b * t ^ (-11 : ℤ) := by
  have h : deriv F =ᶠ[nhds t] G := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (dF hx).deriv
  rw [h.deriv_eq]
  exact (dG ht).deriv

lemma lm00 (f : Coeff) : lieMetric f 0 0 = fun t => 2 * deriv f t := by
  funext t
  simp [lieMetric, field, coordDerivative, metric,
    show metric 0 0 = fun _ => 1 from rfl, show field f 0 = f from rfl]
  ring

lemma lm01 (f : Coeff) : lieMetric f 0 1 = fun _ => 0 := by
  funext t
  simp [lieMetric, field, coordDerivative, metric,
    show metric 0 1 = fun _ => 0 from rfl, show field f 1 = fun _ => 0 from rfl]

lemma lm10 (f : Coeff) : lieMetric f 1 0 = fun _ => 0 := by
  funext t
  simp [lieMetric, field, coordDerivative, metric,
    show metric 1 0 = fun _ => 0 from rfl, show field f 1 = fun _ => 0 from rfl]

lemma lm11 (f : Coeff) : lieMetric f 1 1 = fun t => 12 * f t * t^11 := by
  funext t
  simp [lieMetric, field, coordDerivative, metric, deriv_pow_field,
    show metric 1 1 = fun t => t^12 from rfl]
  ring

lemma curv : curvature 1 0 1 0 = fun t => -30 * (t ^ 2)⁻¹ := by
  funext t
  simp [curvature, Fin.sum_univ_two, christoffel, coordDerivative, div_eq_mul_inv,
    deriv_const_mul_field]
  rw [show christoffel 1 1 0 = fun t => 6 / t from rfl]
  simp [div_eq_mul_inv, deriv_const_mul_field, deriv_inv, ← inv_pow]
  ring

lemma dcurv {t : ℝ} (_ht : 0 < t) : deriv (curvature 1 0 1 0) t =
    60 * t ^ (-3 : ℤ) := by
  rw [curv]
  rw [show (fun t : ℝ => -30 * (t ^ 2)⁻¹) = fun t => -30 * t ^ (-2 : ℤ) by
    funext x; simp [zpow_neg]]
  rw [deriv_const_mul_field, deriv_zpow]
  norm_num; ring

end OMA.P_mo_452784

open OMA.P_mo_452784

theorem OMA.solution : type_of% @OMA.S_mo_452784.main := by
  refine ⟨inferInstance, ?_, F, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hp : 0 < t := by linarith [ht.1]
    have hn := ne_of_gt hp
    refine ⟨⟨by norm_num [metric], by simpa [metric] using pow_pos hp 12⟩, ?_, ?_⟩
    · intro k j
      fin_cases k <;> fin_cases j <;>
        simp [inverseMetric, metric, hn]
    · intro k i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [leviCivitaFormula, inverseMetric, christoffel, coordDerivative] <;> field_simp <;> ring_nf <;>
        simp [show metric 0 0 = fun _ => 1 from rfl,
          show metric 1 1 = fun t => t^12 from rfl,
          show metric 0 1 = fun _ => 0 from rfl,
          show metric 1 0 = fun _ => 0 from rfl, deriv_pow_field] <;> ring
  · exact (contDiffOn_const.mul (smooth 4)).add (contDiffOn_const.mul (smooth (-9)))
  · exact (contDiffOn_const.mul (smooth 5)).sub (contDiffOn_const.mul (smooth (-8)))
  · intro t ht i
    fin_cases i <;>
      simp [field, inverseMetric, coordDerivative, (dH ht).deriv]
  · intro t ht i
    have hp : 0 < t := by linarith [ht.1]
    have hn := ne_of_gt hp
    fin_cases i <;> simp [divergence, covariantTwo, Fin.sum_univ_two, inverseMetric,
      christoffel, coordDerivative, lm00, lm01, lm10, lm11, deriv_const_mul_field,
      (dF hp).deriv, ddF hp]
    simp [F, G, zpow_neg]; field_simp; ring
  · intro t ht j
    rcases ht with rfl | rfl <;> fin_cases j <;>
      norm_num [lm00, lm01, metric, (dF (by norm_num : (0:ℝ) < 1)).deriv,
        (dF (by norm_num : (0:ℝ) < 2)).deriv, G, a, b, zpow_neg]
  · refine ⟨3/2, by constructor <;> norm_num, ?_, ?_⟩
    · simp [lieConnection, field, christoffel, coordDerivative]
      rw [show christoffel 0 0 0 = fun _ => 0 from rfl,
        show coordDerivative 0 (field F 0) = deriv F from rfl]
      simp [ddF (by norm_num : (0 : ℝ) < 3/2)]
      norm_num [a, b, zpow_neg]
    · simp [lieCurvature, Fin.sum_univ_two, field, coordDerivative,
        curv]
      rw [show field F 1 = fun _ => 0 from rfl, show field F 0 = F from rfl]
      simp [(dF (by norm_num : (0 : ℝ) < 3/2)).deriv]
      norm_num [F, G, a, b, zpow_neg]
