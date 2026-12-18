import OMAReductions.R_mo_202008_R1

-- Step mo-202008.R1.H2
-- Credit: @shingokmg
-- Method: the iterates stay in the open positive quadrant; for positive parameters with
-- minimum c the integrand is at most t / (t^3 + c^3) ≤ (2 + 2 / c^3) / (1 + t^2).

namespace OMA.P_mo_202008_R1_H2

open MeasureTheory OMA.S_mo_202008

lemma step_pos (s : ℝ × ℝ) (h1 : 0 < s.1) (h2 : 0 < s.2) :
    0 < (cubicStep s).1 ∧ 0 < (cubicStep s).2 := by
  constructor
  · simp only [cubicStep]; positivity
  · simp only [cubicStep]
    apply Real.rpow_pos_of_pos
    positivity

lemma iter_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ n : ℕ, 0 < ((cubicStep^[n]) (a, b)).1 ∧ 0 < ((cubicStep^[n]) (a, b)).2 := by
  intro n
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos _ ih.1 ih.2

lemma cube_root_cube (x : ℝ) (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hx (by norm_num)

lemma integrable_of_pos (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (integrand (A, B)) (Set.Ioi 0) := by
  set c := min A B with hc
  have hc0 : 0 < c := lt_min hA hB
  have hcA : c ≤ A := min_le_left _ _
  have hcB : c ≤ B := min_le_right _ _
  set K : ℝ := 2 + 2 / c ^ 3 with hK
  have hK0 : 0 < K := by positivity
  have hg : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul K
  refine Integrable.mono' hg.integrableOn ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    apply ContinuousAt.continuousWithinAt
    unfold integrand
    apply ContinuousAt.div continuousAt_id
    · exact ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)).continuousAt
    · apply ne_of_gt
      apply Real.rpow_pos_of_pos
      positivity
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have hden_pos : 0 < ((t ^ 3 + A ^ 3) * (t ^ 3 + B ^ 3) ^ 2) ^ (1 / 3 : ℝ) := by
      apply Real.rpow_pos_of_pos; positivity
    have hlow : t ^ 3 + c ^ 3 ≤ ((t ^ 3 + A ^ 3) * (t ^ 3 + B ^ 3) ^ 2) ^ (1 / 3 : ℝ) := by
      have h3 : (t ^ 3 + c ^ 3) ^ 3 ≤ (t ^ 3 + A ^ 3) * (t ^ 3 + B ^ 3) ^ 2 := by
        have e1 : t ^ 3 + c ^ 3 ≤ t ^ 3 + A ^ 3 := by gcongr
        have e2 : t ^ 3 + c ^ 3 ≤ t ^ 3 + B ^ 3 := by gcongr
        have p0 : 0 ≤ t ^ 3 + c ^ 3 := by positivity
        calc (t ^ 3 + c ^ 3) ^ 3 = (t ^ 3 + c ^ 3) * (t ^ 3 + c ^ 3) ^ 2 := by ring
          _ ≤ (t ^ 3 + A ^ 3) * (t ^ 3 + B ^ 3) ^ 2 := by gcongr
      calc t ^ 3 + c ^ 3 = ((t ^ 3 + c ^ 3) ^ 3) ^ (1 / 3 : ℝ) :=
            (cube_root_cube _ (by positivity)).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hnn : 0 ≤ integrand (A, B) t := by
      unfold integrand; exact div_nonneg ht0.le hden_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold integrand
    simp only
    have hq : 0 < t ^ 3 + c ^ 3 := by positivity
    calc t / ((t ^ 3 + A ^ 3) * (t ^ 3 + B ^ 3) ^ 2) ^ (1 / 3 : ℝ)
        ≤ t / (t ^ 3 + c ^ 3) := div_le_div_of_nonneg_left ht0.le hq hlow
      _ ≤ K * (1 + t ^ 2)⁻¹ := by
        rw [div_le_iff₀ hq, mul_comm K, mul_assoc, ← div_eq_inv_mul,
          le_div_iff₀ (by positivity)]
        have hc3 : 0 < c ^ 3 := by positivity
        have e : K * (t ^ 3 + c ^ 3) = 2 * t ^ 3 + 2 * c ^ 3 + 2 * t ^ 3 / c ^ 3 + 2 := by
          rw [hK]; field_simp; ring
        rw [e]
        have : 0 ≤ 2 * t ^ 3 / c ^ 3 := by positivity
        nlinarith [sq_nonneg (t - 1), sq_nonneg t, mul_pos ht0 ht0]

end OMA.P_mo_202008_R1_H2

theorem OMA.solution : OMA.R_mo_202008_R1.H2 := by
  intro a b ha hb n
  have h := OMA.P_mo_202008_R1_H2.iter_pos a b ha hb (n + 1)
  exact OMA.P_mo_202008_R1_H2.integrable_of_pos _ _ h.1 h.2
