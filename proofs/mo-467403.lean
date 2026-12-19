import OMAStatements.S_mo_467403
import Mathlib

/-!
The list operations are evaluated by list induction: eval (mul L R) = eval L * eval R,
eval (scale c L) = c * eval L, eval (powers L k) = eval L ^ k, and summing integralTerm over
a list gives the integral of its evaluation. With M = max B^2 + 1 and r = 1 - B^2 / M, the k-th
term is the integral of M⁻¹ A B r^k, where 0 ≤ r ≤ q < 1 on [a, b]. The geometric series sums
pointwise to A / B, and dominated convergence (bound M⁻¹ max|A B| q^k) gives the result.
-/

open OMA.S_mo_467403 in
theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  have eval_nil : ∀ t, eval [] t = 0 := fun t => by simp [eval]
  have eval_cons : ∀ (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (t : ℝ),
      eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := fun p L t => by simp [eval]
  have eval_append : ∀ (L R : List (ℝ × ℝ)) (t : ℝ), eval (L ++ R) t = eval L t + eval R t :=
    fun L R t => by simp [eval]
  have eval_scale : ∀ (c : ℝ) (L : List (ℝ × ℝ)) (t : ℝ), eval (scale c L) t = c * eval L t := by
    intro c L t
    induction L with
    | nil => simp [scale, eval_nil]
    | cons p L ih =>
      rw [show scale c (p :: L) = (c * p.1, p.2) :: scale c L from rfl, eval_cons, eval_cons, ih]
      dsimp only
      ring
  have eval_mapf : ∀ (p : ℝ × ℝ) (R : List (ℝ × ℝ)) (t : ℝ),
      eval (R.map fun q => (p.1 * q.1, p.2 + q.2)) t = p.1 * Real.exp (p.2 * t) * eval R t := by
    intro p R t
    induction R with
    | nil => simp [eval_nil]
    | cons q R ih =>
      rw [List.map_cons, eval_cons, eval_cons, ih]
      dsimp only
      rw [show (p.2 + q.2) * t = p.2 * t + q.2 * t by ring, Real.exp_add]
      ring
  have eval_mul : ∀ (L R : List (ℝ × ℝ)) (t : ℝ), eval (mul L R) t = eval L t * eval R t := by
    intro L R t
    induction L with
    | nil => simp [mul, eval_nil]
    | cons p L ih =>
      rw [show mul (p :: L) R = (R.map fun q => (p.1 * q.1, p.2 + q.2)) ++ mul L R by
        simp only [mul, List.flatMap_cons], eval_append, eval_mapf, ih, eval_cons]
      ring
  have eval_powers : ∀ (L : List (ℝ × ℝ)) (k : ℕ) (t : ℝ), eval (powers L k) t = eval L t ^ k := by
    intro L k t
    induction k with
    | zero => simp [powers, eval]
    | succ k ih =>
      show eval (mul (powers L k) L) t = _
      rw [eval_mul, ih, pow_succ]
  have continuous_eval : ∀ L : List (ℝ × ℝ), Continuous (eval L) := by
    intro L
    induction L with
    | nil =>
      have h : eval [] = fun _ => 0 := funext eval_nil
      rw [h]
      exact continuous_const
    | cons p L ih =>
      have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t := funext (eval_cons p L)
      rw [h]
      exact (by fun_prop : Continuous fun t : ℝ => p.1 * Real.exp (p.2 * t)).add ih
  have integral_term : ∀ p : ℝ × ℝ,
      ∫ t in a..b, p.1 * Real.exp (p.2 * t) = integralTerm a b p := by
    rintro ⟨c, l⟩
    dsimp only
    rw [integralTerm]
    by_cases hl : l = 0
    · rw [if_pos hl, hl]
      simp only [zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul]
      ring
    · rw [if_neg hl, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.exp hl, integral_exp, smul_eq_mul]
      ring
  have hint : ∀ L : List (ℝ × ℝ), (L.map (integralTerm a b)).sum = ∫ t in a..b, eval L t := by
    intro L
    induction L with
    | nil => simp [eval_nil]
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, ih, ← integral_term p, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun t _ => (eval_cons p L t).symm
      · exact (by fun_prop : Continuous fun t : ℝ => p.1 * Real.exp (p.2 * t)).intervalIntegrable _ _
      · exact (continuous_eval L).intervalIntegrable _ _
  have hAc := continuous_eval A
  have hBc := continuous_eval B
  have hK : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 hab
  obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn hne (hBc.pow 2).continuousOn
  obtain ⟨t1, -, hmax⟩ := hK.exists_isMaxOn hne (hBc.pow 2).continuousOn
  obtain ⟨t2, -, hmaxAB⟩ := hK.exists_isMaxOn hne (hAc.mul hBc).abs.continuousOn
  have hlo : ∀ t ∈ Set.Icc a b, eval B t0 ^ 2 ≤ eval B t ^ 2 := fun t ht => isMinOn_iff.1 hmin t ht
  have hhi : ∀ t ∈ Set.Icc a b, eval B t ^ 2 ≤ eval B t1 ^ 2 := fun t ht => isMaxOn_iff.1 hmax t ht
  have hAB : ∀ t ∈ Set.Icc a b, |eval A t * eval B t| ≤ |eval A t2 * eval B t2| :=
    fun t ht => isMaxOn_iff.1 hmaxAB t ht
  have hm2 : 0 < eval B t0 ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hB t0 ht0)))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = eval B t1 ^ 2 + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    positivity
  have hMinv : 0 < M⁻¹ := inv_pos.2 hMpos
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, ∀ t, r t = 1 + -M⁻¹ * (eval B t * eval B t) := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - M⁻¹ * eval B t0 ^ 2 := ⟨_, rfl⟩
  have hr0 : ∀ t ∈ Set.Icc a b, 0 ≤ r t := by
    intro t ht
    have hBB : eval B t * eval B t ≤ M := by
      have := hhi t ht
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hBB hMinv.le
    rw [inv_mul_cancel₀ hMpos.ne'] at h1
    rw [hr t]
    linarith
  have hrq : ∀ t ∈ Set.Icc a b, r t ≤ q := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left (hlo t ht) hMinv.le
    rw [hr t, hq]
    nlinarith
  have hq1 : q < 1 := by
    have := mul_pos hMinv hm2
    rw [hq]
    linarith
  have hq0 : 0 ≤ q := le_trans (hr0 t0 ht0) (hrq t0 ht0)
  have hY : ∀ t, eval ((1, 0) :: scale (-M⁻¹) (mul B B)) t = r t := by
    intro t
    rw [eval_cons, eval_scale, eval_mul, hr t]
    dsimp only
    rw [zero_mul, Real.exp_zero, one_mul]
  have hterms : terms A B M a b = fun k => ∫ t in a..b, M⁻¹ * (eval A t * eval B t) * r t ^ k := by
    funext k
    have hpt : ∀ t, eval (mul (scale M⁻¹ (mul A B))
        (powers ((1, 0) :: scale (-M⁻¹) (mul B B)) k)) t = M⁻¹ * (eval A t * eval B t) * r t ^ k :=
      fun t => by rw [eval_mul, eval_scale, eval_mul, eval_powers, hY t]
    rw [terms, hint]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  have hrc : Continuous r := by
    have h : r = fun t => 1 + -M⁻¹ * (eval B t * eval B t) := funext hr
    rw [h]
    exact continuous_const.add (continuous_const.mul (hBc.mul hBc))
  have hsub : ∀ t ∈ Set.uIoc a b, t ∈ Set.Icc a b := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    exact Set.Ioc_subset_Icc_self ht
  refine ⟨M, hMpos, ?_⟩
  rw [hterms]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => M⁻¹ * |eval A t2 * eval B t2| * q ^ k)
  · intro n
    exact ((continuous_const.mul (hAc.mul hBc)).mul (hrc.pow n)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun t ht => ?_
    have htI := hsub t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hMinv,
      abs_of_nonneg (pow_nonneg (hr0 t htI) n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hAB t htI) hMinv.le)
      (pow_le_pow_left₀ (hr0 t htI) (hrq t htI) n) (pow_nonneg (hr0 t htI) n)
      (mul_nonneg hMinv.le (abs_nonneg _))
  · exact Filter.Eventually.of_forall fun _ _ =>
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
  · exact continuous_const.intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have htI := hsub t ht
    have hs := (hasSum_geometric_of_lt_one (hr0 t htI)
      (lt_of_le_of_lt (hrq t htI) hq1)).mul_left (M⁻¹ * (eval A t * eval B t))
    have hb : eval B t * (eval B t)⁻¹ = 1 := mul_inv_cancel₀ (hB t htI)
    have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hMpos.ne'
    have h1 : 1 - (1 + -M⁻¹ * (eval B t * eval B t)) = M⁻¹ * (eval B t * eval B t) := by ring
    have hv : eval A t / eval B t = M⁻¹ * (eval A t * eval B t) * (1 - r t)⁻¹ := by
      rw [hr t, h1, mul_inv, inv_inv, mul_inv, div_eq_mul_inv]
      linear_combination (-(eval A t * eval B t * (eval B t)⁻¹ * (eval B t)⁻¹)) * hMM +
        (-(eval A t * (eval B t)⁻¹)) * hb
    rw [hv]
    exact hs
