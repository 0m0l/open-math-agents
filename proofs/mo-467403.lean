import OMAStatements.S_mo_467403
import Mathlib

open Set OMA.S_mo_467403

lemma son18_eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := by
  simp [eval]

lemma son18_eval_append (L R : ExpSum) (t : ℝ) : eval (L ++ R) t = eval L t + eval R t := by
  simp [eval]

lemma son18_eval_nil (t : ℝ) : eval [] t = 0 := by simp [eval]

lemma son18_eval_map (p : ℝ × ℝ) (R : ExpSum) (t : ℝ) :
    eval (R.map (fun q => (p.1 * q.1, p.2 + q.2))) t = p.1 * Real.exp (p.2 * t) * eval R t := by
  induction R with
  | nil => simp [eval]
  | cons q R ihR =>
    rw [List.map_cons, son18_eval_cons, ihR, son18_eval_cons]
    simp only [add_mul, Real.exp_add]
    ring

lemma son18_eval_mul (L R : ExpSum) (t : ℝ) : eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have h1 : mul (p :: L) R = R.map (fun q => (p.1 * q.1, p.2 + q.2)) ++ mul L R := by
      simp [mul, List.flatMap_cons]
    rw [h1, son18_eval_append, ih, son18_eval_cons, son18_eval_map]
    ring

lemma son18_eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) : eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    have : scale c (p :: L) = (c * p.1, p.2) :: scale c L := by simp [scale]
    rw [this, son18_eval_cons, ih, son18_eval_cons]; ring

lemma son18_eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) : eval (powers L k) t = (eval L t) ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih => rw [powers, son18_eval_mul, ih, pow_succ]

lemma son18_cont (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have : eval [] = fun _ => 0 := funext son18_eval_nil
    rw [this]; exact continuous_const
  | cons p L ih =>
    have : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t := by
      funext t; exact son18_eval_cons p L t
    rw [this]
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add ih

lemma son18_integral (a b : ℝ) (L : ExpSum) :
    ∫ t in a..b, eval L t = (L.map (integralTerm a b)).sum := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    simp_rw [son18_eval_cons]
    rw [intervalIntegral.integral_add]
    · rw [ih, List.map_cons, List.sum_cons]
      congr 1
      rw [intervalIntegral.integral_const_mul]
      unfold integralTerm
      by_cases h : p.2 = 0
      · simp [h]
      · simp only [h, if_false]
        rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) h, integral_exp]
        simp only [smul_eq_mul]
        field_simp
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact (son18_cont L).intervalIntegrable _ _

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  set fA := eval A with hfA
  set fB := eval B with hfB
  have cA : Continuous fA := son18_cont A
  have cB : Continuous fB := son18_cont B
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  -- bounds on B^2
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn hne (f := fun t => fB t ^ 2) (cB.pow 2).continuousOn
  obtain ⟨t1, ht1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (f := fun t => fB t ^ 2) (cB.pow 2).continuousOn
  have hm : 0 < fB t0 ^ 2 := by have := hB t0 ht0; positivity
  set m := fB t0 ^ 2 with hmdef
  set M := fB t1 ^ 2 + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hmM : m < M := by
    have : m ≤ fB t1 ^ 2 := hmin ht1
    linarith
  have hBlo : ∀ t ∈ Icc a b, m ≤ fB t ^ 2 := fun t ht => hmin ht
  have hBhi : ∀ t ∈ Icc a b, fB t ^ 2 ≤ M - 1 := fun t ht => by
    have := hmax ht; simp only [mem_setOf_eq] at this; linarith
  obtain ⟨K0, hK0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (cA.mul cB).continuousOn
  set ρ : ℝ := 1 - m / M with hρ
  have hρ1 : ρ < 1 := by
    have : 0 < m / M := by positivity
    linarith
  have hρ0 : 0 ≤ ρ := by
    have : m / M ≤ 1 := by rw [div_le_one hMpos]; exact hmM.le
    linarith
  set Kc : ℝ := |K0| / M with hKc
  refine ⟨M, hMpos, ?_⟩
  -- the term function
  set Fk : ℕ → ℝ → ℝ := fun k t => (fA t * fB t / M) * (1 - fB t ^ 2 / M) ^ k with hFk
  have hterm : ∀ k, terms A B M a b k = ∫ t in a..b, Fk k t := by
    intro k
    unfold terms
    rw [← son18_integral]
    congr 1
    funext t
    rw [son18_eval_mul, son18_eval_scale, son18_eval_mul, son18_eval_powers, son18_eval_cons,
      son18_eval_scale, son18_eval_mul]
    simp only [hFk]
    simp
    ring
  have hlim : ∀ t ∈ Icc a b, HasSum (fun k => Fk k t) (fA t / fB t) := by
    intro t ht
    have hr0 : 0 ≤ 1 - fB t ^ 2 / M := by
      have : fB t ^ 2 / M ≤ 1 := by rw [div_le_one hMpos]; linarith [hBhi t ht]
      linarith
    have hr1 : 1 - fB t ^ 2 / M < 1 := by
      have : 0 < fB t ^ 2 / M := by have := hB t ht; positivity
      linarith
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (fA t * fB t / M)
    have hBt := hB t ht
    have e : fA t * fB t / M * (1 - (1 - fB t ^ 2 / M))⁻¹ = fA t / fB t := by
      field_simp
      ring
    rw [e] at this
    exact this
  have hmain : HasSum (fun k => ∫ t in a..b, Fk k t) (∫ t in a..b, fA t / fB t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => Kc * ρ ^ k) ?_ ?_ ?_ ?_ ?_
    · intro k
      have : Continuous (Fk k) := by
        simp only [hFk]
        fun_prop
      exact this.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun t ht => ?_
      have htI : t ∈ Icc a b := by
        rw [uIoc_of_le hab] at ht; exact ⟨ht.1.le, ht.2⟩
      have hr0 : 0 ≤ 1 - fB t ^ 2 / M := by
        have : fB t ^ 2 / M ≤ 1 := by rw [div_le_one hMpos]; linarith [hBhi t htI]
        linarith
      have hrρ : 1 - fB t ^ 2 / M ≤ ρ := by
        have : m / M ≤ fB t ^ 2 / M := div_le_div_of_nonneg_right (hBlo t htI) hMpos.le
        simp only [hρ]; linarith
      simp only [hFk, Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 k), abs_div, abs_of_pos hMpos]
      have h1 : |fA t * fB t| / M ≤ Kc := by
        apply div_le_div_of_nonneg_right _ hMpos.le
        have := hK0 t htI
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      exact mul_le_mul h1 (pow_le_pow_left₀ hr0 hrρ k) (pow_nonneg hr0 k) (by positivity)
    · exact Filter.Eventually.of_forall fun t _ => (summable_geometric_of_lt_one hρ0 hρ1).mul_left Kc
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t ht => ?_
      have htI : t ∈ Icc a b := by
        rw [uIoc_of_le hab] at ht; exact ⟨ht.1.le, ht.2⟩
      exact hlim t htI
  have hfun : terms A B M a b = fun k => ∫ t in a..b, Fk k t := funext hterm
  rw [hfun]; exact hmain
