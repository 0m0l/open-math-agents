import OMAStatements.S_mo_111586

open MeasureTheory Filter Topology Real

namespace OMA.P_mo_111586

open OMA.S_mo_111586

noncomputable def expPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => expPoly n x + (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)

lemma expPoly_zero (n : ℕ) : expPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [expPoly, ih]

lemma hasDerivAt_expPoly (n : ℕ) (t : ℝ) :
    HasDerivAt (expPoly (n + 1)) (-expPoly n t) t := by
  induction n generalizing t with
  | zero =>
    have hfun : expPoly 1 = fun x : ℝ => 1 + (-1 : ℝ) ^ 1 * x ^ 1 / (Nat.factorial 1 : ℝ) := rfl
    rw [hfun]
    refine ((((hasDerivAt_pow 1 t).const_mul ((-1 : ℝ) ^ 1)).div_const
      (Nat.factorial 1 : ℝ)).const_add 1).congr_deriv ?_
    simp [expPoly]
  | succ n ih =>
    have hfun : expPoly (n + 2) = fun x : ℝ =>
        expPoly (n + 1) x + (-1 : ℝ) ^ (n + 2) * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := rfl
    rw [hfun]
    have hd1 : HasDerivAt (expPoly (n + 1)) (-expPoly n t) t := ih t
    have hd2 : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ (n + 2) * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
        ((-1 : ℝ) ^ (n + 2) * (↑(n + 2) * t ^ (n + 2 - 1)) / (Nat.factorial (n + 2) : ℝ)) t :=
      ((hasDerivAt_pow (n + 2) t).const_mul ((-1 : ℝ) ^ (n + 2))).div_const (Nat.factorial (n + 2) : ℝ)
    refine (hd1.fun_add hd2).congr_deriv ?_
    simp only [expPoly, Nat.factorial_succ]
    push_cast
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne]
    ring

lemma exp_neg_poly_bound_gen (n : ℕ) :
    ∀ x ≥ 0, 0 ≤ (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) - expPoly n x) := by
  induction n with
  | zero =>
    intro x hx
    simp only [zero_add, pow_one, expPoly]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  | succ n ih =>
    intro x hx
    let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (n + 2) * (Real.exp (-t) - expPoly (n + 1) t)
    have hcont : Continuous g := by
      have : Continuous (expPoly (n + 1)) := by
        clear ih
        induction n + 1 with
        | zero => exact continuous_const
        | succ m ihm =>
          simp only [expPoly]
          exact ihm.add (by fun_prop)
      exact continuous_const.mul ((Real.continuous_exp.comp continuous_neg).sub this)
    have hdiff : Differentiable ℝ g := by
      intro t
      have hd1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hd2 : HasDerivAt (expPoly (n + 1)) (-expPoly n t) t := hasDerivAt_expPoly n t
      exact ((hd1.fun_sub hd2).const_mul ((-1 : ℝ) ^ (n + 2))).differentiableAt
    have hg : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn
      intro t ht
      rw [interior_Ici] at ht
      have hd1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hd2 : HasDerivAt (expPoly (n + 1)) (-expPoly n t) t := hasDerivAt_expPoly n t
      have hd : HasDerivAt g ((-1 : ℝ) ^ (n + 1) * (Real.exp (-t) - expPoly n t)) t := by
        refine ((hd1.fun_sub hd2).const_mul ((-1 : ℝ) ^ (n + 2))).congr_deriv ?_
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ (-1 : ℝ) (n + 1)]
        ring
      rw [hd.deriv]
      exact ih t ht.le
    have h0 := hg (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
    have hg0 : g 0 = 0 := by simp [g, expPoly_zero]
    rw [hg0] at h0
    exact h0

lemma exp_neg_poly_bound (u : ℝ) (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) ∧
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h4 := exp_neg_poly_bound_gen 4 u hu
  have h5 := exp_neg_poly_bound_gen 5 u hu
  simp only [expPoly, Nat.factorial] at h4 h5
  norm_num at h4 h5
  exact ⟨by linarith, by linarith⟩

lemma sqrt_pi_bounds : (177 / 100 : ℝ) < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < (1775 / 1000 : ℝ) := by
  have h1 : (177 / 100 : ℝ) ^ 2 < Real.pi := by
    have := Real.pi_gt_d2
    linarith
  have h2 : Real.pi < (1775 / 1000 : ℝ) ^ 2 := by
    have := Real.pi_lt_d2
    linarith
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 177 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1775 / 1000)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le h2

lemma erf_one_bounds : (84 / 100 : ℝ) < erf 1 ∧ erf 1 < (85 / 100 : ℝ) := by
  have hint :
      (1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤ (1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 : ℝ) := by
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 ≤ Real.exp (-t ^ 2) := by
      intro t _
      have := (exp_neg_poly_bound (t ^ 2) (sq_nonneg t)).1
      linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring,
        show (t ^ 2) ^ 4 = t ^ 8 by ring, show (t ^ 2) ^ 5 = t ^ 10 by ring]
    have hhigh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-t ^ 2) ≤ 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 := by
      intro t _
      have := (exp_neg_poly_bound (t ^ 2) (sq_nonneg t)).2
      linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring,
        show (t ^ 2) ^ 4 = t ^ 8 by ring]
    have h_int_low :
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) =
          1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320 := by
      have hp : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
        intro k
        simp [integral_pow]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [intervalIntegral.integral_div, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hp]
      norm_num
    have h_int_high :
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24) =
          1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 := by
      have hp : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
        intro k
        simp [integral_pow]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [intervalIntegral.integral_div, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hp]
      norm_num
    constructor
    · rw [← h_int_low]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop) hlow
    · rw [← h_int_high]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop) hhigh
  obtain ⟨hs1, hs2⟩ := sqrt_pi_bounds
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold erf
  constructor
  · have hmul : (2 / (1775 / 1000 : ℝ)) * (1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216 - 1 / 1320) ≤
        2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by norm_num) hs0 hs2.le
      · exact hint.1
      · norm_num
      · positivity
    linarith
  · have hmul : 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) ≤
        (2 / (177 / 100 : ℝ)) * (1 - 1 / 3 + 1 / 10 - 1 / 42 + 1 / 216) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1.le
      · exact hint.2
      · exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => (Real.exp_pos _).le)
      · positivity
    linarith

lemma integrable_exp_neg_sq : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ecfe1ee4c7dd561a35471eab66a0107ac9b4051f/proofs/mo-162821.lean#L1906-L1965 (via LTS Wiki)
lemma gaussian_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
  have h : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hsplit : ∫ t : ℝ, Real.exp (-t ^ 2) =
      (∫ t in Set.Iic 0, Real.exp (-t ^ 2)) + ∫ t in Set.Ioi 0, Real.exp (-t ^ 2) := by
    rw [← MeasureTheory.setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
      (Set.disjoint_left.mpr fun x (hx1 : x ≤ 0) (hx2 : 0 < x) => not_lt_of_ge hx1 hx2)
      measurableSet_Ioi integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn]
    rw [Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  have hsym : ∫ t in Set.Iic (0 : ℝ), Real.exp (-t ^ 2) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    have hneg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ))
      measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ h => neg_inj.mp h) (fun x => Real.exp (-x ^ 2))
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; constructor
      · rintro ⟨y, (hy : 0 < y), rfl⟩; exact neg_lt_zero.mpr hy
      · intro (hx : x < 0); exact ⟨-x, neg_pos.mpr hx, neg_neg x⟩
    rw [himg] at hneg
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic, hneg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [neg_sq]
  linarith

lemma one_sub_erf_eq {x : ℝ} (hx : 0 ≤ x) :
    1 - erf x = 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) =
      (∫ t in Set.Ioc 0 x, Real.exp (-t ^ 2)) + ∫ t in Set.Ioi x, Real.exp (-t ^ 2) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioc 0 x) :=
      integrable_exp_neg_sq.integrableOn
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi x) :=
      integrable_exp_neg_sq.integrableOn
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi h1 h2,
      Set.Ioc_union_Ioi_eq_Ioi hx]
  have hint : ∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-t ^ 2) = ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) :=
    (intervalIntegral.integral_of_le hx).symm
  rw [gaussian_Ioi, hint] at hsplit
  have hs0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold erf
  field_simp [hs0]
  linarith

lemma erf_pos_lt_one {x : ℝ} (hx : 0 < x) : 0 < erf x ∧ erf x < 1 := by
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  constructor
  · unfold erf
    apply mul_pos (by positivity)
    exact intervalIntegral.intervalIntegral_pos_of_pos integrable_exp_neg_sq.intervalIntegrable
      (fun t => Real.exp_pos _) hx
  · rw [← sub_pos, one_sub_erf_eq hx.le]
    apply mul_pos (by positivity)
    have h1 : 0 < Real.exp (-(x + 1) ^ 2) := Real.exp_pos _
    have h2 : Real.exp (-(x + 1) ^ 2) = ∫ t in x..(x + 1), Real.exp (-(x + 1) ^ 2) := by
      simp
    have h3 : ∫ t in x..(x + 1), Real.exp (-(x + 1) ^ 2) ≤ ∫ t in x..(x + 1), Real.exp (-t ^ 2) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const integrable_exp_neg_sq.intervalIntegrable
      intro t ht
      apply Real.exp_le_exp.mpr
      have : t ^ 2 ≤ (x + 1) ^ 2 := by nlinarith [ht.1, ht.2]
      linarith
    have h4 : ∫ t in x..(x + 1), Real.exp (-t ^ 2) = ∫ t in Set.Ioc x (x + 1), Real.exp (-t ^ 2) :=
      intervalIntegral.integral_of_le (by linarith)
    have h5 : ∫ t in Set.Ioc x (x + 1), Real.exp (-t ^ 2) ≤ ∫ t in Set.Ioi x, Real.exp (-t ^ 2) :=
      MeasureTheory.setIntegral_mono_set integrable_exp_neg_sq.integrableOn
        (Eventually.of_forall (fun t => (Real.exp_pos _).le))
        (Eventually.of_forall (fun t ht => ht.1))
    linarith

lemma one_sub_erf_le {x : ℝ} (hx : 0 < x) :
    1 - erf x ≤ Real.exp (-x ^ 2) / (x * Real.sqrt Real.pi) := by
  rw [one_sub_erf_eq hx.le]
  have hle : ∀ t ∈ Set.Ioi x, Real.exp (-t ^ 2) ≤ Real.exp (x ^ 2) * Real.exp (-(2 * x) * t) := by
    intro t _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (t - x) ^ 2 := sq_nonneg _
    linarith
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi x) :=
    integrable_exp_neg_sq.integrableOn
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (x ^ 2) * Real.exp (-(2 * x) * t)) (Set.Ioi x) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * x) < 0) x).const_mul _
  have hint_le : ∫ t in Set.Ioi x, Real.exp (-t ^ 2) ≤
      ∫ t in Set.Ioi x, Real.exp (x ^ 2) * Real.exp (-(2 * x) * t) :=
    MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Ioi hle
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * x) < 0) x] at hint_le
  have hmul : 2 / Real.sqrt Real.pi * ∫ t in Set.Ioi x, Real.exp (-t ^ 2) ≤
      2 / Real.sqrt Real.pi * (Real.exp (x ^ 2) * (-Real.exp (-(2 * x) * x) / -(2 * x))) :=
    mul_le_mul_of_nonneg_left hint_le (by positivity)
  have heq : 2 / Real.sqrt Real.pi * (Real.exp (x ^ 2) * (-Real.exp (-(2 * x) * x) / -(2 * x))) =
      Real.exp (-x ^ 2) / (x * Real.sqrt Real.pi) := by
    have hs0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hx0 : x ≠ 0 := hx.ne'
    have hexp : Real.exp (x ^ 2) * Real.exp (-(2 * x) * x) = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      2 / Real.sqrt Real.pi * (Real.exp (x ^ 2) * (-Real.exp (-(2 * x) * x) / -(2 * x)))
        = 2 / Real.sqrt Real.pi * ((Real.exp (x ^ 2) * Real.exp (-(2 * x) * x)) / (2 * x)) := by ring
      _ = 2 / Real.sqrt Real.pi * (Real.exp (-x ^ 2) / (2 * x)) := by rw [hexp]
      _ = Real.exp (-x ^ 2) / (x * Real.sqrt Real.pi) := by field_simp [hs0, hx0]
  linarith

lemma one_sub_erf_two_le : 1 - erf 2 ≤ (6 / 1000 : ℝ) := by
  have hle := one_sub_erf_le (by norm_num : (0 : ℝ) < 2)
  have hexp1 : (271 / 100 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp4 : (271 / 100 : ℝ) ^ 4 < Real.exp 4 := by
    have : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [this]
    exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  have hexp_neg4 : Real.exp (-4) < (100 / 271 : ℝ) ^ 4 := by
    rw [Real.exp_neg, show (100 / 271 : ℝ) ^ 4 = ((271 / 100 : ℝ) ^ 4)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hexp4
  have hs1 : (177 / 100 : ℝ) < Real.sqrt Real.pi := sqrt_pi_bounds.1
  have hden : (2 : ℝ) * (177 / 100) < 2 * Real.sqrt Real.pi := by linarith
  have hdiv : Real.exp (-((2 : ℝ) ^ 2)) / (2 * Real.sqrt Real.pi) ≤
      (100 / 271 : ℝ) ^ 4 / (2 * (177 / 100)) := by
    rw [show -((2 : ℝ) ^ 2) = -4 by norm_num]
    exact div_le_div₀ (by norm_num) hexp_neg4.le (by norm_num) hden.le
  norm_num at hdiv
  linarith

lemma one_sub_erf_tail_le (n : ℕ) : 1 - erf ((n + 3 : ℕ) : ℝ) ≤ (1 / 19 : ℝ) ^ (n + 3) := by
  have hn : (3 : ℝ) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
  have hpos : (0 : ℝ) < (n + 3 : ℕ) := by linarith
  have hle := one_sub_erf_le hpos
  have hs1 : (177 / 100 : ℝ) < Real.sqrt Real.pi := sqrt_pi_bounds.1
  have hden : (1 : ℝ) ≤ (n + 3 : ℕ) * Real.sqrt Real.pi := by nlinarith
  have hdiv : Real.exp (-((n + 3 : ℕ) : ℝ) ^ 2) / ((n + 3 : ℕ) * Real.sqrt Real.pi) ≤
      Real.exp (-((n + 3 : ℕ) : ℝ) ^ 2) :=
    div_le_self (Real.exp_pos _).le hden
  have hsq : (3 : ℝ) * (n + 3 : ℕ) ≤ ((n + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hexp_le : Real.exp (-((n + 3 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-3 * (n + 3 : ℕ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_eq : Real.exp (-3 * (n + 3 : ℕ)) = (Real.exp (-3)) ^ (n + 3) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp3 : (19 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    linarith
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 19 := by
    rw [Real.exp_neg, one_div]
    exact (inv_strictAnti₀ (by norm_num) hexp3).le
  have hpow : (Real.exp (-3)) ^ (n + 3) ≤ (1 / 19 : ℝ) ^ (n + 3) :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg3 _
  linarith [hle, hdiv, hexp_le, hexp_eq, hpow]

lemma prod_one_sub_ge_one_sub_sum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (N : ℕ) :
    1 - ∑ k ∈ Finset.range N, a k ≤ ∏ k ∈ Finset.range N, (1 - a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - a N := by linarith [(ha N).2]
    have h2 : 0 ≤ a N := (ha N).1
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, a k := Finset.sum_nonneg (fun k _ => (ha k).1)
    nlinarith

lemma main_proof :
    Multipliable (fun n : ℕ => erf (n + 1)) ∧
      83 / 100 < ∏' n : ℕ, erf (n + 1) ∧ ∏' n : ℕ, erf (n + 1) < 85 / 100 := by
  have h_pos_lt : ∀ n : ℕ, 0 < erf (n + 1) ∧ erf (n + 1) < 1 :=
    fun n => erf_pos_lt_one (by positivity)
  have h_pos_lt3 : ∀ n : ℕ, 0 < erf ((n : ℝ) + 3) ∧ erf ((n : ℝ) + 3) < 1 := fun n => by
    have := h_pos_lt (n + 2)
    push_cast at this
    rwa [show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring] at this
  have h_tail_sum : Summable (fun n : ℕ => 1 - erf (n + 3)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 19 : ℝ) < 1)).comp_injective
        (fun (a b : ℕ) (h : a + 3 = b + 3) => by omega))
    · linarith [(h_pos_lt3 n).2]
    · simpa [show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; ring] using one_sub_erf_tail_le n
  have h_sum : Summable (fun n : ℕ => -(1 - erf (n + 1))) := by
    rw [← summable_nat_add_iff 2]
    refine h_tail_sum.neg.congr (fun n => ?_)
    push_cast
    ring_nf
  have h_mult : Multipliable (fun n : ℕ => erf (n + 1)) := by
    refine (Real.multipliable_one_add_of_summable h_sum).congr (fun n => by ring)
  have h_tendsto : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, erf (n + 1))
      Filter.atTop (nhds (∏' n : ℕ, erf (n + 1))) :=
    h_mult.hasProd.tendsto_prod_nat
  have h_tail_tsum : ∑' n : ℕ, (1 - erf (n + 3)) ≤ 1 / 1000 := by
    have h_geom : Summable (fun n : ℕ => (1 / 19 : ℝ) ^ 3 * (1 / 19 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 19 : ℝ) < 1)).mul_left _
    have h1 : ∑' n : ℕ, (1 - erf (n + 3)) ≤ ∑' n : ℕ, (1 / 19 : ℝ) ^ 3 * (1 / 19 : ℝ) ^ n := by
      refine h_tail_sum.tsum_le_tsum (fun n => ?_) h_geom
      have := one_sub_erf_tail_le n
      rw [pow_add, mul_comm ((1 / 19 : ℝ) ^ n)] at this
      simpa [show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; ring] using this
    have h2 : ∑' n : ℕ, (1 / 19 : ℝ) ^ 3 * (1 / 19 : ℝ) ^ n = (1 / 19 : ℝ) ^ 3 * (1 - 1 / 19)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    linarith
  have h_lower : 83 / 100 < ∏' n : ℕ, erf (n + 1) := by
    have h_part : ∀ N : ℕ, (84 / 100 : ℝ) * (994 / 1000) * (999 / 1000) ≤
        ∏ n ∈ Finset.range (N + 2), erf (n + 1) := by
      intro N
      have hsplit : ∏ n ∈ Finset.range (N + 2), erf (n + 1) =
          erf 1 * erf 2 * ∏ n ∈ Finset.range N, erf (n + 3) := by
        induction N with
        | zero => simp [Finset.prod_range_succ]; norm_num
        | succ N ih =>
          rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
          have heq : erf ((↑(N + 2) : ℝ) + 1) = erf ((N : ℝ) + 3) := by
            congr 1; push_cast; ring
          rw [heq]
          ring
      rw [hsplit]
      have hprod_tail : 999 / 1000 ≤ ∏ n ∈ Finset.range N, erf (n + 3) := by
        have h_ineq := prod_one_sub_ge_one_sub_sum (fun n => 1 - erf (n + 3))
          (fun n => ⟨by linarith [(h_pos_lt3 n).2], by linarith [(h_pos_lt3 n).1]⟩) N
        have h_sum_le : ∑ n ∈ Finset.range N, (1 - erf (n + 3)) ≤ ∑' n : ℕ, (1 - erf (n + 3)) :=
          h_tail_sum.sum_le_tsum (Finset.range N) (fun n _ => by linarith [(h_pos_lt3 n).2])
        have h_congr : ∏ n ∈ Finset.range N, (1 - (1 - erf (n + 3))) =
            ∏ n ∈ Finset.range N, erf (n + 3) := by
          refine Finset.prod_congr rfl (fun n _ => by ring)
        linarith
      have h_e1 : (84 / 100 : ℝ) ≤ erf 1 := erf_one_bounds.1.le
      have h_e2 : (994 / 1000 : ℝ) ≤ erf 2 := by linarith [one_sub_erf_two_le]
      have h_e12 : (84 / 100 : ℝ) * (994 / 1000) ≤ erf 1 * erf 2 :=
        mul_le_mul h_e1 h_e2 (by norm_num) (by linarith [(h_pos_lt 0).1])
      exact mul_le_mul h_e12 hprod_tail (by norm_num) (by positivity)
    have h_tendsto2 : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (N + 2), erf (n + 1))
        Filter.atTop (nhds (∏' n : ℕ, erf (n + 1))) :=
      h_tendsto.comp (Filter.tendsto_add_atTop_nat 2)
    have h_lim : (84 / 100 : ℝ) * (994 / 1000) * (999 / 1000) ≤ ∏' n : ℕ, erf (n + 1) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds h_tendsto2 h_part
    linarith
  have h_upper : ∏' n : ℕ, erf (n + 1) < 85 / 100 := by
    have h_part : ∀ N : ℕ, ∏ n ∈ Finset.range (N + 1), erf (n + 1) ≤ erf 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        have h_nonneg : 0 ≤ ∏ n ∈ Finset.range (N + 1), erf (n + 1) :=
          Finset.prod_nonneg (fun n _ => (h_pos_lt n).1.le)
        have hle1 : (∏ n ∈ Finset.range (N + 1), erf (n + 1)) * erf (↑(N + 1) + 1) ≤
            (∏ n ∈ Finset.range (N + 1), erf (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (h_pos_lt (N + 1)).2.le h_nonneg
        linarith
    have h_tendsto1 : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), erf (n + 1))
        Filter.atTop (nhds (∏' n : ℕ, erf (n + 1))) :=
      h_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    have h_lim : ∏' n : ℕ, erf (n + 1) ≤ erf 1 :=
      le_of_tendsto_of_tendsto' h_tendsto1 tendsto_const_nhds h_part
    linarith [erf_one_bounds.2]
  exact ⟨h_mult, h_lower, h_upper⟩

end OMA.P_mo_111586

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := OMA.P_mo_111586.main_proof
