import OMAStatements.S_mo_124005

/-!
# Continuous choices in Malliavin's two-convolution factorization

We prove that for every `n : ℕ` there exist continuous maps `u₀, u₁, v₀, v₁ : Test n → Test n`
(with respect to the full LF-space topology on `𝓓(ℝⁿ, ℂ)`) such that every `f : Test n`
satisfies `f = u₀(f) * v₀(f) + u₁(f) * v₁(f)`, with `v₁ = id` for `n ≥ 1`.
-/

noncomputable section

namespace MO124005

open MeasureTheory Filter Topology Complex Finset
open scoped Distributions Real FourierTransform ContDiff

abbrev Euc (n : ℕ) := OMA.S_mo_124005.Euclidean n
abbrev Test (n : ℕ) := OMA.S_mo_124005.Test n

/-! ### Section 1: Elementary symmetric series and partial fractions -/

lemma curry_fderiv_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n r : ℕ} {g : α → Euc n → Euc n [×r + 1]→L[ℝ] ℂ}
    {g0 : α → Euc n → Euc n [×r]→L[ℝ] ℂ} {bound : α → ℝ}
    {D : Euc n →L[ℝ] Euc n [×r]→L[ℝ] ℂ} {x : Euc n} {δ : ℝ} (hδ : 0 < δ)
    (hstep0 : HasFDerivAt (fun y => ∫ t, g0 t y ∂μ) D x)
    (hint0 : ∀ y ∈ Metric.ball x δ, Integrable (fun t => g0 t y) μ)
    (hmeas1 : AEStronglyMeasurable (fun t => g t x) μ)
    (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x δ, ‖g t y‖ ≤ bound t)
    (hderiv : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x δ,
      HasFDerivAt (g0 t) (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Euc n) ℂ (g t y)) y) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Euc n) ℂ).symm D =
      ∫ t, g t x ∂μ := by
  have hint1 : Integrable (fun t => g t x) μ :=
    Integrable.mono' hbound_int hmeas1
      (hbound.mono fun t ht => ht x (Metric.mem_ball_self hδ))
  ext v
  rw [continuousMultilinearCurryLeftEquiv_symm_apply,
    ContinuousMultilinearMap.integral_apply hint1 v]
  let ev : (Euc n [×r]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Euc n) ℂ (Fin.tail v)
  let ev1 : (Euc n [×r + 1]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 1) => Euc n) ℂ v
  have hline : HasDerivAt (fun s : ℝ => x + s • v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x
  have h0x : x + (0 : ℝ) • v 0 = x := by simp
  have hlhs : HasDerivAt (fun s : ℝ => ev (∫ t, g0 t (x + s • v 0) ∂μ)) ((D (v 0)) (Fin.tail v)) 0 := by
    have hf0 : HasFDerivAt (ev ∘ fun y => ∫ t, g0 t y ∂μ) (ev.comp D) (x + (0 : ℝ) • v 0) := by
      rw [h0x]; exact ev.hasFDerivAt.comp x hstep0
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • v 0) 0 hf0 hline
  let η : ℝ := δ / (‖v 0‖ + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have hmem : ∀ s ∈ Metric.ball (0 : ℝ) η, x + s • v 0 ∈ Metric.ball x δ := fun s hs => by
    simp only [Metric.mem_ball, dist_self_add_left, norm_smul, Real.dist_eq, sub_zero,
      Real.norm_eq_abs] at hs ⊢
    calc |s| * ‖v 0‖ ≤ |s| * (‖v 0‖ + 1) := by nlinarith [abs_nonneg s]
      _ < η * (‖v 0‖ + 1) := mul_lt_mul_of_pos_right hs (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have hlhs' : HasDerivAt (fun s : ℝ => ∫ t, ev (g0 t (x + s • v 0)) ∂μ)
      ((D (v 0)) (Fin.tail v)) 0 :=
    hlhs.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun s hs =>
      (ev.integral_comp_comm (hint0 _ (hmem s hs))))
  let C : ℝ := ∏ i : Fin (r + 1), ‖v i‖
  have hrhs : HasDerivAt (fun s : ℝ => ∫ t, ev (g0 t (x + s • v 0)) ∂μ)
      (∫ t, g t x v ∂μ) 0 := by
    have hrhs0 : HasDerivAt (fun s : ℝ => ∫ t, ev (g0 t (x + s • v 0)) ∂μ)
        (∫ t, g t (x + (0 : ℝ) • v 0) v ∂μ) 0 :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => ev (g0 t (x + s • v 0)))
      (F' := fun s t => g t (x + s • v 0) v)
      (bound := fun t => bound t * C)
      (Metric.ball_mem_nhds 0 hη)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun s hs =>
        (ev.integrable_comp (hint0 _ (hmem s hs))).aestronglyMeasurable)
      (by simpa [h0x] using ev.integrable_comp (hint0 x (Metric.mem_ball_self hδ)))
      (by simpa [h0x, ev1] using ev1.continuous.comp_aestronglyMeasurable hmeas1)
      (by filter_upwards [hbound] with t ht s hs
          exact (ContinuousMultilinearMap.le_opNorm (g t (x + s • v 0)) v).trans
            (mul_le_mul_of_nonneg_right (ht _ (hmem s hs)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      (hbound_int.mul_const C)
      (by filter_upwards [hderiv] with t ht s hs
          have hls : HasDerivAt (fun u : ℝ => x + u • v 0) (v 0) s := by
            simpa using ((hasDerivAt_id s).smul_const (v 0)).const_add x
          have hd := (ev.hasFDerivAt.comp (x + s • v 0) (ht _ (hmem s hs))).comp_hasDerivAt s hls
          have hval : (ev.comp (continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (r + 1) => Euc n) ℂ (g t (x + s • v 0)))) (v 0) =
              g t (x + s • v 0) v := by
            simp only [ev, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
              continuousMultilinearCurryLeftEquiv_apply]
            congr 1; ext i; refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp [Fin.tail]
          rwa [hval] at hd)).2
    rwa [h0x] at hrhs0
  exact hlhs'.unique hrhs

lemma curry_iteratedFDeriv_succ {n k : ℕ} (f : Euc n → ℂ) (x : Euc n) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Euc n) ℂ
      (iteratedFDeriv ℝ (k + 1) f x) = fderiv ℝ (iteratedFDeriv ℝ k f) x := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

lemma curry_smul_iteratedFDeriv_succ {n k : ℕ} (c : ℝ) (f : Euc n → ℂ) (x : Euc n) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Euc n) ℂ
      (c • iteratedFDeriv ℝ (k + 1) f x) = c • fderiv ℝ (iteratedFDeriv ℝ k f) x := by
  rw [map_smul, curry_iteratedFDeriv_succ]

lemma norm_ofReal_mul_eq_smul_zero {n : ℕ} (c : ℝ) (g : Euc n → ℂ) (x : Euc n) :
    ‖(c : ℂ) * g x‖ = ‖c • iteratedFDeriv ℝ 0 g x‖ := by
  rw [norm_mul, Complex.norm_real, norm_smul, norm_iteratedFDeriv_zero]

structure GoodSeq (a : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < a j
  le0 : a 0 ≤ 1 / 4
  step : ∀ j, a (j + 1) ≤ a j / 4

lemma GoodSeq.le_div_pow {a : ℕ → ℝ} (ha : GoodSeq a) (j d : ℕ) :
    a (j + d) ≤ a j / 4 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc a (j + (d + 1)) = a ((j + d) + 1) := by rw [Nat.add_assoc]
      _ ≤ a (j + d) / 4 := ha.step (j + d)
      _ ≤ (a j / 4 ^ d) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = a j / 4 ^ (d + 1) := by rw [div_div, pow_succ]

lemma GoodSeq.le_pow {a : ℕ → ℝ} (ha : GoodSeq a) (j : ℕ) :
    a j ≤ (1 / 4 : ℝ) ^ (j + 1) := by
  calc a j = a (0 + j) := by simp
    _ ≤ a 0 / 4 ^ j := ha.le_div_pow 0 j
    _ ≤ (1 / 4) / 4 ^ j := div_le_div_of_nonneg_right ha.le0 (by positivity)
    _ = (1 / 4 : ℝ) ^ (j + 1) := by rw [one_div_pow]; ring

lemma GoodSeq.lt_of_lt {a : ℕ → ℝ} (ha : GoodSeq a) {j k : ℕ} (hjk : j < k) :
    a k < a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  calc a (j + d + 1) = a (j + (d + 1)) := by rw [Nat.add_assoc]
    _ ≤ a j / 4 ^ (d + 1) := ha.le_div_pow j (d + 1)
    _ < a j := div_lt_self (ha.pos j) (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d))

lemma GoodSeq.summable {a : ℕ → ℝ} (ha : GoodSeq a) : Summable a :=
  Summable.of_nonneg_of_le (fun j => (ha.pos j).le) ha.le_pow
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective)

def cFin (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | M + 1, m + 1 => cFin a M (m + 1) + a M * cFin a M m

lemma cFin_zero (a : ℕ → ℝ) (M : ℕ) : cFin a M 0 = 1 := by cases M <;> rfl

lemma cFin_eq_zero_of_gt (a : ℕ → ℝ) : ∀ M m, M < m → cFin a M m = 0
  | 0, _ + 1, _ => rfl
  | M + 1, m + 1, h => by
    simp [cFin, cFin_eq_zero_of_gt a M (m + 1) (by omega),
      cFin_eq_zero_of_gt a M m (by omega)]

lemma cFin_nonneg {a : ℕ → ℝ} (ha : GoodSeq a) : ∀ M m, 0 ≤ cFin a M m
  | 0, 0 => zero_le_one
  | 0, _ + 1 => le_rfl
  | _ + 1, 0 => zero_le_one
  | M + 1, m + 1 => add_nonneg (cFin_nonneg ha M (m + 1))
      (mul_nonneg (ha.pos M).le (cFin_nonneg ha M m))

lemma cFin_mono {a : ℕ → ℝ} (ha : GoodSeq a) (m : ℕ) : Monotone (fun M => cFin a M m) :=
  monotone_nat_of_le_succ fun M => by
    cases m with
    | zero => simp [cFin_zero]
    | succ m =>
      simp only [cFin, le_add_iff_nonneg_right]
      exact mul_nonneg (ha.pos M).le (cFin_nonneg ha M m)

lemma cFin_poly (a : ℕ → ℝ) (M : ℕ) (t : ℝ) :
    ∑ m ∈ range (M + 1), cFin a M m * t ^ m = ∏ j ∈ range M, (1 + a j * t) := by
  induction M with
  | zero => simp [cFin]
  | succ M ih =>
    rw [prod_range_succ, ← ih, Finset.sum_mul, sum_range_succ']
    simp only [cFin_zero, one_mul, pow_zero]
    have hsplit : ∑ k ∈ range (M + 1), cFin a (M + 1) (k + 1) * t ^ (k + 1) =
        ∑ k ∈ range (M + 1), cFin a M (k + 1) * t ^ (k + 1) +
        ∑ k ∈ range (M + 1), a M * cFin a M k * t ^ (k + 1) := by
      rw [← sum_add_distrib]; congr 1; ext k; simp [cFin]; ring
    rw [hsplit, sum_range_succ (fun k => cFin a M (k + 1) * t ^ (k + 1)),
      cFin_eq_zero_of_gt a M (M + 1) (by omega), zero_mul, add_zero]
    have h1 : (∑ k ∈ range M, cFin a M (k + 1) * t ^ (k + 1)) + 1 =
        ∑ m ∈ range (M + 1), cFin a M m * t ^ m := by
      rw [sum_range_succ']; simp [cFin_zero]
    calc (∑ x ∈ range M, cFin a M (x + 1) * t ^ (x + 1) +
          ∑ k ∈ range (M + 1), a M * cFin a M k * t ^ (k + 1)) + 1
        = ((∑ x ∈ range M, cFin a M (x + 1) * t ^ (x + 1)) + 1) +
          ∑ k ∈ range (M + 1), a M * cFin a M k * t ^ (k + 1) := by ring
      _ = ∑ m ∈ range (M + 1), cFin a M m * t ^ m +
          ∑ m ∈ range (M + 1), a M * cFin a M m * t ^ (m + 1) := by rw [h1]
      _ = ∑ m ∈ range (M + 1), cFin a M m * t ^ m * (1 + a M * t) := by
          rw [← sum_add_distrib]; congr 1; ext m; ring

lemma exp_two_thirds_le_two : Real.exp (2 / 3) ≤ 2 := by
  have h := Real.exp_bound (x := (2 / 3 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  rw [abs_le] at h; norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

def auxProd (K : ℕ) : ℝ := ∏ d ∈ range K, (1 + 2 / 4 ^ (d + 1))

lemma auxProd_le_two (K : ℕ) : auxProd K ≤ 2 := by
  have h1 : auxProd K ≤ Real.exp (∑ d ∈ range K, (2 / 4 ^ (d + 1) : ℝ)) := by
    calc ∏ d ∈ range K, (1 + 2 / 4 ^ (d + 1) : ℝ)
        ≤ ∏ d ∈ range K, Real.exp (2 / 4 ^ (d + 1)) :=
          prod_le_prod (fun _ _ => by positivity)
            (fun d _ => by linarith [Real.add_one_le_exp (2 / 4 ^ (d + 1) : ℝ)])
      _ = Real.exp (∑ d ∈ range K, (2 / 4 ^ (d + 1) : ℝ)) := (Real.exp_sum _ _).symm
  have hgeom : ∑ d ∈ range K, ((1 / 4 : ℝ) ^ d) ≤ (1 - 1 / 4)⁻¹ :=
    (Summable.sum_le_tsum (range K) (fun _ _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
      (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum : ∑ d ∈ range K, (2 / 4 ^ (d + 1) : ℝ) ≤ 2 / 3 := by
    have heq : ∑ d ∈ range K, (2 / 4 ^ (d + 1) : ℝ) =
        (1 / 2) * ∑ d ∈ range K, (1 / 4 : ℝ) ^ d := by
      rw [mul_sum]; congr 1; ext d; rw [one_div_pow]; ring
    rw [heq]; linarith
  exact h1.trans ((Real.exp_le_exp.mpr hsum).trans exp_two_thirds_le_two)

lemma cFin_le_auxProd {a : ℕ → ℝ} (ha : GoodSeq a) :
    ∀ M m, cFin a M m ≤ auxProd (M - m) * ∏ j ∈ range m, a j
  | 0, 0 => by simp [cFin, auxProd]
  | 0, m + 1 => by
    simp only [cFin]
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
      (prod_nonneg fun j _ => (ha.pos j).le)
  | M + 1, 0 => by
    simp only [cFin, Nat.sub_zero, prod_range_zero, mul_one]
    exact one_le_prod fun d _ => by
      have : (0 : ℝ) ≤ 2 / 4 ^ (d + 1) := by positivity
      linarith
  | M + 1, m + 1 => by
    by_cases hMm : M < m
    · rw [cFin_eq_zero_of_gt a (M + 1) (m + 1) (by omega)]
      exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun j _ => (ha.pos j).le)
    · rcases eq_or_lt_of_le (not_lt.mp hMm) with hEq | hlt
      · have hih := cFin_le_auxProd ha m m
        simp only [Nat.sub_self, auxProd, prod_range_zero, one_mul] at hih
        have hzero : cFin a m (m + 1) = 0 := cFin_eq_zero_of_gt a m (m + 1) (by omega)
        rw [← hEq, cFin, hzero, zero_add, Nat.sub_self, auxProd, prod_range_zero, one_mul,
          prod_range_succ]
        nlinarith [ha.pos m]
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        have hM : M = m + (d + 1) := by omega
        rw [hM]; simp only [cFin]
        have ih1 := cFin_le_auxProd ha (m + (d + 1)) (m + 1)
        have ih2 := cFin_le_auxProd ha (m + (d + 1)) m
        rw [show m + (d + 1) - (m + 1) = d from by omega] at ih1
        rw [show m + (d + 1) - m = d + 1 from by omega] at ih2
        rw [show m + (d + 1) + 1 - (m + 1) = d + 1 from by omega]
        have haM : a (m + (d + 1)) ≤ a m / 4 ^ (d + 1) := ha.le_div_pow m (d + 1)
        have hP : auxProd (d + 1) = auxProd d * (1 + 2 / 4 ^ (d + 1)) := by
          simp [auxProd, prod_range_succ]
        have hPd : 0 ≤ auxProd d := prod_nonneg fun _ _ => by positivity
        have h1 : a (m + (d + 1)) * cFin a (m + (d + 1)) m ≤
            (1 / 4 ^ (d + 1)) * auxProd (d + 1) * ∏ j ∈ range (m + 1), a j := by
          rw [prod_range_succ]
          calc a (m + (d + 1)) * cFin a (m + (d + 1)) m
              ≤ (a m / 4 ^ (d + 1)) * (auxProd (d + 1) * ∏ j ∈ range m, a j) :=
                mul_le_mul haM ih2 (cFin_nonneg ha _ _) (div_nonneg (ha.pos m).le (by positivity))
            _ = (1 / 4 ^ (d + 1)) * auxProd (d + 1) * ((∏ j ∈ range m, a j) * a m) := by ring
        have h2 : (1 / 4 ^ (d + 1) : ℝ) * auxProd (d + 1) ≤ (2 / 4 ^ (d + 1)) * auxProd d := by
          have h4 : (4 : ℝ) ≤ 4 ^ (d + 1) := by
            calc (4 : ℝ) = 4 ^ 1 := by ring
              _ ≤ 4 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hle : 1 + 2 / 4 ^ (d + 1) ≤ (2 : ℝ) := by
            have : (2 : ℝ) / 4 ^ (d + 1) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          rw [hP]
          calc (1 / 4 ^ (d + 1)) * (auxProd d * (1 + 2 / 4 ^ (d + 1)))
              ≤ (1 / 4 ^ (d + 1)) * (auxProd d * 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hPd) (by positivity)
            _ = (2 / 4 ^ (d + 1)) * auxProd d := by ring
        have hprod1 : 0 ≤ ∏ j ∈ range (m + 1), a j := prod_nonneg fun j _ => (ha.pos j).le
        rw [hP]
        calc cFin a (m + (d + 1)) (m + 1) + a (m + (d + 1)) * cFin a (m + (d + 1)) m
            ≤ auxProd d * (∏ j ∈ range (m + 1), a j) +
              (2 / 4 ^ (d + 1)) * auxProd d * (∏ j ∈ range (m + 1), a j) :=
              add_le_add ih1 (h1.trans (mul_le_mul_of_nonneg_right h2 hprod1))
          _ = auxProd d * (1 + 2 / 4 ^ (d + 1)) * ∏ j ∈ range (m + 1), a j := by ring

lemma cFin_le {a : ℕ → ℝ} (ha : GoodSeq a) (M m : ℕ) :
    cFin a M m ≤ 2 * ∏ j ∈ range m, a j :=
  (cFin_le_auxProd ha M m).trans
    (mul_le_mul_of_nonneg_right (auxProd_le_two _) (prod_nonneg fun j _ => (ha.pos j).le))

def cInf (a : ℕ → ℝ) (m : ℕ) : ℝ := ⨆ M, cFin a M m

lemma tendsto_cFin {a : ℕ → ℝ} (ha : GoodSeq a) (m : ℕ) :
    Tendsto (fun M => cFin a M m) atTop (nhds (cInf a m)) :=
  tendsto_atTop_ciSup (cFin_mono ha m) ⟨2 * ∏ j ∈ range m, a j, by
    rintro _ ⟨M, rfl⟩; exact cFin_le ha M m⟩

lemma cFin_le_cInf {a : ℕ → ℝ} (ha : GoodSeq a) (M m : ℕ) : cFin a M m ≤ cInf a m :=
  le_ciSup ⟨2 * ∏ j ∈ range m, a j, by rintro _ ⟨K, rfl⟩; exact cFin_le ha K m⟩ M

lemma cInf_nonneg {a : ℕ → ℝ} (ha : GoodSeq a) (m : ℕ) : 0 ≤ cInf a m :=
  (cFin_nonneg ha 0 m).trans (cFin_le_cInf ha 0 m)

lemma cInf_le {a : ℕ → ℝ} (ha : GoodSeq a) (m : ℕ) :
    cInf a m ≤ 2 * ∏ j ∈ range m, a j :=
  ciSup_le fun M => cFin_le ha M m

lemma cInf_sub_cFin_le {a : ℕ → ℝ} (ha : GoodSeq a) (M m : ℕ) :
    |cInf a m - cFin a M m| ≤ 2 * (1 / 4 : ℝ) ^ M := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cFin_le_cInf ha M m))]
  cases m with
  | zero =>
    have : cInf a 0 = 1 := by simp [cInf, cFin_zero]
    rw [this, cFin_zero, sub_self]; positivity
  | succ m =>
    have hstep : ∀ K, cFin a (K + 1) (m + 1) - cFin a K (m + 1) ≤ (1 / 2) * (1 / 4 : ℝ) ^ K := by
      intro K
      simp only [cFin, add_sub_cancel_left]
      have h2 : cFin a K m ≤ 2 := by
        calc cFin a K m ≤ 2 * ∏ j ∈ range m, a j := cFin_le ha K m
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
              (prod_le_one (fun j _ => (ha.pos j).le) fun j _ =>
                (ha.le_pow j).trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
          _ = 2 := mul_one 2
      calc a K * cFin a K m ≤ (1 / 4 : ℝ) ^ (K + 1) * 2 :=
            mul_le_mul (ha.le_pow K) h2 (cFin_nonneg ha K m) (by positivity)
        _ = (1 / 2) * (1 / 4 : ℝ) ^ K := by ring
    have hfin : ∀ N, cFin a (N + M) (m + 1) - cFin a M (m + 1) ≤ 2 * (1 / 4 : ℝ) ^ M := by
      intro N
      have htel : cFin a (N + M) (m + 1) - cFin a M (m + 1) =
          ∑ k ∈ range N, (cFin a (M + k + 1) (m + 1) - cFin a (M + k) (m + 1)) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [sum_range_succ, ← ih, show N + 1 + M = M + N + 1 from by omega,
            show N + M = M + N from by omega]; ring
      rw [htel]
      have hgeom : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k ≤ (1 - 1 / 4)⁻¹ :=
        (Summable.sum_le_tsum (range N) (fun _ _ => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
          (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
      calc ∑ k ∈ range N, (cFin a (M + k + 1) (m + 1) - cFin a (M + k) (m + 1))
          ≤ ∑ k ∈ range N, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (M + k) :=
            sum_le_sum fun k _ => hstep (M + k)
        _ = (1 / 2) * (1 / 4 : ℝ) ^ M * ∑ k ∈ range N, (1 / 4 : ℝ) ^ k := by
            rw [mul_sum]; congr 1; ext k; rw [pow_add]; ring
        _ ≤ (1 / 2) * (1 / 4 : ℝ) ^ M * (1 - 1 / 4)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ 2 * (1 / 4 : ℝ) ^ M := by
            have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
            nlinarith
    have hlim : Tendsto (fun N => cFin a (N + M) (m + 1) - cFin a M (m + 1))
        atTop (nhds (cInf a (m + 1) - cFin a M (m + 1))) :=
      ((tendsto_cFin ha (m + 1)).comp (tendsto_add_atTop_nat M)).sub tendsto_const_nhds
    exact le_of_tendsto' hlim hfin

lemma cInf_root_zero {a : ℕ → ℝ} (ha : GoodSeq a) (j : ℕ) :
    ∑' m, (-1 : ℝ) ^ m * cInf a m * (a j)⁻¹ ^ m = 0 := by
  let B : ℕ → ℝ := fun m => 2 * (∏ k ∈ range m, a k) * (a j)⁻¹ ^ m
  have hBpos : ∀ r, 0 < B r := fun r =>
    mul_pos (mul_pos two_pos (prod_pos fun k _ => ha.pos k))
      (pow_pos (inv_pos.mpr (ha.pos j)) r)
  have hB : Summable B := by
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) one_pos
    · filter_upwards with m using (hBpos m).ne'
    · have hrat : ∀ᶠ m in atTop, ‖B (m + 1)‖ / ‖B m‖ = a m * (a j)⁻¹ := by
        filter_upwards with m
        rw [Real.norm_of_nonneg (hBpos _).le, Real.norm_of_nonneg (hBpos _).le]
        have hBm : B (m + 1) = B m * (a m * (a j)⁻¹) := by
          simp only [B, prod_range_succ, pow_succ]; ring
        rw [hBm, mul_div_cancel_left₀ _ (hBpos m).ne']
      rw [tendsto_congr' hrat]
      simpa using ha.summable.tendsto_atTop_zero.mul_const (a j)⁻¹
  have hlim : Tendsto (fun M => ∑' m, (-1 : ℝ) ^ m * cFin a M m * (a j)⁻¹ ^ m)
      atTop (nhds (∑' m, (-1 : ℝ) ^ m * cInf a m * (a j)⁻¹ ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence hB
      (fun m => (tendsto_const_nhds.mul (tendsto_cFin ha m)).mul tendsto_const_nhds) ?_
    filter_upwards with M m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (cFin_nonneg ha M m),
      abs_of_nonneg (pow_nonneg (inv_pos.mpr (ha.pos j)).le m)]
    exact mul_le_mul_of_nonneg_right (cFin_le ha M m) (pow_nonneg (inv_nonneg.mpr (ha.pos j).le) m)
  have hev : ∀ᶠ M in atTop, ∑' m, (-1 : ℝ) ^ m * cFin a M m * (a j)⁻¹ ^ m = 0 := by
    filter_upwards [eventually_gt_atTop j] with M hMj
    rw [tsum_eq_sum (s := range (M + 1)) fun m hm => by
      have hgt : M < m := Nat.lt_of_succ_le (not_lt.mp fun h => hm (Finset.mem_range.mpr h))
      simp [cFin_eq_zero_of_gt a M m hgt]]
    have heq : ∑ m ∈ range (M + 1), (-1 : ℝ) ^ m * cFin a M m * (a j)⁻¹ ^ m =
        ∑ m ∈ range (M + 1), cFin a M m * (-(a j)⁻¹) ^ m := by
      congr 1; ext m; ring
    rw [heq, cFin_poly]
    exact prod_eq_zero (Finset.mem_range.mpr hMj) (by field_simp [(ha.pos j).ne']; ring)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

def Phi (a : ℕ → ℝ) (t : ℝ) : ℝ := ∏' j, (1 + a j * t)

lemma multipliable_Phi {a : ℕ → ℝ} (ha : GoodSeq a) (t : ℝ) :
    Multipliable (fun j => 1 + a j * t) :=
  Real.multipliable_one_add_of_summable (ha.summable.mul_right t)

lemma Phi_split {a : ℕ → ℝ} (ha : GoodSeq a) (t : ℝ) (M : ℕ) :
    (∏ j ∈ range M, (1 + a j * t)) * (∏' k, (1 + a (k + M) * t)) = Phi a t := by
  have h1 : Tendsto (fun N => ∏ j ∈ range (N + M), (1 + a j * t)) atTop (nhds (Phi a t)) :=
    (multipliable_Phi ha t).hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat M)
  have hmul2 : Multipliable (fun k => 1 + a (k + M) * t) :=
    Real.multipliable_one_add_of_summable
      ((ha.summable.comp_injective (add_left_injective M)).mul_right t)
  have h2 : Tendsto (fun N => (∏ j ∈ range M, (1 + a j * t)) *
      ∏ k ∈ range N, (1 + a (k + M) * t))
      atTop (nhds ((∏ j ∈ range M, (1 + a j * t)) * ∏' k, (1 + a (k + M) * t))) :=
    hmul2.hasProd.tendsto_prod_nat.const_mul _
  have heq : ∀ N, ∏ j ∈ range (N + M), (1 + a j * t) =
      (∏ j ∈ range M, (1 + a j * t)) * ∏ k ∈ range N, (1 + a (k + M) * t) := by
    intro N; rw [add_comm N M, prod_range_add]
    exact congrArg _ (prod_congr rfl fun k _ => by rw [add_comm M k])
  exact tendsto_nhds_unique (h2.congr fun N => (heq N).symm) h1

lemma tail_Phi_ge_one {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    1 ≤ ∏' k, (1 + a (k + N) * t) := by
  have hmul2 : Multipliable (fun k => 1 + a (k + N) * t) :=
    Real.multipliable_one_add_of_summable
      ((ha.summable.comp_injective (add_left_injective N)).mul_right t)
  refine ge_of_tendsto' hmul2.hasProd.tendsto_prod_nat fun K => one_le_prod fun k _ => ?_
  linarith [mul_nonneg (ha.pos (k + N)).le ht]

lemma prod_le_Phi {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∏ j ∈ range N, (1 + a j * t) ≤ Phi a t := by
  rw [← Phi_split ha t N]
  exact le_mul_of_one_le_right
    (prod_nonneg fun j _ => by linarith [mul_nonneg (ha.pos j).le ht]) (tail_Phi_ge_one ha ht N)

lemma Phi_pos {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) : 0 < Phi a t :=
  lt_of_lt_of_le (by simp) (prod_le_Phi ha ht 0)

lemma Phi_div_prod {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) (M : ℕ) :
    (∏ j ∈ range M, (1 + a j * t)) / Phi a t = (∏' k, (1 + a (k + M) * t))⁻¹ := by
  have hsplit := Phi_split ha t M
  have hp1 : 0 < ∏ j ∈ range M, (1 + a j * t) :=
    prod_pos fun j _ => by linarith [mul_nonneg (ha.pos j).le ht]
  rw [← hsplit, div_mul_eq_div_div, div_self hp1.ne', one_div]

lemma tail_Phi_le_exp {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) (M : ℕ) :
    ∏' k, (1 + a (k + M) * t) ≤ Real.exp (t * (1 / 4 : ℝ) ^ M) := by
  have hmul2 : Multipliable (fun k => 1 + a (k + M) * t) :=
    Real.multipliable_one_add_of_summable
      ((ha.summable.comp_injective (add_left_injective M)).mul_right t)
  refine le_of_tendsto' hmul2.hasProd.tendsto_prod_nat fun K => ?_
  calc ∏ k ∈ range K, (1 + a (k + M) * t)
      ≤ ∏ k ∈ range K, Real.exp (a (k + M) * t) :=
        prod_le_prod (fun k _ => by linarith [mul_nonneg (ha.pos (k + M)).le ht])
          (fun k _ => by linarith [Real.add_one_le_exp (a (k + M) * t)])
    _ = Real.exp (∑ k ∈ range K, a (k + M) * t) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (t * (1 / 4 : ℝ) ^ M) := by
        apply Real.exp_le_exp.mpr
        have hgeom : ∑ k ∈ range K, (1 / 4 : ℝ) ^ k ≤ (1 - 1 / 4)⁻¹ :=
          (Summable.sum_le_tsum (range K) (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))).trans_eq
            (tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
        calc ∑ k ∈ range K, a (k + M) * t
            ≤ ∑ k ∈ range K, (1 / 4 : ℝ) ^ (k + M + 1) * t :=
              sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ha.le_pow _) ht
          _ = t * (1 / 4 : ℝ) ^ M * (1 / 4) * ∑ k ∈ range K, (1 / 4 : ℝ) ^ k := by
              rw [mul_sum]; congr 1; ext k; rw [pow_add, pow_add]; ring
          _ ≤ t * (1 / 4 : ℝ) ^ M * (1 / 4) * (1 - 1 / 4)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ t * (1 / 4 : ℝ) ^ M := by
              have : 0 ≤ t * (1 / 4 : ℝ) ^ M := by positivity
              nlinarith

def bFin (a : ℕ → ℝ) (M j : ℕ) : ℝ :=
  if j < M then ∏ k ∈ (range M).erase j, (1 - a k / a j)⁻¹ else 0

lemma partial_fractions_fin {a : ℕ → ℝ} (ha : GoodSeq a) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    (∏ j ∈ range M, (1 + a j * t))⁻¹ = ∑ j ∈ range M, bFin a M j / (1 + a j * t) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hne_a : ∀ j k, j ≠ k → a j ≠ a k := fun j k h => by
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact (ha.lt_of_lt h1).ne'
    · exact (ha.lt_of_lt h1).ne
  have hpos_t : ∀ j, 0 < 1 + a j * t := fun j => by linarith [mul_nonneg (ha.pos j).le ht]
  suffices hpoly : ∀ x : ℝ, ∑ j ∈ range (M + 1),
      bFin a (M + 1) j * (∏ k ∈ (range (M + 1)).erase j, (1 + a k * x)) = 1 by
    have hmul : (∑ j ∈ range (M + 1), bFin a (M + 1) j / (1 + a j * t)) *
          ∏ k ∈ range (M + 1), (1 + a k * t) =
        ∑ j ∈ range (M + 1), bFin a (M + 1) j *
          ∏ k ∈ (range (M + 1)).erase j, (1 + a k * t) := by
      rw [sum_mul]; refine sum_congr rfl fun j hj => ?_
      rw [← mul_prod_erase (range (M + 1)) _ hj]
      field_simp [(hpos_t j).ne']
    exact (eq_inv_of_mul_eq_one_left (hmul.trans (hpoly t))).symm
  let P : Polynomial ℝ := (∑ j ∈ range (M + 1),
    Polynomial.C (bFin a (M + 1) j) *
      ∏ k ∈ (range (M + 1)).erase j, (1 + Polynomial.C (a k) * Polynomial.X)) - 1
  have hroots : ∀ j ∈ range (M + 1), Polynomial.eval (-(a j)⁻¹) P = 0 := by
    intro j hj
    simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X]
    rw [sum_eq_single j]
    · simp only [bFin, Finset.mem_range.mp hj, ↓reduceIte, ← prod_mul_distrib]
      have h1 : ∏ k ∈ (range (M + 1)).erase j,
          ((1 - a k / a j)⁻¹ * (1 + a k * -(a j)⁻¹)) = 1 := by
        apply prod_eq_one; intro k hk
        have hsub : 1 - a k / a j ≠ 0 := fun h0 =>
          hne_a k j (ne_of_mem_erase hk) ((div_eq_one_iff_eq (ha.pos j).ne').mp (sub_eq_zero.mp h0).symm)
        rw [show 1 + a k * -(a j)⁻¹ = 1 - a k / a j from by ring, inv_mul_cancel₀ hsub]
      linarith
    · intro l _ hlj
      rw [prod_eq_zero (mem_erase.mpr ⟨hlj.symm, hj⟩)
        (by field_simp [(ha.pos j).ne']; ring), mul_zero]
    · intro h; exact absurd hj h
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ M := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1deg : ∀ k ∈ (range (M + 1)).erase j,
          (1 + Polynomial.C (a k) * Polynomial.X).natDegree ≤ 1 := fun k _ => by compute_degree!
      calc ∑ k ∈ (range (M + 1)).erase j,
            (1 + Polynomial.C (a k) * Polynomial.X).natDegree
          ≤ ∑ _k ∈ (range (M + 1)).erase j, 1 := Finset.sum_le_sum (f := fun k => (1 + Polynomial.C (a k) * Polynomial.X).natDegree) (g := fun _ => 1) h1deg
        _ = M := by simp [card_erase_of_mem hj]
    let S : Finset ℝ := (range (M + 1)).image (fun j => -(a j)⁻¹)
    have hle_m : S.val ≤ P.roots := (Multiset.le_iff_subset S.nodup).mpr fun r hr => by
      rcases mem_image.mp (Finset.mem_def.mpr hr) with ⟨j, hj, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hroots j hj)
    have hcardS : S.card = M + 1 := by
      rw [card_image_of_injOn]
      · simp
      · intro j _ k _ hjk
        by_contra hne'; exact hne_a j k hne' (inv_injective (neg_injective hjk))
    have h1 : S.card ≤ P.roots.card := Multiset.card_le_card hle_m
    have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro x
  have : Polynomial.eval x P = 0 := by rw [hP0]; simp
  simp only [P, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X] at this
  linarith

lemma abs_bFin_le {a : ℕ → ℝ} (ha : GoodSeq a) (M j : ℕ) :
    |bFin a M j| ≤ 2 * (1 / 2 : ℝ) ^ j := by
  unfold bFin
  split_ifs with hj
  · rw [abs_prod, ← prod_filter_mul_prod_filter_not _ (· < j) _, mul_comm]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · let S := ((range M).erase j).filter (fun k => ¬ k < j)
      have hkgt : ∀ k ∈ S, j < k := fun k hk => by
        simp only [S, mem_filter, mem_erase, Finset.mem_range, not_lt] at hk
        exact lt_of_le_of_ne hk.2 hk.1.1.symm
      calc ∏ k ∈ S, |(1 - a k / a j)⁻¹|
          ≤ ∏ k ∈ S, Real.exp (2 * (1 / 4 : ℝ) ^ (k - j)) := by
            refine prod_le_prod (fun _ _ => abs_nonneg _) fun k hk => ?_
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hkgt k hk)
            have hk_eq : k = j + (d + 1) := by omega
            rw [hk_eq, show j + (d + 1) - j = d + 1 from by omega]
            have hrat : a (j + (d + 1)) / a j ≤ (1 / 4 : ℝ) ^ (d + 1) := by
              rw [div_le_iff₀ (ha.pos j), one_div_pow, one_div_mul_eq_div]
              exact ha.le_div_pow j (d + 1)
            set u := (1 / 4 : ℝ) ^ (d + 1)
            have hu0 : 0 ≤ u := by positivity
            have hu : u ≤ 1 / 4 := by
              calc (1 / 4 : ℝ) ^ (d + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                _ = 1 / 4 := pow_one _
            rw [abs_inv, abs_of_pos (by linarith)]
            calc (1 - a (j + (d + 1)) / a j)⁻¹ ≤ (1 - u)⁻¹ :=
                  inv_anti₀ (by linarith) (by linarith)
              _ ≤ 1 + 2 * u := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
              _ ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        _ = Real.exp (∑ k ∈ S, 2 * (1 / 4 : ℝ) ^ (k - j)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑ d ∈ range M, 2 * (1 / 4 : ℝ) ^ (d + 1)) := by
            apply Real.exp_le_exp.mpr
            have hsub : ∑ k ∈ S, 2 * (1 / 4 : ℝ) ^ (k - j) =
                ∑ d ∈ S.image (fun k => k - j - 1), 2 * (1 / 4 : ℝ) ^ (d + 1) := by
              rw [sum_image]
              · refine sum_congr rfl fun k hk => ?_
                have := hkgt k hk; congr 2; omega
              · intro k1 hk1 k2 hk2 (heq : k1 - j - 1 = k2 - j - 1)
                have := hkgt k1 hk1; have := hkgt k2 hk2; omega
            rw [hsub]
            refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
            rcases mem_image.mp hd with ⟨k, hk, rfl⟩
            have hlt : k < M := Finset.mem_range.mp (mem_of_mem_erase (mem_filter.mp hk).1)
            have := hkgt k hk
            exact Finset.mem_range.mpr (by omega)
        _ ≤ 2 := by
            have hgeom : ∑ d ∈ range M, (1 / 4 : ℝ) ^ d ≤ (1 - 1 / 4)⁻¹ :=
              (Summable.sum_le_tsum (range M) (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
                (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
            have hsum : ∑ d ∈ range M, 2 * (1 / 4 : ℝ) ^ (d + 1) ≤ 2 / 3 := by
              have heq : ∑ d ∈ range M, 2 * (1 / 4 : ℝ) ^ (d + 1) =
                  (1 / 2) * ∑ d ∈ range M, (1 / 4 : ℝ) ^ d := by
                rw [mul_sum]; congr 1; ext d; ring
              rw [heq]; linarith
            exact (Real.exp_le_exp.mpr hsum).trans exp_two_thirds_le_two
    · have hfilt : ((range M).erase j).filter (· < j) = range j := by
        ext k; simp only [mem_filter, mem_erase, Finset.mem_range]; omega
      rw [hfilt]
      calc ∏ k ∈ range j, |(1 - a k / a j)⁻¹|
          ≤ ∏ _k ∈ range j, (1 / 2 : ℝ) := by
            refine prod_le_prod (fun _ _ => abs_nonneg _) fun k hk => ?_
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
            rw [show j = k + (d + 1) from by omega]
            have hle := ha.le_div_pow k (d + 1)
            have h4 : (4 : ℝ) ≤ 4 ^ (d + 1) := by
              calc (4 : ℝ) = 4 ^ 1 := by ring
                _ ≤ 4 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hrat : 4 ≤ a k / a (k + (d + 1)) := by
              rw [le_div_iff₀ (ha.pos _)]
              have hmul : a (k + (d + 1)) * 4 ^ (d + 1) ≤ a k :=
                (le_div_iff₀ (by positivity)).mp hle
              nlinarith [ha.pos (k + (d + 1))]
            rw [abs_inv, abs_of_neg (by linarith), neg_sub, inv_le_iff_one_le_mul₀ (by linarith)]
            linarith
        _ = (1 / 2 : ℝ) ^ j := by simp
  · simp

def bInf (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ k ∈ range j, (1 - a k / a j)⁻¹) * (∏' d, (1 - a (j + 1 + d) / a j))⁻¹

lemma tendsto_bFin {a : ℕ → ℝ} (ha : GoodSeq a) (j : ℕ) :
    Tendsto (fun M => bFin a M j) atTop (nhds (bInf a j)) := by
  have hsum : Summable (fun d => -(a (j + 1 + d) / a j)) :=
    ((ha.summable.comp_injective (add_right_injective (j + 1))).div_const (a j)).neg
  have hmul : Multipliable (fun d => 1 - a (j + 1 + d) / a j) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum
  have hne : ∏' d, (1 - a (j + 1 + d) / a j) ≠ 0 := by
    have hge : ∀ N, Real.exp (-2 / 3) ≤ ∏ d ∈ range N, (1 - a (j + 1 + d) / a j) := by
      intro N
      have h1 : ∀ d, Real.exp (-2 * (1 / 4 : ℝ) ^ (d + 1)) ≤ 1 - a (j + 1 + d) / a j := by
        intro d
        have hrat : a (j + 1 + d) / a j ≤ (1 / 4 : ℝ) ^ (d + 1) := by
          rw [show j + 1 + d = j + (d + 1) from by omega, div_le_iff₀ (ha.pos j),
            one_div_pow, one_div_mul_eq_div]
          exact ha.le_div_pow j (d + 1)
        set u := (1 / 4 : ℝ) ^ (d + 1)
        have hu : u ≤ 1 / 4 := by
          calc (1 / 4 : ℝ) ^ (d + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 4 := pow_one _
        have hexp : (1 + 2 * u)⁻¹ ≤ 1 - u := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [show 0 ≤ u from by positivity]
        have hexp2 : Real.exp (-2 * u) ≤ (1 + 2 * u)⁻¹ := by
          rw [show -2 * u = -(2 * u) from by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * u)])
        linarith
      calc Real.exp (-2 / 3) ≤ Real.exp (∑ d ∈ range N, -2 * (1 / 4 : ℝ) ^ (d + 1)) := by
            apply Real.exp_le_exp.mpr
            have hgeom : ∑ d ∈ range N, (1 / 4 : ℝ) ^ d ≤ (1 - 1 / 4)⁻¹ :=
              (Summable.sum_le_tsum (range N) (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
                (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
            have heq : ∑ d ∈ range N, -2 * (1 / 4 : ℝ) ^ (d + 1) =
                -(1 / 2) * ∑ d ∈ range N, (1 / 4 : ℝ) ^ d := by
              rw [mul_sum]; congr 1; ext d; ring
            rw [heq]; linarith
        _ = ∏ d ∈ range N, Real.exp (-2 * (1 / 4 : ℝ) ^ (d + 1)) := Real.exp_sum _ _
        _ ≤ ∏ d ∈ range N, (1 - a (j + 1 + d) / a j) :=
            prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun d _ => h1 d
    exact (lt_of_lt_of_le (Real.exp_pos _)
      (ge_of_tendsto' hmul.hasProd.tendsto_prod_nat hge)).ne'
  have hcomp : Tendsto (fun N => bFin a (N + (j + 1)) j) atTop (nhds (bInf a j)) := by
    have heq : ∀ N, bFin a (N + (j + 1)) j =
        (∏ k ∈ range j, (1 - a k / a j)⁻¹) *
        (∏ d ∈ range N, (1 - a (j + 1 + d) / a j))⁻¹ := by
      intro N
      simp only [bFin, show j < N + (j + 1) from by omega, ↓reduceIte]
      have hdisj : Disjoint (range j) ((range N).image (fun d => j + 1 + d)) := by
        rw [disjoint_left]; intro k hk1 hk2
        have := Finset.mem_range.mp hk1
        rcases mem_image.mp hk2 with ⟨d, _, rfl⟩; omega
      have hunion : (range (N + (j + 1))).erase j =
          range j ∪ (range N).image (fun d => j + 1 + d) := by
        ext k; simp only [mem_erase, Finset.mem_range, mem_union, mem_image]
        constructor
        · intro ⟨hkj, hlt⟩
          exact if h : k < j then Or.inl h else Or.inr ⟨k - j - 1, by omega, by omega⟩
        · rintro (h | ⟨d, hd, rfl⟩) <;> omega
      rw [hunion, prod_union hdisj, prod_image (fun d1 _ d2 _ (h : j + 1 + d1 = j + 1 + d2) =>
        by omega), ← prod_inv_distrib]
    simp_rw [heq]
    exact (hmul.hasProd.tendsto_prod_nat.inv₀ hne).const_mul _
  exact (tendsto_add_atTop_iff_nat (j + 1)).mp hcomp

lemma abs_bInf_le {a : ℕ → ℝ} (ha : GoodSeq a) (j : ℕ) :
    |bInf a j| ≤ 2 * (1 / 2 : ℝ) ^ j :=
  le_of_tendsto' (tendsto_bFin ha j).abs fun M => abs_bFin_le ha M j

lemma summable_abs_bInf {a : ℕ → ℝ} (ha : GoodSeq a) : Summable (fun j => |bInf a j|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_bInf_le ha)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)

lemma tsum_abs_bInf_le {a : ℕ → ℝ} (ha : GoodSeq a) : ∑' j, |bInf a j| ≤ 4 := by
  calc ∑' j, |bInf a j| ≤ ∑' j, 2 * (1 / 2 : ℝ) ^ j :=
        (summable_abs_bInf ha).tsum_le_tsum (abs_bInf_le ha)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    _ = 2 * (1 - 1 / 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 4 := by norm_num

lemma inv_Phi_eq_tsum {a : ℕ → ℝ} (ha : GoodSeq a) {t : ℝ} (ht : 0 ≤ t) :
    (Phi a t)⁻¹ = ∑' j, bInf a j / (1 + a j * t) := by
  have hpos : ∀ j, 1 ≤ 1 + a j * t := fun j => by linarith [mul_nonneg (ha.pos j).le ht]
  have hlim1 : Tendsto (fun M => (∏ j ∈ range (M + 1), (1 + a j * t))⁻¹)
      atTop (nhds (Phi a t)⁻¹) :=
    ((multipliable_Phi ha t).hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).inv₀
      (Phi_pos ha ht).ne'
  have hlim2 : Tendsto (fun M => ∑' j, bFin a (M + 1) j / (1 + a j * t))
      atTop (nhds (∑' j, bInf a j / (1 + a j * t))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
      (fun j => ((tendsto_bFin ha j).comp (tendsto_add_atTop_nat 1)).div_const _) ?_
    filter_upwards with M j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + a j * t by linarith [hpos j])]
    exact (div_le_self (abs_nonneg (bFin a (M + 1) j)) (hpos j)).trans (abs_bFin_le ha (M + 1) j)
  have heq : ∀ M, (∏ j ∈ range (M + 1), (1 + a j * t))⁻¹ =
      ∑' j, bFin a (M + 1) j / (1 + a j * t) := fun M => by
    rw [partial_fractions_fin ha (Nat.succ_pos M) ht,
      tsum_eq_sum (s := range (M + 1)) fun j hj => by
        have hge : M + 1 ≤ j := not_lt.mp fun h => hj (Finset.mem_range.mpr h)
        simp [bFin, not_lt.mpr hge]]
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun M => (heq M).symm)

/-! ### Section 2: Analytic and Gevrey-2 algebra + cutoff function -/

lemma gevrey2_binom (a b : ℕ) :
    ((a + b).choose a : ℝ) * (a.factorial : ℝ) ^ 2 * (b.factorial : ℝ) ^ 2 ≤
      ((a + b).factorial : ℝ) ^ 2 := by
  have h1 : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have h2 : a.factorial * b.factorial ≤ (a + b).factorial := by
    rw [← h1]
    calc a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
      _ ≤ (a + b).choose a * (a.factorial * b.factorial) :=
          Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_right a b))
      _ = (a + b).choose a * a.factorial * b.factorial := by ring
  have hnat : (a + b).choose a * a.factorial ^ 2 * b.factorial ^ 2 ≤ (a + b).factorial ^ 2 := by
    calc (a + b).choose a * a.factorial ^ 2 * b.factorial ^ 2
        = ((a + b).choose a * a.factorial * b.factorial) * (a.factorial * b.factorial) := by ring
      _ = (a + b).factorial * (a.factorial * b.factorial) := by rw [h1]
      _ ≤ (a + b).factorial * (a + b).factorial := Nat.mul_le_mul_left _ h2
      _ = (a + b).factorial ^ 2 := by ring
  exact_mod_cast hnat

lemma analytic_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} {Cf Bf Cg Bg : ℝ}
    (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf) (hCg : 0 ≤ Cg) (hBg : 0 ≤ Bg)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ r, ‖iteratedFDeriv ℝ r f x‖ ≤ Cf * Bf ^ r * r.factorial)
    (hgb : ∀ r, ‖iteratedFDeriv ℝ r g x‖ ≤ Cg * Bg ^ r * r.factorial) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖ ≤
      (Cf * Cg) * (Bf + Bg) ^ r * r.factorial := by
  calc ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖
      ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (r - i) g x‖ :=
        norm_iteratedFDeriv_mul_le (N := ((r : ℕ∞) : WithTop ℕ∞))
          (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top)) x
          (by exact_mod_cast le_rfl)
    _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
          (Cf * Bf ^ i * i.factorial) * (Cg * Bg ^ (r - i) * (r - i).factorial) :=
        sum_le_sum fun i _ => mul_le_mul
          (mul_le_mul_of_nonneg_left (hfb i) (Nat.cast_nonneg _)) (hgb (r - i))
          (norm_nonneg _) (by positivity)
    _ ≤ ∑ i ∈ range (r + 1),
          (Cf * Cg) * (r.factorial : ℝ) * (Bf ^ i * Bg ^ (r - i) * r.choose i) := by
        refine sum_le_sum fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : (r.choose i : ℝ) * i.factorial * (r - i).factorial = r.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
        have hc1 : (1 : ℝ) ≤ r.choose i := by exact_mod_cast Nat.choose_pos hir
        calc (r.choose i : ℝ) * (Cf * Bf ^ i * i.factorial) *
              (Cg * Bg ^ (r - i) * (r - i).factorial)
            = (Cf * Cg) * ((r.choose i : ℝ) * i.factorial * (r - i).factorial) *
              (Bf ^ i * Bg ^ (r - i) * 1) := by ring
          _ = (Cf * Cg) * r.factorial * (Bf ^ i * Bg ^ (r - i) * 1) := by rw [hch]
          _ ≤ (Cf * Cg) * r.factorial * (Bf ^ i * Bg ^ (r - i) * r.choose i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 (by positivity))
                (by positivity)
    _ = (Cf * Cg) * (Bf + Bg) ^ r * r.factorial := by rw [← mul_sum, ← add_pow]; ring

lemma gevrey2_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} {Cf Bf Cg Bg : ℝ}
    (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf) (hCg : 0 ≤ Cg) (hBg : 0 ≤ Bg)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ r, ‖iteratedFDeriv ℝ r f x‖ ≤ Cf * Bf ^ r * (r.factorial : ℝ) ^ 2)
    (hgb : ∀ r, ‖iteratedFDeriv ℝ r g x‖ ≤ Cg * Bg ^ r * (r.factorial : ℝ) ^ 2) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖ ≤
      (Cf * Cg) * (Bf + Bg) ^ r * (r.factorial : ℝ) ^ 2 := by
  calc ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖
      ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (r - i) g x‖ :=
        norm_iteratedFDeriv_mul_le (N := ((r : ℕ∞) : WithTop ℕ∞))
          (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top)) x
          (by exact_mod_cast le_rfl)
    _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
          (Cf * Bf ^ i * (i.factorial : ℝ) ^ 2) *
          (Cg * Bg ^ (r - i) * ((r - i).factorial : ℝ) ^ 2) :=
        sum_le_sum fun i _ => mul_le_mul
          (mul_le_mul_of_nonneg_left (hfb i) (Nat.cast_nonneg _)) (hgb (r - i))
          (norm_nonneg _) (by positivity)
    _ ≤ ∑ i ∈ range (r + 1),
          (Cf * Cg) * ((r.factorial : ℝ) ^ 2) * (Bf ^ i * Bg ^ (r - i) * (r.choose i : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hb := gevrey2_binom i (r - i)
        rw [Nat.add_sub_of_le hir] at hb
        have hc : (1 : ℝ) ≤ r.choose i := by exact_mod_cast Nat.choose_pos hir
        calc (r.choose i : ℝ) * (Cf * Bf ^ i * (i.factorial : ℝ) ^ 2) *
              (Cg * Bg ^ (r - i) * ((r - i).factorial : ℝ) ^ 2)
            = (Cf * Cg) * (Bf ^ i * Bg ^ (r - i)) *
              ((r.choose i : ℝ) * (i.factorial : ℝ) ^ 2 * ((r - i).factorial : ℝ) ^ 2) := by ring
          _ ≤ (Cf * Cg) * (Bf ^ i * Bg ^ (r - i)) * ((r.factorial : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = (Cf * Cg) * ((r.factorial : ℝ) ^ 2) * (Bf ^ i * Bg ^ (r - i) * 1) := by ring
          _ ≤ (Cf * Cg) * ((r.factorial : ℝ) ^ 2) * (Bf ^ i * Bg ^ (r - i) * (r.choose i : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
                (by positivity)
    _ = (Cf * Cg) * (Bf + Bg) ^ r * (r.factorial : ℝ) ^ 2 := by
        rw [← mul_sum, ← add_pow]; ring

lemma iteratedDeriv_real_eq_complex {f : ℝ → ℝ} {fC : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiff ℝ ∞ f) (hfC : DifferentiableOn ℂ fC U)
    (heq : ∀ s : ℝ, (s : ℂ) ∈ U → (f s : ℂ) = fC (s : ℂ)) (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    ((iteratedDeriv k f t : ℝ) : ℂ) = iteratedDeriv k fC (t : ℂ) := by
  induction k generalizing t with
  | zero => simpa using heq t ht
  | succ k ih =>
    have hopen : IsOpen {s : ℝ | (s : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
    have hnhds : ∀ᶠ s in nhds t, ((iteratedDeriv k f s : ℝ) : ℂ) = iteratedDeriv k fC (s : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => ih hs
    have hana : ContDiffOn ℂ ∞ fC U := hfC.contDiffOn hU
    have hdk : DifferentiableAt ℂ (iteratedDeriv k fC) (t : ℂ) := by
      have hcd : ContDiffAt ℂ ((1 : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k fC) (t : ℂ) := by
        have h1 : ContDiffAt ℂ (((1 + k : ℕ) : ℕ∞) : WithTop ℕ∞) fC (t : ℂ) :=
          (hana.contDiffAt (hU.mem_nhds ht)).of_le (WithTop.coe_le_coe.mpr le_top)
        have h2 := h1.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := k) (by norm_cast)
        have heq_f : iteratedDeriv k fC = fun z => iteratedFDeriv ℂ k fC z (fun _ => 1) := by
          ext z; rw [iteratedDeriv_eq_iteratedFDeriv]
        rw [heq_f]
        exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ℂ) ℂ (fun _ => 1)).contDiff.contDiffAt.comp
          (t : ℂ) h2
      exact hcd.differentiableAt one_ne_zero
    have hdR : HasDerivAt (fun u : ℝ => iteratedDeriv k fC (u : ℂ))
        (iteratedDeriv (k + 1) fC (t : ℂ)) t := by
      rw [iteratedDeriv_succ]
      simpa using hdk.hasDerivAt.comp_ofReal
    have hdL : HasDerivAt (fun u : ℝ => ((iteratedDeriv k f u : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) f t : ℝ) : ℂ) t := by
      rw [iteratedDeriv_succ]
      have hcd : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k f) := by
        rw [iteratedDeriv_eq_iterate]
        exact (hf.of_le (by exact_mod_cast le_top : (((1 + k : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞)).iterate_deriv' 1 k
      exact ((hcd.differentiable one_ne_zero) t).hasDerivAt.ofReal_comp
    exact (hdL.congr_of_eventuallyEq (Filter.EventuallyEq.symm hnhds)).unique hdR

lemma norm_iteratedDeriv_expNegInvGlue (r : ℕ) (t : ℝ) :
    ‖iteratedDeriv r expNegInvGlue t‖ ≤ 9 ^ r * (r.factorial : ℝ) ^ 2 := by
  by_cases ht : t ≤ 0
  · have hzero : iteratedDeriv r expNegInvGlue t = 0 := by
      rcases lt_or_eq_of_le ht with hlt | rfl
      · have heq : expNegInvGlue =ᶠ[nhds t] 0 := by
          filter_upwards [gt_mem_nhds hlt] with s hs
          exact expNegInvGlue.zero_of_nonpos hs.le
        simpa using heq.iteratedDeriv_eq r
      · have hcont : Continuous (iteratedDeriv r expNegInvGlue) :=
          expNegInvGlue.contDiff.continuous_iteratedDeriv r (WithTop.coe_le_coe.mpr le_top)
        have hseq : Tendsto (fun k : ℕ => iteratedDeriv r expNegInvGlue (-(1 / ((k : ℝ) + 1))))
            atTop (nhds (iteratedDeriv r expNegInvGlue 0)) :=
          hcont.continuousAt.tendsto.comp (by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
        have hz : ∀ k : ℕ, iteratedDeriv r expNegInvGlue (-(1 / ((k : ℝ) + 1))) = 0 := fun k => by
          have hneg : -(1 / ((k : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
          have heq : expNegInvGlue =ᶠ[nhds (-(1 / ((k : ℝ) + 1)))] 0 := by
            filter_upwards [gt_mem_nhds hneg] with s hs
            exact expNegInvGlue.zero_of_nonpos hs.le
          simpa using heq.iteratedDeriv_eq r
        exact tendsto_nhds_unique hseq (by simp_rw [hz]; exact tendsto_const_nhds)
    rw [hzero, norm_zero]; positivity
  · replace ht : 0 < t := not_le.mp ht
    let fC : ℂ → ℂ := fun z => cexp (-z⁻¹)
    let U : Set ℂ := {z : ℂ | 0 < z.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hfC : DifferentiableOn ℂ fC U := fun z hz =>
      (Complex.differentiableAt_exp.comp z
        (differentiableAt_id.inv (fun h0 => by simp [U, h0] at hz)).neg).differentiableWithinAt
    have hR : 0 < t / 2 := by linarith
    have hdiff : DiffContOnCl ℂ fC (Metric.ball (t : ℂ) (t / 2)) :=
      (hfC.mono fun z hz => by
        rw [closure_ball _ hR.ne', Metric.mem_closedBall, Complex.dist_eq] at hz
        have := (abs_re_le_norm (z - t)).trans hz
        simp only [sub_re, ofReal_re, abs_le] at this
        change 0 < z.re; linarith).diffContOnCl
    have hbound : ∀ z ∈ Metric.sphere (t : ℂ) (t / 2), ‖fC z‖ ≤ Real.exp (-(2 / (9 * t))) := by
      intro z hz
      simp only [fC, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [Metric.mem_sphere, Complex.dist_eq] at hz
      have hre : t / 2 ≤ z.re := by
        have := (abs_re_le_norm (z - t)).trans_eq hz
        simp only [sub_re, ofReal_re, abs_le] at this; linarith
      have hnorm : ‖z‖ ≤ 3 * t / 2 := by
        calc ‖z‖ = ‖(z - t) + (t : ℂ)‖ := by ring_nf
          _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ = t / 2 + t := by rw [hz, Complex.norm_real, Real.norm_of_nonneg ht.le]
          _ = 3 * t / 2 := by ring
      have hpos_sq : 0 < Complex.normSq z :=
        Complex.normSq_pos.mpr fun h0 => by subst h0; simp at hre; linarith
      have hsq : Complex.normSq z ≤ (3 * t / 2) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      rw [neg_re, inv_re, neg_le_neg_iff]
      calc 2 / (9 * t) = (t / 2) / ((3 * t / 2) ^ 2) := by field_simp; ring
        _ ≤ z.re / Complex.normSq z := div_le_div₀ (by linarith) hre hpos_sq hsq
    have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hR hdiff hbound
    have hrel : ‖iteratedDeriv r expNegInvGlue t‖ = ‖iteratedDeriv r fC (t : ℂ)‖ := by
      rw [← Complex.norm_real, iteratedDeriv_real_eq_complex hU expNegInvGlue.contDiff hfC
        (fun s hs => by
          have hs' : 0 < s := by simpa [U] using hs
          simp [expNegInvGlue, not_le.mpr hs', fC, Complex.ofReal_exp]) r (by simpa [U] using ht)]
    rw [hrel]
    have hpow : (2 / (9 * t)) ^ r * Real.exp (-(2 / (9 * t))) ≤ r.factorial := by
      have hexp := (div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos)).mp
        (Real.pow_div_factorial_le_exp (2 / (9 * t)) (by positivity) r)
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have h9 : ((t / 2) ^ r)⁻¹ = 9 ^ r * (2 / (9 * t)) ^ r := by
      rw [← mul_pow, ← inv_pow]; congr 1; field_simp [ht.ne']
    calc ‖iteratedDeriv r fC (t : ℂ)‖
        ≤ r.factorial * Real.exp (-(2 / (9 * t))) / (t / 2) ^ r := hcauchy
      _ = ((t / 2) ^ r)⁻¹ * r.factorial * Real.exp (-(2 / (9 * t))) := by ring
      _ = 9 ^ r * (r.factorial : ℝ) * ((2 / (9 * t)) ^ r * Real.exp (-(2 / (9 * t)))) := by
          rw [h9]; ring
      _ ≤ 9 ^ r * (r.factorial : ℝ) * r.factorial :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 9 ^ r * (r.factorial : ℝ) ^ 2 := by ring

lemma comp_linear_iteratedFDeriv_le {n : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (L : Euc n →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (r : ℕ) (x : Euc n) :
    ‖iteratedFDeriv ℝ r (fun y => g (L y)) x‖ ≤ ‖iteratedDeriv r g (L x)‖ := by
  have hcomp : iteratedFDeriv ℝ r (g ∘ L) x =
      (iteratedFDeriv ℝ r g (L x)).compContinuousLinearMap (fun _ => L) :=
    L.iteratedFDeriv_comp_right hg x (i := r) (WithTop.coe_le_coe.mpr le_top)
  calc ‖iteratedFDeriv ℝ r (fun y => g (L y)) x‖
      ≤ ‖iteratedFDeriv ℝ r g (L x)‖ * ∏ _j : Fin r, ‖L‖ := by
        change ‖iteratedFDeriv ℝ r (g ∘ L) x‖ ≤ _; rw [hcomp]
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r g (L x)‖ * 1 :=
        mul_le_mul_of_nonneg_left (prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)
          (norm_nonneg _)
    _ = ‖iteratedDeriv r g (L x)‖ := by rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

lemma norm_proj_euc_le {n : ℕ} (i : Fin n) : ‖(EuclideanSpace.proj i : Euc n →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y i

lemma iteratedDeriv_ofReal_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun u : ℝ => (f u : ℂ)) s = ((iteratedDeriv r f s : ℝ) : ℂ) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv r (fun u : ℝ => (f u : ℂ)) =
        fun u => ((iteratedDeriv r f u : ℝ) : ℂ) from funext ih]
    have hcd : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) (iteratedDeriv r f) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.of_le (by exact_mod_cast le_top : (((1 + r : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞)).iterate_deriv' 1 r
    have hd : DifferentiableAt ℝ (iteratedDeriv r f) s := (hcd.differentiable one_ne_zero) s
    exact hd.hasDerivAt.ofReal_comp.deriv

def bump1 (t : ℝ) : ℝ := expNegInvGlue t * expNegInvGlue (1 - t)

lemma bump1_contDiff : ContDiff ℝ ∞ bump1 :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bump1_int_pos : 0 < ∫ u in Set.Ioc (0 : ℝ) 1, bump1 u := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_pos zero_lt_one bump1_contDiff.continuous.continuousOn
    (fun u _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    ⟨1 / 2, by norm_num, mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
      (expNegInvGlue.pos_of_pos (by norm_num))⟩

def step1 (s : ℝ) : ℝ :=
  (∫ u in Set.Ioc (0 : ℝ) 1, bump1 u)⁻¹ * ∫ u in (s - 1)..1, bump1 u

lemma hasDerivAt_step1 (x : ℝ) :
    HasDerivAt step1 (-(∫ u in Set.Ioc (0 : ℝ) 1, bump1 u)⁻¹ * bump1 (x - 1)) x := by
  let I0 := ∫ u in Set.Ioc (0 : ℝ) 1, bump1 u
  have h1 : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..y, bump1 u) (bump1 (x - 1)) (x - 1) :=
    intervalIntegral.integral_hasDerivAt_right
      (bump1_contDiff.continuous.intervalIntegrable 0 (x - 1))
      (bump1_contDiff.continuous.stronglyMeasurableAtFilter volume (nhds (x - 1)))
      bump1_contDiff.continuous.continuousAt
  have h1' : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..(y - 1), bump1 u) (bump1 (x - 1)) x := by
    have hc := HasDerivAt.comp (𝕜 := ℝ) x h1 ((hasDerivAt_id x).sub_const 1)
    simpa [Function.comp_def] using hc
  have h2 : HasDerivAt (fun y : ℝ => I0⁻¹ * ((∫ u in (0 : ℝ)..1, bump1 u) -
      ∫ u in (0 : ℝ)..(y - 1), bump1 u)) (-I0⁻¹ * bump1 (x - 1)) x := by
    simpa [neg_mul] using (h1'.const_sub (∫ u in (0 : ℝ)..1, bump1 u)).const_mul I0⁻¹
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [step1, I0]; congr 1
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (bump1_contDiff.continuous.intervalIntegrable (μ := volume) 0 (y - 1))
    (bump1_contDiff.continuous.intervalIntegrable (μ := volume) (y - 1) 1)]

lemma step1_contDiff : ContDiff ℝ ∞ step1 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_step1 x).differentiableAt, ?_⟩
  have hd : deriv step1 = fun x =>
      -(∫ u in Set.Ioc (0 : ℝ) 1, bump1 u)⁻¹ * bump1 (x - 1) :=
    funext fun x => (hasDerivAt_step1 x).deriv
  rw [hd]
  exact contDiff_const.mul (bump1_contDiff.comp (contDiff_id.sub contDiff_const))

lemma step1_of_le_one {s : ℝ} (hs : s ≤ 1) : step1 s = 1 := by
  simp only [step1]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (bump1_contDiff.continuous.intervalIntegrable (μ := volume) (s - 1) 0)
    (bump1_contDiff.continuous.intervalIntegrable (μ := volume) 0 1)).symm
  have hz : ∫ u in (s - 1)..0, bump1 u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      simp [bump1, expNegInvGlue.zero_of_nonpos hu.2]
  rw [hsplit, hz, zero_add, intervalIntegral.integral_of_le zero_le_one,
    inv_mul_cancel₀ bump1_int_pos.ne']

lemma step1_of_two_le {s : ℝ} (hs : 2 ≤ s) : step1 s = 0 := by
  simp only [step1]
  have hz : ∫ u in (s - 1)..1, bump1 u = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by linarith), neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      simp [bump1, expNegInvGlue.zero_of_nonpos (by linarith [hu.1] : 1 - u ≤ 0)]
  rw [hz, mul_zero]

lemma step1_gevrey : ∃ C ≥ (1 : ℝ), ∀ r s,
    ‖iteratedDeriv r step1 s‖ ≤ C * 18 ^ r * (r.factorial : ℝ) ^ 2 := by
  let I0 := ∫ u in Set.Ioc (0 : ℝ) 1, bump1 u
  refine ⟨max 1 I0⁻¹, le_max_left _ _, fun r s => ?_⟩
  have hbump : ∀ k t, ‖iteratedDeriv k bump1 t‖ ≤ 18 ^ k * (k.factorial : ℝ) ^ 2 := by
    intro k t
    have h1 : ∀ m, ‖iteratedFDeriv ℝ m (fun u : ℝ => (expNegInvGlue u : ℂ)) t‖ ≤
        1 * 9 ^ m * (m.factorial : ℝ) ^ 2 := fun m => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_ofReal_eq expNegInvGlue.contDiff, Complex.norm_real, one_mul]
      exact norm_iteratedDeriv_expNegInvGlue m t
    have hg2 : ContDiff ℝ ∞ (fun u : ℝ => expNegInvGlue (1 - u)) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
    have h2 : ∀ m, ‖iteratedFDeriv ℝ m (fun u : ℝ => (expNegInvGlue (1 - u) : ℂ)) t‖ ≤
        1 * 9 ^ m * (m.factorial : ℝ) ^ 2 := fun m => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ofReal_eq hg2, Complex.norm_real]
      have hsub : iteratedDeriv m (fun u : ℝ => expNegInvGlue (1 - u)) t =
          (-1) ^ m * iteratedDeriv m expNegInvGlue (1 - t) := by
        let gn : ℝ → ℝ := fun v => expNegInvGlue (-v)
        have hfn : (fun u : ℝ => expNegInvGlue (1 - u)) = fun u => gn (u + (-1)) := by
          ext u; simp only [gn]; congr 1; ring
        rw [hfn, congrFun (iteratedDeriv_comp_add_const m gn (-1)) t,
          iteratedDeriv_comp_neg m expNegInvGlue (t + -1), smul_eq_mul]
        congr 2; ring
      rw [hsub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul]
      exact norm_iteratedDeriv_expNegInvGlue m (1 - t)
    have hmul := gevrey2_mul zero_le_one (by norm_num) zero_le_one (by norm_num)
      (f := fun u : ℝ => (expNegInvGlue u : ℂ))
      (g := fun u : ℝ => (expNegInvGlue (1 - u) : ℂ))
      (Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff)
      (Complex.ofRealCLM.contDiff.comp hg2) h1 h2 k
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hmul
    have hfn : (fun u : ℝ => (expNegInvGlue u : ℂ) * (expNegInvGlue (1 - u) : ℂ)) =
        fun u => (bump1 u : ℂ) := by ext u; simp [bump1]
    rw [hfn, iteratedDeriv_ofReal_eq bump1_contDiff, Complex.norm_real] at hmul
    simpa [show (9 : ℝ) + 9 = 18 from by norm_num] using hmul
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    have h01 : 0 ≤ step1 s ∧ step1 s ≤ 1 := by
      by_cases h1 : s ≤ 1
      · rw [step1_of_le_one h1]; exact ⟨zero_le_one, le_rfl⟩
      · by_cases h2 : 2 ≤ s
        · rw [step1_of_two_le h2]; exact ⟨le_rfl, zero_le_one⟩
        · have hnn : 0 ≤ ∫ u in (s - 1)..1, bump1 u :=
            intervalIntegral.integral_nonneg (by linarith) fun u _ =>
              mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
          have hle : ∫ u in (s - 1)..1, bump1 u ≤ I0 := by
            rw [show I0 = ∫ u in (0 : ℝ)..1, bump1 u from
              (intervalIntegral.integral_of_le zero_le_one).symm,
              ← intervalIntegral.integral_add_adjacent_intervals
                (bump1_contDiff.continuous.intervalIntegrable 0 (s - 1))
                (bump1_contDiff.continuous.intervalIntegrable (s - 1) 1)]
            have : 0 ≤ ∫ u in (0 : ℝ)..(s - 1), bump1 u :=
              intervalIntegral.integral_nonneg (by linarith) fun u _ =>
                mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
            linarith
          exact ⟨mul_nonneg (inv_nonneg.mpr bump1_int_pos.le) hnn,
            (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr bump1_int_pos.le)).trans_eq
              (inv_mul_cancel₀ bump1_int_pos.ne')⟩
    rw [Real.norm_of_nonneg h01.1]
    exact h01.2.trans (le_max_left _ _)
  | succ r =>
    have hderiv : deriv step1 = fun x => (-I0⁻¹) * bump1 (x + (-1)) :=
      funext fun x => by simpa [I0, sub_eq_add_neg] using (hasDerivAt_step1 x).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_add_const, norm_mul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr bump1_int_pos.le)]
    have hfac : (r.factorial : ℝ) ^ 2 ≤ ((r + 1).factorial : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ r))) 2
    have hpow : (18 : ℝ) ^ r ≤ 18 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
    calc I0⁻¹ * ‖iteratedDeriv r bump1 (s + -1)‖
        ≤ max 1 I0⁻¹ * (18 ^ r * (r.factorial : ℝ) ^ 2) :=
          mul_le_mul (le_max_right _ _) (hbump r _) (norm_nonneg _) (by positivity)
      _ ≤ max 1 I0⁻¹ * (18 ^ (r + 1) * ((r + 1).factorial : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow hfac (by positivity) (by positivity)) (by positivity)
      _ = max 1 I0⁻¹ * 18 ^ (r + 1) * ((r + 1).factorial : ℝ) ^ 2 := by ring

def cutoffFactor (s : ℝ) : ℂ := ((step1 s * step1 (-s) : ℝ) : ℂ)

lemma cutoffFactor_contDiff : ContDiff ℝ ∞ cutoffFactor :=
  Complex.ofRealCLM.contDiff.comp (step1_contDiff.mul (step1_contDiff.comp contDiff_neg))

def cutoff (n : ℕ) (x : Euc n) : ℂ := ∏ i : Fin n, cutoffFactor (x i)

lemma proj_contDiff {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun x : Euc n => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma cutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  contDiff_prod fun i _ => cutoffFactor_contDiff.comp (proj_contDiff i)

lemma cutoff_eq_one {n : ℕ} {x : Euc n} (hx : ‖x‖ ≤ 1) : cutoff n x = 1 := by
  refine prod_eq_one fun i _ => ?_
  have hi : |x i| ≤ 1 := (Real.norm_eq_abs (x i)).symm.trans_le
    ((PiLp.norm_apply_le x i).trans hx)
  rw [abs_le] at hi
  have hneg : -x i ≤ 1 := by linarith [hi.1]
  simp [cutoffFactor, step1_of_le_one hi.2, step1_of_le_one hneg]

def box2 (n : ℕ) : Set (Euc n) := {x | ∀ i : Fin n, |x i| ≤ 2}

lemma isCompact_box2 (n : ℕ) : IsCompact (box2 n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : box2 n = ⋂ i : Fin n, (fun x : Euc n => |x i|) ⁻¹' Set.Iic 2 := by
      ext x; simp [box2]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Iic.preimage (EuclideanSpace.proj i).continuous.abs
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * Real.sqrt n, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin n, (2 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; nlinarith [hx i, abs_nonneg (x i)])
      _ = 2 * Real.sqrt n := by simp [mul_comm (n : ℝ)]

lemma cutoff_eq_zero_of_not_mem {n : ℕ} {x : Euc n} (hx : x ∉ box2 n) : cutoff n x = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin n, 2 < |x i| := by simpa [box2] using hx
  refine prod_eq_zero (mem_univ i) ?_
  rcases lt_abs.mp hi with h | h
  · simp [cutoffFactor, step1_of_two_le h.le]
  · simp [cutoffFactor, step1_of_two_le (by linarith : 2 ≤ -x i)]

lemma cutoff_tsupport_subset (n : ℕ) : tsupport (cutoff n) ⊆ box2 n :=
  closure_minimal (fun _ hx => by_contra fun h => hx (cutoff_eq_zero_of_not_mem h))
    (isCompact_box2 n).isClosed

lemma cutoff_gevrey (n : ℕ) : ∃ C ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ r (x : Euc n),
    ‖iteratedFDeriv ℝ r (cutoff n) x‖ ≤ C * B ^ r * (r.factorial : ℝ) ^ 2 := by
  obtain ⟨Cs, hCs1, hCs⟩ := step1_gevrey
  have hgC : ContDiff ℝ ∞ (fun s : ℝ => (step1 s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp step1_contDiff
  have hfac : ∀ (i : Fin n) r (x : Euc n),
      ‖iteratedFDeriv ℝ r (fun y : Euc n => cutoffFactor (y i)) x‖ ≤
        Cs ^ 2 * 36 ^ r * (r.factorial : ℝ) ^ 2 := fun i r x => by
    let L : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hL : ‖L‖ ≤ 1 := norm_proj_euc_le i
    have hp1 : ∀ m, ‖iteratedFDeriv ℝ m (fun y : Euc n => (step1 (L y) : ℂ)) x‖ ≤
        Cs * 18 ^ m * (m.factorial : ℝ) ^ 2 := fun m =>
      (comp_linear_iteratedFDeriv_le hgC L hL m x).trans <| by
        rw [iteratedDeriv_ofReal_eq step1_contDiff, Complex.norm_real]; exact hCs m (L x)
    have hp2 : ∀ m, ‖iteratedFDeriv ℝ m (fun y : Euc n => (step1 ((-L) y) : ℂ)) x‖ ≤
        Cs * 18 ^ m * (m.factorial : ℝ) ^ 2 := fun m =>
      (comp_linear_iteratedFDeriv_le hgC (-L) (by rwa [norm_neg]) m x).trans <| by
        rw [iteratedDeriv_ofReal_eq step1_contDiff, Complex.norm_real]; exact hCs m ((-L) x)
    have h := gevrey2_mul (by positivity) (by norm_num) (by positivity) (by norm_num)
      (hgC.comp L.contDiff) (hgC.comp (-L).contDiff) hp1 hp2 r
    simpa [cutoffFactor, L, sq, show (18 : ℝ) + 18 = 36 from by norm_num] using h
  suffices hind : ∀ (S : Finset (Fin n)), ∃ C ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ r (x : Euc n),
      ‖iteratedFDeriv ℝ r (fun y : Euc n => ∏ i ∈ S, cutoffFactor (y i)) x‖ ≤
        C * B ^ r * (r.factorial : ℝ) ^ 2 from hind univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, 1, le_rfl, fun r x => ?_⟩
    simp only [prod_empty]
    cases r with
    | zero => simp [iteratedFDeriv_zero_eq_comp]
    | succ r => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
  | @insert i S hiS ih =>
    obtain ⟨C0, hC0, B0, hB0, h0⟩ := ih
    refine ⟨Cs ^ 2 * C0, by nlinarith [hCs1, hC0], 36 + B0, by linarith, fun r x => ?_⟩
    have heq : (fun y : Euc n => ∏ j ∈ insert i S, cutoffFactor (y j)) =
        fun y => cutoffFactor (y i) * ∏ j ∈ S, cutoffFactor (y j) :=
      funext fun y => prod_insert hiS
    have hcd1 : ContDiff ℝ ∞ (fun y : Euc n => cutoffFactor (y i)) :=
      cutoffFactor_contDiff.comp (proj_contDiff i)
    have hcd2 : ContDiff ℝ ∞ (fun y : Euc n => ∏ j ∈ S, cutoffFactor (y j)) :=
      contDiff_prod fun j _ => cutoffFactor_contDiff.comp (proj_contDiff j)
    rw [heq]
    exact gevrey2_mul (by positivity) (by norm_num) (by positivity) (by positivity)
      hcd1 hcd2 (fun m => hfac i m x) (fun m => h0 m x) r

/-! ### Section 3: Heat/Yukawa kernel, fundamental solution `K_a`, and test functions `φ_a, ψ_a` -/

def heat (n : ℕ) (u : ℝ) (x : Euc n) : ℂ :=
  (((4 * Real.pi * u) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ)

lemma gauss1d_deriv_le {u R s : ℝ} (hu : 0 < u) (hR : 0 < R) (r : ℕ) :
    ‖iteratedDeriv r (fun y : ℝ => (Real.exp (-y ^ 2 / (4 * u)) : ℂ)) s‖ ≤
      Real.exp (-((max 0 (|s| - R)) ^ 2 - R ^ 2) / (4 * u)) * (1 / R) ^ r * r.factorial := by
  let fC : ℂ → ℂ := fun z => cexp (-z ^ 2 / (4 * (u : ℂ)))
  have hfC : Differentiable ℂ fC := fun z =>
    Complex.differentiableAt_exp.comp z ((differentiableAt_id.pow 2).neg.div_const _)
  have hbound : ∀ z ∈ Metric.sphere (s : ℂ) R,
      ‖fC z‖ ≤ Real.exp (-((max 0 (|s| - R)) ^ 2 - R ^ 2) / (4 * u)) := by
    intro z hz
    simp only [fC, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Metric.mem_sphere, Complex.dist_eq] at hz
    have hre_abs : max 0 (|s| - R) ≤ |z.re| := by
      refine max_le (abs_nonneg _) ?_
      have h1 := (abs_re_le_norm (z - s)).trans_eq hz
      simp only [sub_re, ofReal_re] at h1
      have h2 := abs_sub_abs_le_abs_sub s z.re
      linarith [abs_sub_comm z.re s]
    have him_abs : |z.im| ≤ R := by
      have h1 := (abs_im_le_norm (z - s)).trans_eq hz
      simpa [sub_im, ofReal_im] using h1
    have hsq_re : (max 0 (|s| - R)) ^ 2 - R ^ 2 ≤ (z ^ 2).re := by
      have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
      rw [hz2]
      have h1 : (max 0 (|s| - R)) ^ 2 ≤ z.re ^ 2 := by
        rw [← sq_abs z.re]; nlinarith [le_max_left 0 (|s| - R)]
      have h2 : z.im ^ 2 ≤ R ^ 2 := by rw [← sq_abs z.im]; nlinarith [abs_nonneg z.im]
      linarith
    have hre_eq : (-z ^ 2 / (4 * (u : ℂ))).re = -(z ^ 2).re / (4 * u) := by
      rw [show (4 : ℂ) * (u : ℂ) = ((4 * u : ℝ) : ℂ) from by push_cast; ring,
        div_ofReal_re, neg_re]
    rw [hre_eq]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq_re) (by positivity)
  have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hR
    hfC.differentiableOn.diffContOnCl hbound
  have hcd : ContDiff ℝ ∞ (fun y : ℝ => Real.exp (-y ^ 2 / (4 * u))) :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const _)
  rw [iteratedDeriv_ofReal_eq hcd,
    iteratedDeriv_real_eq_complex isOpen_univ hcd hfC.differentiableOn
      (fun y _ => by simp [fC, Complex.ofReal_exp]) r (Set.mem_univ _)]
  calc ‖iteratedDeriv r fC (s : ℂ)‖
      ≤ r.factorial * Real.exp (-((max 0 (|s| - R)) ^ 2 - R ^ 2) / (4 * u)) / R ^ r := hc
    _ = Real.exp (-((max 0 (|s| - R)) ^ 2 - R ^ 2) / (4 * u)) * (1 / R) ^ r * r.factorial := by
        rw [one_div_pow]; ring

lemma heat_contDiff {n : ℕ} {u : ℝ} (_hu : 0 < u) : ContDiff ℝ ∞ (heat n u) := by
  unfold heat
  refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_exp.comp ?_))
  have hnsq : (fun x : Euc n => -‖x‖ ^ 2 / (4 * u)) =
      fun x => -(∑ i : Fin n, (x i) ^ 2) / (4 * u) := by
    ext x; simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  rw [hnsq]
  exact ((ContDiff.sum fun i _ => (proj_contDiff i).pow 2).neg).div_const _

def heatConst (n : ℕ) : ℝ := 1 + (100 * (n : ℝ)) ^ n * n.factorial

lemma heat_iteratedFDeriv_le {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    {x : Euc n} (hx : 1 / 3 ≤ ‖x‖) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (heat n u) x‖ ≤
      heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by
  have hsum_sq : (1 / 9 : ℝ) ≤ ∑ i : Fin n, (x i) ^ 2 := by
    have h1 : (1 / 9 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  obtain ⟨i0, _, hi0⟩ : ∃ i0 ∈ (univ : Finset (Fin n)), (1 / (9 * (n : ℝ))) ≤ (x i0) ^ 2 := by
    by_contra hall
    have hlt : ∑ i : Fin n, (x i) ^ 2 < ∑ _i : Fin n, (1 / (9 * (n : ℝ))) :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i hi => not_le.mp fun h => hall ⟨i, hi, h⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    field_simp [hn0] at hlt; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let R : ℝ := 1 / (12 * (n : ℝ))
  have hR : 0 < R := by positivity
  let M : Fin n → ℝ := fun i => Real.exp (-((max 0 (|x i| - R)) ^ 2 - R ^ 2) / (4 * u))
  have hprod_fn : ∀ (S : Finset (Fin n)) m,
      ‖iteratedFDeriv ℝ m (fun y : Euc n =>
        ∏ i ∈ S, (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ)) x‖ ≤
        (∏ i ∈ S, M i) * ((S.card : ℝ) * (12 * n)) ^ m * m.factorial := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m; simp only [prod_empty, card_empty, Nat.cast_zero, zero_mul]
      cases m with
      | zero => simp [iteratedFDeriv_zero_eq_comp]
      | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    | @insert i S hiS ih =>
      intro m
      have heq : (fun y : Euc n => ∏ j ∈ insert i S, (Real.exp (-(y j) ^ 2 / (4 * u)) : ℂ)) =
          fun y => (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ) *
            ∏ j ∈ S, (Real.exp (-(y j) ^ 2 / (4 * u)) : ℂ) := funext fun y => prod_insert hiS
      have hg : ContDiff ℝ ∞ (fun s : ℝ => (Real.exp (-s ^ 2 / (4 * u)) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const _))
      have h1 : ∀ k, ‖iteratedFDeriv ℝ k
          (fun y : Euc n => (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ)) x‖ ≤
          M i * (12 * n) ^ k * k.factorial := fun k => by
        refine (comp_linear_iteratedFDeriv_le hg (EuclideanSpace.proj i)
          (norm_proj_euc_le i) k x).trans ?_
        have := gauss1d_deriv_le hu hR k (s := x i)
        simpa [M, R, one_div_one_div] using this
      have hcd1 : ContDiff ℝ ∞ (fun y : Euc n => (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ)) :=
        hg.comp (proj_contDiff i)
      have hcd2 : ContDiff ℝ ∞
          (fun y : Euc n => ∏ j ∈ S, (Real.exp (-(y j) ^ 2 / (4 * u)) : ℂ)) :=
        contDiff_prod fun j _ => hg.comp (proj_contDiff j)
      have hmul := analytic_mul (Real.exp_pos _).le (by positivity)
        (prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity) hcd1 hcd2 h1 ih m
      rw [heq, prod_insert hiS, card_insert_of_notMem hiS]
      convert hmul using 2; push_cast; ring
  have hprod_M : ∏ i : Fin n, M i ≤ Real.exp (-1 / (100 * n * u)) := by
    simp only [M, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [← sum_erase_add _ _ (mem_univ i0)]
    have hi0_abs : 1 / (3 * Real.sqrt n) ≤ |x i0| := by
      have hsq : (1 / (3 * Real.sqrt n)) ^ 2 ≤ |x i0| ^ 2 := by
        rw [sq_abs, one_div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        simpa [show (3 : ℝ) ^ 2 = 9 from by norm_num] using hi0
      nlinarith [abs_nonneg (x i0), show 0 < 1 / (3 * Real.sqrt n) from by positivity]
    have hR_le : R ≤ 1 / (12 * Real.sqrt n) := by
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      nlinarith
    have hi0_term : -((max 0 (|x i0| - R)) ^ 2 - R ^ 2) / (4 * u) ≤ -1 / (72 * n * u) := by
      have hsub_ge : 1 / (4 * Real.sqrt n) ≤ |x i0| - R := by
        have : 1 / (3 * Real.sqrt n) - 1 / (12 * Real.sqrt n) = 1 / (4 * Real.sqrt n) := by
          field_simp; ring
        linarith
      have hge : 1 / (4 * Real.sqrt n) ≤ max 0 (|x i0| - R) :=
        hsub_ge.trans (le_max_right 0 _)
      have hsq1 : 1 / (16 * n) ≤ (max 0 (|x i0| - R)) ^ 2 := by
        calc 1 / (16 * (n : ℝ)) = (1 / (4 * Real.sqrt n)) ^ 2 := by
              rw [one_div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
          _ ≤ (max 0 (|x i0| - R)) ^ 2 := by nlinarith [show 0 ≤ 1 / (4 * Real.sqrt n) by positivity]
      have hsq2 : R ^ 2 ≤ 1 / (144 * (n : ℝ)) := by
        calc R ^ 2 ≤ (1 / (12 * Real.sqrt n)) ^ 2 :=
              pow_le_pow_left₀ hR.le hR_le 2
          _ = 1 / (144 * (n : ℝ)) := by
              rw [one_div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      have hdiff : 1 / (18 * n) ≤ (max 0 (|x i0| - R)) ^ 2 - R ^ 2 := by
        have : (1 : ℝ) / (16 * n) - 1 / (144 * n) = 1 / (18 * n) := by field_simp; ring
        linarith
      calc -((max 0 (|x i0| - R)) ^ 2 - R ^ 2) / (4 * u)
          ≤ -(1 / (18 * n)) / (4 * u) :=
            div_le_div_of_nonneg_right (neg_le_neg hdiff) (by positivity)
        _ = -1 / (72 * n * u) := by field_simp; ring
    have hrest : ∑ i ∈ univ.erase i0, -((max 0 (|x i| - R)) ^ 2 - R ^ 2) / (4 * u) ≤
        1 / (576 * n * u) := by
      calc ∑ i ∈ univ.erase i0, -((max 0 (|x i| - R)) ^ 2 - R ^ 2) / (4 * u)
          ≤ ∑ _i ∈ univ.erase i0, R ^ 2 / (4 * u) :=
            sum_le_sum fun i _ => div_le_div_of_nonneg_right
              (by nlinarith [sq_nonneg (max 0 (|x i| - R))]) (by positivity)
        _ ≤ (n : ℝ) * (R ^ 2 / (4 * u)) := by
            simp only [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (univ.erase i0).card ≤ (univ : Finset (Fin n)).card := card_erase_le
            rw [card_univ, Fintype.card_fin] at hc
            exact Nat.cast_le.mpr hc
        _ = 1 / (576 * n * u) := by simp only [R]; field_simp; ring
    have hcomb : -1 / (72 * (n : ℝ) * u) + 1 / (576 * n * u) ≤ -1 / (100 * n * u) := by
      have : -1 / (72 * (n : ℝ) * u) + 1 / (576 * n * u) = -(7 / 576) / (n * u) := by
        field_simp; ring
      rw [this, show -1 / (100 * (n : ℝ) * u) = -(1 / 100) / (n * u) from by field_simp]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hpref : (4 * Real.pi * u) ^ (-(n : ℝ) / 2) * Real.exp (-1 / (100 * n * u)) ≤
      heatConst n := by
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have hle1 : (4 * Real.pi * u) ^ (-(n : ℝ) / 2) ≤ u ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hu.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos h4pi (by linarith))
    have hcase : u ^ (-(n : ℝ) / 2) * Real.exp (-1 / (100 * n * u)) ≤ heatConst n := by
      by_cases hu1 : 1 ≤ u
      · calc u ^ (-(n : ℝ) / 2) * Real.exp (-1 / (100 * n * u))
            ≤ 1 * 1 := mul_le_mul
              (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
              (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
              (Real.exp_pos _).le zero_le_one
          _ ≤ heatConst n := by simp only [heatConst]; linarith [show (0 : ℝ) ≤ (100 * (n : ℝ)) ^ n * n.factorial by positivity]
      · replace hu1 : u < 1 := not_le.mp hu1
        have hrpow : u ^ (-(n : ℝ) / 2) ≤ u ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hu hu1.le (by linarith)
        have hupow : u ^ (-(n : ℝ)) = (u ^ n)⁻¹ := by
          rw [Real.rpow_neg hu.le, Real.rpow_natCast]
        let w : ℝ := 1 / (100 * (n : ℝ) * u)
        have hw : 0 < w := by positivity
        have hexp := (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)).mp
          (Real.pow_div_factorial_le_exp w hw.le n)
        have hw_bd : w ^ n * Real.exp (-w) ≤ n.factorial := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have hrew : (u ^ n)⁻¹ = (100 * (n : ℝ)) ^ n * w ^ n := by
          simp only [w, ← mul_pow]; rw [← inv_pow]; congr 1; field_simp
        calc u ^ (-(n : ℝ) / 2) * Real.exp (-1 / (100 * n * u))
            ≤ (u ^ n)⁻¹ * Real.exp (-w) := by
              rw [← hupow, show -1 / (100 * (n : ℝ) * u) = -w from by simp [w]; ring]
              exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
          _ = (100 * (n : ℝ)) ^ n * (w ^ n * Real.exp (-w)) := by rw [hrew]; ring
          _ ≤ (100 * (n : ℝ)) ^ n * n.factorial :=
              mul_le_mul_of_nonneg_left hw_bd (by positivity)
          _ ≤ heatConst n := by simp [heatConst]
    exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans hcase
  have hheat_eq : heat n u = fun y : Euc n =>
      (((4 * Real.pi * u) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        ∏ i : Fin n, (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ) := by
    ext y; simp only [heat, smul_eq_mul, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Real.exp_sum]
    congr 3
    simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      neg_div, sum_div]
  have hcd_all : ContDiff ℝ ∞
      (fun y : Euc n => ∏ i : Fin n, (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ)) :=
    contDiff_prod fun i _ => Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (((proj_contDiff i).pow 2).neg.div_const _))
  rw [hheat_eq, iteratedFDeriv_const_smul_apply' (f := fun y : Euc n =>
    ∏ i : Fin n, (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ))
    (hcd_all.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hu_all := hprod_fn univ r
  simp only [card_univ, Fintype.card_fin, show (n : ℝ) * (12 * n) = 12 * n ^ 2 from by ring] at hu_all
  calc (4 * Real.pi * u) ^ (-(n : ℝ) / 2) *
        ‖iteratedFDeriv ℝ r (fun y : Euc n =>
          ∏ i : Fin n, (Real.exp (-(y i) ^ 2 / (4 * u)) : ℂ)) x‖
      ≤ (4 * Real.pi * u) ^ (-(n : ℝ) / 2) *
        ((∏ i : Fin n, M i) * (12 * (n : ℝ) ^ 2) ^ r * r.factorial) :=
        mul_le_mul_of_nonneg_left hu_all (Real.rpow_nonneg (by positivity) _)
    _ ≤ (4 * Real.pi * u) ^ (-(n : ℝ) / 2) *
        (Real.exp (-1 / (100 * n * u)) * (12 * (n : ℝ) ^ 2) ^ r * r.factorial) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_M (by positivity))
            (by positivity))
          (Real.rpow_nonneg (by positivity) _)
    _ = ((4 * Real.pi * u) ^ (-(n : ℝ) / 2) * Real.exp (-1 / (100 * n * u))) *
        (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by ring
    _ ≤ heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (by positivity))
          (by positivity)

lemma integrable_exp_neg_Ioi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
  simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0

lemma integral_exp_neg_mul_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t) = b⁻¹ := by
  have hnb : -b < 0 := neg_neg_of_pos hb
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s => -b⁻¹ * Real.exp (-b * s)) (Real.exp (-b * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
      simpa using (hasDerivAt_id t).const_mul (-b)
    have heq : -b⁻¹ * (Real.exp (-b * t) * -b) = Real.exp (-b * t) := by
      calc -b⁻¹ * (Real.exp (-b * t) * -b) = (b⁻¹ * b) * Real.exp (-b * t) := by ring
        _ = 1 * Real.exp (-b * t) := by rw [inv_mul_cancel₀ hb.ne']
        _ = Real.exp (-b * t) := one_mul _
    have h2 := h1.exp.const_mul (-b⁻¹)
    rwa [heq] at h2
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-b * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi hnb 0
  have hlim : Tendsto (fun s : ℝ => -b⁻¹ * Real.exp (-b * s)) atTop (nhds 0) := by
    have hbot : Tendsto (fun s : ℝ => -b * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hnb tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (-b⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simpa using h

lemma integral_exp_neg_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  simpa using integral_exp_neg_mul_Ioi (b := 1) zero_lt_one

lemma continuousOn_heat_iteratedFDeriv {n : ℕ} {α : ℝ} (hα : 0 < α) (k : ℕ) (y : Euc n) :
    ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ k (heat n (α * t)) y) (Set.Ioi 0) := by
  let g0 : Euc n → ℂ := fun z => (Real.exp (-‖z‖ ^ 2) : ℂ)
  have hg0 : ContDiff ℝ ∞ g0 := by
    have : g0 = fun z : Euc n => (Real.exp (-∑ i : Fin n, (z i) ^ 2) : ℂ) := by
      ext z; simp [g0, EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
    rw [this]
    exact Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (ContDiff.sum fun i _ => (proj_contDiff i).pow 2).neg)
  let s : ℝ → ℝ := fun t => (4 * (α * t)) ^ (-(1 / 2 : ℝ))
  have hs_cont : ContinuousOn s (Set.Ioi 0) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn.rpow_const
      fun t (ht : 0 < t) => Or.inl (mul_pos (by norm_num) (mul_pos hα ht)).ne'
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ), iteratedFDeriv ℝ k (heat n (α * t)) y =
      (((4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2) * (s t) ^ k : ℝ) : ℂ) •
        iteratedFDeriv ℝ k g0 (s t • y) := by
    intro t (ht : 0 < t)
    have hu : 0 < 4 * (α * t) := mul_pos (by norm_num) (mul_pos hα ht)
    have hst : 0 < s t := Real.rpow_pos_of_pos hu _
    let L : Euc n →L[ℝ] Euc n := s t • ContinuousLinearMap.id ℝ (Euc n)
    have hfn : heat n (α * t) = fun z =>
        (((4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • g0 (L z) := by
      ext z; simp only [heat, g0, L, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, ← Complex.ofReal_mul, norm_smul, Real.norm_of_nonneg hst.le, mul_pow]
      congr 3
      have hsq : s t ^ 2 = (4 * (α * t))⁻¹ := by
        calc s t ^ 2 = (4 * (α * t)) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) := by
              simp only [s, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
          _ = (4 * (α * t)) ^ (-1 : ℝ) := by norm_num
          _ = (4 * (α * t))⁻¹ := Real.rpow_neg_one _
      rw [hsq, neg_div, div_eq_inv_mul]
    have hsm := iteratedFDeriv_const_smul_apply' (x := y) (i := k)
      (a := (((4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) (f := g0 ∘ L)
      ((hg0.comp L.contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hfn]; change iteratedFDeriv ℝ k (fun z => _ • (g0 ∘ L) z) y = _
    rw [hsm, L.iteratedFDeriv_comp_right hg0 y (i := k) (WithTop.coe_le_coe.mpr le_top)]
    ext v
    simp only [smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, L, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hc1 : ContinuousOn (fun t : ℝ =>
      (((4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2) * (s t) ^ k : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn <| ContinuousOn.mul
      ((continuous_const.mul (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun t (ht : 0 < t) =>
          Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hα ht)).ne')
      (hs_cont.pow k)
  have hc2 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ k g0 (s t • y)) (Set.Ioi 0) :=
    (hg0.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn
      (hs_cont.smul continuousOn_const)
  exact (hc1.smul hc2).congr heq

def yukawa (n : ℕ) (α : ℝ) (x : Euc n) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (α * t) x

lemma yukawa_iteratedFDeriv_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (r : ℕ) :
    (∀ x : Euc n, 1 / 3 < ‖x‖ →
      iteratedFDeriv ℝ r (yukawa n α) x =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • iteratedFDeriv ℝ r (heat n (α * t)) x) ∧
    (∀ x : Euc n, 1 / 3 < ‖x‖ → DifferentiableAt ℝ (iteratedFDeriv ℝ r (yukawa n α)) x) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmeas_t : ∀ (k : ℕ) (y : Euc n),
      AEStronglyMeasurable
        (fun t : ℝ => Real.exp (-t) • iteratedFDeriv ℝ k (heat n (α * t)) y) μ := fun k y =>
    ((Real.continuous_exp.comp continuous_neg).continuousOn.smul
      (continuousOn_heat_iteratedFDeriv hα k y)).aestronglyMeasurable measurableSet_Ioi
  have hstep : ∀ (k : ℕ) (x : Euc n), 1 / 3 < ‖x‖ →
      HasFDerivAt (fun y => ∫ t, Real.exp (-t) • iteratedFDeriv ℝ k (heat n (α * t)) y ∂μ)
        (∫ t, Real.exp (-t) • fderiv ℝ (iteratedFDeriv ℝ k (heat n (α * t))) x ∂μ) x := by
    intro k x hx
    let δ : ℝ := (‖x‖ - 1 / 3) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let Ck : ℝ := heatConst n * (12 * (n : ℝ) ^ 2) ^ (k + 1) * (k + 1).factorial
    have hs : Metric.ball x δ ∈ nhds x := Metric.ball_mem_nhds x hδ
    have hball : ∀ y ∈ Metric.ball x δ, 1 / 3 ≤ ‖y‖ := fun y hy => by
      have h1 : ‖x - y‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy
      have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      dsimp [δ] at h1; linarith
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun y t => Real.exp (-t) • iteratedFDeriv ℝ k (heat n (α * t)) y)
      (F' := fun y t => Real.exp (-t) • fderiv ℝ (iteratedFDeriv ℝ k (heat n (α * t))) y)
      (bound := fun t => Real.exp (-t) * Ck) hs
      (Filter.Eventually.of_forall fun y => hmeas_t k y) ?_ ?_ ?_ ?_ ?_
    · refine Integrable.mono' (integrable_exp_neg_Ioi.mul_const
        (heatConst n * (12 * (n : ℝ) ^ 2) ^ k * k.factorial)) (hmeas_t k x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (heat_iteratedFDeriv_le hn (mul_pos hα ht) hx.le k) (Real.exp_pos _).le
    · let hlin := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => Euc n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      have heq : (fun t : ℝ => Real.exp (-t) • fderiv ℝ (iteratedFDeriv ℝ k (heat n (α * t))) x) =ᵐ[μ]
          fun t => hlin (Real.exp (-t) • iteratedFDeriv ℝ (k + 1) (heat n (α * t)) x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (_ : 0 < t)
        change _ = continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Euc n) ℂ _
        exact (curry_smul_iteratedFDeriv_succ (k := k) (Real.exp (-t)) (heat n (α * t)) x).symm
      exact (hlin.continuous.comp_aestronglyMeasurable (hmeas_t (k + 1) x)).congr heq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
      rw [
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_fderiv_iteratedFDeriv]
      exact mul_le_mul_of_nonneg_left
        (heat_iteratedFDeriv_le hn (mul_pos hα ht) (hball y hy) (k + 1)) (Real.exp_pos _).le
    · exact integrable_exp_neg_Ioi.mul_const Ck
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y _
      exact (((heat_contDiff (mul_pos hα ht)).contDiffAt.iteratedFDeriv_right
        (m := (1 : ℕ∞)) (i := k) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul (Real.exp (-t))
  induction r with
  | zero =>
    have heq : ∀ x : Euc n, 1 / 3 < ‖x‖ → iteratedFDeriv ℝ 0 (yukawa n α) x =
        ∫ t, Real.exp (-t) • iteratedFDeriv ℝ 0 (heat n (α * t)) x ∂μ := fun x _ => by
      let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      change L (∫ t, Real.exp (-t) • heat n (α * t) x ∂μ) =
        ∫ t, Real.exp (-t) • L (heat n (α * t) x) ∂μ
      have hint0 : Integrable (fun t => Real.exp (-t) • heat n (α * t) x) μ := by
        refine Integrable.mono' (integrable_exp_neg_Ioi.mul_const (heatConst n))
          (((continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
            (hmeas_t 0 x))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h0 := heat_iteratedFDeriv_le hn (mul_pos hα ht) (by linarith : (1 / 3 : ℝ) ≤ ‖x‖) 0
        simpa using mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      rw [← ContinuousLinearMap.integral_comp_comm L hint0]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => map_smul L _ _)
    refine ⟨heq, fun x hx => ?_⟩
    have hloc : iteratedFDeriv ℝ 0 (yukawa n α) =ᶠ[nhds x]
        fun y => ∫ t, Real.exp (-t) • iteratedFDeriv ℝ 0 (heat n (α * t)) y ∂μ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact heq y hy
    exact ((hstep 0 x hx).congr_of_eventuallyEq hloc).differentiableAt
  | succ r ih =>
    have heq : ∀ x : Euc n, 1 / 3 < ‖x‖ → iteratedFDeriv ℝ (r + 1) (yukawa n α) x =
        ∫ t, Real.exp (-t) • iteratedFDeriv ℝ (r + 1) (heat n (α * t)) x ∂μ := fun x hx => by
      have hloc : iteratedFDeriv ℝ r (yukawa n α) =ᶠ[nhds x]
          fun y => ∫ t, Real.exp (-t) • iteratedFDeriv ℝ r (heat n (α * t)) y ∂μ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact ih.1 y hy
      have hfd : fderiv ℝ (iteratedFDeriv ℝ r (yukawa n α)) x =
          ∫ t, Real.exp (-t) • fderiv ℝ (iteratedFDeriv ℝ r (heat n (α * t))) x ∂μ :=
        ((hstep r x hx).congr_of_eventuallyEq hloc).fderiv
      let L := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) => Euc n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      let eL : (Euc n →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin r => Euc n) ℂ) ≃L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => Euc n) ℂ :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
      let L' := eL.toContinuousLinearMap
      have h1 : iteratedFDeriv ℝ (r + 1) (yukawa n α) x =
          L' (fderiv ℝ (iteratedFDeriv ℝ r (yukawa n α)) x) := by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      let δ : ℝ := (‖x‖ - 1 / 3) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hball : ∀ y ∈ Metric.ball x δ, (1 / 3 : ℝ) ≤ ‖y‖ := fun y hy => by
        have hxy : ‖y - x‖ < δ := Metric.mem_ball.mp hy
        have := norm_sub_norm_le x y; rw [norm_sub_rev] at this; dsimp [δ] at hxy; linarith
      rw [h1, hfd]
      exact curry_fderiv_integral (g0 := fun t y => Real.exp (-t) • iteratedFDeriv ℝ r (heat n (α * t)) y)
        (g := fun t y => Real.exp (-t) • iteratedFDeriv ℝ (r + 1) (heat n (α * t)) y) hδ (hstep r x hx)
        (fun y hy => Integrable.mono' (integrable_exp_neg_Ioi.mul_const
          (heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial)) (hmeas_t r y)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_left
                (heat_iteratedFDeriv_le hn (mul_pos hα ht) (hball y hy) r) (Real.exp_pos _).le))
        (hmeas_t (r + 1) x)
        (integrable_exp_neg_Ioi.mul_const
          (heatConst n * (12 * (n : ℝ) ^ 2) ^ (r + 1) * (r + 1).factorial))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left
              (heat_iteratedFDeriv_le hn (mul_pos hα ht) (hball y hy) (r + 1)) (Real.exp_pos _).le)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y _
            have hd : HasFDerivAt (fun z => Real.exp (-t) • iteratedFDeriv ℝ r (heat n (α * t)) z)
                (Real.exp (-t) • fderiv ℝ (iteratedFDeriv ℝ r (heat n (α * t))) y) y :=
              ((((heat_contDiff (n := n) (mul_pos hα ht)).contDiffAt (x := y)).iteratedFDeriv_right
                (m := (1 : ℕ∞)) (le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.add_lt_top.mpr
                  ⟨ENat.natCast_lt_top 1, ENat.natCast_lt_top r⟩)))).differentiableAt
                one_ne_zero).hasFDerivAt.const_smul (Real.exp (-t))
            rwa [← curry_smul_iteratedFDeriv_succ] at hd)
    refine ⟨heq, fun x hx => ?_⟩
    have hloc : iteratedFDeriv ℝ (r + 1) (yukawa n α) =ᶠ[nhds x]
        fun y => ∫ t, Real.exp (-t) • iteratedFDeriv ℝ (r + 1) (heat n (α * t)) y ∂μ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact heq y hy
    exact ((hstep (r + 1) x hx).congr_of_eventuallyEq hloc).differentiableAt

lemma yukawa_contDiffOn {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ ∞ (yukawa n α) {x : Euc n | 1 / 3 < ‖x‖} := by
  have hopen : IsOpen {x : Euc n | 1 / 3 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine contDiffOn_of_differentiableOn (n := (⊤ : ℕ∞)) fun k _ x hx => ?_
  exact (((yukawa_iteratedFDeriv_eq hn hα k).2 x hx).differentiableWithinAt).congr
    (fun z hz => iteratedFDerivWithin_of_isOpen (n := k) hopen hz)
    (iteratedFDerivWithin_of_isOpen (n := k) hopen hx)

lemma yukawa_iteratedFDeriv_le {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (yukawa n α) x‖ ≤
      heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by
  rw [(yukawa_iteratedFDeriv_eq hn hα r).1 x hx]
  calc ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • iteratedFDeriv ℝ r (heat n (α * t)) x‖
      ≤ ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * (heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial) := by
        refine norm_integral_le_of_norm_le
          (integrable_exp_neg_Ioi.mul_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          (heat_iteratedFDeriv_le hn (mul_pos hα ht) hx.le r) (Real.exp_pos _).le
    _ = heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by
        rw [integral_mul_const, integral_exp_neg_Ioi, one_mul]

/-! ### Negative Laplacian and eigenfunction property of `yukawa` -/

def eBasis {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1

lemma norm_eBasis {n : ℕ} (i : Fin n) : ‖(eBasis i : Euc n)‖ = 1 := by simp [eBasis]

def negLap {n : ℕ} (f : Euc n → ℂ) (x : Euc n) : ℂ :=
  -∑ i : Fin n, iteratedFDeriv ℝ 2 f x ![eBasis i, eBasis i]

lemma negLap_eq_coord {n : ℕ} {f : Euc n → ℂ} {x : Euc n} (hf : ContDiffAt ℝ ∞ f x) :
    negLap f x = -∑ i : Fin n, iteratedDeriv 2 (fun s : ℝ => f (x + s • eBasis i)) 0 := by
  simp only [negLap]; congr 1; refine sum_congr rfl fun i _ => ?_
  have hd1 : ∀ᶠ s in nhds (0 : ℝ),
      deriv (fun u : ℝ => f (x + u • eBasis i)) s = fderiv ℝ f (x + s • eBasis i) (eBasis i) := by
    have hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
      ((hf.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).eventually
        (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
    have hcont : ContinuousAt (fun s : ℝ => x + s • eBasis i) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hdiff0 : ∀ᶠ y in nhds (x + (0 : ℝ) • eBasis i), DifferentiableAt ℝ f y := by simpa using hdiff
    filter_upwards [hcont.eventually hdiff0] with s hs
    have hl : HasDerivAt (fun u : ℝ => x + u • eBasis i) (eBasis i) s := by
      simpa using ((hasDerivAt_id s).smul_const (eBasis i)).const_add x
    exact (HasFDerivAt.comp_hasDerivAt s hs.hasFDerivAt hl).deriv
  have hd2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • eBasis i) (eBasis i))
      (fderiv ℝ (fderiv ℝ f) x (eBasis i) (eBasis i)) 0 := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ => x + s • eBasis i) (eBasis i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eBasis i)).const_add x
    have h0x : x + (0 : ℝ) • eBasis i = x := by simp
    have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • eBasis i))
        (fderiv ℝ (fderiv ℝ f) x (eBasis i)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0x.symm ▸ hdf.hasFDerivAt) hline
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (ContinuousLinearMap.apply ℝ ℂ (eBasis i)).hasFDerivAt hcomp
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2.congr_of_eventuallyEq hd1).deriv,
    iteratedFDeriv_two_apply]; rfl

lemma heat_pde {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : Euc n) :
    negLap (heat n (α * t)) x =
      -((α⁻¹ : ℝ) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t := by
  have hu : 0 < α * t := mul_pos hα ht
  rw [negLap_eq_coord (heat_contDiff hu).contDiffAt]
  let A : ℝ → ℝ := fun s => (4 * Real.pi * (α * s)) ^ (-(n : ℝ) / 2)
  let E : ℝ → ℝ := fun s => Real.exp (-‖x‖ ^ 2 / (4 * (α * s)))
  have hcoord : ∀ i : Fin n,
      iteratedDeriv 2 (fun s : ℝ => heat n (α * t) (x + s • eBasis i)) 0 =
        ((A t * E t * ((x i) ^ 2 / (4 * (α * t) ^ 2) - 1 / (2 * (α * t))) : ℝ) : ℂ) := by
    intro i
    have hfn : (fun s : ℝ => heat n (α * t) (x + s • eBasis i)) =
        fun s => ((A t * Real.exp (-(‖x‖ ^ 2 + 2 * s * x i + s ^ 2) / (4 * (α * t))) : ℝ) : ℂ) := by
      ext s; simp only [heat, A]; congr 3
      have hnorm : ‖x + s • eBasis i‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * x i + s ^ 2 := by
        rw [@norm_add_sq_real, norm_smul, norm_eBasis, mul_one, Real.norm_eq_abs, sq_abs]
        have hinn : @inner ℝ (Euc n) _ x (s • eBasis i) = s * x i := by
          rw [inner_smul_right, eBasis, EuclideanSpace.inner_single_right]; simp
        rw [hinn]; ring
      rw [hnorm]
    rw [hfn]
    let q : ℝ → ℝ := fun s => -(‖x‖ ^ 2 + 2 * s * x i + s ^ 2) / (4 * (α * t))
    have hq1 : ∀ s, HasDerivAt q (-(2 * x i + 2 * s) / (4 * (α * t))) s := fun s => by
      have hpoly : HasDerivAt (fun r : ℝ => ‖x‖ ^ 2 + 2 * r * x i + r ^ 2)
          (0 + 2 * 1 * x i + 2 * s ^ (2 - 1)) s :=
        (((hasDerivAt_const s (‖x‖ ^ 2)).add
          (((hasDerivAt_id s).const_mul 2).mul_const (x i))).add
          (hasDerivAt_pow 2 s))
      have h3 := hpoly.neg.div_const (4 * (α * t))
      rwa [show -(0 + 2 * 1 * x i + 2 * s ^ (2 - 1)) / (4 * (α * t)) =
        -(2 * x i + 2 * s) / (4 * (α * t)) from by ring] at h3
    have hd1 : ∀ s, HasDerivAt (fun r => A t * Real.exp (q r))
        (A t * (Real.exp (q s) * (-(2 * x i + 2 * s) / (4 * (α * t))))) s := fun s =>
      ((hq1 s).exp).const_mul (A t)
    have hd2 : HasDerivAt (fun s => A t * (Real.exp (q s) * (-(2 * x i + 2 * s) / (4 * (α * t)))))
        (A t * ((Real.exp (q 0) * (-(2 * x i + 2 * 0) / (4 * (α * t)))) *
          (-(2 * x i + 2 * 0) / (4 * (α * t))) +
          Real.exp (q 0) * (-2 / (4 * (α * t))))) 0 := by
      have hl : HasDerivAt (fun s => -(2 * x i + 2 * s) / (4 * (α * t)))
          (-2 / (4 * (α * t))) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => 2 * x i + 2 * s) (0 + 2 * 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (2 * x i)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
        simpa using h0.neg.div_const (4 * (α * t))
      exact (((hq1 0).exp).mul hl).const_mul (A t)
    have hcd : ContDiff ℝ ∞ (fun r => A t * Real.exp (q r)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (by dsimp [q]; fun_prop))
    rw [iteratedDeriv_ofReal_eq hcd, iteratedDeriv_succ, iteratedDeriv_one]
    have hdeq : deriv (fun r => A t * Real.exp (q r)) =
        fun s => A t * (Real.exp (q s) * (-(2 * x i + 2 * s) / (4 * (α * t)))) :=
      funext fun s => (hd1 s).deriv
    rw [hdeq, hd2.deriv]; congr 1
    have hq0 : Real.exp (q 0) = E t := by simp [q, E]
    rw [hq0]; field_simp [hu.ne']; ring
  have ht_deriv : deriv (fun s : ℝ => heat n (α * s) x) t =
      ((α * A t * E t * (‖x‖ ^ 2 / (4 * (α * t) ^ 2) - (n : ℝ) / (2 * (α * t))) : ℝ) : ℂ) := by
    have hA : HasDerivAt A (A t * (-(n : ℝ) / (2 * t))) t := by
      have hlin : HasDerivAt (fun s => 4 * Real.pi * (α * s)) (4 * Real.pi * α) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul α).const_mul (4 * Real.pi)
      have hp := HasDerivAt.rpow_const (p := -(n : ℝ) / 2) hlin
        (Or.inl (show 4 * Real.pi * (α * t) ≠ 0 by positivity))
      have heq_p : 4 * Real.pi * α * (-(n : ℝ) / 2) *
          (4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2 - 1) = A t * (-(n : ℝ) / (2 * t)) := by
        simp only [A]
        rw [show -(n : ℝ) / 2 - 1 = -(n : ℝ) / 2 + (-1) from by ring,
          Real.rpow_add (by positivity), Real.rpow_neg_one]
        field_simp [ht.ne', hα.ne', Real.pi_pos.ne']
      rwa [heq_p] at hp
    have hE : HasDerivAt E (E t * (‖x‖ ^ 2 / (4 * α * t ^ 2))) t := by
      have h1 : HasDerivAt (fun s => -‖x‖ ^ 2 / (4 * α) * s⁻¹)
          (-‖x‖ ^ 2 / (4 * α) * (-(t ^ 2)⁻¹)) t :=
        (hasDerivAt_inv ht.ne').const_mul _
      have h2 : (fun s => -‖x‖ ^ 2 / (4 * (α * s))) = fun s => -‖x‖ ^ 2 / (4 * α) * s⁻¹ := by
        ext s; ring
      convert (h2 ▸ h1).exp using 1
      simp only [E]; field_simp [ht.ne', hα.ne']
    have hprod : HasDerivAt (fun s => ((A s * E s : ℝ) : ℂ))
        ((A t * (-(n : ℝ) / (2 * t)) * E t + A t * (E t * (‖x‖ ^ 2 / (4 * α * t ^ 2))) : ℝ) : ℂ) t :=
      (hA.mul hE).ofReal_comp
    rw [show (fun s : ℝ => heat n (α * s) x) = fun s => ((A s * E s : ℝ) : ℂ) from rfl,
      hprod.deriv]
    congr 1; field_simp [ht.ne', hα.ne']; ring
  simp_rw [hcoord, ht_deriv, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  have hsum : ∑ i : Fin n, A t * E t * ((x i) ^ 2 / (4 * (α * t) ^ 2) - 1 / (2 * (α * t))) =
      A t * E t * (‖x‖ ^ 2 / (4 * (α * t) ^ 2) - (n : ℝ) / (2 * (α * t))) := by
    rw [← mul_sum, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    · simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (x i))]
    · ring
  rw [hsum]; field_simp [hα.ne']

lemma yukawa_negLap {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    negLap (yukawa n α) x = -((α⁻¹ : ℝ) : ℂ) * yukawa n α x := by
  have h2 := (yukawa_iteratedFDeriv_eq hn hα 2).1 x hx
  have hint2 : Integrable (fun t : ℝ => Real.exp (-t) • iteratedFDeriv ℝ 2 (heat n (α * t)) x)
      (volume.restrict (Set.Ioi 0)) := by
    refine Integrable.mono' (integrable_exp_neg_Ioi.mul_const
      (heatConst n * (12 * (n : ℝ) ^ 2) ^ 2 * (2 : ℕ).factorial)) ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.smul
        (continuousOn_heat_iteratedFDeriv hα 2 x)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (heat_iteratedFDeriv_le hn (mul_pos hα ht) hx.le 2) (Real.exp_pos _).le
  have hlap_int : negLap (yukawa n α) x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • negLap (heat n (α * t)) x := by
    simp only [negLap, h2]
    have hev : ∀ i : Fin n,
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • iteratedFDeriv ℝ 2 (heat n (α * t)) x)
          ![eBasis i, eBasis i] =
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) • iteratedFDeriv ℝ 2 (heat n (α * t)) x ![eBasis i, eBasis i] := fun i => by
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc n) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ ![eBasis i, eBasis i]
      simpa [L] using (ContinuousLinearMap.integral_comp_comm L hint2).symm
    simp_rw [hev]
    rw [← integral_finsetSum univ fun i _ => by
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc n) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ ![eBasis i, eBasis i]
      exact L.integrable_comp hint2, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards with t; simp [smul_neg, smul_sum]
  rw [hlap_int]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • negLap (heat n (α * t)) x =
      -((α⁻¹ : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [heat_pde hα ht x, Complex.real_smul]; ring
  rw [hcongr]; congr 1
  let g : ℝ → ℂ := fun t => if 0 < t then (Real.exp (-t) : ℂ) * heat n (α * t) x else 0
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g
      ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
        Real.exp (-t) • heat n (α * t) x) t := by
    intro t (ht : 0 < t)
    have hdiff_h : DifferentiableAt ℝ (fun s : ℝ => heat n (α * s) x) t := by
      refine Complex.ofRealCLM.differentiableAt.comp t (DifferentiableAt.mul ?_ ?_)
      · exact (((differentiableAt_id.const_mul α).const_mul (4 * Real.pi)).rpow_const
          (Or.inl (by positivity)))
      · exact Real.differentiableAt_exp.comp t (differentiableAt_const _ |>.div
          ((differentiableAt_id.const_mul α).const_mul 4) (by positivity))
    have hexp : HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
      simpa using ((hasDerivAt_neg t).exp).ofReal_comp
    have hprod : HasDerivAt (fun s => (Real.exp (-s) : ℂ) * heat n (α * s) x)
        ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
          Real.exp (-t) • heat n (α * t) x) t := by
      have hp := hexp.mul hdiff_h.hasDerivAt
      have heq_d : -(Real.exp (-t) : ℂ) * heat n (α * t) x +
            (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t =
          (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
            Real.exp (-t) • heat n (α * t) x := by
        rw [Complex.real_smul]; ring
      rwa [heq_d] at hp
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs; simp [g, hs]
  have hg0 : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (by linarith)
    refine squeeze_zero_norm' (a := fun t : ℝ =>
      (4 * Real.pi * (α * t)) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (α * t)))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [g, ht, ↓reduceIte, norm_mul, heat, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    · let c : ℝ := ‖x‖ ^ 2 / (4 * α)
      have hc : 0 < c := by positivity
      have hlim : Tendsto (fun w : ℝ =>
          (4 * Real.pi * α * c / w) ^ (-(n : ℝ) / 2) * Real.exp (-w)) atTop (nhds 0) := by
        have heq : ∀ᶠ w : ℝ in atTop,
            (4 * Real.pi * α * c / w) ^ (-(n : ℝ) / 2) * Real.exp (-w) =
            (4 * Real.pi * α * c) ^ (-(n : ℝ) / 2) * (w ^ ((n : ℝ) / 2) * Real.exp (-w)) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
          rw [Real.div_rpow (by positivity) hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
            show -(-(n : ℝ) / 2) = (n : ℝ) / 2 from by ring, mul_assoc]
        rw [tendsto_congr' heq]
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2) 1
          zero_lt_one).const_mul ((4 * Real.pi * α * c) ^ (-(n : ℝ) / 2))
      refine (hlim.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply]
      congr 2
      · field_simp [hc.ne', ht.ne']
      · simp only [c]; field_simp [hα.ne', ht.ne']
  have hginf : Tendsto g atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => Real.exp (-t) * heatConst n) ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (heatConst n))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [g, ht, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 := heat_iteratedFDeriv_le hn (mul_pos hα ht) hx.le 0
    simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one] at h0
    exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
  have hint_g1 : IntegrableOn
      (fun t => (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t) (Set.Ioi 0) := by
    have heq : ∀ t ∈ Set.Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t =
        -((α : ℝ) : ℂ) * (Real.exp (-t) • negLap (heat n (α * t)) x) := fun t (ht : 0 < t) => by
      rw [heat_pde hα ht x, Complex.real_smul]
      have hαC : ((α : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      push_cast; field_simp [hαC]
    refine Integrable.congr ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (heq t ht).symm)
    refine Integrable.const_mul ?_ _
    simp only [negLap, smul_neg, smul_sum]
    refine (integrable_finsetSum univ fun i _ => ?_).neg
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc n) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ ![eBasis i, eBasis i]
    exact L.integrable_comp hint2
  have hint_g2 : IntegrableOn (fun t => Real.exp (-t) • heat n (α * t) x) (Set.Ioi 0) := by
    refine Integrable.mono' (integrable_exp_neg_Ioi.mul_const (heatConst n)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.smul
        (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_))
      · exact ((continuous_const.mul (continuous_const.mul continuous_id)).continuousOn).rpow_const
          fun t (ht : 0 < t) =>
            Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hα ht)).ne'
      · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div
          (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn
          fun t (ht : 0 < t) => (mul_pos (by norm_num) (mul_pos hα ht)).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h0 := heat_iteratedFDeriv_le hn (mul_pos hα ht) hx.le 0
      simpa using mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
  have hftc : ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
        Real.exp (-t) • heat n (α * t) x) = (0 : ℂ) - 0 := by
    have hlim_eps : Tendsto (fun k : ℕ => ∫ t in Set.Ioi ((1 : ℝ) / (k + 1)),
        ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
          Real.exp (-t) • heat n (α * t) x)) atTop
        (nhds (∫ t in Set.Ioi (0 : ℝ),
          ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
            Real.exp (-t) • heat n (α * t) x))) := by
      have hint := hint_g1.sub hint_g2
      let fn : ℝ → ℂ := fun t =>
        (Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
          Real.exp (-t) • heat n (α * t) x
      have heq_ind : ∀ k : ℕ, ∫ t in Set.Ioi ((1 : ℝ) / ((k : ℝ) + 1)), fn t =
          ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi ((1 : ℝ) / (k + 1))).indicator fn t := fun k => by
        rw [← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioi,
          Set.indicator_indicator,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) by positivity))]
      have hfn_eq : (fun k : ℕ => ∫ t in Set.Ioi ((1 : ℝ) / (k + 1)), fn t) =
          (fun k : ℕ => ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi ((1 : ℝ) / ((k : ℝ) + 1))) fn t) := by
        ext k; exact heq_ind k
      rw [hfn_eq]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖fn t‖)
        (fun k => hint.aestronglyMeasurable.indicator measurableSet_Ioi) hint.norm
        (fun k => Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self fn t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((k : ℝ) + 1) < t :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ht)
      exact tendsto_const_nhds.congr'
        (hev.mono fun k hk => (Set.indicator_of_mem (Set.mem_Ioi.mpr hk) fn).symm)
    have heval : ∀ k : ℕ, ∫ t in Set.Ioi ((1 : ℝ) / (k + 1)),
        ((Real.exp (-t) : ℂ) * deriv (fun s : ℝ => heat n (α * s) x) t -
          Real.exp (-t) • heat n (α * t) x) = 0 - g ((1 : ℝ) / (k + 1)) := fun k =>
      by
      have hposk : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      exact integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t (ht : t ∈ Set.Ici ((1 : ℝ) / ((k : ℝ) + 1))) => hg_deriv t (lt_of_lt_of_le hposk ht))
        ((hint_g1.sub hint_g2).mono_set (Set.Ioi_subset_Ioi hposk.le)) hginf
    have hg0_seq : Tendsto (fun k : ℕ => (0 : ℂ) - g ((1 : ℝ) / ((k : ℝ) + 1)))
        atTop (nhds (0 - 0)) :=
      tendsto_const_nhds.sub (hg0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Filter.Eventually.of_forall fun k : ℕ =>
          show (1 : ℝ) / ((k : ℝ) + 1) ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity))))
    exact tendsto_nhds_unique hlim_eps (hg0_seq.congr fun k => (heval k).symm)
  rw [integral_sub hint_g1 hint_g2, sub_self, sub_eq_zero] at hftc
  exact hftc

lemma yukawa_iter_negLap {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (m : ℕ)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    (negLap)^[m] (yukawa n α) x = (-((α⁻¹ : ℝ) : ℂ)) ^ m * yukawa n α x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hloc : (negLap)^[m] (yukawa n α) =ᶠ[nhds x]
        fun y => (-((α⁻¹ : ℝ) : ℂ)) ^ m * yukawa n α y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact ih hy
    have hlap_eq : negLap ((negLap)^[m] (yukawa n α)) x =
        negLap (fun y => (-((α⁻¹ : ℝ) : ℂ)) ^ m * yukawa n α y) x := by
      simp only [negLap, (hloc.iteratedFDeriv ℝ 2).self_of_nhds]
    have hcd : ContDiffAt ℝ ∞ (yukawa n α) x :=
      (yukawa_contDiffOn hn hα).contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
    have hsmul : negLap (fun y => (-((α⁻¹ : ℝ) : ℂ)) ^ m * yukawa n α y) x =
        (-((α⁻¹ : ℝ) : ℂ)) ^ m * negLap (yukawa n α) x := by
      let c : ℂ := (-((α⁻¹ : ℝ) : ℂ)) ^ m
      have hcd2 : ContDiffAt ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (yukawa n α) x :=
        hcd.of_le (WithTop.coe_le_coe.mpr le_top)
      have hsm : iteratedFDeriv ℝ 2 (fun y => c • yukawa n α y) x =
          c • iteratedFDeriv ℝ 2 (yukawa n α) x :=
        iteratedFDeriv_const_smul_apply' (i := 2) hcd2
      have hpt : ∀ i : Fin n,
          iteratedFDeriv ℝ 2 (fun y => c * yukawa n α y) x ![eBasis i, eBasis i] =
          c * iteratedFDeriv ℝ 2 (yukawa n α) x ![eBasis i, eBasis i] := fun i => by
        change iteratedFDeriv ℝ 2 (fun y => c • yukawa n α y) x ![eBasis i, eBasis i] = _
        rw [hsm]; rfl
      simp only [negLap]; simp_rw [show ∀ i : Fin n,
        iteratedFDeriv ℝ 2 (fun y => (-((α⁻¹ : ℝ) : ℂ)) ^ m * yukawa n α y) x ![eBasis i, eBasis i] =
        c * iteratedFDeriv ℝ 2 (yukawa n α) x ![eBasis i, eBasis i] from hpt, ← mul_sum]
      simp [c]
    rw [hlap_eq, hsmul, yukawa_negLap hn hα hx, pow_succ]; ring

lemma yukawa_eq_fourier_limit {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    Tendsto (fun k : ℕ => ∫ ξ : Euc n, cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x ξ) *
        ((Real.exp (-4 * Real.pi ^ 2 * (1 / ((k : ℝ) + 1)) * ‖ξ‖ ^ 2) /
          (1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) : ℝ) : ℂ))
      atTop (nhds (yukawa n α x)) := by
  have heval : ∀ ε : ℝ, 0 < ε →
      ∫ ξ : Euc n, cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x ξ) *
        ((Real.exp (-4 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) /
          (1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (α * t + ε) x := by
    intro ε hε
    let μt := volume.restrict (Set.Ioi (0 : ℝ))
    let F : Euc n × ℝ → ℂ := fun p =>
      cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x p.1) *
        ((Real.exp (-p.2) * Real.exp (-4 * Real.pi ^ 2 * (α * p.2 + ε) * ‖p.1‖ ^ 2) : ℝ) : ℂ)
    have hF_int : Integrable F (volume.prod μt) := by
      have hg : Integrable (fun ξ : Euc n => Real.exp (-(4 * Real.pi ^ 2 * ε) * ‖ξ‖ ^ 2)) := by
        have hb0 : 0 < (((4 * Real.pi ^ 2 * ε : ℝ) : ℂ)).re := by
          rw [ofReal_re]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hε
        have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc n) hb0 0 0
        refine hc.norm.congr (Filter.Eventually.of_forall fun ξ => ?_)
        have hex : (-(((4 * Real.pi ^ 2 * ε : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 +
            0 * (@inner ℝ (Euc n) _ 0 ξ : ℂ)) =
            ((-(4 * Real.pi ^ 2 * ε) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        dsimp only; rw [hex, Complex.norm_exp, ofReal_re]
      refine Integrable.mono' (hg.mul_prod integrable_exp_neg_Ioi) ?_ ?_
      · refine Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop)
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p (ht : 0 < p.2)
        have hnorm1 : ‖cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x p.1)‖ = 1 := by
          rw [show (2 : ℂ) * Real.pi * I * @inner ℝ (Euc n) _ x p.1 =
            ((2 * Real.pi * @inner ℝ (Euc n) _ x p.1 : ℝ) : ℂ) * I from by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        simp only [F, norm_mul, hnorm1, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [mul_comm (Real.exp (-p.2))]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        have : 0 ≤ 4 * Real.pi ^ 2 * (α * p.2) * ‖p.1‖ ^ 2 := by positivity
        linarith
    have hLHS : ∀ ξ : Euc n, ∫ t, F (ξ, t) ∂μt =
        cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x ξ) *
          ((Real.exp (-4 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) /
            (1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) : ℝ) : ℂ) := fun ξ => by
      have heq : (fun t : ℝ => F (ξ, t)) = fun t =>
          (cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x ξ) *
            (Real.exp (-4 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) : ℂ)) *
          ((Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) * t) : ℝ) : ℂ) := by
        ext t; simp only [F]
        have hr : Real.exp (-t) * Real.exp (-4 * Real.pi ^ 2 * (α * t + ε) * ‖ξ‖ ^ 2) =
            Real.exp (-4 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) *
              Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hr, Complex.ofReal_mul, ← mul_assoc]
      simp_rw [heq, integral_const_mul]
      rw [show ∫ a : ℝ, ((Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) * a) : ℝ) : ℂ) ∂μt =
        ((∫ a : ℝ, Real.exp (-(1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) * a) ∂μt : ℝ) : ℂ) from
        integral_ofReal]
      have hint := integral_exp_neg_mul_Ioi
        (b := 1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) (by positivity)
      rw [hint, Complex.ofReal_div, Complex.ofReal_inv]; ring
    have hRHS : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ξ : Euc n, F (ξ, t) =
        Real.exp (-t) • heat n (α * t + ε) x := fun t (ht : 0 < t) => by
      let u := α * t + ε
      have hu : 0 < u := by positivity
      let b : ℂ := ((4 * Real.pi ^ 2 * u : ℝ) : ℂ)
      have hb : 0 < b.re := by
        simp only [b, ofReal_re]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hu
      have hfg := fourier_gaussian_innerProductSpace (V := Euc n) hb (-x)
      rw [Real.fourier_eq] at hfg
      have hcongr : ∫ ξ : Euc n, F (ξ, t) =
          (Real.exp (-t) : ℂ) *
            ∫ v : Euc n, cexp (↑(-2 * Real.pi * @inner ℝ (Euc n) _ v (-x)) * I) *
              cexp (-b * (‖v‖ : ℂ) ^ 2) := by
        rw [← integral_const_mul]; congr 1; ext v
        simp only [F, b, u, Complex.ofReal_mul, Complex.ofReal_exp, inner_neg_right,
          real_inner_comm v x]
        push_cast; ring_nf
      rw [hcongr]
      have hfg' : ∫ v : Euc n, cexp (↑(-2 * Real.pi * @inner ℝ (Euc n) _ v (-x)) * I) *
            cexp (-b * (‖v‖ : ℂ) ^ 2) =
          (↑Real.pi / b) ^ ((Module.finrank ℝ (Euc n) : ℂ) / 2) *
            cexp (-↑Real.pi ^ 2 * (‖-x‖ : ℂ) ^ 2 / b) := by
        rw [← hfg]; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only; rw [Circle.smul_def, Real.fourierChar_apply]
        congr 2; push_cast; ring
      rw [hfg', finrank_euclideanSpace, Fintype.card_fin, norm_neg, Complex.real_smul, heat]
      congr 1
      have hpi_b : (↑Real.pi : ℂ) / b = (((4 * Real.pi * u)⁻¹ : ℝ) : ℂ) := by
        simp only [b]; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        field_simp [hpi, huC]
      have hpow : ((↑Real.pi : ℂ) / b) ^ ((n : ℂ) / 2) =
          (((4 * Real.pi * u) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
        have hcast : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hpi_b, hcast, ← Complex.ofReal_cpow (by positivity)]
        congr 1
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
      have hexp : cexp (-↑Real.pi ^ 2 * (‖x‖ : ℂ) ^ 2 / b) =
          ((Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1
        simp only [b]; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        field_simp [hpi, huC]
      rw [hpow, hexp, Complex.ofReal_mul]
    calc ∫ ξ : Euc n, cexp (2 * Real.pi * I * @inner ℝ (Euc n) _ x ξ) *
          ((Real.exp (-4 * Real.pi ^ 2 * ε * ‖ξ‖ ^ 2) /
            (1 + 4 * Real.pi ^ 2 * α * ‖ξ‖ ^ 2) : ℝ) : ℂ)
        = ∫ ξ : Euc n, ∫ t, F (ξ, t) ∂μt := by simp_rw [hLHS]
      _ = ∫ t, (∫ ξ : Euc n, F (ξ, t)) ∂μt := integral_integral_swap hF_int
      _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (α * t + ε) x :=
          setIntegral_congr_fun measurableSet_Ioi hRHS
  simp_rw [fun k : ℕ => heval (1 / ((k : ℝ) + 1)) (by positivity)]
  refine tendsto_integral_of_dominated_convergence
    (fun t => Real.exp (-t) * heatConst n) ?_ (integrable_exp_neg_Ioi.mul_const _) ?_ ?_
  · intro k
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.smul
      (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ ?_))
    · exact ((continuous_const.mul ((continuous_const.mul continuous_id).add
        continuous_const)).continuousOn).rpow_const fun t (ht : 0 < t) =>
        Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (add_pos (mul_pos hα ht) (by positivity))).ne'
    · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuous_const.mul ((continuous_const.mul continuous_id).add
          continuous_const)).continuousOn fun t (ht : 0 < t) =>
        (mul_pos (by norm_num) (add_pos (mul_pos hα ht) (by positivity))).ne')
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 := heat_iteratedFDeriv_le hn (by positivity : 0 < α * t + 1 / ((k : ℝ) + 1)) hx.le 0
    simpa using mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hu_lim : Tendsto (fun k : ℕ => α * t + 1 / ((k : ℝ) + 1)) atTop (nhds (α * t)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : ContinuousAt (fun u : ℝ => heat n u x) (α * t) := by
      have hu : 0 < α * t := mul_pos hα ht
      refine Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.mul ?_ ?_)
      · exact ((continuousAt_id.const_mul (4 * Real.pi)).rpow_const (Or.inl (by positivity)))
      · exact Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_id.const_mul 4) (by positivity))
    exact (hc.tendsto.comp hu_lim).const_smul (Real.exp (-t))



/-! ### Section 4: Fundamental solution `ker`, cutoff functions `phiFun`/`psiFun`, and 2-convolution identity -/

def domInt (n : ℕ) (c : ℝ) (r : ℕ) (ξ : Euc n) : ℝ :=
  c ^ (-(r : ℝ) / 2) * ∏ i : Fin n, (1 + c * (ξ i) ^ 2)⁻¹

lemma integrable_inv_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ => (1 + c * s ^ 2)⁻¹) := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h1 : Integrable (fun s : ℝ => (1 + (Real.sqrt c * s) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' hsc
  simpa [mul_pow, Real.sq_sqrt hc.le] using h1

lemma integrable_domInt (n : ℕ) {c : ℝ} (hc : 0 < c) (r : ℕ) :
    Integrable (domInt n c r) := by
  unfold domInt
  refine Integrable.const_mul ?_ _
  have hpi : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, (1 + c * (x i) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (s : ℝ) => (1 + c * s ^ 2)⁻¹)
      fun _ => integrable_inv_one_add_mul_sq hc
  exact (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable hpi

lemma inv_Phi_dom_le {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) {c : ℝ} (hc : 0 < c)
    (r : ℕ) (hca : ∀ j < r + n, c ≤ 4 * Real.pi ^ 2 * a j) (ξ : Euc n) :
    ‖ξ‖ ^ r * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ ≤ domInt n c r ξ := by
  have ht : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hphi := prod_le_Phi ha ht (r + n)
  rw [prod_range_add] at hphi
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h1 : (Real.sqrt c * ‖ξ‖) ^ r ≤
      ∏ j ∈ range r, (1 + a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
    have hpc : (Real.sqrt c * ‖ξ‖) ^ r = ∏ _j ∈ range r, (Real.sqrt c * ‖ξ‖) := by simp
    rw [hpc]
    refine prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
    have hjc := hca j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_add_right r n))
    have hsq : 0 ≤ (1 - Real.sqrt c * ‖ξ‖) ^ 2 := sq_nonneg _
    have hc2 : (Real.sqrt c * ‖ξ‖) ^ 2 = c * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    have hmul : c * ‖ξ‖ ^ 2 ≤ a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
      calc c * ‖ξ‖ ^ 2 ≤ (4 * Real.pi ^ 2 * a j) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hjc (sq_nonneg _)
        _ = a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by ring
    nlinarith [mul_nonneg hsc.le (norm_nonneg ξ)]
  have h2 : ∏ i : Fin n, (1 + c * (ξ i) ^ 2) ≤
      ∏ k ∈ range n, (1 + a (r + k) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => 1 + a (r + k) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))]
    refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    have hic := hca (r + i.1) (Nat.add_lt_add_left i.2 r)
    have hxi : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have hle := PiLp.norm_apply_le ξ i
      rw [Real.norm_eq_abs] at hle
      rw [← sq_abs (ξ i)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have : c * (ξ i) ^ 2 ≤ a (r + i.1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
      calc c * (ξ i) ^ 2 ≤ c * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hxi hc.le
        _ ≤ (4 * Real.pi ^ 2 * a (r + i.1)) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hic (sq_nonneg _)
        _ = a (r + i.1) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by ring
    linarith
  have hprod_pos : 0 < ∏ i : Fin n, (1 + c * (ξ i) ^ 2) := prod_pos fun i _ => by positivity
  have hcomb : (Real.sqrt c) ^ r * ‖ξ‖ ^ r * ∏ i : Fin n, (1 + c * (ξ i) ^ 2) ≤
      Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    rw [← mul_pow]
    exact (mul_le_mul h1 h2 hprod_pos.le
      (prod_nonneg fun j _ => by linarith [mul_nonneg (ha.pos j).le ht])).trans hphi
  have hcr : c ^ (-(r : ℝ) / 2) = ((Real.sqrt c) ^ r)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]
    congr 1; ring
  have hpos_d : 0 < Real.sqrt c ^ r * ∏ i : Fin n, (1 + c * (ξ i) ^ 2) :=
    mul_pos (pow_pos hsc r) hprod_pos
  have hdom_eq : domInt n c r ξ = (Real.sqrt c ^ r * ∏ i : Fin n, (1 + c * (ξ i) ^ 2))⁻¹ := by
    rw [domInt, hcr, Finset.prod_inv_distrib, mul_inv]
  rw [hdom_eq, mul_inv_le_iff₀ (Phi_pos ha ht), inv_mul_eq_div, le_div_iff₀' hpos_d]
  calc Real.sqrt c ^ r * (∏ i : Fin n, (1 + c * (ξ i) ^ 2)) * ‖ξ‖ ^ r
      = Real.sqrt c ^ r * ‖ξ‖ ^ r * ∏ i : Fin n, (1 + c * (ξ i) ^ 2) := by ring
    _ ≤ Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := hcomb

def pw {n : ℕ} (x ξ : Euc n) : ℂ :=
  cexp (2 * Real.pi * I * (@inner ℝ (Euc n) _ x ξ : ℂ))

lemma norm_pw {n : ℕ} (x ξ : Euc n) : ‖pw x ξ‖ = 1 := by
  unfold pw
  rw [show (2 : ℂ) * Real.pi * I * (@inner ℝ (Euc n) _ x ξ : ℂ) =
    ((2 * Real.pi * @inner ℝ (Euc n) _ x ξ : ℝ) : ℂ) * I from by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

def pwLin {n : ℕ} (ξ : Euc n) : Euc n →L[ℝ] ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) • (I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))

lemma pwLin_apply {n : ℕ} (ξ v : Euc n) :
    pwLin ξ v = 2 * Real.pi * I * (@inner ℝ (Euc n) _ v ξ : ℂ) := by
  simp only [pwLin, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm ξ v, smul_eq_mul]
  push_cast; ring

lemma norm_pwLin_le {n : ℕ} (ξ : Euc n) : ‖pwLin ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [pwLin_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
  calc 2 * Real.pi * ‖@inner ℝ (Euc n) _ v ξ‖
      ≤ 2 * Real.pi * (‖v‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm v ξ) (by positivity)
    _ = 2 * Real.pi * ‖ξ‖ * ‖v‖ := by ring

lemma pw_contDiff {n : ℕ} (ξ : Euc n) : ContDiff ℝ ∞ (fun x => pw x ξ) := by
  have heq : (fun x => pw x ξ) = fun x => cexp (pwLin ξ x) := by
    ext x; simp [pw, pwLin_apply]
  rw [heq]; exact Complex.contDiff_exp.comp (pwLin ξ).contDiff

def pwMulti {n : ℕ} (ξ : Euc n) (r : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => Euc n) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℂ).compContinuousLinearMap (fun _ => pwLin ξ)

lemma pw_hasFDerivAt {n : ℕ} (ξ x : Euc n) :
    HasFDerivAt (fun y => pw y ξ) (pw x ξ • pwLin ξ) x := by
  have heq : (fun y => pw y ξ) = Complex.exp ∘ pwLin ξ := by ext y; simp [pw, pwLin_apply]
  have he : HasFDerivAt Complex.exp
      ((1 : ℂ →L[ℂ] ℂ).smulRight (cexp (pwLin ξ x)) |>.restrictScalars ℝ) (pwLin ξ x) :=
    (Complex.hasDerivAt_exp (pwLin ξ x)).hasFDerivAt.restrictScalars ℝ
  have h1 := he.comp x (pwLin ξ).hasFDerivAt
  rw [heq]; refine h1.congr_fderiv ?_; ext v; simp [pw, pwLin_apply, mul_comm]

lemma pw_iteratedFDeriv {n : ℕ} (ξ : Euc n) (r : ℕ) (x : Euc n) :
    iteratedFDeriv ℝ r (fun y => pw y ξ) x = pw x ξ • pwMulti ξ r := by
  induction r generalizing x with
  | zero => ext v; simp [pwMulti]
  | succ r ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, funext ih]
    have hd : HasFDerivAt (fun y => pw y ξ • pwMulti ξ r)
        ((pw x ξ • pwLin ξ).smulRight (pwMulti ξ r)) x :=
      (pw_hasFDerivAt ξ x).smul_const (pwMulti ξ r)
    rw [hd.fderiv]
    ext v
    simp only [continuousMultilinearCurryLeftEquiv_symm_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, pwMulti,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ, Fin.tail_def, smul_eq_mul]
    ring

lemma continuous_pwMulti {n : ℕ} (r : ℕ) :
    Continuous (fun ξ : Euc n => pwMulti ξ r) := by
  have hclm : Continuous (fun ξ : Euc n => pwLin ξ) := by
    have h0 : Continuous (fun ξ : Euc n => Complex.ofRealCLM.comp (innerSL ℝ ξ)) :=
      (ContinuousLinearMap.compL ℝ (Euc n) ℝ ℂ Complex.ofRealCLM).continuous.comp
        (innerSL ℝ (E := Euc n)).continuous
    exact (h0.const_smul (I : ℂ)).const_smul (((2 * Real.pi : ℝ) : ℂ))
  induction r with
  | zero =>
    have : (fun ξ : Euc n => pwMulti ξ 0) =
        fun _ => (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℂ).compContinuousLinearMap
          (fun _ => (0 : Euc n →L[ℝ] ℂ)) := by
      ext ξ v; simp [pwMulti]
    rw [this]; exact continuous_const
  | succ r ih =>
    let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => Euc n) ℂ).symm
    let smL := ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n [×r]→L[ℝ] ℂ)
    have hre : Continuous (fun ξ : Euc n => Complex.reCLM.comp (pwLin ξ)) :=
      (ContinuousLinearMap.compL ℝ (Euc n) ℂ ℝ Complex.reCLM).continuous.comp hclm
    have him : Continuous (fun ξ : Euc n => Complex.imCLM.comp (pwLin ξ)) :=
      (ContinuousLinearMap.compL ℝ (Euc n) ℂ ℝ Complex.imCLM).continuous.comp hclm
    have hsm : Continuous (fun ξ : Euc n =>
        (smL (Complex.reCLM.comp (pwLin ξ))) (pwMulti ξ r) +
        (smL (Complex.imCLM.comp (pwLin ξ))) ((I : ℂ) • pwMulti ξ r)) :=
      ((smL.continuous.comp hre).clm_apply ih).add
        ((smL.continuous.comp him).clm_apply (ih.const_smul (I : ℂ)))
    refine (eL.continuous.comp hsm).congr fun ξ => ?_
    ext v
    change (((pwLin ξ (v 0)).re • pwMulti ξ r) (Fin.tail v)) +
        (((pwLin ξ (v 0)).im • ((I : ℂ) • pwMulti ξ r)) (Fin.tail v)) = pwMulti ξ (r + 1) v
    simp only [smul_apply, pwMulti, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ, Fin.tail_def,
      Complex.real_smul, smul_eq_mul]
    have hri : ((pwLin ξ (v 0)).re : ℂ) + ((pwLin ξ (v 0)).im : ℂ) * I = pwLin ξ (v 0) :=
      Complex.re_add_im (pwLin ξ (v 0))
    linear_combination (∏ j : Fin r, pwLin ξ (v j.succ)) * hri

lemma norm_pw_iteratedFDeriv_le {n : ℕ} (ξ : Euc n) (r : ℕ) (x : Euc n) :
    ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ ≤ (2 * Real.pi) ^ r * ‖ξ‖ ^ r := by
  rw [pw_iteratedFDeriv, norm_smul, norm_pw, one_mul]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  simp only [pwMulti, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Complex.norm_prod]
  calc ∏ i : Fin r, ‖pwLin ξ (v i)‖
      ≤ ∏ i : Fin r, (2 * Real.pi * ‖ξ‖ * ‖v i‖) :=
        prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
          (ContinuousLinearMap.le_opNorm (pwLin ξ) (v i)).trans
            (mul_le_mul_of_nonneg_right (norm_pwLin_le ξ) (norm_nonneg _))
    _ = (2 * Real.pi) ^ r * ‖ξ‖ ^ r * ∏ i : Fin r, ‖v i‖ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow]

lemma pw_negLap {n : ℕ} (ξ x : Euc n) :
    negLap (fun y => pw y ξ) x = ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * pw x ξ := by
  simp only [negLap, pw_iteratedFDeriv, smul_apply, pwMulti,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  have hterm : ∀ i : Fin n, pw x ξ * (∏ k : Fin 2, pwLin ξ (![eBasis i, eBasis i] k)) =
      -(((4 * Real.pi ^ 2 * (ξ i) ^ 2 : ℝ) : ℂ) * pw x ξ) := fun i => by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pwLin_apply, eBasis,
      EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real]
    have hI : (I : ℂ) ^ 2 = -1 := I_sq
    push_cast; linear_combination pw x ξ * (4 * (Real.pi : ℂ) ^ 2 * (ξ i : ℂ) ^ 2) * hI
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, sum_neg_distrib, neg_neg, ← sum_mul,
    ← Complex.ofReal_sum, ← mul_sum]
  congr 2
  simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]

def ker (n : ℕ) (a : ℕ → ℝ) (x : Euc n) : ℂ :=
  ∫ ξ : Euc n, (((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * pw x ξ

lemma min_coeff_pos {a : ℕ → ℝ} (ha : GoodSeq a) (N : ℕ) :
    ∃ c > (0 : ℝ), ∀ j < N, c ≤ 4 * Real.pi ^ 2 * a j :=
  ⟨2 * Real.pi ^ 2 * a N, mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (ha.pos N),
    fun j hj => by
      have := ha.lt_of_lt hj
      nlinarith [sq_pos_of_pos Real.pi_pos, ha.pos N]⟩

lemma continuous_Phi {a : ℕ → ℝ} (ha : GoodSeq a) :
    Continuous (fun t : ℝ => Phi a (4 * Real.pi ^ 2 * t ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro t0
  let R : ℝ := |t0| + 1
  have hlim : TendstoUniformlyOn
      (fun M (t : ℝ) => ∏ j ∈ range M, (1 + a j * (4 * Real.pi ^ 2 * t ^ 2)))
      (fun t : ℝ => Phi a (4 * Real.pi ^ 2 * t ^ 2)) atTop (Metric.ball t0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let T : ℝ := 4 * Real.pi ^ 2 * R ^ 2
    have hT : 0 ≤ T := by positivity
    have hexp_lim : Tendsto (fun M : ℕ => Real.exp T * (Real.exp (T * (1 / 4 : ℝ) ^ M) - 1))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun M : ℕ => T * (1 / 4 : ℝ) ^ M) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)).const_mul T
      have h1 : Tendsto (fun M : ℕ => Real.exp (T * (1 / 4 : ℝ) ^ M) - 1) atTop (nhds 0) := by
        simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h1.const_mul (Real.exp T)
    filter_upwards [hexp_lim.eventually (gt_mem_nhds hε)] with M hM t ht
    have htR : |t| ≤ R := by
      have := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at this
      have h1 := abs_sub_abs_le_abs_sub t t0
      dsimp [R]; linarith
    have hs : 4 * Real.pi ^ 2 * t ^ 2 ≤ T := by
      dsimp [T]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) htR 2
    have hs0 : 0 ≤ 4 * Real.pi ^ 2 * t ^ 2 := by positivity
    rw [Real.dist_eq, ← Phi_split ha (4 * Real.pi ^ 2 * t ^ 2) M]
    set P := ∏ j ∈ range M, (1 + a j * (4 * Real.pi ^ 2 * t ^ 2))
    set Q := ∏' k, (1 + a (k + M) * (4 * Real.pi ^ 2 * t ^ 2))
    have hP0 : 0 ≤ P := prod_nonneg fun j _ => by linarith [mul_nonneg (ha.pos j).le hs0]
    have hQ1 : 1 ≤ Q := tail_Phi_ge_one ha hs0 M
    have hPle : P ≤ Real.exp T := by
      have hphi0 : Phi a (4 * Real.pi ^ 2 * t ^ 2) ≤ Real.exp (4 * Real.pi ^ 2 * t ^ 2) := by
        have hsp := Phi_split ha (4 * Real.pi ^ 2 * t ^ 2) 0
        simp only [prod_range_zero, one_mul, add_zero] at hsp
        rw [← hsp]
        simpa using tail_Phi_le_exp ha hs0 0
      exact (prod_le_Phi ha hs0 M).trans (hphi0.trans (Real.exp_le_exp.mpr hs))
    have hQle : Q ≤ Real.exp (T * (1 / 4 : ℝ) ^ M) :=
      (tail_Phi_le_exp ha hs0 M).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (by positivity)))
    rw [show P * Q - P = P * (Q - 1) from by ring,
      abs_of_nonneg (mul_nonneg hP0 (by linarith))]
    exact lt_of_le_of_lt (mul_le_mul hPle (by linarith) (by linarith) (Real.exp_pos _).le) hM
  exact (hlim.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun M =>
    (continuous_finsetProd (range M) fun j _ =>
      continuous_const.add (continuous_const.mul (continuous_const.mul
        (continuous_id.pow 2)))).continuousOn))).continuousAt
    (Metric.ball_mem_nhds t0 zero_lt_one)

lemma ker_iteratedFDeriv {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) (r : ℕ) :
    (∀ x : Euc n, iteratedFDeriv ℝ r (ker n a) x =
      ∫ ξ : Euc n, ((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
        iteratedFDeriv ℝ r (fun y => pw y ξ) x) ∧
    (∀ x : Euc n, DifferentiableAt ℝ (iteratedFDeriv ℝ r (ker n a)) x) := by
  have hphi_cont : Continuous (fun ξ : Euc n => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) :=
    ((continuous_Phi ha).comp continuous_norm).inv₀
      fun ξ => (Phi_pos ha (by positivity)).ne'
  have hmeas : ∀ (k : ℕ) (x : Euc n), AEStronglyMeasurable
      (fun ξ : Euc n => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ k (fun y => pw y ξ) x) volume := fun k x => by
    refine Continuous.aestronglyMeasurable (hphi_cont.smul ?_)
    have heq : (fun ξ : Euc n => iteratedFDeriv ℝ k (fun y => pw y ξ) x) =
        fun ξ => pw x ξ • pwMulti ξ k := funext fun ξ => pw_iteratedFDeriv ξ k x
    rw [heq]
    refine Continuous.smul (f := fun ξ : Euc n => pw x ξ)
      (g := fun ξ : Euc n => pwMulti ξ k) ?_ ?_
    · unfold pw
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    · exact continuous_pwMulti _
  have hint_k : ∀ (k : ℕ) (x : Euc n), Integrable
      (fun ξ : Euc n => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ k (fun y => pw y ξ) x) := fun k x => by
    obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (k + n)
    refine Integrable.mono' ((integrable_domInt n hc k).const_mul ((2 * Real.pi) ^ k))
      (hmeas k x) (Filter.Eventually.of_forall fun ξ => ?_)
    have hp : 0 ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
      inv_nonneg.mpr (Phi_pos ha (by positivity)).le
    rw [norm_smul, Real.norm_of_nonneg hp]
    calc (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ‖iteratedFDeriv ℝ k (fun y => pw y ξ) x‖
        ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ((2 * Real.pi) ^ k * ‖ξ‖ ^ k) :=
          mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ k x) hp
      _ = (2 * Real.pi) ^ k * (‖ξ‖ ^ k * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by ring
      _ ≤ (2 * Real.pi) ^ k * domInt n c k ξ :=
          mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc k hca ξ) (by positivity)
  have hstep : ∀ (k : ℕ) (x : Euc n), HasFDerivAt
      (fun y => ∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ k (fun z => pw z ξ) y)
      (∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        fderiv ℝ (iteratedFDeriv ℝ k (fun z => pw z ξ)) x) x := fun k x => by
    obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (k + 1 + n)
    let eL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => Euc n) ℂ).toContinuousLinearEquiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (s := Set.univ)
      (F := fun y ξ => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ k (fun z => pw z ξ) y)
      (F' := fun y ξ => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        fderiv ℝ (iteratedFDeriv ℝ k (fun z => pw z ξ)) y)
      (bound := fun ξ => (2 * Real.pi) ^ (k + 1) * domInt n c (k + 1) ξ)
      Filter.univ_mem (Filter.Eventually.of_forall fun y => hmeas k y) (hint_k k x) ?_ ?_
      ((integrable_domInt n hc (k + 1)).const_mul _) ?_
    · exact (eL.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
        (hmeas (k + 1) x)).congr (Filter.Eventually.of_forall fun ξ => by
          exact curry_smul_iteratedFDeriv_succ _ _ _)
    · refine Filter.Eventually.of_forall fun ξ y _ => ?_
      have hp : 0 ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
        inv_nonneg.mpr (Phi_pos ha (by positivity)).le
      rw [norm_smul, Real.norm_of_nonneg hp, norm_fderiv_iteratedFDeriv]
      calc (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ *
            ‖iteratedFDeriv ℝ (k + 1) (fun z => pw z ξ) y‖
          ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ((2 * Real.pi) ^ (k + 1) * ‖ξ‖ ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ (k + 1) y) hp
        _ = (2 * Real.pi) ^ (k + 1) * (‖ξ‖ ^ (k + 1) * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by
            ring
        _ ≤ (2 * Real.pi) ^ (k + 1) * domInt n c (k + 1) ξ :=
            mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc (k + 1) hca ξ) (by positivity)
    · refine Filter.Eventually.of_forall fun ξ y _ => ?_
      exact (((pw_contDiff ξ).contDiffAt.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := k)
        (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero).hasFDerivAt.const_smul
        (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹
  induction r with
  | zero =>
    have heq : ∀ x : Euc n, iteratedFDeriv ℝ 0 (ker n a) x =
        ∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
          iteratedFDeriv ℝ 0 (fun y => pw y ξ) x := fun x => by
      let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hint0 : Integrable (fun ξ : Euc n => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • pw x ξ) :=
        ((continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
          (hint_k 0 x))
      have hker : ker n a x = ∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • pw x ξ := by
        simp [ker, Complex.real_smul]
      change L (ker n a x) = ∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • L (pw x ξ)
      rw [hker, ← ContinuousLinearMap.integral_comp_comm L hint0]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => map_smul L _ _)
    exact ⟨heq, fun x => ((hstep 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)).differentiableAt⟩
  | succ r ih =>
    have heq : ∀ x : Euc n, iteratedFDeriv ℝ (r + 1) (ker n a) x =
        ∫ ξ : Euc n, (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
          iteratedFDeriv ℝ (r + 1) (fun y => pw y ξ) x := fun x => by
      have hfd := ((hstep r x).congr_of_eventuallyEq (Filter.Eventually.of_forall ih.1)).fderiv
      let eL := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
      have h1 : iteratedFDeriv ℝ (r + 1) (ker n a) x =
          eL (fderiv ℝ (iteratedFDeriv ℝ r (ker n a)) x) := by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (r + 1 + n)
      rw [h1, hfd]
      exact curry_fderiv_integral (g0 := fun ξ y => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • iteratedFDeriv ℝ r (fun z => pw z ξ) y)
        (g := fun ξ y => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • iteratedFDeriv ℝ (r + 1) (fun z => pw z ξ) y)
        zero_lt_one (hstep r x) (fun y _ => hint_k r y)
        (hmeas (r + 1) x) ((integrable_domInt n hc (r + 1)).const_mul ((2 * Real.pi) ^ (r + 1)))
        (Filter.Eventually.of_forall fun ξ y _ => by
          have hp : 0 ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
            inv_nonneg.mpr (Phi_pos ha (by positivity)).le
          rw [norm_smul, Real.norm_of_nonneg hp]
          calc (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ *
                ‖iteratedFDeriv ℝ (r + 1) (fun z => pw z ξ) y‖
              ≤ (2 * Real.pi) ^ (r + 1) *
                  (‖ξ‖ ^ (r + 1) * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by
                have := mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ (r + 1) y) hp
                linarith
            _ ≤ (2 * Real.pi) ^ (r + 1) * domInt n c (r + 1) ξ :=
                mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc (r + 1) hca ξ) (by positivity))
        (Filter.Eventually.of_forall fun ξ y _ => by
          have hd : HasFDerivAt
              (fun z => (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • iteratedFDeriv ℝ r (fun u => pw u ξ) z)
              ((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ • fderiv ℝ (iteratedFDeriv ℝ r (fun u => pw u ξ)) y) y :=
            ((((pw_contDiff ξ).contDiffAt (x := y)).iteratedFDeriv_right (m := (1 : ℕ∞))
              (le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.add_lt_top.mpr
                ⟨ENat.natCast_lt_top 1, ENat.natCast_lt_top r⟩)))).differentiableAt
              one_ne_zero).hasFDerivAt.const_smul (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹
          rwa [← curry_smul_iteratedFDeriv_succ] at hd)
    exact ⟨heq, fun x => ((hstep (r + 1) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)).differentiableAt⟩

lemma ker_contDiff {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) : ContDiff ℝ ∞ (ker n a) := by
  rw [contDiff_infty]; intro m
  exact contDiff_of_differentiable_iteratedFDeriv
    fun k _ => (ker_iteratedFDeriv ha k).2

lemma ker_weight_iteratedFDeriv {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) (m r : ℕ) :
    let w : Euc n → ℝ := fun ξ => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m *
      (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹
    (∀ x : Euc n, iteratedFDeriv ℝ r (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ) x =
      ∫ ξ : Euc n, w ξ • iteratedFDeriv ℝ r (fun y => pw y ξ) x) ∧
    (∀ x : Euc n, DifferentiableAt ℝ
      (iteratedFDeriv ℝ r (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ)) x) := by
  intro w
  have hw_nn : ∀ ξ, 0 ≤ w ξ := fun ξ =>
    mul_nonneg (by positivity) (inv_nonneg.mpr (Phi_pos ha (by positivity)).le)
  have hmeas : ∀ (k : ℕ) (x : Euc n), AEStronglyMeasurable
      (fun ξ : Euc n => w ξ • iteratedFDeriv ℝ k (fun y => pw y ξ) x) volume := fun k x => by
    simp_rw [pw_iteratedFDeriv]
    have hcw : Continuous w := ((continuous_const.mul (continuous_norm.pow 2)).pow m).mul
      (((continuous_Phi ha).comp continuous_norm).inv₀ fun ξ => (Phi_pos ha (by positivity)).ne')
    have hcpw : Continuous (fun ξ : Euc n => pw x ξ) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    exact (hcw.smul (hcpw.smul (continuous_pwMulti k))).aestronglyMeasurable
  have hbound : ∀ (k : ℕ) {c : ℝ} (hc : 0 < c),
      (∀ j < 2 * m + k + n, c ≤ 4 * Real.pi ^ 2 * a j) →
      ∀ (ξ y : Euc n), ‖w ξ • iteratedFDeriv ℝ k (fun z => pw z ξ) y‖ ≤
        (2 * Real.pi) ^ (2 * m + k) * domInt n c (2 * m + k) ξ := fun k {c} hc hca ξ y => by
    rw [norm_smul, Real.norm_of_nonneg (hw_nn ξ)]
    calc w ξ * ‖iteratedFDeriv ℝ k (fun z => pw z ξ) y‖
        ≤ w ξ * ((2 * Real.pi) ^ k * ‖ξ‖ ^ k) :=
          mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ k y) (hw_nn ξ)
      _ = (2 * Real.pi) ^ (2 * m + k) *
          (‖ξ‖ ^ (2 * m + k) * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by
          simp only [w]; rw [pow_add, pow_add, pow_mul, pow_mul]; ring
      _ ≤ (2 * Real.pi) ^ (2 * m + k) * domInt n c (2 * m + k) ξ :=
          mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc (2 * m + k) hca ξ) (by positivity)
  have hint_k : ∀ (k : ℕ) (x : Euc n), Integrable
      (fun ξ : Euc n => w ξ • iteratedFDeriv ℝ k (fun y => pw y ξ) x) := fun k x => by
    obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + k + n)
    exact Integrable.mono' ((integrable_domInt n hc (2 * m + k)).const_mul _) (hmeas k x)
      (Filter.Eventually.of_forall fun ξ => hbound k hc hca ξ x)
  have hstep : ∀ (k : ℕ) (x : Euc n), HasFDerivAt
      (fun y => ∫ ξ : Euc n, w ξ • iteratedFDeriv ℝ k (fun z => pw z ξ) y)
      (∫ ξ : Euc n, w ξ • fderiv ℝ (iteratedFDeriv ℝ k (fun z => pw z ξ)) x) x := fun k x => by
    obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + (k + 1) + n)
    let eL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => Euc n) ℂ).toContinuousLinearEquiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (F' := fun y ξ => w ξ • fderiv ℝ (iteratedFDeriv ℝ k (fun z => pw z ξ)) y)
      (bound := fun ξ => (2 * Real.pi) ^ (2 * m + (k + 1)) * domInt n c (2 * m + (k + 1)) ξ)
      Filter.univ_mem (Filter.Eventually.of_forall fun y => hmeas k y) (hint_k k x)
      ((eL.toContinuousLinearMap.continuous.comp_aestronglyMeasurable (hmeas (k + 1) x)).congr
        (Filter.Eventually.of_forall fun ξ => by
          exact curry_smul_iteratedFDeriv_succ _ _ _))
      (Filter.Eventually.of_forall fun ξ y _ => by
        have := hbound (k + 1) hc hca ξ y
        rwa [norm_smul, norm_fderiv_iteratedFDeriv, ← norm_smul])
      ((integrable_domInt n hc (2 * m + (k + 1))).const_mul _)
      (Filter.Eventually.of_forall fun ξ y _ =>
        (((pw_contDiff ξ).contDiffAt.iteratedFDeriv_right (m := (1 : ℕ∞))
          (le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.add_lt_top.mpr
            ⟨ENat.natCast_lt_top 1, ENat.natCast_lt_top k⟩)))).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (w ξ))
  induction r with
  | zero =>
    have heq0 : ∀ x : Euc n,
        iteratedFDeriv ℝ 0 (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ) x =
        ∫ ξ : Euc n, w ξ • iteratedFDeriv ℝ 0 (fun y => pw y ξ) x := fun x => by
      let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hcw : Continuous w := ((continuous_const.mul (continuous_norm.pow 2)).pow m).mul
        (((continuous_Phi ha).comp continuous_norm).inv₀ fun ξ => (Phi_pos ha (by positivity)).ne')
      have hcpw : Continuous (fun ξ : Euc n => pw x ξ) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
      obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + 0 + n)
      have hint0 : Integrable (fun ξ : Euc n => ((w ξ : ℝ) : ℂ) * pw x ξ) :=
        Integrable.mono' ((integrable_domInt n hc (2 * m + 0)).const_mul ((2 * Real.pi) ^ (2 * m + 0)))
          ((Complex.continuous_ofReal.comp hcw).mul hcpw).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by
            rw [norm_ofReal_mul_eq_smul_zero]; exact hbound 0 hc hca ξ x)
      change L (∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw x ξ) = _
      rw [← L.integral_comp_comm hint0]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change L ((w ξ) • pw x ξ) = (w ξ) • L (pw x ξ); exact map_smul L _ _)
    exact ⟨heq0, fun x => ((hstep 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq0)).differentiableAt⟩
  | succ r ih =>
    have heq : ∀ x : Euc n,
        iteratedFDeriv ℝ (r + 1) (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ) x =
        ∫ ξ : Euc n, w ξ • iteratedFDeriv ℝ (r + 1) (fun y => pw y ξ) x := fun x => by
      have hfd := ((hstep r x).congr_of_eventuallyEq (Filter.Eventually.of_forall ih.1)).fderiv
      let eL := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
      obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + (r + 1) + n)
      have h1 : iteratedFDeriv ℝ (r + 1) (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ) x =
          eL (fderiv ℝ (iteratedFDeriv ℝ r (fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ)) x) := by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      rw [h1, hfd]
      exact curry_fderiv_integral (g0 := fun ξ y => w ξ • iteratedFDeriv ℝ r (fun z => pw z ξ) y)
        (g := fun ξ y => w ξ • iteratedFDeriv ℝ (r + 1) (fun z => pw z ξ) y)
        zero_lt_one (hstep r x) (fun y _ => hint_k r y)
        (hmeas (r + 1) x)
        ((integrable_domInt n hc (2 * m + (r + 1))).const_mul ((2 * Real.pi) ^ (2 * m + (r + 1))))
        (Filter.Eventually.of_forall fun ξ y _ => hbound (r + 1) hc hca ξ y)
        (Filter.Eventually.of_forall fun ξ y _ => by
          have hd : HasFDerivAt
              (fun z => w ξ • iteratedFDeriv ℝ r (fun u => pw u ξ) z)
              (w ξ • fderiv ℝ (iteratedFDeriv ℝ r (fun u => pw u ξ)) y) y :=
            ((((pw_contDiff ξ).contDiffAt (x := y)).iteratedFDeriv_right (m := (1 : ℕ∞))
              (le_of_lt (WithTop.coe_lt_coe.mpr (WithTop.add_lt_top.mpr
                ⟨ENat.natCast_lt_top 1, ENat.natCast_lt_top r⟩)))).differentiableAt
              one_ne_zero).hasFDerivAt.const_smul (w ξ)
          rwa [← curry_smul_iteratedFDeriv_succ] at hd)
    exact ⟨heq, fun x => ((hstep (r + 1) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)).differentiableAt⟩

lemma ker_iter_negLap {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) (m : ℕ) (x : Euc n) :
    (negLap)^[m] (ker n a) x =
      ∫ ξ : Euc n, (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m *
        (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * pw x ξ := by
  induction m generalizing x with
  | zero => simp [ker]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let w : Euc n → ℝ := fun ξ => (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m *
      (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹
    have hfn : (negLap)^[m] (ker n a) = fun y => ∫ ξ : Euc n, ((w ξ : ℝ) : ℂ) * pw y ξ :=
      funext ih
    have hd2 : iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) x =
        ∫ ξ : Euc n, w ξ • iteratedFDeriv ℝ 2 (fun y => pw y ξ) x := by
      rw [hfn]; exact (ker_weight_iteratedFDeriv ha m 2).1 x
    have hint2 : Integrable (fun ξ : Euc n => w ξ • iteratedFDeriv ℝ 2 (fun y => pw y ξ) x) := by
      obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + 2 + n)
      refine Integrable.mono'
        ((integrable_domInt n hc (2 * m + 2)).const_mul ((2 * Real.pi) ^ (2 * m + 2))) ?_ ?_
      · simp_rw [pw_iteratedFDeriv]
        exact Continuous.aestronglyMeasurable (Continuous.smul
          (((continuous_const.mul (continuous_norm.pow 2)).pow m).mul
            (((continuous_Phi ha).comp continuous_norm).inv₀
              fun ξ => (Phi_pos ha (by positivity)).ne'))
          (Continuous.smul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
            (continuous_pwMulti 2)))
      · refine Filter.Eventually.of_forall fun ξ => ?_
        have hwn : 0 ≤ w ξ := mul_nonneg (by positivity)
          (inv_nonneg.mpr (Phi_pos ha (by positivity)).le)
        rw [norm_smul, Real.norm_of_nonneg hwn]
        calc w ξ * ‖iteratedFDeriv ℝ 2 (fun z => pw z ξ) x‖
            ≤ w ξ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ 2 x) hwn
          _ = (2 * Real.pi) ^ (2 * m + 2) *
              (‖ξ‖ ^ (2 * m + 2) * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by
              simp only [w]; rw [pow_add, pow_add, pow_mul, pow_mul]; ring
          _ ≤ (2 * Real.pi) ^ (2 * m + 2) * domInt n c (2 * m + 2) ξ :=
              mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc (2 * m + 2) hca ξ) (by positivity)
    have hev : ∀ i : Fin n,
        iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) x ![eBasis i, eBasis i] =
        ∫ ξ : Euc n, w ξ • (iteratedFDeriv ℝ 2 (fun y => pw y ξ) x ![eBasis i, eBasis i]) :=
      fun i => by
        rw [hd2, ContinuousMultilinearMap.integral_apply hint2]
        rfl
    simp only [negLap, hev]
    have hint2i : ∀ i ∈ (univ : Finset (Fin n)),
        Integrable (fun ξ : Euc n => w ξ • (iteratedFDeriv ℝ 2 (fun y => pw y ξ) x
          ![eBasis i, eBasis i])) := fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
        ![eBasis i, eBasis i]).integrable_comp hint2
    rw [← integral_finsetSum univ hint2i, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← smul_sum, ← smul_neg]
    change w ξ • negLap (fun z => pw z ξ) x = _
    rw [pw_negLap ξ x, Complex.real_smul]
    simp only [w, pow_succ]; push_cast; ring

lemma ker_continuous_param {X : Type*} [TopologicalSpace X] {n : ℕ}
    {a : X → ℕ → ℝ} (ha : ∀ p, GoodSeq (a p)) (hcont : ∀ j, Continuous (fun p => a p j))
    (r : ℕ) (p0 : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in nhds p0, ∀ x : Euc n,
      ‖iteratedFDeriv ℝ r (ker n (a p)) x - iteratedFDeriv ℝ r (ker n (a p0)) x‖ < ε := by
  let c : ℝ := 2 * Real.pi ^ 2 * a p0 (r + n)
  have hc : 0 < c := mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) ((ha p0).pos _)
  have hca0 : ∀ j < r + n, c ≤ 4 * Real.pi ^ 2 * a p0 j := fun j hj => by
    have := (ha p0).lt_of_lt hj; dsimp [c]; nlinarith [sq_pos_of_pos Real.pi_pos]
  have hU1 : ∀ᶠ p in nhds p0, ∀ j < r + n, c ≤ 4 * Real.pi ^ 2 * a p j := by
    have : ∀ j ∈ range (r + n), ∀ᶠ p in nhds p0, c ≤ 4 * Real.pi ^ 2 * a p j := fun j hj => by
      have hlt : a p0 (r + n) / 2 < a p0 j := by
        have := (ha p0).lt_of_lt (Finset.mem_range.mp hj); linarith [(ha p0).pos (r + n)]
      filter_upwards [(hcont j).continuousAt.eventually (lt_mem_nhds hlt)] with p hp
      dsimp [c]; nlinarith [sq_pos_of_pos Real.pi_pos]
    filter_upwards [(Filter.eventually_all_finset (range (r + n))).mpr this] with p hp j hj
    exact hp j (Finset.mem_range.mpr hj)
  let gDom : Euc n → ℝ := fun ξ => 2 * ((2 * Real.pi) ^ r * domInt n c r ξ)
  have hgDom : Integrable gDom := ((integrable_domInt n hc r).const_mul _).const_mul 2
  have htail_lim : Tendsto (fun K : ℕ => ∫ ξ in (Metric.closedBall (0 : Euc n) K)ᶜ, gDom ξ)
      atTop (nhds 0) := by
    have heq : ∀ K : ℕ, ∫ ξ in (Metric.closedBall (0 : Euc n) K)ᶜ, gDom ξ =
        ∫ ξ : Euc n, (Metric.closedBall (0 : Euc n) K)ᶜ.indicator gDom ξ :=
      fun K => (integral_indicator measurableSet_closedBall.compl).symm
    simp_rw [heq]
    have h0 := tendsto_integral_of_dominated_convergence (fun ξ => ‖gDom ξ‖)
      (fun K => hgDom.aestronglyMeasurable.indicator
        measurableSet_closedBall.compl)
      hgDom.norm (fun _ => Filter.Eventually.of_forall fun ξ => norm_indicator_le_norm_self _ _)
      (Filter.Eventually.of_forall fun ξ => by
        obtain ⟨K0, hK0⟩ := exists_nat_gt ‖ξ‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K0] with K hK
        have hmem : ξ ∈ Metric.closedBall (0 : Euc n) K := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          exact hK0.le.trans (Nat.cast_le.mpr hK)
        have hnm : ξ ∉ (Metric.closedBall (0 : Euc n) K)ᶜ := fun hc => hc hmem
        exact (Set.indicator_of_notMem hnm gDom).symm)
    simpa using h0
  obtain ⟨K, hK⟩ := (htail_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  let R : ℝ := (K : ℝ) + 1
  let T : ℝ := 4 * Real.pi ^ 2 * R ^ 2
  let V : ℝ := (volume (Metric.closedBall (0 : Euc n) K)).toReal
  let A : ℝ := (2 * Real.pi) ^ r * R ^ r * (V + 1)
  have hA : 0 < A := by positivity
  let δ : ℝ := ε / (8 * A)
  have hδ : 0 < δ := by positivity
  have hM_lim : Tendsto (fun M : ℕ => 1 - Real.exp (-(T * (1 / 4 : ℝ) ^ M))) atTop (nhds 0) := by
    have h0 : Tendsto (fun M : ℕ => -(T * (1 / 4 : ℝ) ^ M)) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_mul T).neg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.continuous_exp.continuousAt.tendsto.comp h0)
  obtain ⟨M, hM⟩ := (hM_lim.eventually (gt_mem_nhds hδ)).exists
  have hU2 : ∀ᶠ p in nhds p0, ∀ t : ℝ, 0 ≤ t → t ≤ T →
      |(∏ j ∈ range M, (1 + a p j * t))⁻¹ - (∏ j ∈ range M, (1 + a p0 j * t))⁻¹| < δ := by
    let η : ℝ := δ / ((M : ℝ) + 1) / (T + 1) / Real.exp T
    have hη : 0 < η := by positivity
    have hall : ∀ j ∈ range M, ∀ᶠ p in nhds p0, |a p j - a p0 j| < η := fun j _ => by
      have hc0 : ContinuousAt (fun p => |a p j - a p0 j|) p0 :=
        ((hcont j).sub continuous_const).abs.continuousAt
      have hz0 : |a p0 j - a p0 j| = 0 := by simp
      exact hc0.eventually (hz0 ▸ gt_mem_nhds hη)
    filter_upwards [(Filter.eventually_all_finset (range M)).mpr hall] with p hp t ht0 htT
    have hp1 : 1 ≤ ∏ j ∈ range M, (1 + a p j * t) :=
      one_le_prod fun j _ => by linarith [mul_nonneg ((ha p).pos j).le ht0]
    have hp01 : 1 ≤ ∏ j ∈ range M, (1 + a p0 j * t) :=
      one_le_prod fun j _ => by linarith [mul_nonneg ((ha p0).pos j).le ht0]
    have hdiff_inv : |(∏ j ∈ range M, (1 + a p j * t))⁻¹ - (∏ j ∈ range M, (1 + a p0 j * t))⁻¹| ≤
        |(∏ j ∈ range M, (1 + a p j * t)) - (∏ j ∈ range M, (1 + a p0 j * t))| := by
      rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm]
      exact div_le_self (abs_nonneg _) (by rw [abs_of_pos (by nlinarith)]; nlinarith)
    have hbound_fac : ∀ j ∈ range M, |1 + a p j * t| ≤ Real.exp (a p j * t) ∧
        |1 + a p0 j * t| ≤ Real.exp (a p0 j * t) := fun j _ =>
      ⟨by rw [abs_of_nonneg (by linarith [mul_nonneg ((ha p).pos j).le ht0])]
          linarith [Real.add_one_le_exp (a p j * t)],
       by rw [abs_of_nonneg (by linarith [mul_nonneg ((ha p0).pos j).le ht0])]
          linarith [Real.add_one_le_exp (a p0 j * t)]⟩
    have hpd : |(∏ j ∈ range M, (1 + a p j * t)) - (∏ j ∈ range M, (1 + a p0 j * t))| ≤
        (M : ℝ) * (η * T) * Real.exp T := by
      have he1 : ∀ j, 1 + a p j * t ≤ Real.exp ((1 / 4 : ℝ) ^ (j + 1) * t) := fun j =>
        (by linarith [mul_le_mul_of_nonneg_right ((ha p).le_pow j) ht0] :
          1 + a p j * t ≤ 1 + (1 / 4 : ℝ) ^ (j + 1) * t).trans
          (by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) ^ (j + 1) * t)])
      have he0 : ∀ j, 1 + a p0 j * t ≤ Real.exp ((1 / 4 : ℝ) ^ (j + 1) * t) := fun j =>
        (by linarith [mul_le_mul_of_nonneg_right ((ha p0).le_pow j) ht0] :
          1 + a p0 j * t ≤ 1 + (1 / 4 : ℝ) ^ (j + 1) * t).trans
          (by linarith [Real.add_one_le_exp ((1 / 4 : ℝ) ^ (j + 1) * t)])
      have hind : ∀ K ≤ M,
          |(∏ j ∈ range K, (1 + a p j * t)) - (∏ j ∈ range K, (1 + a p0 j * t))| ≤
            (K : ℝ) * (η * T) * ∏ j ∈ range K, Real.exp ((1 / 4 : ℝ) ^ (j + 1) * t) := by
        intro K hKM
        induction K with
        | zero => simp
        | succ K ih =>
          rw [prod_range_succ, prod_range_succ, prod_range_succ]
          set u1 := ∏ j ∈ range K, (1 + a p j * t)
          set u0 := ∏ j ∈ range K, (1 + a p0 j * t)
          set E := ∏ j ∈ range K, Real.exp ((1 / 4 : ℝ) ^ (j + 1) * t)
          have hu0_le : |u0| ≤ E := by
            rw [abs_of_nonneg (prod_nonneg fun j _ =>
              by linarith [mul_nonneg ((ha p0).pos j).le ht0])]
            exact prod_le_prod (fun j _ => by linarith [mul_nonneg ((ha p0).pos j).le ht0])
              fun j _ => he0 j
          have h1p_nn : 0 ≤ 1 + a p K * t := by linarith [mul_nonneg ((ha p).pos K).le ht0]
          have hK_lt : |a p K - a p0 K| * t ≤ η * T :=
            mul_le_mul (hp K (Finset.mem_range.mpr (Nat.lt_of_succ_le hKM))).le htT ht0 hη.le
          have h1e : 1 ≤ Real.exp ((1 / 4 : ℝ) ^ (K + 1) * t) :=
            Real.one_le_exp (by positivity)
          calc |u1 * (1 + a p K * t) - u0 * (1 + a p0 K * t)|
              = |(u1 - u0) * (1 + a p K * t) + u0 * ((a p K - a p0 K) * t)| := by ring_nf
            _ ≤ |u1 - u0| * |1 + a p K * t| + |u0| * (|a p K - a p0 K| * |t|) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_mul]
            _ ≤ ((K : ℝ) * (η * T) * E) * Real.exp ((1 / 4 : ℝ) ^ (K + 1) * t) +
                E * (η * T) * Real.exp ((1 / 4 : ℝ) ^ (K + 1) * t) := by
                rw [abs_of_nonneg h1p_nn, abs_of_nonneg ht0]
                refine add_le_add (mul_le_mul (ih (Nat.le_of_succ_le hKM)) (he1 K) h1p_nn
                  (by positivity)) ?_
                calc |u0| * (|a p K - a p0 K| * t) ≤ E * (η * T) * 1 := by
                      rw [mul_one]
                      exact mul_le_mul hu0_le hK_lt (by positivity)
                        (prod_nonneg fun _ _ => (Real.exp_pos _).le)
                  _ ≤ E * (η * T) * Real.exp ((1 / 4 : ℝ) ^ (K + 1) * t) :=
                      mul_le_mul_of_nonneg_left h1e (by positivity)
            _ = ((K + 1 : ℕ) : ℝ) * (η * T) * (E * Real.exp ((1 / 4 : ℝ) ^ (K + 1) * t)) := by
                push_cast; ring
      refine (hind M le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.exp_sum, ← sum_mul]
      refine Real.exp_le_exp.mpr ?_
      have hsm : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1)) := by
        simp_rw [pow_succ']
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hs1 : ∑ j ∈ range M, (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := by
        refine (Summable.sum_le_tsum (range M) (fun _ _ => by positivity) hsm).trans ?_
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc (∑ j ∈ range M, (1 / 4 : ℝ) ^ (j + 1)) * t ≤ 1 * T :=
            mul_le_mul hs1 htT ht0 zero_le_one
        _ = T := one_mul T
    have hlt : (M : ℝ) * (η * T) * Real.exp T < δ := by
      have h1 : (M : ℝ) / ((M : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have h2 : T / (T + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have heq : (M : ℝ) * (η * T) * Real.exp T =
          δ * ((M : ℝ) / ((M : ℝ) + 1)) * (T / (T + 1)) := by
        dsimp [η]; field_simp [(Real.exp_pos T).ne']
      rw [heq]
      have hTnn : 0 ≤ T / (T + 1) := by positivity
      calc δ * ((M : ℝ) / ((M : ℝ) + 1)) * (T / (T + 1))
          ≤ δ * ((M : ℝ) / ((M : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < δ * 1 * 1 := by nlinarith
        _ = δ := by ring
    exact lt_of_le_of_lt (hdiff_inv.trans hpd) hlt
  filter_upwards [hU1, hU2] with p hp1 hp2 x
  rw [(ker_iteratedFDeriv (ha p) r).1 x, (ker_iteratedFDeriv (ha p0) r).1 x]
  have hint_q : ∀ q, GoodSeq (a q) → Integrable (fun ξ : Euc n =>
      (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ r (fun y => pw y ξ) x) := fun q hq => by
    obtain ⟨cq, hcq, hcaq⟩ := min_coeff_pos hq (r + n)
    refine Integrable.mono' ((integrable_domInt n hcq r).const_mul ((2 * Real.pi) ^ r)) ?_
      (Filter.Eventually.of_forall fun ξ => ?_)
    · have hpc : Continuous (fun ξ : Euc n => (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) :=
        ((continuous_Phi hq).comp continuous_norm).inv₀ fun ξ => (Phi_pos hq (by positivity)).ne'
      refine (hpc.smul ?_).aestronglyMeasurable
      rw [show (fun ξ : Euc n => iteratedFDeriv ℝ r (fun y => pw y ξ) x) =
        fun ξ => pw x ξ • pwMulti ξ r from funext fun ξ => pw_iteratedFDeriv ξ r x]
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).smul ?_
      exact continuous_pwMulti _
    · have hp0 : 0 ≤ (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
        inv_nonneg.mpr (Phi_pos hq (by positivity)).le
      rw [norm_smul, Real.norm_of_nonneg hp0]
      calc (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖
          ≤ (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ((2 * Real.pi) ^ r * ‖ξ‖ ^ r) :=
            mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ r x) hp0
        _ = (2 * Real.pi) ^ r * (‖ξ‖ ^ r * (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by ring
        _ ≤ (2 * Real.pi) ^ r * domInt n cq r ξ :=
            mul_le_mul_of_nonneg_left (inv_Phi_dom_le hq hcq r hcaq ξ) (by positivity)
  have hint_diff := (hint_q p (ha p)).sub (hint_q p0 (ha p0))
  rw [← integral_sub (hint_q p (ha p)) (hint_q p0 (ha p0))]
  let B := Metric.closedBall (0 : Euc n) K
  have hBmeas : MeasurableSet B := measurableSet_closedBall
  have hsplit : ∫ ξ : Euc n, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ r (fun y => pw y ξ) x -
        (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ •
        iteratedFDeriv ℝ r (fun y => pw y ξ) x) =
      (∫ ξ in B, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
          (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
          iteratedFDeriv ℝ r (fun y => pw y ξ) x) +
      (∫ ξ in Bᶜ, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
          (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
          iteratedFDeriv ℝ r (fun y => pw y ξ) x) := by
    simp_rw [← sub_smul]
    exact (integral_add_compl hBmeas (hint_diff.congr
      (Filter.Eventually.of_forall fun ξ => (sub_smul _ _ _).symm))).symm
  rw [hsplit]
  have hpart1 : ‖∫ ξ in B, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
      (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
      iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ < ε / 2 := by
    have hpt : ∀ ξ ∈ B, ‖((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
        (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
        iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ ≤
        3 * δ * ((2 * Real.pi) ^ r * R ^ r) := fun ξ hξ => by
      have hξR : ‖ξ‖ ≤ R := by
        have : ‖ξ‖ ≤ K := by simpa [B, Metric.mem_closedBall] using hξ
        dsimp [R]; linarith
      set t := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
      have ht0 : 0 ≤ t := by positivity
      have htT : t ≤ T := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg ξ) hξR 2) (by positivity)
      have htail_diff : ∀ q : X, |(Phi (a q) t)⁻¹ - (∏ j ∈ range M, (1 + a q j * t))⁻¹| ≤ δ :=
        fun q => by
          rw [← Phi_split (ha q) t M, mul_inv]
          set P := (∏ j ∈ range M, (1 + a q j * t))⁻¹
          set Q := (∏' k, (1 + a q (k + M) * t))⁻¹
          have hP0 : 0 ≤ P := inv_nonneg.mpr
            (prod_nonneg fun j _ => by linarith [mul_nonneg ((ha q).pos j).le ht0])
          have hP1 : P ≤ 1 := inv_le_one_of_one_le₀
            (one_le_prod fun j _ => by linarith [mul_nonneg ((ha q).pos j).le ht0])
          have hQ1 : Q ≤ 1 := inv_le_one_of_one_le₀ (tail_Phi_ge_one (ha q) ht0 M)
          have hQge : Real.exp (-(T * (1 / 4 : ℝ) ^ M)) ≤ Q := by
            rw [Real.exp_neg]
            exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (tail_Phi_ge_one (ha q) ht0 M))
              ((tail_Phi_le_exp (ha q) ht0 M).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htT (by positivity))))
          rw [show P * Q - P = -(P * (1 - Q)) from by ring, abs_neg,
            abs_of_nonneg (mul_nonneg hP0 (by linarith))]
          calc P * (1 - Q) ≤ 1 * (1 - Real.exp (-(T * (1 / 4 : ℝ) ^ M))) :=
                mul_le_mul hP1 (by linarith) (by linarith) zero_le_one
            _ ≤ δ := by linarith [hM]
      have htot : |(Phi (a p) t)⁻¹ - (Phi (a p0) t)⁻¹| ≤ 3 * δ := by
        have h1 := htail_diff p
        have h2 := htail_diff p0
        have h3 := (hp2 t ht0 htT).le
        calc |(Phi (a p) t)⁻¹ - (Phi (a p0) t)⁻¹|
            ≤ |(Phi (a p) t)⁻¹ - (∏ j ∈ range M, (1 + a p j * t))⁻¹| +
              |(∏ j ∈ range M, (1 + a p j * t))⁻¹ - (Phi (a p0) t)⁻¹| := abs_sub_le _ _ _
          _ ≤ δ + (|(∏ j ∈ range M, (1 + a p j * t))⁻¹ - (∏ j ∈ range M, (1 + a p0 j * t))⁻¹| +
              |(∏ j ∈ range M, (1 + a p0 j * t))⁻¹ - (Phi (a p0) t)⁻¹|) :=
              add_le_add h1 (abs_sub_le _ _ _)
          _ ≤ δ + (δ + δ) := add_le_add le_rfl (add_le_add h3 (by rwa [abs_sub_comm]))
          _ = 3 * δ := by ring
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul htot ((norm_pw_iteratedFDeriv_le ξ r x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ξ) hξR r) (by positivity)))
        (norm_nonneg _) (by positivity)
    have hvol : volume B < ⊤ := ProperSpace.isCompact_closedBall (0 : Euc n) K |>.measure_lt_top
    calc ‖∫ ξ in B, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
          (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
          iteratedFDeriv ℝ r (fun y => pw y ξ) x‖
        ≤ ∫ _ξ in B, 3 * δ * ((2 * Real.pi) ^ r * R ^ r) :=
          norm_integral_le_of_norm_le (integrableOn_const hvol.ne)
            ((ae_restrict_mem hBmeas).mono hpt)
      _ = V * (3 * δ * ((2 * Real.pi) ^ r * R ^ r)) := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ ≤ (3 / 8) * ε := by
          have hV : V ≤ V + 1 := by linarith
          have heq : (V + 1) * (3 * δ * ((2 * Real.pi) ^ r * R ^ r)) = (3 / 8) * ε := by
            have hV1 : (0 : ℝ) < V + 1 := by
              have : 0 ≤ V := ENNReal.toReal_nonneg; linarith
            have hR0 : (0 : ℝ) < R := by dsimp [R]; positivity
            have hpi0 : (0 : ℝ) < (2 * Real.pi) ^ r := by positivity
            dsimp [δ, A]; field_simp [hV1.ne', hR0.ne', hpi0.ne']
          calc V * (3 * δ * ((2 * Real.pi) ^ r * R ^ r))
              ≤ (V + 1) * (3 * δ * ((2 * Real.pi) ^ r * R ^ r)) :=
                mul_le_mul_of_nonneg_right hV (by positivity)
            _ = (3 / 8) * ε := heq
      _ < ε / 2 := by linarith
  have hpart2 : ‖∫ ξ in Bᶜ, ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
      (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) •
      iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ < ε / 2 := by
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le hgDom.integrableOn
      (Filter.Eventually.of_forall fun ξ => ?_)) hK
    rw [norm_smul, Real.norm_eq_abs]
    have hbd : ∀ q, GoodSeq (a q) → (∀ j < r + n, c ≤ 4 * Real.pi ^ 2 * a q j) →
        (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ ≤
          (2 * Real.pi) ^ r * domInt n c r ξ := fun q hq hcq => by
      have hp0 : 0 ≤ (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
        inv_nonneg.mpr (Phi_pos hq (by positivity)).le
      calc (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖
          ≤ (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ * ((2 * Real.pi) ^ r * ‖ξ‖ ^ r) :=
            mul_le_mul_of_nonneg_left (norm_pw_iteratedFDeriv_le ξ r x) hp0
        _ = (2 * Real.pi) ^ r * (‖ξ‖ ^ r * (Phi (a q) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by ring
        _ ≤ (2 * Real.pi) ^ r * domInt n c r ξ :=
            mul_le_mul_of_nonneg_left (inv_Phi_dom_le hq hc r hcq ξ) (by positivity)
    have habs : |(Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
        (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹| ≤
        (Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ +
        (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (inv_nonneg.mpr (Phi_pos (ha p) (by positivity)).le),
          abs_of_nonneg (inv_nonneg.mpr (Phi_pos (ha p0) (by positivity)).le)])
    calc |(Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ -
          (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹| * ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖
        ≤ ((Phi (a p) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ +
          (Phi (a p0) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) * ‖iteratedFDeriv ℝ r (fun y => pw y ξ) x‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ ≤ gDom ξ := by
          rw [add_mul]; dsimp [gDom]; linarith [hbd p (ha p) hp1, hbd p0 (ha p0) hca0]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-! ### Off-origin Yukawa expansion of `ker` and vanishing of `L_a (ker)` -/

lemma ker_eq_tsum_yukawa {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : GoodSeq a)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    ker n a x = ∑' j, (bInf a j : ℂ) * yukawa n (a j) x := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  let Ik : ℕ → ℕ → ℂ := fun k j => ∫ ξ : Euc n, pw x ξ *
      ((Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) /
        (1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hgauss : ∀ k, Integrable (fun ξ : Euc n => Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2)) :=
    fun k => by
      have hb0 : 0 < (((4 * Real.pi ^ 2 * ε k : ℝ) : ℂ)).re := by
        rw [ofReal_re]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (hε k)
      exact (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc n) hb0 0 0).norm.congr
        (Filter.Eventually.of_forall fun ξ => by
          dsimp only
          have : (-(((4 * Real.pi ^ 2 * ε k : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 +
              0 * (@inner ℝ (Euc n) _ 0 ξ : ℂ)) =
              ((-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_exp, ofReal_re])
  have hreg_eq : ∀ k, ∫ ξ : Euc n,
      (((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ *
        Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) : ℝ) : ℂ) * pw x ξ =
      ∑' j, (bInf a j : ℂ) * Ik k j := fun k => by
    let fj : ℕ → Euc n → ℂ := fun j ξ => (bInf a j : ℂ) * (pw x ξ *
      ((Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) /
        (1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) : ℝ) : ℂ))
    have hfj_int : ∀ j, Integrable (fj j) := fun j => by
      refine Integrable.mono' ((hgauss k).const_mul |bInf a j|) ?_
        (Filter.Eventually.of_forall fun ξ => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_const.mul (Continuous.mul ?_ ?_)
        · unfold pw; exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
        · exact Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2))).div
            (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
            fun ξ => by have := (ha.pos j).le; positivity)
      · have hden : 1 ≤ 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 := by
          have : 0 ≤ 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (ha.pos j).le) (sq_nonneg _)
          linarith
        simp only [fj, norm_mul, norm_pw, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.exp_pos _), abs_of_pos (show 0 < 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2
            by linarith)]
        exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hden) (abs_nonneg _)
    have hsum_int : Summable (fun j => ∫ ξ : Euc n, ‖fj j ξ‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun j => ?_) ((summable_abs_bInf ha).mul_right
          (∫ ξ : Euc n, Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2)))
      rw [← integral_const_mul]
      refine integral_mono (hfj_int j).norm ((hgauss k).const_mul _) fun ξ => ?_
      have hden : 1 ≤ 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 := by
        have : 0 ≤ 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) (ha.pos j).le) (sq_nonneg _)
        linarith
      simp only [fj, norm_mul, norm_pw, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hden) (abs_nonneg _)
    have hswap : ∫ ξ : Euc n, ∑' j, fj j ξ = ∑' j, ∫ ξ : Euc n, fj j ξ :=
      integral_tsum (fun j => (hfj_int j).aestronglyMeasurable) (by
        rw [← lt_top_iff_ne_top]
        have heq : ∀ j, ∫⁻ ξ : Euc n, ‖fj j ξ‖ₑ = ENNReal.ofReal (∫ ξ : Euc n, ‖fj j ξ‖) :=
          fun j => (ofReal_integral_norm_eq_lintegral_enorm (hfj_int j)).symm
        simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
          (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
        exact ENNReal.ofReal_lt_top)
    have hpt : ∀ ξ : Euc n, (((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ *
        Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) : ℝ) : ℂ) * pw x ξ = ∑' j, fj j ξ := fun ξ => by
      rw [inv_Phi_eq_tsum ha (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)]
      have hsm : Summable (fun j => bInf a j / (1 + a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) :=
        Summable.of_norm_bounded (summable_abs_bInf ha) fun j => by
          have h1 : 1 ≤ 1 + a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
            linarith [mul_nonneg (ha.pos j).le (show 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity)]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) by linarith)]
          exact div_le_self (abs_nonneg _) h1
      rw [← tsum_mul_right, Complex.ofReal_tsum, ← tsum_mul_right]
      congr 1; ext j; simp only [fj]
      rw [show 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 = 1 + a j * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
        from by ring]
      push_cast; ring
    simp_rw [hpt, hswap, fj, integral_const_mul]; rfl
  have hLHS : Tendsto (fun k => ∫ ξ : Euc n,
      (((Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ *
        Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) : ℝ) : ℂ) * pw x ξ)
      atTop (nhds (ker n a x)) := by
    obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (0 + n)
    refine tendsto_integral_of_dominated_convergence (domInt n c 0)
      (fun k => ?_) (integrable_domInt n hc 0) (fun k => Filter.Eventually.of_forall fun ξ => ?_)
      (Filter.Eventually.of_forall fun ξ => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_ofReal.comp ((((continuous_Phi ha).comp continuous_norm).inv₀
        fun ξ => (Phi_pos ha (by positivity)).ne').mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))).mul ?_
      unfold pw; exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    · have hp : 0 ≤ (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ :=
        inv_nonneg.mpr (Phi_pos ha (by positivity)).le
      have he : Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2 :=
            mul_nonneg (mul_nonneg (by positivity) (hε k).le) (sq_nonneg _)
          linarith)
      rw [norm_mul, norm_pw, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
      exact (mul_le_of_le_one_right hp he).trans
        (by simpa using inv_Phi_dom_le ha hc 0 hca ξ)
    · have h0 : Tendsto (fun k : ℕ => -4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) atTop (nhds 0) := by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (-4 * Real.pi ^ 2)).mul_const (‖ξ‖ ^ 2)
        simpa [ε] using this
      have h1 : Tendsto (fun k : ℕ => Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2))
          atTop (nhds 1) := by
        have := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at this
        exact this.congr fun k => by simp [Function.comp, neg_mul]
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (h1.const_mul (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹)).mul_const (pw x ξ)
      simpa [ker] using h2
  have hIk_bd : ∀ k j, ‖Ik k j‖ ≤ heatConst n := fun k j => by
    have hFub : Ik k j = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (a j * t + ε k) x := by
      let μt := volume.restrict (Set.Ioi (0 : ℝ))
      let F : Euc n × ℝ → ℂ := fun p => pw x p.1 *
        ((Real.exp (-p.2) * Real.exp (-4 * Real.pi ^ 2 * (a j * p.2 + ε k) * ‖p.1‖ ^ 2) : ℝ) : ℂ)
      have hFi : Integrable F (volume.prod μt) :=
        Integrable.mono' ((hgauss k).mul_prod integrable_exp_neg_Ioi)
          (Continuous.aestronglyMeasurable <| by
            refine (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_fst)))).mul ?_
            exact Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_snd.neg).mul
              (Real.continuous_exp.comp ((continuous_const.mul
                ((continuous_const.mul continuous_snd).add continuous_const)).mul
                (continuous_fst.norm.pow 2)))))
          ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)).mono
            fun p (ht : 0 < p.2) => by
              simp only [F, norm_mul, norm_pw, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              rw [mul_comm (Real.exp (-p.2))]
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              have : 0 ≤ 4 * Real.pi ^ 2 * (a j * p.2) * ‖p.1‖ ^ 2 :=
                mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (ha.pos j).le ht.le)) (sq_nonneg _)
              linarith)
      have h1 : ∀ ξ, ∫ t, F (ξ, t) ∂μt = pw x ξ *
          ((Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) /
            (1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) : ℝ) : ℂ) := fun ξ => by
        have he : (fun t => F (ξ, t)) = fun t =>
            (pw x ξ * (Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) : ℂ)) *
            ((Real.exp (-(1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) * t) : ℝ) : ℂ) := by
          ext t; simp only [F]
          have hr : Real.exp (-t) * Real.exp (-4 * Real.pi ^ 2 * (a j * t + ε k) * ‖ξ‖ ^ 2) =
              Real.exp (-4 * Real.pi ^ 2 * ε k * ‖ξ‖ ^ 2) *
                Real.exp (-(1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) * t) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hr, Complex.ofReal_mul, ← mul_assoc]
        have hpos_b : 0 < 1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2 := by
          have := (ha.pos j).le; positivity
        simp_rw [he, integral_const_mul]
        rw [show ∫ t : ℝ, ((Real.exp (-(1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) * t) : ℝ) : ℂ) ∂μt =
          ((∫ t : ℝ, Real.exp (-(1 + 4 * Real.pi ^ 2 * a j * ‖ξ‖ ^ 2) * t) ∂μt : ℝ) : ℂ) from
          integral_ofReal, integral_exp_neg_mul_Ioi hpos_b, Complex.ofReal_div,
          Complex.ofReal_inv]; ring
      have h2 : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ ξ, F (ξ, t) =
          Real.exp (-t) • heat n (a j * t + ε k) x := fun t (ht : 0 < t) => by
        let u := a j * t + ε k
        have hu : 0 < u := add_pos (mul_pos (ha.pos j) ht) (hε k)
        let b : ℂ := ((4 * Real.pi ^ 2 * u : ℝ) : ℂ)
        have hb : 0 < b.re := by
          rw [ofReal_re]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hu
        have hfg := fourier_gaussian_innerProductSpace (V := Euc n) hb (-x)
        rw [Real.fourier_eq, finrank_euclideanSpace, Fintype.card_fin, norm_neg] at hfg
        have hc1 : ∫ ξ, F (ξ, t) = (Real.exp (-t) : ℂ) *
            ∫ v : Euc n, Real.fourierChar (-@inner ℝ (Euc n) _ v (-x)) •
              cexp (-b * (‖v‖ : ℂ) ^ 2) := by
          rw [← integral_const_mul]; congr 1; ext v
          rw [Circle.smul_def, Real.fourierChar_apply]
          simp only [F, pw, b, u, Complex.ofReal_mul, Complex.ofReal_exp, inner_neg_right,
            real_inner_comm v x]; push_cast; ring_nf
        rw [hc1, hfg, Complex.real_smul, heat]; congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        have hpb : (↑Real.pi : ℂ) / b = (((4 * Real.pi * u)⁻¹ : ℝ) : ℂ) := by
          simp only [b]; push_cast; field_simp [hpi, huC]
        have hcast : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hpb, hcast, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_mul,
          Complex.ofReal_exp]
        congr 2
        · rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
        · change -↑Real.pi ^ 2 * (‖x‖ : ℂ) ^ 2 / (((4 * Real.pi ^ 2 * u : ℝ) : ℂ)) =
            ((-‖x‖ ^ 2 / (4 * u) : ℝ) : ℂ)
          push_cast; field_simp [hpi, huC]
      calc Ik k j = ∫ ξ, ∫ t, F (ξ, t) ∂μt := by simp_rw [Ik, h1]
        _ = ∫ t, (∫ ξ, F (ξ, t)) ∂μt := integral_integral_swap hFi
        _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (a j * t + ε k) x :=
            setIntegral_congr_fun measurableSet_Ioi h2
    rw [hFub]
    calc ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • heat n (a j * t + ε k) x‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * heatConst n :=
          norm_integral_le_of_norm_le (integrable_exp_neg_Ioi.mul_const _)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              have h0 := heat_iteratedFDeriv_le hn
                (add_pos (mul_pos (ha.pos j) ht) (hε k)) hx.le 0
              simpa using mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
      _ = heatConst n := by rw [integral_mul_const, integral_exp_neg_Ioi, one_mul]
  have hRHS : Tendsto (fun k => ∑' j, (bInf a j : ℂ) * Ik k j)
      atTop (nhds (∑' j, (bInf a j : ℂ) * yukawa n (a j) x)) := by
    refine tendsto_tsum_of_dominated_convergence ((summable_abs_bInf ha).mul_right (heatConst n))
      (fun j => (yukawa_eq_fourier_limit hn (ha.pos j) hx).const_mul _) ?_
    filter_upwards with k j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hIk_bd k j) (abs_nonneg _)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun k => (hreg_eq k).symm)

lemma ker_off_origin_iteratedFDeriv {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : GoodSeq a)
    (r : ℕ) {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    iteratedFDeriv ℝ r (ker n a) x =
      ∑' j, (bInf a j : ℂ) • iteratedFDeriv ℝ r (yukawa n (a j)) x := by
  have hopen : IsOpen {y : Euc n | 1 / 3 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hstep : ∀ (k : ℕ) (y : Euc n), 1 / 3 < ‖y‖ → HasFDerivAt
      (fun z => ∑' j, (bInf a j : ℂ) • iteratedFDeriv ℝ k (yukawa n (a j)) z)
      (∑' j, (bInf a j : ℂ) • fderiv ℝ (iteratedFDeriv ℝ k (yukawa n (a j))) y) y :=
    fun k y hy => by
      let Ck := heatConst n * (12 * (n : ℝ) ^ 2) ^ (k + 1) * (k + 1).factorial
      exact hasFDerivAt_tsum_of_isPreconnected
        (f := fun j z => (bInf a j : ℂ) • iteratedFDeriv ℝ k (yukawa n (a j)) z)
        (f' := fun j z => (bInf a j : ℂ) • fderiv ℝ (iteratedFDeriv ℝ k (yukawa n (a j))) z)
        ((summable_abs_bInf ha).mul_right Ck) Metric.isOpen_ball
        (convex_ball y ((‖y‖ - 1 / 3) / 2)).isPreconnected
        (fun j z hz => by
          have hz3 : 1 / 3 < ‖z‖ := by
            have h1 : ‖y - z‖ < (‖y‖ - 1 / 3) / 2 := by
              simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hz
            linarith [norm_sub_norm_le y z]
          exact ((yukawa_iteratedFDeriv_eq hn (ha.pos j) k).2 z hz3).hasFDerivAt.const_smul
            (bInf a j : ℂ))
        (fun j z hz => by
          have hz3 : 1 / 3 < ‖z‖ := by
            have h1 : ‖y - z‖ < (‖y‖ - 1 / 3) / 2 := by
              simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hz
            linarith [norm_sub_norm_le y z]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_fderiv_iteratedFDeriv]
          exact mul_le_mul_of_nonneg_left
            (yukawa_iteratedFDeriv_le hn (ha.pos j) hz3 (k + 1)) (abs_nonneg _))
        (Metric.mem_ball_self (by linarith))
        (Summable.of_norm_bounded
          ((summable_abs_bInf ha).mul_right
            (heatConst n * (12 * (n : ℝ) ^ 2) ^ k * k.factorial)) fun j => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (yukawa_iteratedFDeriv_le hn (ha.pos j) hy k)
            (abs_nonneg _))
        (Metric.mem_ball_self (by linarith))
  induction r generalizing x with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hsm : Summable (fun j => (bInf a j : ℂ) * yukawa n (a j) x) :=
      Summable.of_norm_bounded ((summable_abs_bInf ha).mul_right (heatConst n)) fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_left (yukawa_iteratedFDeriv_le hn (ha.pos j) hx 0)
          (abs_nonneg _)
    change L (ker n a x) = ∑' j, (bInf a j : ℂ) • L (yukawa n (a j) x)
    rw [ker_eq_tsum_yukawa hn ha hx, L.map_tsum hsm]
    exact tsum_congr fun j => by
      change L ((bInf a j) • yukawa n (a j) x) = (bInf a j) • L (yukawa n (a j) x)
      exact map_smul L _ _
  | succ r ih =>
    have hloc : iteratedFDeriv ℝ r (ker n a) =ᶠ[nhds x]
        fun z => ∑' j, (bInf a j : ℂ) • iteratedFDeriv ℝ r (yukawa n (a j)) z :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => ih hz
    have hfd := ((hstep r x hx).congr_of_eventuallyEq hloc).fderiv
    let eL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (r + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
    have hsm1 : Summable (fun j => (bInf a j : ℂ) •
        iteratedFDeriv ℝ (r + 1) (yukawa n (a j)) x) :=
      Summable.of_norm_bounded
        ((summable_abs_bInf ha).mul_right
          (heatConst n * (12 * (n : ℝ) ^ 2) ^ (r + 1) * (r + 1).factorial)) fun j => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (yukawa_iteratedFDeriv_le hn (ha.pos j) hx (r + 1)) (abs_nonneg _)
    have hhs : HasSum (fun j => (bInf a j : ℂ) •
        fderiv ℝ (iteratedFDeriv ℝ r (yukawa n (a j))) x)
        (eL.symm (∑' j, (bInf a j : ℂ) • iteratedFDeriv ℝ (r + 1) (yukawa n (a j)) x)) :=
      (hsm1.hasSum.map eL.symm.toAddMonoidHom eL.symm.continuous).congr_fun fun j => by
        exact (curry_smul_iteratedFDeriv_succ (bInf a j) (yukawa n (a j)) x).symm
    have h1 : iteratedFDeriv ℝ (r + 1) (ker n a) x =
        eL (fderiv ℝ (iteratedFDeriv ℝ r (ker n a)) x) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [h1, hfd, hhs.tsum_eq, ContinuousLinearEquiv.apply_symm_apply]

lemma ker_off_origin_bound {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : GoodSeq a)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (ker n a) x‖ ≤
      (4 * heatConst n) * (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by
  rw [ker_off_origin_iteratedFDeriv hn ha r hx]
  let Cr := heatConst n * (12 * (n : ℝ) ^ 2) ^ r * r.factorial
  have hCr : 0 ≤ Cr := by dsimp [Cr, heatConst]; positivity
  calc ‖∑' j, (bInf a j : ℂ) • iteratedFDeriv ℝ r (yukawa n (a j)) x‖
      ≤ ∑' j, |bInf a j| * Cr :=
        norm_tsum_le_tsum_norm ((summable_abs_bInf ha).mul_right Cr |> Summable.of_nonneg_of_le
          (fun _ => norm_nonneg _) fun j => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (yukawa_iteratedFDeriv_le hn (ha.pos j) hx r)
              (abs_nonneg _)) |>.trans
          (Summable.tsum_le_tsum (fun j => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (yukawa_iteratedFDeriv_le hn (ha.pos j) hx r)
              (abs_nonneg _))
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (yukawa_iteratedFDeriv_le hn (ha.pos j) hx r)
                (abs_nonneg _)) ((summable_abs_bInf ha).mul_right Cr))
            ((summable_abs_bInf ha).mul_right Cr))
    _ = (∑' j, |bInf a j|) * Cr := tsum_mul_right
    _ ≤ 4 * Cr := mul_le_mul_of_nonneg_right (tsum_abs_bInf_le ha) hCr
    _ = (4 * heatConst n) * (12 * (n : ℝ) ^ 2) ^ r * r.factorial := by dsimp [Cr]; ring

/-! ### Iterated negative Laplacian derivative bound -/

lemma prod_norm_snoc1 {n : ℕ} (p : ℕ) (i : Fin n) (u : Fin p → Euc n) :
    ∏ j : Fin (p + 1), ‖Fin.snoc (α := fun _ => Euc n) u (eBasis i) j‖ = ∏ j : Fin p, ‖u j‖ := by
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, norm_eBasis, mul_one]
  exact Finset.prod_congr rfl fun j _ => by rw [Fin.snoc_castSucc]

lemma prod_norm_snoc2 {n : ℕ} (q : ℕ) (i : Fin n) (v : Fin q → Euc n) :
    ∏ j : Fin ((q + 1) + 1),
      ‖Fin.snoc (α := fun _ => Euc n) (Fin.snoc (α := fun _ => Euc n) v (eBasis i)) (eBasis i) j‖ =
      ∏ j : Fin q, ‖v j‖ :=
  (prod_norm_snoc1 (q + 1) i (Fin.snoc (α := fun _ => Euc n) v (eBasis i))).trans
    (prod_norm_snoc1 q i v)

lemma iteratedFDeriv_eval_two {n : ℕ} : ∀ (r : ℕ) {f : Euc n → ℂ} {x : Euc n},
    ContDiffAt ℝ (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) f x → ∀ (i : Fin n) (v : Fin r → Euc n),
      iteratedFDeriv ℝ r (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x v =
        iteratedFDeriv ℝ (r + 2) f x (Fin.snoc (Fin.snoc v (eBasis i)) (eBasis i))
  | 0, f, x, _, i, v => by
    simp only [iteratedFDeriv_zero_apply]
    congr 1; ext j; fin_cases j <;> rfl
  | r + 1, f, x, hf, i, v => by
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) f y :=
      (hf.of_le (by norm_cast; omega)).eventually (by intro h; exact ENat.natCast_ne_top (r + 2) (WithTop.coe_injective h))
    let evr : (Euc n [×r]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Euc n) ℂ (Fin.tail v)
    let w2 : Fin (r + 2) → Euc n := Fin.snoc (Fin.snoc (Fin.tail v) (eBasis i)) (eBasis i)
    let evr2 : (Euc n [×r + 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 2) => Euc n) ℂ w2
    let g : Euc n → ℂ := fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]
    have hg : ContDiffAt ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
        ![eBasis i, eBasis i]).contDiff.contDiffAt.comp x
        (hf.iteratedFDeriv_right (i := 2) (m := ((r + 1 : ℕ) : ℕ∞)) (by norm_cast))
    have hd1 : HasFDerivAt (fun y => iteratedFDeriv ℝ r g y (Fin.tail v))
        (evr.comp (fderiv ℝ (iteratedFDeriv ℝ r g) x)) x :=
      evr.hasFDerivAt.comp x
        ((hg.iteratedFDeriv_right (i := r) (m := (1 : ℕ∞))
          (by norm_cast; omega)).differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => iteratedFDeriv ℝ (r + 2) f y w2)
        (evr2.comp (fderiv ℝ (iteratedFDeriv ℝ (r + 2) f) x)) x :=
      evr2.hasFDerivAt.comp x
        ((hf.iteratedFDeriv_right (i := r + 2) (m := (1 : ℕ∞))
          (le_of_eq (by show (((1 : ℕ∞) : WithTop ℕ∞) + (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞)) = (((r + 1 + 2 : ℕ) : ℕ∞) : WithTop ℕ∞); rw [← WithTop.coe_add]; norm_cast; omega))).differentiableAt one_ne_zero).hasFDerivAt
    have hloc : (fun y => iteratedFDeriv ℝ (r + 2) f y w2) =ᶠ[nhds x]
        (fun y => iteratedFDeriv ℝ r g y (Fin.tail v)) :=
      hev.mono fun y hy => (iteratedFDeriv_eval_two r hy i (Fin.tail v)).symm
    have heq := congrArg (fun L : Euc n →L[ℝ] ℂ => L (v 0))
      ((hd1.congr_of_eventuallyEq hloc).unique hd2)
    simp only [evr, evr2, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.apply_apply] at heq
    rw [iteratedFDeriv_succ_apply_left, heq]
    change (iteratedFDeriv ℝ ((r + 2) + 1) f x) (Fin.cons (v 0) w2) =
      (iteratedFDeriv ℝ ((r + 2) + 1) f x) (Fin.snoc (Fin.snoc v (eBasis i)) (eBasis i))
    congr 1; ext j
    refine Fin.cases ?_ (fun j1 => ?_) j
    · simp [w2, Fin.snoc]
    · dsimp only [Fin.cons_succ, w2]
      refine Fin.lastCases ?_ (fun j2 => ?_) j1
      · simp [Fin.snoc]
      · refine Fin.lastCases ?_ (fun j3 => ?_) j2
        · simp [Fin.snoc]
        · rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail_def,
            ← Fin.castSucc_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma negLap_contDiff {n : ℕ} {f : Euc n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (negLap f) :=
  (ContDiff.sum fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ ![eBasis i, eBasis i]).contDiff.comp
      (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := 2) (by show ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))).neg

lemma iter_negLap_contDiff {n : ℕ} {f : Euc n → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ ((negLap)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact negLap_contDiff ih

lemma norm_iteratedFDeriv_negLap_le {n : ℕ} {f : Euc n → ℂ} (hf : ContDiff ℝ ∞ f)
    (r : ℕ) (x : Euc n) :
    ‖iteratedFDeriv ℝ r (negLap f) x‖ ≤ (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) f x‖ := by
  have hterm : ∀ i : Fin n,
      ‖iteratedFDeriv ℝ r (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x‖ ≤
        ‖iteratedFDeriv ℝ (r + 2) f x‖ := fun i => by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
    rw [iteratedFDeriv_eval_two r (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) i v]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    congr 1
    exact prod_norm_snoc2 r i v
  unfold negLap
  have hneg : iteratedFDeriv ℝ r (fun y => -∑ i : Fin n,
      iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x =
      -iteratedFDeriv ℝ r (fun y => ∑ i : Fin n,
        iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := iteratedFDeriv_neg_apply
  rw [hneg, norm_neg]
  have hsum : iteratedFDeriv ℝ r (fun y => ∑ i : Fin n,
      iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x =
      ∑ i : Fin n, iteratedFDeriv ℝ r
        (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := by
    classical
    have : ∀ (S : Finset (Fin n)), iteratedFDeriv ℝ r (fun y => ∑ i ∈ S,
        iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x =
        ∑ i ∈ S, iteratedFDeriv ℝ r
          (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [iteratedFDeriv_fun_zero]
      | @insert j S hjS ih =>
        have hfn : (fun y => ∑ i ∈ insert j S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) =
            (fun y => iteratedFDeriv ℝ 2 f y ![eBasis j, eBasis j]) +
            (fun y => ∑ i ∈ S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) := by
          ext y; simp [sum_insert hjS]
        have hcd1 : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ 2 f y ![eBasis j, eBasis j]) :=
          (ContinuousMultilinearMap.apply ℝ _ ℂ ![eBasis j, eBasis j]).contDiff.comp
            (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := 2) (by show ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
        have hcd2 : ContDiff ℝ ∞
            (fun y => ∑ i ∈ S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) :=
          ContDiff.sum fun i _ =>
            (ContinuousMultilinearMap.apply ℝ _ ℂ ![eBasis i, eBasis i]).contDiff.comp
              (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := 2) (by show ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
        rw [hfn, iteratedFDeriv_add_apply (hcd1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hcd2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), ih, sum_insert hjS]
    exact this univ
  rw [hsum]
  calc ‖∑ i : Fin n, iteratedFDeriv ℝ r
        (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x‖
      ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ r
          (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ (r + 2) f x‖ := sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) f x‖ := by simp

lemma norm_iteratedFDeriv_iter_negLap_le {n : ℕ} {f : Euc n → ℂ} (hf : ContDiff ℝ ∞ f)
    (m r : ℕ) (x : Euc n) :
    ‖iteratedFDeriv ℝ r ((negLap)^[m] f) x‖ ≤
      (n : ℝ) ^ m * ‖iteratedFDeriv ℝ (r + 2 * m) f x‖ := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc ‖iteratedFDeriv ℝ r (negLap ((negLap)^[m] f)) x‖
        ≤ (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) ((negLap)^[m] f) x‖ :=
          norm_iteratedFDeriv_negLap_le (iter_negLap_contDiff hf m) r x
      _ ≤ (n : ℝ) * ((n : ℝ) ^ m * ‖iteratedFDeriv ℝ (r + 2 + 2 * m) f x‖) :=
          mul_le_mul_of_nonneg_left (ih (r + 2)) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (r + 2 * (m + 1)) f x‖ := by
          rw [show r + 2 + 2 * m = r + 2 * (m + 1) from by omega, pow_succ', mul_assoc]

lemma iter_negLap_congr_nhds {n : ℕ} {f g : Euc n → ℂ} {x : Euc n}
    (h : f =ᶠ[nhds x] g) (m : ℕ) : (negLap)^[m] f =ᶠ[nhds x] (negLap)^[m] g := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [ih.iteratedFDeriv ℝ 2] with y hy
    simp [negLap, hy]

structure VeryGoodSeq (n : ℕ) (a : ℕ → ℝ) : Prop extends GoodSeq a where
  decay : ∀ j, a j ≤ 1 / (4 * ((n : ℝ) + 1) * ((j : ℝ) + 1) ^ 8)

lemma VeryGoodSeq.cInf_bound {n : ℕ} {a : ℕ → ℝ} (ha : VeryGoodSeq n a) (m : ℕ) :
    cInf a m ≤ 2 * (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8 := by
  have hprod : ∏ j ∈ range m, a j ≤
      (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8 := by
    have hfac : ∏ j ∈ range m, ((j : ℝ) + 1) = m.factorial := by
      induction m with
      | zero => simp
      | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    calc ∏ j ∈ range m, a j
        ≤ ∏ j ∈ range m, (1 / (4 * ((n : ℝ) + 1)) / ((j : ℝ) + 1) ^ 8) :=
          prod_le_prod (fun j _ => (ha.pos j).le) fun j _ => by
            rw [div_div]; exact ha.decay j
      _ = (1 / (4 * ((n : ℝ) + 1))) ^ m / (∏ j ∈ range m, ((j : ℝ) + 1)) ^ 8 := by
          rw [prod_div_distrib, prod_const, card_range, prod_pow]
      _ = (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8 := by rw [hfac]
  calc cInf a m ≤ 2 * ∏ j ∈ range m, a j := cInf_le ha.toGoodSeq m
    _ ≤ 2 * ((1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left hprod zero_le_two
    _ = 2 * (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8 := by ring

lemma factorial_add_two_mul_sq_le (s m : ℕ) :
    ((s + 2 * m).factorial : ℝ) ^ 2 ≤
      (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m * (m.factorial : ℝ) ^ 4 := by
  have hchoose_le : ∀ N k, k ≤ N → N.choose k ≤ 2 ^ N := fun N k hk => by
    rw [← Nat.sum_range_choose N]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h1 : (s + 2 * m).factorial ≤ 2 ^ (s + 2 * m) * s.factorial * (2 * m).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s (2 * m))
    rw [Nat.add_sub_cancel_left] at hch; rw [← hch]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hchoose_le _ _ (Nat.le_add_right _ _)))
  have h2 : (2 * m).factorial ≤ 2 ^ (2 * m) * (m.factorial * m.factorial) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m from by omega] at hch; rw [← hch, mul_assoc]
    exact Nat.mul_le_mul_right _ (hchoose_le _ _ (by omega))
  have h16 : (2 : ℕ) ^ (2 * m) * 2 ^ (2 * m) = 16 ^ m := by
    rw [← pow_add, show 2 * m + 2 * m = 4 * m from by omega, pow_mul]; norm_num
  have h3 : (s + 2 * m).factorial ≤ 2 ^ s * s.factorial * 16 ^ m * m.factorial ^ 2 := by
    calc (s + 2 * m).factorial
        ≤ 2 ^ (s + 2 * m) * s.factorial * (2 ^ (2 * m) * (m.factorial * m.factorial)) :=
          h1.trans (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ s * s.factorial * (2 ^ (2 * m) * 2 ^ (2 * m)) * m.factorial ^ 2 := by
          rw [pow_add]; ring
      _ = 2 ^ s * s.factorial * 16 ^ m * m.factorial ^ 2 := by rw [h16]
  have h3r : ((s + 2 * m).factorial : ℝ) ≤
      2 ^ s * (s.factorial : ℝ) * 16 ^ m * (m.factorial : ℝ) ^ 2 := by exact_mod_cast h3
  calc ((s + 2 * m).factorial : ℝ) ^ 2
      ≤ (2 ^ s * (s.factorial : ℝ) * 16 ^ m * (m.factorial : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3r 2
    _ = (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m * (m.factorial : ℝ) ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [show (2 : ℝ) ^ (s * 2) = (2 ^ 2) ^ s from by rw [← pow_mul, mul_comm],
          show (16 : ℝ) ^ (m * 2) = (16 ^ 2) ^ m from by rw [← pow_mul, mul_comm]]
        norm_num

lemma summable_gevrey_series (C B : ℝ) (s : ℕ) :
    Summable (fun m : ℕ => 2 * C * B ^ (s + 2 * m) *
      (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ)) := by
  have heq : (fun m : ℕ => 2 * C * B ^ (s + 2 * m) *
      (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ)) =
      fun m => (2 * C * B ^ s * (4 ^ s * (s.factorial : ℝ) ^ 2)) *
        ((256 * B ^ 2) ^ m / (m.factorial : ℝ)) := by
    ext m; rw [pow_add, pow_mul, mul_pow]; ring
  rw [heq]
  exact (Real.summable_pow_div_factorial (256 * B ^ 2)).mul_left _

lemma gevrey_term_le {n : ℕ} {a : ℕ → ℝ} (ha : VeryGoodSeq n a) {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) {f : Euc n → ℂ} (hf : ContDiff ℝ ∞ f) {x : Euc n}
    (hfb : ∀ r, ‖iteratedFDeriv ℝ r f x‖ ≤ C * B ^ r * (r.factorial : ℝ) ^ 2) (s m : ℕ) :
    cInf a m * ‖iteratedFDeriv ℝ s ((negLap)^[m] f) x‖ ≤
      2 * C * B ^ (s + 2 * m) * (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ m * (1 / (4 * ((n : ℝ) + 1))) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by
      rw [mul_one_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfac : (m.factorial : ℝ) ^ 4 / (m.factorial : ℝ) ^ 8 ≤ 1 / (m.factorial : ℝ) := by
    have hf1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
    have hf3 : (1 : ℝ) ≤ (m.factorial : ℝ) ^ 3 := one_le_pow₀ hf1
    have hpos : (0 : ℝ) < m.factorial := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    calc (m.factorial : ℝ) ^ 4 * m.factorial = (m.factorial : ℝ) ^ 5 * 1 := by ring
      _ ≤ (m.factorial : ℝ) ^ 5 * (m.factorial : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hf3 (by positivity)
      _ = 1 * (m.factorial : ℝ) ^ 8 := by ring
  calc cInf a m * ‖iteratedFDeriv ℝ s ((negLap)^[m] f) x‖
      ≤ (2 * (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8) *
        ((n : ℝ) ^ m * (C * B ^ (s + 2 * m) * ((s + 2 * m).factorial : ℝ) ^ 2)) :=
        mul_le_mul (ha.cInf_bound m)
          ((norm_iteratedFDeriv_iter_negLap_le hf m s x).trans
            (mul_le_mul_of_nonneg_left (hfb (s + 2 * m)) (by positivity)))
          (norm_nonneg _) (by positivity)
    _ ≤ (2 * (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8) *
        ((n : ℝ) ^ m * (C * B ^ (s + 2 * m) *
          ((4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m * (m.factorial : ℝ) ^ 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (factorial_add_two_mul_sq_le s m) (by positivity))
          (by positivity)) (by positivity)
    _ = (2 * C * B ^ (s + 2 * m) * (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m) *
        ((n : ℝ) ^ m * (1 / (4 * ((n : ℝ) + 1))) ^ m) *
        ((m.factorial : ℝ) ^ 4 / (m.factorial : ℝ) ^ 8) := by ring
    _ ≤ (2 * C * B ^ (s + 2 * m) * (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m) * 1 *
        (1 / (m.factorial : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hfac
          (by positivity) (by positivity)
    _ = 2 * C * B ^ (s + 2 * m) * (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ) := by
        ring

def curryRight1 {n : ℕ} (m : ℕ) (w : Euc n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Euc n) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc n) ℂ :=
  ((ContinuousLinearMap.apply ℝ ℂ w).compContinuousMultilinearMapL ℝ
    (fun _ : Fin m => Euc n) (Euc n →L[ℝ] ℂ) ℂ).comp
    (continuousMultilinearCurryRightEquiv' ℝ m (Euc n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma curryRight1_apply {n : ℕ} (m : ℕ) (w : Euc n)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Euc n) ℂ) (v : Fin m → Euc n) :
    curryRight1 m w M v = M (Fin.snoc v w) := rfl

def curryRight2 {n : ℕ} (k : ℕ) (i : Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * (k + 1)) => Euc n) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (2 * k) => Euc n) ℂ :=
  (curryRight1 (2 * k) (eBasis i)).comp (curryRight1 (2 * k + 1) (eBasis i))

lemma norm_curryRight2_le {n : ℕ} (k : ℕ) (i : Fin n)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * (k + 1)) => Euc n) ℂ) :
    ‖curryRight2 k i M‖ ≤ ‖M‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun v => ?_
  simp only [curryRight2, ContinuousLinearMap.comp_apply, curryRight1_apply]
  refine (M.le_opNorm _).trans (le_of_eq ?_)
  congr 1
  exact prod_norm_snoc2 (2 * k) i v

def evLapCLM (n : ℕ) : ∀ m : ℕ,
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) => Euc n) ℂ →L[ℝ] ℂ
  | 0 => (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  | m + 1 => -∑ i : Fin n, (evLapCLM n m).comp (curryRight2 m i)

lemma iter_negLap_eq_evLapCLM_fin {n : ℕ} (m : ℕ) :
    ∀ {f : Euc n → ℂ} {x : Euc n},
      ContDiffAt ℝ (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) f x →
      (negLap)^[m] f x = evLapCLM n m (iteratedFDeriv ℝ (2 * m) f x) := by
  induction m with
  | zero => intro f x _; simp [evLapCLM]
  | succ m ih =>
    intro f x hf
    rw [Function.iterate_succ_apply]
    have hcd_nl : ∀ {y : Euc n},
        ContDiffAt ℝ (((2 * (m + 1) : ℕ) : ℕ∞) : WithTop ℕ∞) f y →
        ContDiffAt ℝ (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) (negLap f) y := fun {y} hy =>
      (ContDiffAt.sum fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
          ![eBasis i, eBasis i]).contDiff.contDiffAt.comp y
          (hy.iteratedFDeriv_right (i := 2) (m := ((2 * m : ℕ) : ℕ∞))
            (by norm_cast))).neg
    have hloc : (negLap)^[m] (negLap f) =ᶠ[nhds x]
        fun y => evLapCLM n m (iteratedFDeriv ℝ (2 * m) (negLap f) y) :=
      (hf.eventually (by intro h; exact ENat.natCast_ne_top (2 * (m + 1)) (WithTop.coe_injective h))).mono fun y hy => ih (hcd_nl hy)
    rw [hloc.self_of_nhds]
    simp only [evLapCLM, neg_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
    have hcd_i : ∀ i : Fin n, ContDiffAt ℝ (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
        ![eBasis i, eBasis i]).contDiff.contDiffAt.comp x
        (hf.iteratedFDeriv_right (i := 2) (m := ((2 * m : ℕ) : ℕ∞)) (by norm_cast))
    have hsum_d : iteratedFDeriv ℝ (2 * m) (negLap f) x =
        -∑ i : Fin n, iteratedFDeriv ℝ (2 * m)
          (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := by
      have hneg : negLap f =
          -(fun y => ∑ i : Fin n, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) := rfl
      rw [hneg, iteratedFDeriv_neg_apply]; congr 1
      have hS : ∀ S : Finset (Fin n), iteratedFDeriv ℝ (2 * m)
          (fun y => ∑ i ∈ S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x =
          ∑ i ∈ S, iteratedFDeriv ℝ (2 * m)
            (fun y => iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) x := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hjS ihS =>
          have hfn : (fun y => ∑ i ∈ insert j S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) =
              (fun y => iteratedFDeriv ℝ 2 f y ![eBasis j, eBasis j]) +
              (fun y => ∑ i ∈ S, iteratedFDeriv ℝ 2 f y ![eBasis i, eBasis i]) := by
            ext y; simp [sum_insert hjS]
          rw [hfn, iteratedFDeriv_add_apply (hcd_i j) (ContDiffAt.sum fun i _ => hcd_i i),
            ihS, sum_insert hjS]
      exact hS univ
    rw [hsum_d, map_neg, map_sum]; congr 1; refine sum_congr rfl fun i _ => ?_
    congr 1; ext v
    rw [iteratedFDeriv_eval_two (2 * m) hf i v]
    simp only [curryRight2, ContinuousLinearMap.comp_apply, curryRight1_apply]; rfl

lemma iter_negLap_eq_evLapCLM {n : ℕ} (m : ℕ) {f : Euc n → ℂ} {x : Euc n}
    (hf : ContDiffAt ℝ ∞ f x) :
    (negLap)^[m] f x = evLapCLM n m (iteratedFDeriv ℝ (2 * m) f x) :=
  iter_negLap_eq_evLapCLM_fin m (hf.of_le (WithTop.coe_le_coe.mpr le_top))

lemma ker_vanish_off_origin {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : VeryGoodSeq n a)
    {x : Euc n} (hx : 1 / 3 < ‖x‖) :
    ∑' m, (cInf a m : ℂ) * (negLap)^[m] (ker n a) x = 0 := by
  have hterm : ∀ m, (negLap)^[m] (ker n a) x =
      ∑' j, (bInf a j : ℂ) * ((-(((a j)⁻¹ : ℝ) : ℂ)) ^ m * yukawa n (a j) x) := fun m => by
    rw [iter_negLap_eq_evLapCLM m (ker_contDiff ha.toGoodSeq).contDiffAt,
      ker_off_origin_iteratedFDeriv hn ha.toGoodSeq (2 * m) hx]
    have hsm : Summable (fun j => (bInf a j : ℂ) •
        iteratedFDeriv ℝ (2 * m) (yukawa n (a j)) x) :=
      Summable.of_norm_bounded
        ((summable_abs_bInf ha.toGoodSeq).mul_right
          (heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * (2 * m).factorial)) fun j => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (yukawa_iteratedFDeriv_le hn (ha.pos j) hx (2 * m)) (abs_nonneg _)
    rw [(evLapCLM n m).map_tsum hsm]
    congr 1; ext j
    have hcd : ContDiffAt ℝ ∞ (yukawa n (a j)) x :=
      (yukawa_contDiffOn hn (ha.pos j)).contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
    rw [show (bInf a j : ℂ) • iteratedFDeriv ℝ (2 * m) (yukawa n (a j)) x =
        (bInf a j) • iteratedFDeriv ℝ (2 * m) (yukawa n (a j)) x from rfl,
      map_smul, ← iter_negLap_eq_evLapCLM m hcd, yukawa_iter_negLap hn (ha.pos j) m hx,
      Complex.real_smul]
  simp_rw [hterm, ← tsum_mul_left]
  let F : ℕ → ℕ → ℂ := fun m j =>
    (cInf a m : ℂ) * ((bInf a j : ℂ) * ((-(((a j)⁻¹ : ℝ) : ℂ)) ^ m * yukawa n (a j) x))
  have hF_bd : ∀ m j, ‖F m j‖ ≤ |bInf a j| *
      (2 * heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * 256 ^ m / (m.factorial : ℝ)) :=
    fun m j => by
      have heq : F m j = (cInf a m : ℂ) * ((bInf a j : ℂ) * (negLap)^[m] (yukawa n (a j)) x) := by
        simp only [F, yukawa_iter_negLap hn (ha.pos j) m hx]
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cInf_nonneg ha.toGoodSeq m),
        Complex.norm_real, Real.norm_eq_abs, mul_left_comm (cInf a m)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hlap_bd : ‖(negLap)^[m] (yukawa n (a j)) x‖ ≤
          (n : ℝ) ^ m * (heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * ((2 * m).factorial : ℝ) ^ 2) := by
        have hy := yukawa_iteratedFDeriv_le hn (ha.pos j) hx (2 * m)
        have hcd : ContDiffAt ℝ ∞ (yukawa n (a j)) x :=
          (yukawa_contDiffOn hn (ha.pos j)).contDiffAt
            ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
        have hev_le : ∀ k (M : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * k) => Euc n) ℂ),
            ‖evLapCLM n k M‖ ≤ (n : ℝ) ^ k * ‖M‖ := fun k => by
          induction k with
          | zero => intro M; simp [evLapCLM]
          | succ k ihk =>
            intro M
            simp only [evLapCLM, neg_apply, _root_.sum_apply,
              ContinuousLinearMap.comp_apply, norm_neg]
            calc ‖∑ i : Fin n, evLapCLM n k _‖
                ≤ ∑ i : Fin n, (n : ℝ) ^ k * ‖M‖ := (norm_sum_le _ _).trans
                  (sum_le_sum fun i _ => (ihk _).trans (mul_le_mul_of_nonneg_left
                    (norm_curryRight2_le k i M) (by positivity)))
              _ = (n : ℝ) ^ (k + 1) * ‖M‖ := by simp [pow_succ', mul_assoc]
        rw [iter_negLap_eq_evLapCLM m hcd]
        refine (hev_le m _).trans (mul_le_mul_of_nonneg_left (hy.trans ?_) (by positivity))
        have h1f : (1 : ℝ) ≤ ((2 * m).factorial : ℝ) :=
          Nat.one_le_cast.mpr (Nat.succ_le_of_lt (2 * m).factorial_pos)
        have hhc : 0 ≤ heatConst n := by dsimp [heatConst]; positivity
        have hfac : ((2 * m).factorial : ℝ) ≤ ((2 * m).factorial : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1f
        exact mul_le_mul_of_nonneg_left hfac (mul_nonneg hhc (by positivity))
      have hfac2 := factorial_add_two_mul_sq_le 0 m
      simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one,
        one_mul] at hfac2
      have h1 : (n : ℝ) ^ m * (1 / (4 * ((n : ℝ) + 1))) ^ m ≤ 1 := by
        rw [← mul_pow]; exact pow_le_one₀ (by positivity)
          (by rw [mul_one_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hfr : (m.factorial : ℝ) ^ 4 / (m.factorial : ℝ) ^ 8 ≤ 1 / (m.factorial : ℝ) := by
        have hf3 : (1 : ℝ) ≤ (m.factorial : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast m.factorial_pos)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (m.factorial : ℝ) ^ 4 * m.factorial = (m.factorial : ℝ) ^ 5 * 1 := by ring
          _ ≤ (m.factorial : ℝ) ^ 5 * (m.factorial : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left hf3 (by positivity)
          _ = 1 * (m.factorial : ℝ) ^ 8 := by ring
      calc cInf a m * ‖(negLap)^[m] (yukawa n (a j)) x‖
          ≤ (2 * (1 / (4 * ((n : ℝ) + 1))) ^ m / (m.factorial : ℝ) ^ 8) *
            ((n : ℝ) ^ m * (heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) *
              (256 ^ m * (m.factorial : ℝ) ^ 4))) :=
            mul_le_mul (ha.cInf_bound m)
              (hlap_bd.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hfac2 (by dsimp [heatConst]; positivity)) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = (2 * heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * 256 ^ m) *
            ((n : ℝ) ^ m * (1 / (4 * ((n : ℝ) + 1))) ^ m) *
            ((m.factorial : ℝ) ^ 4 / (m.factorial : ℝ) ^ 8) := by ring
        _ ≤ (2 * heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * 256 ^ m) * 1 *
            (1 / (m.factorial : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by dsimp [heatConst]; positivity)) hfr
              (by positivity) (by dsimp [heatConst]; positivity)
        _ = 2 * heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * m) * 256 ^ m / (m.factorial : ℝ) := by ring
  have hF_sum : Summable (Function.uncurry F) := by
    have hsm_m := summable_gevrey_series (heatConst n) (12 * (n : ℝ) ^ 2) 0
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at hsm_m
    have hprod : Summable (fun p : ℕ × ℕ => |bInf a p.2| *
        (2 * heatConst n * (12 * (n : ℝ) ^ 2) ^ (2 * p.1) * 256 ^ p.1 / (p.1.factorial : ℝ))) := by
      have := hsm_m.mul_of_nonneg (summable_abs_bInf ha.toGoodSeq)
        (fun _ => by dsimp [heatConst]; positivity) (fun _ => abs_nonneg _)
      exact this.congr fun p => mul_comm _ _
    exact Summable.of_norm_bounded hprod fun p => hF_bd p.1 p.2
  change ∑' m, ∑' j, F m j = 0
  have hF_swap : Summable (Function.uncurry fun j m => F m j) :=
    (hF_sum.comp_injective Prod.swap_injective).congr fun _ => rfl
  have hcomm : ∑' m, ∑' j, F m j = ∑' j, ∑' m, F m j := by
    have h1 : ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' m, ∑' j, F m j :=
      hF_sum.tsum_prod' (fun m => hF_sum.prod_factor m)
    have h2 : ∑' p : ℕ × ℕ, F p.2 p.1 = ∑' j, ∑' m, F m j :=
      hF_swap.tsum_prod' (fun j => hF_swap.prod_factor j)
    rw [← h1, ← h2]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => F p.2 p.1)
  rw [hcomm]
  have hinner : ∀ j, ∑' m, F m j = 0 := fun j => by
    have heq : (fun m => F m j) = fun m =>
        ((bInf a j : ℂ) * yukawa n (a j) x) *
          (((-1 : ℝ) ^ m * cInf a m * (a j)⁻¹ ^ m : ℝ) : ℂ) := by
      ext m; simp only [F]; push_cast; ring
    rw [heq, tsum_mul_left, ← Complex.ofReal_tsum, cInf_root_zero ha.toGoodSeq j,
      Complex.ofReal_zero, mul_zero]
  simp [hinner]

/-! ### Test functions `phiFun` and `psiFun` -/

def phiFun (n : ℕ) (a : ℕ → ℝ) (x : Euc n) : ℂ := cutoff n x * ker n a x

lemma phiFun_contDiff {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) : ContDiff ℝ ∞ (phiFun n a) :=
  (cutoff_contDiff n).mul (ker_contDiff ha)

lemma phiFun_tsupport {n : ℕ} (a : ℕ → ℝ) : tsupport (phiFun n a) ⊆ box2 n :=
  closure_minimal (fun _ hx => by_contra fun h => hx (by simp [phiFun, cutoff_eq_zero_of_not_mem h]))
    (isCompact_box2 n).isClosed

lemma phiFun_off_origin_gevrey (n : ℕ) (hn : 0 < n) :
    ∃ C ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ {a : ℕ → ℝ}, GoodSeq a →
      ∀ {x : Euc n}, 1 / 3 < ‖x‖ → ∀ r,
        ‖iteratedFDeriv ℝ r (phiFun n a) x‖ ≤ C * B ^ r * (r.factorial : ℝ) ^ 2 := by
  obtain ⟨Cc, hCc, Bc, hBc, hcut⟩ := cutoff_gevrey n
  have hhc1 : (1 : ℝ) ≤ 4 * heatConst n := by
    dsimp [heatConst]
    have : (0 : ℝ) ≤ (100 * (n : ℝ)) ^ n * (n.factorial : ℝ) := by positivity
    linarith
  refine ⟨Cc * (4 * heatConst n), by nlinarith,
    Bc + 12 * (n : ℝ) ^ 2, by linarith [show (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 by positivity],
    fun {a} ha {x} hx r => ?_⟩
  refine gevrey2_mul (by positivity) (by positivity)
    (by dsimp [heatConst]; positivity) (by positivity)
    (cutoff_contDiff n) (ker_contDiff ha) (fun m => hcut m x) (fun m => ?_) r
  refine (ker_off_origin_bound hn ha hx m).trans ?_
  have h1f : (1 : ℝ) ≤ (m.factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt m.factorial_pos)
  have hhc : 0 ≤ 4 * heatConst n := by dsimp [heatConst]; positivity
  have hfac : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1f
  exact mul_le_mul_of_nonneg_left hfac (mul_nonneg hhc (pow_nonneg (by positivity) m))

def psiFun (n : ℕ) (a : ℕ → ℝ) (x : Euc n) : ℂ :=
  if 1 / 3 < ‖x‖ then ∑' m, (cInf a m : ℂ) * (negLap)^[m] (phiFun n a) x else 0

lemma psiFun_eq_zero_on_ball {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : VeryGoodSeq n a)
    {x : Euc n} (hx : ‖x‖ < 1) : psiFun n a x = 0 := by
  unfold psiFun
  split_ifs with h3
  · have hloc : phiFun n a =ᶠ[nhds x] ker n a := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc n) zero_lt_one |> fun _ =>
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y (hy : ‖y‖ < 1)
      simp [phiFun, cutoff_eq_one hy.le]
    have hlap : ∀ m, (negLap)^[m] (phiFun n a) x = (negLap)^[m] (ker n a) x :=
      fun m => (iter_negLap_congr_nhds hloc m).self_of_nhds
    simp_rw [hlap]
    exact ker_vanish_off_origin hn ha h3
  · rfl

lemma psiFun_iteratedFDeriv_off_origin {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : VeryGoodSeq n a)
    (s : ℕ) :
    (∀ x : Euc n, 1 / 3 < ‖x‖ → iteratedFDeriv ℝ s (psiFun n a) x =
      ∑' m, (cInf a m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n a)) x) ∧
    (∀ x : Euc n, 1 / 3 < ‖x‖ → DifferentiableAt ℝ (iteratedFDeriv ℝ s (psiFun n a)) x) := by
  obtain ⟨C, hC, B, hB, hphi⟩ := phiFun_off_origin_gevrey n hn
  let dom : ℕ → ℕ → ℝ := fun k m =>
    2 * C * B ^ (k + 2 * m) * (4 ^ k * (k.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ)
  have hdom : ∀ k, Summable (dom k) := fun k => summable_gevrey_series C B k
  have hbd : ∀ k m (y : Euc n), 1 / 3 < ‖y‖ →
      ‖(cInf a m) • iteratedFDeriv ℝ k ((negLap)^[m] (phiFun n a)) y‖ ≤ dom k m :=
    fun k m y hy => by
      rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg ha.toGoodSeq m)]
      exact gevrey_term_le ha (by linarith) (by linarith) (phiFun_contDiff ha.toGoodSeq)
        (hphi ha.toGoodSeq hy) k m
  have hopen : IsOpen {y : Euc n | 1 / 3 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hstep : ∀ k (x : Euc n), 1 / 3 < ‖x‖ → HasFDerivAt
      (fun y => ∑' m, (cInf a m) • iteratedFDeriv ℝ k ((negLap)^[m] (phiFun n a)) y)
      (∑' m, (cInf a m) • fderiv ℝ (iteratedFDeriv ℝ k ((negLap)^[m] (phiFun n a))) x) x :=
    fun k x hx =>
      hasFDerivAt_tsum_of_isPreconnected (hdom (k + 1)) Metric.isOpen_ball
        (convex_ball x ((‖x‖ - 1 / 3) / 2)).isPreconnected
        (fun m y _ => (((iter_negLap_contDiff (phiFun_contDiff ha.toGoodSeq) m).contDiffAt.iteratedFDeriv_right
          (m := (1 : ℕ∞)) (i := k) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (cInf a m))
        (fun m y hy => by
          have hy3 : 1 / 3 < ‖y‖ := by
            have h1 : ‖x - y‖ < (‖x‖ - 1 / 3) / 2 := by
              simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy
            linarith [norm_sub_norm_le x y]
          rw [norm_smul, norm_fderiv_iteratedFDeriv, ← norm_smul]
          exact hbd (k + 1) m y hy3)
        (Metric.mem_ball_self (by linarith))
        (Summable.of_norm_bounded (hdom k) fun m => hbd k m x hx)
        (Metric.mem_ball_self (by linarith))
  induction s with
  | zero =>
    have heq : ∀ x : Euc n, 1 / 3 < ‖x‖ → iteratedFDeriv ℝ 0 (psiFun n a) x =
        ∑' m, (cInf a m) • iteratedFDeriv ℝ 0 ((negLap)^[m] (phiFun n a)) x := fun x hx => by
      let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hsm : Summable (fun m => (cInf a m : ℂ) * (negLap)^[m] (phiFun n a) x) :=
        Summable.of_norm_bounded (hdom 0) fun m => by
          rw [norm_ofReal_mul_eq_smul_zero]; exact hbd 0 m x hx
      change L (psiFun n a x) = ∑' m, (cInf a m) • L ((negLap)^[m] (phiFun n a) x)
      simp only [psiFun, hx, ↓reduceIte]
      rw [L.map_tsum hsm]
      exact tsum_congr fun m => by rw [← Complex.real_smul, map_smul]
    exact ⟨heq, fun x hx => ((hstep 0 x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hx) heq)).differentiableAt⟩
  | succ s ih =>
    have heq : ∀ x : Euc n, 1 / 3 < ‖x‖ → iteratedFDeriv ℝ (s + 1) (psiFun n a) x =
        ∑' m, (cInf a m) • iteratedFDeriv ℝ (s + 1) ((negLap)^[m] (phiFun n a)) x := fun x hx => by
      have hfd := ((hstep s x hx).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hx) ih.1)).fderiv
      let eL := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (s + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
      have hsm1 : Summable (fun m => (cInf a m) •
          iteratedFDeriv ℝ (s + 1) ((negLap)^[m] (phiFun n a)) x) :=
        Summable.of_norm_bounded (hdom (s + 1)) fun m => hbd (s + 1) m x hx
      have hhs : HasSum (fun m => (cInf a m) •
          fderiv ℝ (iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n a))) x)
          (eL.symm (∑' m, (cInf a m) •
            iteratedFDeriv ℝ (s + 1) ((negLap)^[m] (phiFun n a)) x)) :=
        (hsm1.hasSum.map eL.symm.toAddMonoidHom eL.symm.continuous).congr_fun fun m => by
          exact (curry_smul_iteratedFDeriv_succ _ _ _).symm
      have h1 : iteratedFDeriv ℝ (s + 1) (psiFun n a) x =
          eL (fderiv ℝ (iteratedFDeriv ℝ s (psiFun n a)) x) := by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      rw [h1, hfd, hhs.tsum_eq, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨heq, fun x hx => ((hstep (s + 1) x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hx) heq)).differentiableAt⟩

lemma psiFun_contDiff {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} (ha : VeryGoodSeq n a) :
    ContDiff ℝ ∞ (psiFun n a) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : 1 / 3 < ‖x‖
  · have hopen : IsOpen {y : Euc n | 1 / 3 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hcd : ContDiffOn ℝ ∞ (psiFun n a) {y : Euc n | 1 / 3 < ‖y‖} := by
      refine contDiffOn_of_differentiableOn (n := (⊤ : ℕ∞)) fun k _ y hy => ?_
      exact (((psiFun_iteratedFDeriv_off_origin hn ha k).2 y hy).differentiableWithinAt).congr
        (fun z hz => iteratedFDerivWithin_of_isOpen (n := k) hopen hz)
        (iteratedFDerivWithin_of_isOpen (n := k) hopen hy)
    exact hcd.contDiffAt (hopen.mem_nhds hx)
  · have hx1 : ‖x‖ < 1 := by linarith
    have hloc : psiFun n a =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx1)
        fun y hy => psiFun_eq_zero_on_ball hn ha hy
    exact contDiffAt_const.congr_of_eventuallyEq hloc

lemma psiFun_tsupport {n : ℕ} {a : ℕ → ℝ} (_ha : GoodSeq a) : tsupport (psiFun n a) ⊆ box2 n := by
  refine closure_minimal (fun x hx => by_contra fun hnot => hx ?_) (isCompact_box2 n).isClosed
  unfold psiFun
  split_ifs with h3
  · have hloc : phiFun n a =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem ((isCompact_box2 n).isClosed.isOpen_compl.mem_nhds hnot)
        fun y hy => by simp [phiFun, cutoff_eq_zero_of_not_mem hy]
    have hlap : ∀ m, (negLap)^[m] (phiFun n a) x = 0 := fun m => by
      rw [(iter_negLap_congr_nhds hloc m).self_of_nhds]
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        have : negLap (0 : Euc n → ℂ) = 0 := by ext z; simp [negLap]
        rw [this]; exact ih
    simp [hlap]
  · rfl

/-! ### Integration by parts and two-convolution identity -/

set_option maxHeartbeats 800000 in
lemma ibp_negLap {n : ℕ} {u v : Euc n → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsupp : HasCompactSupport v) (x : Euc n) :
    ∫ y : Euc n, u y * negLap v (x - y) = ∫ y : Euc n, negLap u y * v (x - y) := by
  have h1d : ∀ (a b : ℝ → ℂ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → HasCompactSupport b →
      ∫ s : ℝ, a s * iteratedDeriv 2 b s = ∫ s : ℝ, iteratedDeriv 2 a s * b s := by
    intro a b ha hb hsb
    have hibp : ∀ (p q : ℝ → ℂ), ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
        (HasCompactSupport p ∨ HasCompactSupport q) →
        ∫ s : ℝ, p s * deriv q s = -∫ s : ℝ, deriv p s * q s := fun p q hp hq hspq => by
      have hcs : HasCompactSupport (fun s => p s * q s) := by
        rcases hspq with h | h
        · exact h.mul_right
        · exact h.mul_left
      obtain ⟨R0, hR0⟩ := hcs.isCompact.isBounded.subset_ball (0 : ℝ)
      let R : ℝ := max R0 1
      have hR : tsupport (fun s => p s * q s) ⊆ Set.Ioo (-R) R := hR0.trans fun s hs => by
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
        exact ⟨by linarith [le_max_left R0 1], by linarith [le_max_left R0 1]⟩
      have hsupp_pq : ∀ s, R ≤ |s| → p s * q s = 0 := fun s hs =>
        image_eq_zero_of_notMem_tsupport (f := fun t => p t * q t) fun hm => by
          have := hR hm; rw [le_abs] at hs; rcases hs with h | h <;> linarith [this.1, this.2]
      have hcs1 : HasCompactSupport (fun s => p s * deriv q s) := by
        rcases hspq with h | h
        · exact h.mul_right
        · exact (h.deriv).mul_left
      have hcs2 : HasCompactSupport (fun s => deriv p s * q s) := by
        rcases hspq with h | h
        · exact (h.deriv).mul_right
        · exact h.mul_left
      have hi1 : Integrable (fun s => p s * deriv q s) :=
        (hp.continuous.mul (hq.continuous_deriv (by simp))).integrable_of_hasCompactSupport hcs1
      have hi2 : Integrable (fun s => deriv p s * q s) :=
        ((hp.continuous_deriv (by simp)).mul hq.continuous).integrable_of_hasCompactSupport hcs2
      have hzero : ∫ s : ℝ, (deriv p s * q s + p s * deriv q s) = 0 := by
        have hderiv : ∀ s, HasDerivAt (fun t => p t * q t)
            (deriv p s * q s + p s * deriv q s) s := fun s =>
          ((hp.differentiable (by simp) s).hasDerivAt).mul
            ((hq.differentiable (by simp) s).hasDerivAt)
        have hz := integral_of_hasDerivAt_of_tendsto hderiv (hi2.add hi1)
          ((tendsto_const_nhds (x := (0 : ℂ))).congr' (by
            filter_upwards [eventually_le_atBot (-R)] with s hs
            exact (hsupp_pq s (le_abs.mpr (Or.inr (by linarith)))).symm))
          ((tendsto_const_nhds (x := (0 : ℂ))).congr' (by
            filter_upwards [eventually_ge_atTop R] with s hs
            exact (hsupp_pq s (le_abs.mpr (Or.inl hs))).symm))
        rwa [sub_zero] at hz
      rw [integral_add hi2 hi1] at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    have hid2 : ∀ g : ℝ → ℂ, iteratedDeriv 2 g = deriv (deriv g) := fun g => by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [hid2]
    have hcd_d : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (deriv g) := fun {g} hg =>
      contDiff_infty.mpr fun k => (contDiff_succ_iff_deriv.mp
        (hg.of_le (WithTop.coe_le_coe.mpr (le_top : (((k + 1 : ℕ) : ℕ∞) : ℕ∞) ≤ ⊤)))).2.2
    have hd1 : ContDiff ℝ ∞ (deriv a) := hcd_d ha
    have hd2 : ContDiff ℝ ∞ (deriv b) := hcd_d hb
    rw [hibp a (deriv b) ha hd2 (Or.inr hsb.deriv),
      hibp (deriv a) b hd1 hb (Or.inr hsb), neg_neg]
  have hcoord : ∀ i : Fin n,
      ∫ y : Euc n, u y * iteratedFDeriv ℝ 2 v (x - y) ![eBasis i, eBasis i] =
      ∫ y : Euc n, iteratedFDeriv ℝ 2 u y ![eBasis i, eBasis i] * v (x - y) := fun i => by
    let eE : Euc n ≃ᵐ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv
    have hmpE : MeasurePreserving eE volume volume := PiLp.volume_preserving_ofLp (Fin n)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
    let eF := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmpF : MeasurePreserving eF volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let Φ : Euc (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := eE.trans eF
    have hmp : MeasurePreserving Φ volume (volume.prod volume) := hmpE.trans hmpF
    have hΦ_symm : ∀ (s : ℝ) (w : Fin m → ℝ),
        Φ.symm (s, w) = Φ.symm (0, w) + s • eBasis i := fun s w => by
      ext j
      have happ : ∀ t : ℝ, (Φ.symm (t, w)).ofLp j = i.insertNth (α := fun _ => ℝ) t w j := fun _ => rfl
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, happ s, happ 0, eBasis, PiLp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
        rw [if_neg hji, ← hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        ring
    have hcs_vxy : HasCompactSupport (fun y => v (x - y)) :=
      hsupp.comp_homeomorph (Homeomorph.subLeft x)
    let ev2 : (Euc (m + 1) [×2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc (m + 1)) ℂ ![eBasis i, eBasis i]
    have hiL : Integrable (fun y =>
        u y * iteratedFDeriv ℝ 2 v (x - y) ![eBasis i, eBasis i]) := by
      have hcont : Continuous (fun y =>
          u y * iteratedFDeriv ℝ 2 v (x - y) ![eBasis i, eBasis i]) :=
        hu.continuous.mul ((ev2.continuous.comp
          (hv.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))).comp
          (continuous_const.sub continuous_id))
      have hcs2 : HasCompactSupport (fun z => ev2 (iteratedFDeriv ℝ 2 v z)) :=
        (hsupp.iteratedFDeriv 2).comp_left (map_zero ev2)
      exact hcont.integrable_of_hasCompactSupport
        ((hcs2.comp_homeomorph (Homeomorph.subLeft x)).mul_left)
    have hiR : Integrable (fun y =>
        iteratedFDeriv ℝ 2 u y ![eBasis i, eBasis i] * v (x - y)) :=
      ((ev2.continuous.comp
        (hu.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))).mul
        (hv.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hcs_vxy.mul_left
    have hL1 := (hmp.symm.integral_comp' (g := fun y =>
      u y * iteratedFDeriv ℝ 2 v (x - y) ![eBasis i, eBasis i])).symm
    have hR1 := (hmp.symm.integral_comp' (g := fun y =>
      iteratedFDeriv ℝ 2 u y ![eBasis i, eBasis i] * v (x - y))).symm
    rw [hL1, hR1,
      integral_prod_symm (fun p : ℝ × (Fin m → ℝ) =>
        u (Φ.symm p) * iteratedFDeriv ℝ 2 v (x - Φ.symm p) ![eBasis i, eBasis i])
        (hmp.symm.integrable_comp_of_integrable hiL),
      integral_prod_symm (fun p : ℝ × (Fin m → ℝ) =>
        iteratedFDeriv ℝ 2 u (Φ.symm p) ![eBasis i, eBasis i] * v (x - Φ.symm p))
        (hmp.symm.integrable_comp_of_integrable hiR)]
    congr 1; ext w
    let y0 := Φ.symm (0, w)
    let a : ℝ → ℂ := fun s => u (y0 + s • eBasis i)
    let b : ℝ → ℂ := fun s => v (x - (y0 + s • eBasis i))
    have ha : ContDiff ℝ ∞ a :=
      hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hb : ContDiff ℝ ∞ b :=
      hv.comp (contDiff_const.sub (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hsb : HasCompactSupport b := by
      obtain ⟨R, hR⟩ := hcs_vxy.isCompact.isBounded.subset_ball (0 : Euc (m + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + ‖y0‖))
        (b := R + ‖y0‖)) fun s hs => ?_
      have hmem : y0 + s • eBasis i ∈ tsupport (fun y => v (x - y)) :=
        subset_closure (by simpa [b] using hs)
      have hlt : ‖y0 + s • eBasis i‖ < R := by simpa using hR hmem
      have h1 : |s| - ‖y0‖ ≤ ‖y0 + s • eBasis i‖ := by
        have := norm_sub_norm_le (s • eBasis i) (-y0)
        simpa [norm_smul, norm_eBasis, add_comm] using this
      rw [Set.mem_Icc, ← abs_le]; linarith
    have ha2 : ∀ s, iteratedDeriv 2 a s =
        iteratedFDeriv ℝ 2 u (y0 + s • eBasis i) ![eBasis i, eBasis i] := fun s => by
      have htr : iteratedDeriv 2 a s =
          iteratedDeriv 2 (fun t : ℝ => u ((y0 + s • eBasis i) + t • eBasis i)) 0 := by
        have hfn : (fun t : ℝ => u ((y0 + s • eBasis i) + t • eBasis i)) =
            fun t => a (t + s) := by ext t; simp only [a, add_smul]; congr 1; abel
        rw [hfn, congrFun (iteratedDeriv_comp_add_const 2 a s) 0, zero_add]
      rw [htr]
      have hdf : DifferentiableAt ℝ (fderiv ℝ u) (y0 + s • eBasis i) :=
        (hu.contDiffAt.fderiv_right (m := (1 : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
      have hl0 : HasDerivAt (fun r : ℝ => (y0 + s • eBasis i) + r • eBasis i) (eBasis i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eBasis i)).const_add (y0 + s • eBasis i)
      have h0eq : (y0 + s • eBasis i) + (0 : ℝ) • eBasis i = y0 + s • eBasis i := by simp
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0eq.symm ▸ hdf.hasFDerivAt) hl0
      have hd2 : deriv (fun t : ℝ => fderiv ℝ u ((y0 + s • eBasis i) + t • eBasis i) (eBasis i)) 0 =
          (fderiv ℝ (fderiv ℝ u) (y0 + s • eBasis i) (eBasis i)) (eBasis i) := by
        rw [h0eq] at hcomp
        exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (ContinuousLinearMap.apply ℝ ℂ (eBasis i)).hasFDerivAt hcomp).deriv
      have heq1 : deriv a = fun q : ℝ => fderiv ℝ u (y0 + q • eBasis i) (eBasis i) := funext fun q => by
        have hl : HasDerivAt (fun r : ℝ => y0 + r • eBasis i) (eBasis i) q := by
          simpa using ((hasDerivAt_id q).smul_const (eBasis i)).const_add y0
        exact (HasFDerivAt.comp_hasDerivAt q ((hu.differentiable (by simp) _).hasFDerivAt) hl).deriv
      have hid : iteratedDeriv 2 a s =
          deriv (fun t : ℝ => fderiv ℝ u ((y0 + s • eBasis i) + t • eBasis i) (eBasis i)) 0 := by
        change iteratedDeriv (1 + 1) a s = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have heq2 : (fun t : ℝ => fderiv ℝ u ((y0 + s • eBasis i) + t • eBasis i) (eBasis i)) =
            fun t : ℝ => deriv a (t + s) := by
          ext t; rw [heq1]; congr 2; rw [add_comm t s, add_smul, add_assoc]
        rw [heq2, deriv_comp_add_const (deriv a) s 0, zero_add]
      rw [← htr, hid, hd2, iteratedFDeriv_two_apply]; rfl
    have hb2 : ∀ s, iteratedDeriv 2 b s =
        iteratedFDeriv ℝ 2 v (x - (y0 + s • eBasis i)) ![eBasis i, eBasis i] := fun s => by
      have htr : iteratedDeriv 2 b s =
          iteratedDeriv 2 (fun t : ℝ => v ((x - (y0 + s • eBasis i)) + t • (-eBasis i))) 0 := by
        have hfn : (fun t : ℝ => v ((x - (y0 + s • eBasis i)) + t • (-eBasis i))) =
            fun t => b (t + s) := by ext t; simp only [b, add_smul, smul_neg]; congr 1; abel
        rw [hfn, congrFun (iteratedDeriv_comp_add_const 2 b s) 0, zero_add]
      rw [htr]
      have hdf : DifferentiableAt ℝ (fderiv ℝ v) (x - (y0 + s • eBasis i)) :=
        (hv.contDiffAt.fderiv_right (m := (1 : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
      have hl0 : HasDerivAt (fun r : ℝ => (x - (y0 + s • eBasis i)) + r • (-eBasis i)) (-eBasis i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-eBasis i)).const_add
          (x - (y0 + s • eBasis i))
      have h0eq : (x - (y0 + s • eBasis i)) + (0 : ℝ) • (-eBasis i) = x - (y0 + s • eBasis i) := by simp
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0eq.symm ▸ hdf.hasFDerivAt) hl0
      have hd2 : deriv (fun t : ℝ =>
            fderiv ℝ v ((x - (y0 + s • eBasis i)) + t • (-eBasis i)) (-eBasis i)) 0 =
          (fderiv ℝ (fderiv ℝ v) (x - (y0 + s • eBasis i)) (-eBasis i)) (-eBasis i) := by
        rw [h0eq] at hcomp
        exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (ContinuousLinearMap.apply ℝ ℂ (-eBasis i)).hasFDerivAt hcomp).deriv
      have heq1 : deriv b = fun q : ℝ => fderiv ℝ v (x - (y0 + q • eBasis i)) (-eBasis i) :=
        funext fun q => by
          have h1 : HasDerivAt (fun r : ℝ => y0 + r • eBasis i) (eBasis i) q := by
            simpa using ((hasDerivAt_id q).smul_const (eBasis i)).const_add y0
          have hl : HasDerivAt (fun r : ℝ => x - (y0 + r • eBasis i)) (-eBasis i) q := by
            simpa using h1.const_sub x
          exact (HasFDerivAt.comp_hasDerivAt q ((hv.differentiable (by simp) _).hasFDerivAt) hl).deriv
      have hid : iteratedDeriv 2 b s =
          deriv (fun t : ℝ =>
            fderiv ℝ v ((x - (y0 + s • eBasis i)) + t • (-eBasis i)) (-eBasis i)) 0 := by
        change iteratedDeriv (1 + 1) b s = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have heq2 : (fun t : ℝ =>
              fderiv ℝ v ((x - (y0 + s • eBasis i)) + t • (-eBasis i)) (-eBasis i)) =
            fun t : ℝ => deriv b (t + s) := by
          ext t; rw [heq1]; congr 2; rw [add_comm t s, add_smul, smul_neg]; abel
        rw [heq2, deriv_comp_add_const (deriv b) s 0, zero_add]
      rw [← htr, hid, hd2]; simp [map_neg, iteratedFDeriv_two_apply]
    have hcongr1 : ∀ s : ℝ, u (Φ.symm (s, w)) *
        iteratedFDeriv ℝ 2 v (x - Φ.symm (s, w)) ![eBasis i, eBasis i] =
        a s * iteratedDeriv 2 b s := fun s => by rw [hΦ_symm s w, ← hb2 s]
    have hcongr2 : ∀ s : ℝ,
        iteratedFDeriv ℝ 2 u (Φ.symm (s, w)) ![eBasis i, eBasis i] * v (x - Φ.symm (s, w)) =
        iteratedDeriv 2 a s * b s := fun s => by rw [hΦ_symm s w, ← ha2 s]
    simp_rw [hcongr1, hcongr2]
    exact h1d a b ha hb hsb
  have hcs_vxy : HasCompactSupport (fun y : Euc n => v (x - y)) :=
    hsupp.comp_homeomorph (Homeomorph.subLeft x)
  simp only [negLap, mul_neg, neg_mul, mul_sum, sum_mul, integral_neg]
  have hiL : ∀ i ∈ (univ : Finset (Fin n)),
      Integrable (fun a : Euc n => u a * iteratedFDeriv ℝ 2 v (x - a) ![eBasis i, eBasis i]) :=
    fun i _ => by
      have hc : Continuous (fun a : Euc n => u a * iteratedFDeriv ℝ 2 v (x - a) ![eBasis i, eBasis i]) :=
        hu.continuous.mul (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
          ![eBasis i, eBasis i]).continuous.comp
          (hv.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))).comp
          (continuous_const.sub continuous_id))
      have hcs : HasCompactSupport (fun a : Euc n =>
          u a * iteratedFDeriv ℝ 2 v (x - a) ![eBasis i, eBasis i]) :=
        (((hsupp.iteratedFDeriv 2).comp_left (map_zero
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ ![eBasis i, eBasis i]))).comp_homeomorph
          (Homeomorph.subLeft x)).mul_left
      exact hc.integrable_of_hasCompactSupport hcs
  have hiR : ∀ i ∈ (univ : Finset (Fin n)),
      Integrable (fun a : Euc n => iteratedFDeriv ℝ 2 u a ![eBasis i, eBasis i] * v (x - a)) :=
    fun i _ => by
      have hc : Continuous (fun a : Euc n => iteratedFDeriv ℝ 2 u a ![eBasis i, eBasis i] * v (x - a)) :=
        (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc n) ℂ
          ![eBasis i, eBasis i]).continuous.comp
          (hu.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))).mul
          (hv.continuous.comp (continuous_const.sub continuous_id)))
      exact hc.integrable_of_hasCompactSupport hcs_vxy.mul_left
  rw [integral_finsetSum univ hiL, integral_finsetSum univ hiR]
  simp_rw [hcoord]

lemma ibp_iter_negLap {n : ℕ} {u v : Euc n → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsupp : HasCompactSupport v) (m : ℕ) (x : Euc n) :
    ∫ y : Euc n, u y * (negLap)^[m] v (x - y) = ∫ y : Euc n, (negLap)^[m] u y * v (x - y) := by
  have hsupp_m : ∀ k, HasCompactSupport ((negLap)^[k] v) := fun k => by
    induction k with
    | zero => exact hsupp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine HasCompactSupport.of_support_subset_isCompact ih.isCompact fun y hy => ?_
      by_contra hnot
      have h0 : (negLap)^[k] v =ᶠ[nhds y] 0 :=
        Filter.eventually_of_mem (ih.isCompact.isClosed.isOpen_compl.mem_nhds hnot)
          fun z hz => image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [negLap, (h0.iteratedFDeriv ℝ 2).self_of_nhds])
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ibp_negLap hu (iter_negLap_contDiff hv m) (hsupp_m m) x,
      ih (negLap_contDiff hu), Function.iterate_succ_apply]

lemma fourier_ker_approx {n : ℕ} {a : ℕ → ℝ} (ha : GoodSeq a) (f : Test n) (x : Euc n) :
    Tendsto (fun M => ∫ y : Euc n,
        (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y) * f (x - y))
      atTop (nhds (f x)) := by
  let fS : SchwartzMap (Euc n) ℂ := f.hasCompactSupport.toSchwartzMap f.contDiff
  have hf_cont : Continuous (f : Euc n → ℂ) := f.continuous
  have hf_int : Integrable (f : Euc n → ℂ) := fS.integrable
  have hFf_int : Integrable (𝓕 (f : Euc n → ℂ)) :=
    (SchwartzMap.fourierTransformCLM ℂ fS).integrable
  have hstep : ∀ M, ∫ y : Euc n,
      (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y) * f (x - y) =
      ∫ ξ : Euc n, (((∏' k, (1 + a (k + M) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))⁻¹ : ℝ) : ℂ) *
        pw x ξ * 𝓕 (f : Euc n → ℂ) ξ := fun M => by
    have hkerM : ∀ y, ∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y =
        ∫ ξ : Euc n, (((∏' k, (1 + a (k + M) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))⁻¹ : ℝ) : ℂ) *
          pw y ξ := fun y => by
      have hint : ∀ m ∈ range (M + 1), Integrable (fun ξ : Euc n =>
          (cFin a M m : ℂ) * ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m *
            (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * pw y ξ)) := fun m _ => by
        obtain ⟨c, hc, hca⟩ := min_coeff_pos ha (2 * m + n)
        refine Integrable.const_mul (Integrable.mono'
          ((integrable_domInt n hc (2 * m)).const_mul ((2 * Real.pi) ^ (2 * m))) ?_
          (Filter.Eventually.of_forall fun ξ => ?_)) _
        · refine (Complex.continuous_ofReal.comp
            (((continuous_const.mul (continuous_norm.pow 2)).pow m).mul
              (((continuous_Phi ha).comp continuous_norm).inv₀
                fun ξ => (Phi_pos ha (by positivity)).ne'))).mul ?_ |>.aestronglyMeasurable
          unfold pw; exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
        · rw [norm_mul, norm_pw, mul_one, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (by positivity) (inv_nonneg.mpr (Phi_pos ha (by positivity)).le))]
          calc (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ m * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹
              = (2 * Real.pi) ^ (2 * m) *
                (‖ξ‖ ^ (2 * m) * (Phi a (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹) := by
                rw [pow_mul, pow_mul]; ring
            _ ≤ (2 * Real.pi) ^ (2 * m) * domInt n c (2 * m) ξ :=
                mul_le_mul_of_nonneg_left (inv_Phi_dom_le ha hc (2 * m) hca ξ) (by positivity)
      simp_rw [ker_iter_negLap ha, ← integral_const_mul]
      rw [← integral_finsetSum (range (M + 1)) hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      set t := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
      have ht : 0 ≤ t := by positivity
      have hpoly : ∑ m ∈ range (M + 1),
          (cFin a M m : ℂ) * (((t ^ m * (Phi a t)⁻¹ : ℝ) : ℂ) * pw y ξ) =
          ((((∑ m ∈ range (M + 1), cFin a M m * t ^ m) / Phi a t : ℝ) : ℂ)) * pw y ξ := by
        rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_sum, sum_mul, sum_mul]
        congr 1; ext m; push_cast; ring
      dsimp only; change ∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (((t ^ m * (Phi a t)⁻¹ : ℝ) : ℂ) * pw y ξ) = _
      rw [hpoly, cFin_poly, Phi_div_prod ha ht M]
    simp_rw [hkerM]
    let wM : Euc n → ℝ := fun ξ =>
      (∏' k, (1 + a (k + M) * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)))⁻¹
    have hwM_int : Integrable wM := by
      have haM : GoodSeq (fun k => a (k + M)) :=
        ⟨fun k => ha.pos _, by
          have h1 : (1 / 4 : ℝ) ^ (M + 1) ≤ 1 / 4 := by
            simpa using pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (Nat.succ_pos M)
          simpa using (ha.le_pow M).trans h1, fun k => by
          simpa [Nat.add_right_comm k 1 M] using ha.step (k + M)⟩
      obtain ⟨c, hc, hca⟩ := min_coeff_pos haM (0 + n)
      refine Integrable.mono' (integrable_domInt n hc 0)
        ((((continuous_Phi haM).comp continuous_norm).inv₀
          fun ξ => (Phi_pos haM (by positivity)).ne').aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => ?_)
      change ‖(Phi (fun k => a (k + M)) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹‖ ≤ _
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Phi_pos haM (by positivity)).le)]
      simpa using inv_Phi_dom_le haM hc 0 hca ξ
    have hfxy_int : Integrable (fun y : Euc n => f (x - y)) :=
      hf_int.comp_sub_left x
    let G : Euc n × Euc n → ℂ := fun p => (wM p.2 : ℂ) * pw p.1 p.2 * f (x - p.1)
    have hG : Integrable G (volume.prod volume) := by
      have hdom := hfxy_int.norm.mul_prod hwM_int
      refine Integrable.mono' hdom ?_ (Filter.Eventually.of_forall fun p => ?_)
      · have haM : GoodSeq (fun k => a (k + M)) :=
          ⟨fun k => ha.pos _, by
            have h1 : (1 / 4 : ℝ) ^ (M + 1) ≤ 1 / 4 := by
              simpa using pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (Nat.succ_pos M)
            simpa using (ha.le_pow M).trans h1, fun k => by
            simpa [Nat.add_right_comm k 1 M] using ha.step (k + M)⟩
        have hc1 : Continuous (fun p : Euc n × Euc n => (wM p.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (((continuous_Phi haM).comp continuous_snd.norm).inv₀
            fun p => (Phi_pos haM (by positivity)).ne')
        have hc2 : Continuous (fun p : Euc n × Euc n => pw p.1 p.2) :=
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (Continuous.inner (𝕜 := ℝ) (E := Euc n) continuous_fst continuous_snd)))
        have hc3 : Continuous (fun p : Euc n × Euc n => f (x - p.1)) :=
          hf_cont.comp (continuous_const.sub continuous_fst)
        exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable
      · have hnn : 0 ≤ wM p.2 := inv_nonneg.mpr
          (lt_of_lt_of_le zero_lt_one (tail_Phi_ge_one ha (by positivity) M)).le
        simp only [G, norm_mul, norm_pw, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
        exact le_of_eq (mul_comm _ _)
    calc ∫ y : Euc n, (∫ ξ : Euc n, (wM ξ : ℂ) * pw y ξ) * f (x - y)
        = ∫ y : Euc n, ∫ ξ : Euc n, G (y, ξ) := by
          simp_rw [G, integral_mul_const]
      _ = ∫ ξ : Euc n, ∫ y : Euc n, G (y, ξ) := integral_integral_swap hG
      _ = ∫ ξ : Euc n, (wM ξ : ℂ) * pw x ξ * 𝓕 (f : Euc n → ℂ) ξ := by
          congr 1; ext ξ
          have hsub : ∫ y : Euc n, pw y ξ * f (x - y) = pw x ξ * 𝓕 (f : Euc n → ℂ) ξ := by
            have hc := integral_sub_left_eq_self (fun z : Euc n => pw (x - z) ξ * f z) volume x
            simp only [sub_sub_cancel] at hc
            rw [hc, Real.fourier_eq]
            have hpw_sub : ∀ z, pw (x - z) ξ * f z =
                pw x ξ * (Real.fourierChar (-@inner ℝ (Euc n) _ z ξ) • f z) := fun z => by
              rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
              simp only [pw, inner_sub_left, Complex.ofReal_sub]
              rw [show (2 : ℂ) * Real.pi * I * (↑(@inner ℝ (Euc n) _ x ξ) -
                  ↑(@inner ℝ (Euc n) _ z ξ)) =
                2 * Real.pi * I * ↑(@inner ℝ (Euc n) _ x ξ) +
                ((2 * Real.pi * -@inner ℝ (Euc n) _ z ξ : ℝ) : ℂ) * I from by push_cast; ring,
                Complex.exp_add, mul_assoc]
            simp_rw [hpw_sub, integral_const_mul]
          have : (fun y => G (y, ξ)) = fun y => (wM ξ : ℂ) * (pw y ξ * f (x - y)) := by
            ext y; simp [G, mul_assoc]
          simp_rw [this, integral_const_mul, hsub, mul_assoc]
  simp_rw [hstep]
  have hinv : ∫ ξ : Euc n, pw x ξ * 𝓕 (f : Euc n → ℂ) ξ = f x := by
    have := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) x
    rw [Real.fourierInv_eq] at this
    rw [← this]; congr 1; ext ξ
    rw [Circle.smul_def, Real.fourierChar_apply, pw, real_inner_comm ξ x]
    congr 2; push_cast; ring
  rw [← hinv]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 (f : Euc n → ℂ) ξ‖)
    (fun M => ?_) hFf_int.norm (fun M => Filter.Eventually.of_forall fun ξ => ?_)
    (Filter.Eventually.of_forall fun ξ => ?_)
  · have haM : GoodSeq (fun k => a (k + M)) :=
      ⟨fun k => ha.pos _, by
        have h1 : (1 / 4 : ℝ) ^ (M + 1) ≤ 1 / 4 := by
          simpa using pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (Nat.succ_pos M)
        simpa using (ha.le_pow M).trans h1, fun k => by
        simpa [Nat.add_right_comm k 1 M] using ha.step (k + M)⟩
    refine (((Complex.continuous_ofReal.comp
      (((continuous_Phi haM).comp continuous_norm).inv₀
        fun ξ => (Phi_pos haM (by positivity)).ne')).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).aestronglyMeasurable).mul
      hFf_int.aestronglyMeasurable
  · have hge := tail_Phi_ge_one ha (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) M
    rw [norm_mul, norm_mul, norm_pw, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge)
  · set t := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
    have ht : 0 ≤ t := by positivity
    have h1 : Tendsto (fun M : ℕ => (∏' k, (1 + a (k + M) * t))⁻¹) atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun M : ℕ => Real.exp (-(t * (1 / 4 : ℝ) ^ M))) (h := fun _ => (1 : ℝ))
        (by
          have h0 : Tendsto (fun M : ℕ => -(t * (1 / 4 : ℝ) ^ M)) atTop (nhds 0) := by
            simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
              (by norm_num) (by norm_num)).const_mul t).neg
          have h1 := (Real.continuous_exp.tendsto 0).comp h0
          rw [Real.exp_zero] at h1
          exact h1)
        tendsto_const_nhds
        (fun M => by
          dsimp only; rw [Real.exp_neg]
          exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (tail_Phi_ge_one ha ht M))
            (tail_Phi_le_exp ha ht M))
        (fun M => inv_le_one_of_one_le₀ (tail_Phi_ge_one ha ht M))
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const
      (pw x ξ)).mul_const (𝓕 (f : Euc n → ℂ) ξ)

/-! ### Section 5: Global seminorms, parameter selection, LF-space continuity, and `main` -/

structure SeminormTarget {n : ℕ} (_p : Seminorm ℝ (Test n)) where
  val : Test n

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : AddCommGroup (SeminormTarget p) where
  add a b := ⟨a.val + b.val⟩
  add_assoc _ _ _ := congrArg SeminormTarget.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg SeminormTarget.mk (zero_add _)
  add_zero _ := congrArg SeminormTarget.mk (add_zero _)
  nsmul k a := ⟨k • a.val⟩
  nsmul_zero _ := congrArg SeminormTarget.mk (zero_smul ℕ _)
  nsmul_succ k a := congrArg SeminormTarget.mk (succ_nsmul a.val k)
  neg a := ⟨-a.val⟩
  zsmul k a := ⟨k • a.val⟩
  zsmul_zero' _ := congrArg SeminormTarget.mk (zero_smul ℤ _)
  zsmul_succ' k a := congrArg SeminormTarget.mk (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := congrArg SeminormTarget.mk (SubNegMonoid.zsmul_neg' k a.val)
  neg_add_cancel _ := congrArg SeminormTarget.mk (neg_add_cancel _)
  add_comm _ _ := congrArg SeminormTarget.mk (add_comm _ _)

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : Module ℝ (SeminormTarget p) where
  smul c a := ⟨c • a.val⟩
  one_smul _ := congrArg SeminormTarget.mk (one_smul ℝ _)
  mul_smul _ _ _ := congrArg SeminormTarget.mk (mul_smul _ _ _)
  smul_zero _ := congrArg SeminormTarget.mk (smul_zero _)
  smul_add _ _ _ := congrArg SeminormTarget.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg SeminormTarget.mk (add_smul _ _ _)
  zero_smul _ := congrArg SeminormTarget.mk (zero_smul ℝ _)

def seminormTargetOut {n : ℕ} (p : Seminorm ℝ (Test n)) : SeminormTarget p →ₗ[ℝ] Test n where
  toFun := SeminormTarget.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seminormTargetIn {n : ℕ} (p : Seminorm ℝ (Test n)) : Test n →ₗ[ℝ] SeminormTarget p where
  toFun := SeminormTarget.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seminormTargetFam {n : ℕ} (p : Seminorm ℝ (Test n)) :
    SeminormFamily ℝ (SeminormTarget p) Unit :=
  fun _ => p.comp (seminormTargetOut p)

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : TopologicalSpace (SeminormTarget p) :=
  (seminormTargetFam p).moduleFilterBasis.topology

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : IsTopologicalAddGroup (SeminormTarget p) :=
  (seminormTargetFam p).addGroupFilterBasis.isTopologicalAddGroup

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : ContinuousSMul ℝ (SeminormTarget p) :=
  (seminormTargetFam p).moduleFilterBasis.continuousSMul

instance {n : ℕ} (p : Seminorm ℝ (Test n)) : LocallyConvexSpace ℝ (SeminormTarget p) :=
  (WithSeminorms.mk (p := seminormTargetFam p) rfl).toLocallyConvexSpace

lemma continuous_seminorm_test {n : ℕ} (p : Seminorm ℝ (Test n))
    (hp : ∀ K : TopologicalSpace.Compacts (Euc n),
      Continuous (fun f : 𝓓_{K}(Euc n, ℂ) =>
        p (TestFunction.ofSupportedIn (Set.subset_univ (K : Set (Euc n))) f))) :
    Continuous p := by
  have hws : WithSeminorms (seminormTargetFam p) := ⟨rfl⟩
  have heL : Continuous (seminormTargetIn p) :=
    (TestFunction.continuous_iff_continuous_comp (seminormTargetIn p)).mpr fun K hK => by
      let g : 𝓓_{K}(Euc n, ℂ) →ₗ[ℝ] SeminormTarget p :=
        { toFun := seminormTargetIn p ∘ TestFunction.ofSupportedIn hK
          map_add' := fun x y => by
            dsimp; rw [← (seminormTargetIn p).map_add]; congr 1
          map_smul' := fun c x => by
            dsimp; rw [← (seminormTargetIn p).map_smul]; congr 1 }
      exact (hws.continuous_iff_continuous_comp g).mpr fun _ => hp K
  exact (hws.continuous_seminorm ()).comp heL

def supDerivSeminorm (n r : ℕ) : Seminorm ℝ (Test n) where
  toFun f := ⨆ x : Euc n, ‖iteratedFDeriv ℝ r (f : Euc n → ℂ) x‖
  map_zero' := by
    have h0 : (fun x : Euc n => ‖iteratedFDeriv ℝ r ((0 : Test n) : Euc n → ℂ) x‖) = fun _ => 0 := by
      ext x; change ‖iteratedFDeriv ℝ r (0 : Euc n → ℂ) x‖ = 0; simp
    rw [h0, ciSup_const]
  add_le' f g := by
    have hbdd : ∀ h : Test n, BddAbove
        (Set.range fun x : Euc n => ‖iteratedFDeriv ℝ r (h : Euc n → ℂ) x‖) := fun h =>
      (((h.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm).bddAbove_range_of_hasCompactSupport
        ((h.hasCompactSupport.iteratedFDeriv r).norm))
    refine ciSup_le fun x => ?_
    have hadd : iteratedFDeriv ℝ r ((f + g : Test n) : Euc n → ℂ) x =
        iteratedFDeriv ℝ r (f : Euc n → ℂ) x + iteratedFDeriv ℝ r (g : Euc n → ℂ) x :=
      iteratedFDeriv_add_apply (f.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (g.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup (hbdd f) x) (le_ciSup (hbdd g) x))
  neg' f := by
    congr 1; ext x
    change ‖iteratedFDeriv ℝ r (-(f : Euc n → ℂ)) x‖ = _
    rw [iteratedFDeriv_neg_apply, norm_neg]
  smul' c f := by
    simp only [Real.norm_eq_abs]
    have : (fun x : Euc n => ‖iteratedFDeriv ℝ r ((c • f : Test n) : Euc n → ℂ) x‖) =
        fun x => |c| * ‖iteratedFDeriv ℝ r (f : Euc n → ℂ) x‖ := by
      ext x
      change ‖iteratedFDeriv ℝ r (fun y => c • (f : Euc n → ℂ) y) x‖ = _
      rw [iteratedFDeriv_const_smul_apply' (f.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        norm_smul, Real.norm_eq_abs]
    simp_rw [this, Real.mul_iSup_of_nonneg (abs_nonneg c)]

lemma norm_iteratedFDeriv_le_supDeriv {n : ℕ} (r : ℕ) (f : Test n) (x : Euc n) :
    ‖iteratedFDeriv ℝ r (f : Euc n → ℂ) x‖ ≤ supDerivSeminorm n r f :=
  le_ciSup (((f.contDiff.continuous_iteratedFDeriv
    (WithTop.coe_le_coe.mpr le_top)).norm).bddAbove_range_of_hasCompactSupport
    ((f.hasCompactSupport.iteratedFDeriv r).norm)) x

lemma continuous_supDerivSeminorm (n r : ℕ) : Continuous (supDerivSeminorm n r) := by
  refine continuous_seminorm_test _ fun K => ?_
  let q : Seminorm ℝ 𝓓_{K}(Euc n, ℂ) :=
    (supDerivSeminorm n r).comp
      (TestFunction.ofSupportedInCLM ℝ (Set.subset_univ (K : Set (Euc n)))).toLinearMap
  have hsK : Continuous (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ)
      (n := (⊤ : ℕ∞)) (K := K) r) :=
    (ContDiffMapSupportedIn.withSeminorms ℝ (Euc n) ℂ (⊤ : ℕ∞) K).continuous_seminorm r
  have hle : ∀ g : 𝓓_{K}(Euc n, ℂ), q g ≤
      ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K) r g :=
    fun g => ciSup_le fun x =>
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (𝕜 := ℝ) (i := r) (f := g) (x := x)
  have h0 : ContinuousAt q 0 := by
    rw [ContinuousAt, map_zero]
    exact squeeze_zero (fun g => apply_nonneg q g) hle (by simpa using hsK.tendsto 0)
  exact Seminorm.continuous_of_continuousAt_zero h0

def jetSum (n j : ℕ) (f : Test n) : ℝ :=
  ∑ r ∈ range (3 * (j + 1) + 1), supDerivSeminorm n r f

lemma jetSum_nonneg (n j : ℕ) (f : Test n) : 0 ≤ jetSum n j f :=
  sum_nonneg fun r _ => apply_nonneg (supDerivSeminorm n r) f

def aRaw (n j : ℕ) (f : Test n) : ℝ :=
  1 / (4 * ((n : ℝ) + 1) * ((j : ℝ) + 1) ^ 8 * (1 + jetSum n j f))

def aSeq (n : ℕ) (f : Test n) : ℕ → ℝ
  | 0 => aRaw n 0 f
  | j + 1 => min (aSeq n f j / 4) (aRaw n (j + 1) f)

lemma aSeq_raw_le (n : ℕ) (f : Test n) (j : ℕ) : aSeq n f j ≤ aRaw n j f := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact min_le_right _ _

lemma aSeq_veryGood (n : ℕ) (f : Test n) : VeryGoodSeq n (aSeq n f) where
  pos j := by
    induction j with
    | zero => dsimp [aSeq, aRaw]; have := jetSum_nonneg n 0 f; positivity
    | succ j ih =>
      simp only [aSeq, lt_min_iff]
      exact ⟨by linarith, by dsimp [aRaw]; have := jetSum_nonneg n (j + 1) f; positivity⟩
  le0 := by
    dsimp [aSeq, aRaw]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ 1 + jetSum n 0 f := by linarith [jetSum_nonneg n 0 f]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    nlinarith
  step j := min_le_left _ _
  decay j := (aSeq_raw_le n f j).trans <| one_div_le_one_div_of_le (by positivity) <|
    le_mul_of_one_le_right (by positivity) (by linarith [jetSum_nonneg n j f])

lemma aSeq_continuous (n j : ℕ) : Continuous (fun f : Test n => aSeq n f j) := by
  have hraw : ∀ k, Continuous (fun f : Test n => aRaw n k f) := fun k => by
    have hjs : Continuous (fun f : Test n => jetSum n k f) :=
      continuous_finsetSum _ fun r _ => continuous_supDerivSeminorm n r
    exact continuous_const.div (continuous_const.mul (continuous_const.add hjs))
      fun f => by have := jetSum_nonneg n k f; positivity
  induction j with
  | zero => exact hraw 0
  | succ j ih => exact (ih.div_const 4).min (hraw (j + 1))

lemma cInf_aSeq_continuous (n m : ℕ) : Continuous (fun f : Test n => cInf (aSeq n f) m) := by
  have hcFin : ∀ M k, Continuous (fun f : Test n => cFin (aSeq n f) M k) := fun M => by
    induction M with
    | zero => intro k; cases k <;> exact continuous_const
    | succ M ih =>
      intro k; cases k with
      | zero => exact continuous_const
      | succ k => exact (ih (k + 1)).add ((aSeq_continuous n M).mul (ih k))
  have hunif : TendstoUniformly (fun M (f : Test n) => cFin (aSeq n f) M m)
      (fun f : Test n => cInf (aSeq n f) m) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have h0 : Tendsto (fun M : ℕ => 2 * (1 / 4 : ℝ) ^ M) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with M hM f
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (cInf_sub_cFin_le (aSeq_veryGood n f).toGoodSeq M m) hM
  exact hunif.continuous (Filter.Eventually.frequently (Filter.Eventually.of_forall fun M => hcFin M m))

lemma aSeq_cInf_tail_bound {n : ℕ} (f : Test n) {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) (x : Euc n) :
    cInf (aSeq n f) m * ‖iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x‖ ≤
      2 * (1 / 4 : ℝ) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 k]
  have hprod : ∏ j ∈ range (k + 1), aSeq n f j ≤
      (1 / (4 * ((n : ℝ) + 1))) ^ (k + 1) * (1 / (1 + jetSum n k f)) := by
    rw [prod_range_succ, pow_succ]
    have hpre : ∏ j ∈ range k, aSeq n f j ≤ (1 / (4 * ((n : ℝ) + 1))) ^ k := by
      calc ∏ j ∈ range k, aSeq n f j
          ≤ ∏ _j ∈ range k, (1 / (4 * ((n : ℝ) + 1))) :=
            prod_le_prod (fun j _ => ((aSeq_veryGood n f).pos j).le) fun j _ =>
              ((aSeq_veryGood n f).decay j).trans (one_div_le_one_div_of_le (by positivity)
                (le_mul_of_one_le_right (by positivity)
                  (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))))
        _ = (1 / (4 * ((n : ℝ) + 1))) ^ k := by simp
    have hlast : aSeq n f k ≤ (1 / (4 * ((n : ℝ) + 1))) * (1 / (1 + jetSum n k f)) := by
      refine (aSeq_raw_le n f k).trans ?_
      simp only [aRaw, one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by have := jetSum_nonneg n k f; positivity) ?_
      refine mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        (by linarith [jetSum_nonneg n k f])
    calc (∏ j ∈ range k, aSeq n f j) * aSeq n f k
        ≤ (1 / (4 * ((n : ℝ) + 1))) ^ k *
          ((1 / (4 * ((n : ℝ) + 1))) * (1 / (1 + jetSum n k f))) :=
          mul_le_mul hpre hlast ((aSeq_veryGood n f).pos k).le (by positivity)
      _ = _ := by ring
  have hjet : ‖iteratedFDeriv ℝ (r + 2 * (k + 1)) (f : Euc n → ℂ) x‖ ≤ jetSum n k f :=
    (norm_iteratedFDeriv_le_supDeriv _ f x).trans
      (single_le_sum (fun i _ => apply_nonneg (supDerivSeminorm n i) f)
        (Finset.mem_range.mpr (by omega)))
  have hrat : jetSum n k f / (1 + jetSum n k f) ≤ 1 :=
    (div_le_one (by linarith [jetSum_nonneg n k f])).mpr (by linarith)
  have hn1 : ((n : ℝ) / ((n : ℝ) + 1)) ^ (k + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  calc cInf (aSeq n f) (k + 1) * ‖iteratedFDeriv ℝ r ((negLap)^[k + 1] (f : Euc n → ℂ)) x‖
      ≤ (2 * ((1 / (4 * ((n : ℝ) + 1))) ^ (k + 1) * (1 / (1 + jetSum n k f)))) *
        ((n : ℝ) ^ (k + 1) * jetSum n k f) :=
        mul_le_mul ((cInf_le (aSeq_veryGood n f).toGoodSeq _).trans
            (mul_le_mul_of_nonneg_left hprod zero_le_two))
          ((norm_iteratedFDeriv_iter_negLap_le f.contDiff (k + 1) r x).trans
            (mul_le_mul_of_nonneg_left hjet (by positivity)))
          (norm_nonneg _) (by have := jetSum_nonneg n k f; positivity)
    _ = 2 * (1 / 4 : ℝ) ^ (k + 1) * ((n : ℝ) / ((n : ℝ) + 1)) ^ (k + 1) *
        (jetSum n k f / (1 + jetSum n k f)) := by
        simp only [mul_inv_rev, mul_pow, div_eq_mul_inv]; ring
    _ ≤ 2 * (1 / 4 : ℝ) ^ (k + 1) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn1 (by positivity)) hrat
          (by have := jetSum_nonneg n k f; positivity) (by positivity)
    _ = 2 * (1 / 4 : ℝ) ^ (k + 1) := by ring

def lapFun (n : ℕ) (f : Test n) (x : Euc n) : ℂ :=
  ∑' m, (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) x

lemma summable_lapFun_dom (n : ℕ) (f : Test n) (r : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ m (x : Euc n),
      ‖(cInf (aSeq n f) m) • iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x‖ ≤ u m := by
  let u : ℕ → ℝ := fun m =>
    if m < max r 1 then cInf (aSeq n f) m * ((n : ℝ) ^ m * supDerivSeminorm n (r + 2 * m) f)
    else 2 * (1 / 4 : ℝ) ^ m
  have hu : Summable u := by
    refine ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_left 2).congr_atTop ?_
    filter_upwards [eventually_ge_atTop (max r 1)] with m hm
    simp only [u, if_neg (not_lt.mpr hm)]
  refine ⟨u, hu, fun m x => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n f).toGoodSeq m)]
  dsimp only [u]; split_ifs with hm
  · exact mul_le_mul_of_nonneg_left
      ((norm_iteratedFDeriv_iter_negLap_le f.contDiff m r x).trans
        (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_supDeriv _ f x) (by positivity)))
      (cInf_nonneg (aSeq_veryGood n f).toGoodSeq m)
  · replace hm : max r 1 ≤ m := not_lt.mp hm
    exact aSeq_cInf_tail_bound f (le_of_max_le_right hm) (le_of_max_le_left hm) x

lemma lapFun_iteratedFDeriv (n : ℕ) (f : Test n) (r : ℕ) :
    (∀ x : Euc n, iteratedFDeriv ℝ r (lapFun n f) x =
      ∑' m, (cInf (aSeq n f) m) • iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x) ∧
    (∀ x : Euc n, DifferentiableAt ℝ (iteratedFDeriv ℝ r (lapFun n f)) x) := by
  have hstep : ∀ k (x : Euc n), HasFDerivAt
      (fun y => ∑' m, (cInf (aSeq n f) m) • iteratedFDeriv ℝ k ((negLap)^[m] (f : Euc n → ℂ)) y)
      (∑' m, (cInf (aSeq n f) m) • fderiv ℝ (iteratedFDeriv ℝ k ((negLap)^[m] (f : Euc n → ℂ))) x)
      x := fun k x => by
    obtain ⟨u1, hu1, hb1⟩ := summable_lapFun_dom n f (k + 1)
    obtain ⟨u0, hu0, hb0⟩ := summable_lapFun_dom n f k
    exact hasFDerivAt_tsum_of_isPreconnected hu1 isOpen_univ isPreconnected_univ
      (fun m y _ => (((iter_negLap_contDiff f.contDiff m).contDiffAt.iteratedFDeriv_right
        (m := (1 : ℕ∞)) (i := k) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul (cInf (aSeq n f) m))
      (fun m y _ => by
        rw [norm_smul, norm_fderiv_iteratedFDeriv, ← norm_smul]
        exact hb1 m y)
      (Set.mem_univ x) (Summable.of_norm_bounded hu0 fun m => hb0 m x) (Set.mem_univ x)
  induction r with
  | zero =>
    have heq : ∀ x : Euc n, iteratedFDeriv ℝ 0 (lapFun n f) x =
        ∑' m, (cInf (aSeq n f) m) • iteratedFDeriv ℝ 0 ((negLap)^[m] (f : Euc n → ℂ)) x :=
      fun x => by
        obtain ⟨u0, hu0, hb0⟩ := summable_lapFun_dom n f 0
        let L := (continuousMultilinearCurryFin0 ℝ (Euc n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
        have hsm : Summable (fun m => (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) x) :=
          Summable.of_norm_bounded hu0 fun m => by rw [norm_ofReal_mul_eq_smul_zero]; exact hb0 m x
        change L (lapFun n f x) = ∑' m, (cInf (aSeq n f) m) • L ((negLap)^[m] (f : Euc n → ℂ) x)
        unfold lapFun; rw [L.map_tsum hsm]
        exact tsum_congr fun m => by rw [← Complex.real_smul, map_smul]
    exact ⟨heq, fun x => ((hstep 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)).differentiableAt⟩
  | succ r ih =>
    have heq : ∀ x : Euc n, iteratedFDeriv ℝ (r + 1) (lapFun n f) x =
        ∑' m, (cInf (aSeq n f) m) • iteratedFDeriv ℝ (r + 1) ((negLap)^[m] (f : Euc n → ℂ)) x :=
      fun x => by
        obtain ⟨u1, hu1, hb1⟩ := summable_lapFun_dom n f (r + 1)
        have hfd := ((hstep r x).congr_of_eventuallyEq (Filter.Eventually.of_forall ih.1)).fderiv
        let eL := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => Euc n) ℂ).symm.toContinuousLinearEquiv
        have hsm1 : Summable (fun m => (cInf (aSeq n f) m) •
            iteratedFDeriv ℝ (r + 1) ((negLap)^[m] (f : Euc n → ℂ)) x) :=
          Summable.of_norm_bounded hu1 fun m => hb1 m x
        have hhs : HasSum (fun m => (cInf (aSeq n f) m) •
            fderiv ℝ (iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ))) x)
            (eL.symm (∑' m, (cInf (aSeq n f) m) •
              iteratedFDeriv ℝ (r + 1) ((negLap)^[m] (f : Euc n → ℂ)) x)) :=
          (hsm1.hasSum.map eL.symm.toAddMonoidHom eL.symm.continuous).congr_fun fun m => by
            exact (curry_smul_iteratedFDeriv_succ _ _ _).symm
        have h1 : iteratedFDeriv ℝ (r + 1) (lapFun n f) x =
            eL (fderiv ℝ (iteratedFDeriv ℝ r (lapFun n f)) x) := by
          rw [iteratedFDeriv_succ_eq_comp_left]; rfl
        rw [h1, hfd, hhs.tsum_eq, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨heq, fun x => ((hstep (r + 1) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)).differentiableAt⟩

lemma lapFun_tsupport_subset (n : ℕ) (f : Test n) :
    tsupport (lapFun n f) ⊆ tsupport (f : Euc n → ℂ) := by
  refine closure_minimal (fun x hx => by_contra fun hnot => hx ?_) isClosed_closure
  have hloc : (f : Euc n → ℂ) =ᶠ[nhds x] 0 :=
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hlap : ∀ m, (negLap)^[m] (f : Euc n → ℂ) x = 0 := fun m => by
    rw [(iter_negLap_congr_nhds hloc m).self_of_nhds]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      rw [show negLap (0 : Euc n → ℂ) = 0 from funext fun _ => by
        simp [negLap]]
      exact ih
  simp [lapFun, hlap]

def Kbox2 (n : ℕ) : TopologicalSpace.Compacts (Euc n) := ⟨box2 n, isCompact_box2 n⟩

def u0Map {n : ℕ} (_hn : 0 < n) (f : Test n) : Test n :=
  TestFunction.ofSupportedIn (Set.subset_univ (Kbox2 n : Set (Euc n)))
    (ContDiffMapSupportedIn.of_support_subset
      (phiFun_contDiff (aSeq_veryGood n f).toGoodSeq)
      (Set.Subset.trans subset_closure (phiFun_tsupport _)))

def u1Map {n : ℕ} (hn : 0 < n) (f : Test n) : Test n :=
  TestFunction.ofSupportedIn (Set.subset_univ (Kbox2 n : Set (Euc n)))
    (ContDiffMapSupportedIn.of_support_subset
      (psiFun_contDiff hn (aSeq_veryGood n f)).neg
      (Set.Subset.trans subset_closure ((tsupport_neg _).trans_subset
        (psiFun_tsupport (aSeq_veryGood n f).toGoodSeq))))

def v0Map (n : ℕ) (f : Test n) : Test n where
  toFun := lapFun n f
  contDiff' := by
    rw [contDiff_infty]; intro m
    exact contDiff_of_differentiable_iteratedFDeriv
      fun k _ => (lapFun_iteratedFDeriv n f k).2
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
    (subset_closure.trans (lapFun_tsupport_subset n f))
  tsupport_subset' := Set.subset_univ _

lemma factorization_pos {n : ℕ} (hn : 0 < n) (f : Test n) (x : Euc n) :
    f x = OMA.S_mo_124005.convolve (u0Map hn f) (v0Map n f) x + OMA.S_mo_124005.convolve (u1Map hn f) f x := by
  set a := aSeq n f
  have hva : VeryGoodSeq n a := aSeq_veryGood n f
  have ha : GoodSeq a := hva.toGoodSeq
  let sM : ℕ → Euc n → ℂ := fun M z =>
    ∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) z
  have hconv_lhs : Tendsto (fun M => ∫ y : Euc n, phiFun n a y * sM M (x - y))
      atTop (nhds (OMA.S_mo_124005.convolve (u0Map hn f) (v0Map n f) x)) := by
    obtain ⟨u0, hu0, hb0⟩ := summable_lapFun_dom n f 0
    have hsM_unif : ∀ M z, ‖sM M z - lapFun n f z‖ ≤
        ∑' m, ‖((cFin a M m - cInf a m : ℝ) : ℂ) * (negLap)^[m] (f : Euc n → ℂ) z‖ := fun M z => by
      have hsm1 : Summable (fun m => (cFin a M m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) z) :=
        Summable.of_norm_bounded hu0 fun m => by
          have hb := hb0 m z
          rw [norm_smul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
            abs_of_nonneg (cInf_nonneg ha m)] at hb
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
          exact (mul_le_mul_of_nonneg_right (cFin_le_cInf ha M m) (norm_nonneg _)).trans hb
      have hsm2 : Summable (fun m => (cInf a m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) z) :=
        Summable.of_norm_bounded hu0 fun m => by
          rw [norm_ofReal_mul_eq_smul_zero]; exact hb0 m z
      have heqS : sM M z = ∑' m, (cFin a M m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) z :=
        (tsum_eq_sum fun m hm => by
          have : M < m := Nat.lt_of_succ_le (not_lt.mp fun h => hm (Finset.mem_range.mpr h))
          simp [cFin_eq_zero_of_gt a M m this]).symm
      rw [heqS, lapFun, ← hsm1.tsum_sub hsm2]
      refine (norm_tsum_le_tsum_norm (hsm1.sub hsm2).norm).trans (le_of_eq (tsum_congr fun m => ?_))
      congr 1; push_cast; ring
    have hphi_int : Integrable (phiFun n a) :=
      (phiFun_contDiff ha).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_box2 n)
          (subset_closure.trans (phiFun_tsupport a)))
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖phiFun n a y‖ * ∑' m, u0 m)
      (fun M => (hphi_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable <| continuous_finsetSum _ fun m _ =>
          continuous_const.mul ((iter_negLap_contDiff f.contDiff m).continuous.comp
            (continuous_const.sub continuous_id)))))
      (hphi_int.norm.mul_const _)
      (fun M => Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ((sum_le_sum fun m _ => ?_).trans
          (Summable.sum_le_tsum _ (fun _ _ => hu0 |> fun _ =>
            (norm_nonneg _).trans (hb0 _ (x - y))) hu0))
        have hb := hb0 m (x - y)
        rw [norm_smul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
          abs_of_nonneg (cInf_nonneg ha m)] at hb
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
        exact (mul_le_mul_of_nonneg_right (cFin_le_cInf ha M m) (norm_nonneg _)).trans hb)
      (Filter.Eventually.of_forall fun y => by
        refine Tendsto.const_mul (phiFun n a y) ?_
        have hsm_lim : Tendsto (fun M => ∑' m, (cFin a M m : ℂ) *
            (negLap)^[m] (f : Euc n → ℂ) (x - y)) atTop (nhds (lapFun n f (x - y))) := by
          refine tendsto_tsum_of_dominated_convergence hu0
            (fun m => (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_cFin ha m)).mul_const _) ?_
          filter_upwards with M m
          have hb := hb0 m (x - y)
          rw [norm_smul, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
            abs_of_nonneg (cInf_nonneg ha m)] at hb
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
          exact (mul_le_mul_of_nonneg_right (cFin_le_cInf ha M m) (norm_nonneg _)).trans hb
        exact hsm_lim.congr fun M => tsum_eq_sum fun m hm => by
          have : M < m := Nat.lt_of_succ_le (not_lt.mp fun h => hm (Finset.mem_range.mpr h))
          simp [cFin_eq_zero_of_gt a M m this])
  let remFun : Euc n → ℂ := fun y => (cutoff n y - 1) * ker n a y
  have hrem_cd : ContDiff ℝ ∞ remFun := ((cutoff_contDiff n).sub contDiff_const).mul (ker_contDiff ha)
  have hsplit : ∀ M, ∫ y : Euc n, phiFun n a y * sM M (x - y) =
      (∫ y : Euc n, (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y) * f (x - y)) +
      (∫ y : Euc n, (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] remFun y) * f (x - y)) :=
    fun M => by
      have hfxy : HasCompactSupport (fun y : Euc n => (f : Euc n → ℂ) (x - y)) :=
        f.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)
      have hibpM : ∫ y : Euc n, phiFun n a y * sM M (x - y) =
          ∫ y : Euc n, (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (phiFun n a) y) *
            f (x - y) := by
        simp only [sM, mul_sum, sum_mul]
        have hi1 : ∀ m ∈ range (M + 1), Integrable (fun y : Euc n =>
            phiFun n a y * ((cFin a M m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) (x - y))) :=
          fun m _ => ((phiFun_contDiff ha).continuous.mul (continuous_const.mul
            ((iter_negLap_contDiff f.contDiff m).continuous.comp
              (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
            ((HasCompactSupport.of_support_subset_isCompact (isCompact_box2 n)
              (subset_closure.trans (phiFun_tsupport a))).mul_right)
        have hi2 : ∀ m ∈ range (M + 1), Integrable (fun y : Euc n =>
            (cFin a M m : ℂ) * (negLap)^[m] (phiFun n a) y * f (x - y)) := fun m _ =>
          ((continuous_const.mul (iter_negLap_contDiff (phiFun_contDiff ha) m).continuous).mul
            (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            hfxy.mul_left
        rw [integral_finsetSum _ hi1, integral_finsetSum _ hi2]
        refine sum_congr rfl fun m _ => ?_
        have h1 : (fun y : Euc n => phiFun n a y *
            ((cFin a M m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) (x - y))) =
            fun y => (cFin a M m : ℂ) * (phiFun n a y * (negLap)^[m] (f : Euc n → ℂ) (x - y)) := by
          ext y; ring
        have h2 : (fun y : Euc n => (cFin a M m : ℂ) * (negLap)^[m] (phiFun n a) y * f (x - y)) =
            fun y => (cFin a M m : ℂ) * ((negLap)^[m] (phiFun n a) y * f (x - y)) := by
          ext y; ring
        rw [h1, h2, integral_const_mul, integral_const_mul,
          ibp_iter_negLap (phiFun_contDiff ha) f.contDiff f.hasCompactSupport m x]
      have hlin_lap : ∀ m y, (negLap)^[m] (phiFun n a) y =
          (negLap)^[m] (ker n a) y + (negLap)^[m] remFun y := fun m => by
        have hfn : phiFun n a = ker n a + remFun := by ext y; simp [phiFun, remFun]; ring
        rw [hfn]
        induction m with
        | zero => intro y; rfl
        | succ m ih =>
          intro y
          have h1 := (iter_negLap_contDiff (ker_contDiff ha) m).contDiffAt (x := y)
          have h2 := (iter_negLap_contDiff hrem_cd m).contDiffAt (x := y)
          simp only [Function.iterate_succ_apply']
          rw [show (negLap)^[m] (ker n a + remFun) = fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z
            from funext fun z => ih z]
          have hadd : ∀ i : Fin n,
              iteratedFDeriv ℝ 2 (fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z) y
                ![eBasis i, eBasis i] =
              iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) y ![eBasis i, eBasis i] +
              iteratedFDeriv ℝ 2 ((negLap)^[m] remFun) y ![eBasis i, eBasis i] := fun i => by
            have := iteratedFDeriv_add_apply (f := (negLap)^[m] (ker n a))
              (g := (negLap)^[m] remFun) (i := 2) (x := y)
              (h1.of_le (WithTop.coe_le_coe.mpr le_top))
              (h2.of_le (WithTop.coe_le_coe.mpr le_top))
            exact congrArg (fun M => M ![eBasis i, eBasis i]) this
          change -∑ i : Fin n, iteratedFDeriv ℝ 2
              (fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z) y ![eBasis i, eBasis i] =
            (-∑ i : Fin n, iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) y ![eBasis i, eBasis i]) +
            (-∑ i : Fin n, iteratedFDeriv ℝ 2 ((negLap)^[m] remFun) y ![eBasis i, eBasis i])
          rw [sum_congr rfl fun i _ => hadd i, sum_add_distrib, neg_add]
      have hiK : Integrable (fun y : Euc n =>
          (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y) * f (x - y)) :=
        ((continuous_finsetSum (range (M + 1)) fun m _ => continuous_const.mul
          (iter_negLap_contDiff (ker_contDiff ha) m).continuous).mul
          (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          hfxy.mul_left
      have hiRm : Integrable (fun y : Euc n =>
          (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] remFun y) * f (x - y)) :=
        ((continuous_finsetSum (range (M + 1)) fun m _ => continuous_const.mul
          (iter_negLap_contDiff hrem_cd m).continuous).mul
          (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          hfxy.mul_left
      rw [hibpM, ← integral_add hiK hiRm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; simp_rw [hlin_lap]; rw [← add_mul, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun m _ => by ring
  have hrem_lim : Tendsto (fun M => ∫ y : Euc n,
      (∑ m ∈ range (M + 1), (cFin a M m : ℂ) * (negLap)^[m] remFun y) * f (x - y))
      atTop (nhds (∫ y : Euc n, psiFun n a y * f (x - y))) := by
    obtain ⟨C, hC, B, hB, hphi⟩ := phiFun_off_origin_gevrey n hn
    let Ck := 4 * heatConst n
    let Bk := 12 * (n : ℝ) ^ 2
    let domPhi := fun m => 2 * C * B ^ (0 + 2 * m) * (4 ^ 0 * ((0 : ℕ).factorial : ℝ) ^ 2) *
      256 ^ m / (m.factorial : ℝ)
    let domKer := fun m => 2 * Ck * Bk ^ (0 + 2 * m) * (4 ^ 0 * ((0 : ℕ).factorial : ℝ) ^ 2) *
      256 ^ m / (m.factorial : ℝ)
    have hsmP : Summable domPhi := summable_gevrey_series C B 0
    have hsmK : Summable domKer := summable_gevrey_series Ck Bk 0
    let D : ℝ := (∑' m, domPhi m) + (∑' m, domKer m)
    have hker_g : ∀ {y : Euc n}, 1 / 3 < ‖y‖ → ∀ r,
        ‖iteratedFDeriv ℝ r (ker n a) y‖ ≤ Ck * Bk ^ r * (r.factorial : ℝ) ^ 2 :=
      fun {y} hy r => (ker_off_origin_bound hn ha hy r).trans <| by
        have h1f : (1 : ℝ) ≤ (r.factorial : ℝ) :=
          Nat.one_le_cast.mpr (Nat.succ_le_of_lt r.factorial_pos)
        have hCk0 : 0 ≤ Ck * Bk ^ r := by dsimp [Ck, Bk, heatConst]; positivity
        have hfac : (r.factorial : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1f
        exact mul_le_mul_of_nonneg_left hfac hCk0
    have hrem_split : ∀ m y, (negLap)^[m] remFun y =
        (negLap)^[m] (phiFun n a) y - (negLap)^[m] (ker n a) y := fun m => by
      have hfn : phiFun n a = ker n a + remFun := by ext y; simp [phiFun, remFun]; ring
      intro y
      suffices h : (negLap)^[m] (phiFun n a) y =
          (negLap)^[m] (ker n a) y + (negLap)^[m] remFun y by rw [h]; ring
      rw [hfn]
      induction m generalizing y with
      | zero => rfl
      | succ m ih =>
        have h1 := (iter_negLap_contDiff (ker_contDiff ha) m).contDiffAt (x := y)
        have h2 := (iter_negLap_contDiff hrem_cd m).contDiffAt (x := y)
        simp only [Function.iterate_succ_apply']
        rw [show (negLap)^[m] (ker n a + remFun) = fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z
          from funext fun z => @ih z]
        have hadd : ∀ i : Fin n,
            iteratedFDeriv ℝ 2 (fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z) y
              ![eBasis i, eBasis i] =
            iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) y ![eBasis i, eBasis i] +
            iteratedFDeriv ℝ 2 ((negLap)^[m] remFun) y ![eBasis i, eBasis i] := fun i =>
          congrArg (fun M => M ![eBasis i, eBasis i])
            (iteratedFDeriv_add_apply (f := (negLap)^[m] (ker n a)) (g := (negLap)^[m] remFun)
              (h1.of_le (WithTop.coe_le_coe.mpr le_top))
              (h2.of_le (WithTop.coe_le_coe.mpr le_top)))
        change -∑ i : Fin n, iteratedFDeriv ℝ 2
            (fun z => (negLap)^[m] (ker n a) z + (negLap)^[m] remFun z) y ![eBasis i, eBasis i] =
          (-∑ i : Fin n, iteratedFDeriv ℝ 2 ((negLap)^[m] (ker n a)) y ![eBasis i, eBasis i]) +
          (-∑ i : Fin n, iteratedFDeriv ℝ 2 ((negLap)^[m] remFun) y ![eBasis i, eBasis i])
        rw [sum_congr rfl fun i _ => hadd i, sum_add_distrib, neg_add]
    have hrem_zero : ∀ y : Euc n, ‖y‖ < 1 → ∀ m, (negLap)^[m] remFun y = 0 := fun y hy m => by
      have hloc : remFun =ᶠ[nhds y] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
          fun z (hz : ‖z‖ < 1) => by simp [remFun, cutoff_eq_one hz.le]
      rw [(iter_negLap_congr_nhds hloc m).self_of_nhds]
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply, show negLap (0 : Euc n → ℂ) = 0 from
          funext fun _ => by simp [negLap]]
        exact ih
    have hfxy_int : Integrable (fun y : Euc n => (f : Euc n → ℂ) (x - y)) :=
      (f.hasCompactSupport.toSchwartzMap f.contDiff).integrable.comp_sub_left x
    refine tendsto_integral_of_dominated_convergence
      (fun y => D * ‖(f : Euc n → ℂ) (x - y)‖)
      (fun M => (((continuous_finsetSum _ fun m _ => continuous_const.mul
        (iter_negLap_contDiff hrem_cd m).continuous).mul
        (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
      (hfxy_int.norm.const_mul D)
      (fun M => Filter.Eventually.of_forall fun y => ?_)
      (Filter.Eventually.of_forall fun y => ?_)
    · rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hy : ‖y‖ < 1
      · simp only [hrem_zero y hy, mul_zero, sum_const_zero, norm_zero]
        exact add_nonneg (tsum_nonneg fun m => by dsimp [domPhi]; positivity)
          (tsum_nonneg fun m => by dsimp [domKer, Ck, Bk, heatConst]; positivity)
      · have hy3 : 1 / 3 < ‖y‖ := by linarith
        refine (norm_sum_le _ _).trans ?_
        have hle : ∀ m, ‖(cFin a M m : ℂ) * (negLap)^[m] remFun y‖ ≤ domPhi m + domKer m :=
          fun m => by
            rw [hrem_split m y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
            refine (mul_le_mul (cFin_le_cInf ha M m) (norm_sub_le _ _)
              (norm_nonneg _) (cInf_nonneg ha m)).trans ?_
            rw [mul_add]
            have h1 := gevrey_term_le hva (by linarith) (by linarith)
              (phiFun_contDiff ha) (hphi ha hy3) 0 m
            have h2 := gevrey_term_le hva (by dsimp [Ck, heatConst]; positivity)
              (by dsimp [Bk]; positivity) (ker_contDiff ha) (hker_g hy3) 0 m
            simp only [norm_iteratedFDeriv_zero] at h1 h2
            exact add_le_add h1 h2
        refine ((sum_le_sum fun m _ => hle m).trans
          (Summable.sum_le_tsum _ (fun m _ => add_nonneg (by dsimp [domPhi]; positivity)
            (by dsimp [domKer, Ck, Bk, heatConst]; positivity)) (hsmP.add hsmK))).trans_eq ?_
        exact hsmP.tsum_add hsmK
    · refine Tendsto.mul_const _ ?_
      by_cases hy : ‖y‖ < 1
      · simp_rw [hrem_zero y hy, psiFun_eq_zero_on_ball hn hva hy, mul_zero, sum_const_zero]
        exact tendsto_const_nhds
      · have hy3 : 1 / 3 < ‖y‖ := by linarith
        have hlimP : Tendsto (fun M => ∑' m, (cFin a M m : ℂ) * (negLap)^[m] (phiFun n a) y)
            atTop (nhds (∑' m, (cInf a m : ℂ) * (negLap)^[m] (phiFun n a) y)) := by
          refine tendsto_tsum_of_dominated_convergence hsmP
            (fun m => (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_cFin ha m)).mul_const _) ?_
          filter_upwards with M m
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
          have h1 := gevrey_term_le hva (by linarith) (by linarith)
            (phiFun_contDiff ha) (hphi ha hy3) 0 m
          rw [norm_iteratedFDeriv_zero] at h1
          exact (mul_le_mul_of_nonneg_right (cFin_le_cInf ha M m) (norm_nonneg _)).trans h1
        have hlimK : Tendsto (fun M => ∑' m, (cFin a M m : ℂ) * (negLap)^[m] (ker n a) y)
            atTop (nhds (∑' m, (cInf a m : ℂ) * (negLap)^[m] (ker n a) y)) := by
          refine tendsto_tsum_of_dominated_convergence hsmK
            (fun m => (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_cFin ha m)).mul_const _) ?_
          filter_upwards with M m
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cFin_nonneg ha M m)]
          have h2 := gevrey_term_le hva (by dsimp [Ck, heatConst]; positivity)
            (by dsimp [Bk]; positivity) (ker_contDiff ha) (hker_g hy3) 0 m
          rw [norm_iteratedFDeriv_zero] at h2
          exact (mul_le_mul_of_nonneg_right (cFin_le_cInf ha M m) (norm_nonneg _)).trans h2
        have hpsi : psiFun n a y =
            (∑' m, (cInf a m : ℂ) * (negLap)^[m] (phiFun n a) y) -
            (∑' m, (cInf a m : ℂ) * (negLap)^[m] (ker n a) y) := by
          rw [ker_vanish_off_origin hn hva hy3, sub_zero, psiFun, if_pos hy3]
        rw [hpsi]
        refine (hlimP.sub hlimK).congr fun M => ?_
        rw [tsum_eq_sum (s := range (M + 1)) fun m hm => by
            have : M < m := Nat.lt_of_succ_le (not_lt.mp fun h => hm (Finset.mem_range.mpr h))
            simp [cFin_eq_zero_of_gt a M m this],
          tsum_eq_sum (s := range (M + 1)) fun m hm => by
            have : M < m := Nat.lt_of_succ_le (not_lt.mp fun h => hm (Finset.mem_range.mpr h))
            simp [cFin_eq_zero_of_gt a M m this],
          ← sum_sub_distrib]
        refine sum_congr rfl fun m _ => by rw [hrem_split m y, mul_sub]
  have hrhs := (fourier_ker_approx ha f x).add hrem_lim
  have heq : OMA.S_mo_124005.convolve (u0Map hn f) (v0Map n f) x =
      f x + ∫ y : Euc n, psiFun n a y * f (x - y) :=
    tendsto_nhds_unique hconv_lhs (hrhs.congr fun M => (hsplit M).symm)
  have hu1 : OMA.S_mo_124005.convolve (u1Map hn f) f x = -∫ y : Euc n, psiFun n a y * f (x - y) := by
    simp only [OMA.S_mo_124005.convolve, u1Map]; change ∫ y : Euc n, (-psiFun n a y) * f (x - y) = _
    simp_rw [neg_mul, integral_neg]
  rw [heq, hu1]; ring

/-! ### Continuity of `u0Map`, `u1Map`, and `v0Map` -/

lemma continuous_u0Map {n : ℕ} (hn : 0 < n) : Continuous (u0Map hn) := by
  let φK : Test n → 𝓓_{Kbox2 n}(Euc n, ℂ) := fun f =>
    ContDiffMapSupportedIn.of_support_subset
      (phiFun_contDiff (aSeq_veryGood n f).toGoodSeq)
      (Set.Subset.trans subset_closure (phiFun_tsupport _))
  refine (TestFunction.continuous_ofSupportedIn _).comp ?_
  rw [continuous_iff_continuousAt]; intro f0
  refine ((ContDiffMapSupportedIn.withSeminorms ℝ (Euc n) ℂ (⊤ : ℕ∞) (Kbox2 n)).tendsto_nhds
    φK (φK f0)).mpr fun r ε hε => ?_
  obtain ⟨Cc, hCc, Bc, hBc, hcut⟩ := cutoff_gevrey n
  let M : ℝ := ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
    (Cc * Bc ^ i * (i.factorial : ℝ) ^ 2)
  have hM : 0 < M := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.succ_pos r)))
    simp; linarith
  have hall : ∀ j ∈ range (r + 1), ∀ᶠ f in nhds f0, ∀ x : Euc n,
      ‖iteratedFDeriv ℝ j (ker n (aSeq n f)) x -
        iteratedFDeriv ℝ j (ker n (aSeq n f0)) x‖ < ε / (2 * M) := fun j _ =>
    ker_continuous_param (fun f => (aSeq_veryGood n f).toGoodSeq) (aSeq_continuous n) j f0
      (by positivity)
  filter_upwards [(Filter.eventually_all_finset (range (r + 1))).mpr hall] with f hf
  refine lt_of_le_of_lt ((ContDiffMapSupportedIn.seminorm_top_le_iff (𝕜 := ℝ)
    (by positivity : 0 ≤ ε / 2) r (φK f - φK f0)).mpr fun x _ => ?_) (by linarith)
  have hfn : ((φK f - φK f0 : 𝓓_{Kbox2 n}(Euc n, ℂ)) : Euc n → ℂ) =
      fun y => cutoff n y * (ker n (aSeq n f) y - ker n (aSeq n f0) y) := by
    ext y; change phiFun n (aSeq n f) y - phiFun n (aSeq n f0) y = _; simp [phiFun, mul_sub]
  rw [hfn]
  have hcd_diff : ContDiff ℝ ∞ (fun y => ker n (aSeq n f) y - ker n (aSeq n f0) y) :=
    (ker_contDiff (n := n) (aSeq_veryGood n f).toGoodSeq).sub
      (ker_contDiff (n := n) (aSeq_veryGood n f0).toGoodSeq)
  calc ‖iteratedFDeriv ℝ r (fun y => cutoff n y * (ker n (aSeq n f) y - ker n (aSeq n f0) y)) x‖
      ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoff n) x‖ *
          ‖iteratedFDeriv ℝ (r - i) (fun y => ker n (aSeq n f) y - ker n (aSeq n f0) y) x‖ :=
        norm_iteratedFDeriv_mul_le (N := ((r : ℕ∞) : WithTop ℕ∞))
          ((cutoff_contDiff n).of_le (WithTop.coe_le_coe.mpr le_top))
          (hcd_diff.of_le (WithTop.coe_le_coe.mpr le_top)) x (by exact_mod_cast le_rfl)
    _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) * (Cc * Bc ^ i * (i.factorial : ℝ) ^ 2) *
          (ε / (2 * M)) := by
        refine sum_le_sum fun i hi => ?_
        have hsub : iteratedFDeriv ℝ (r - i)
            (fun y => ker n (aSeq n f) y - ker n (aSeq n f0) y) x =
            iteratedFDeriv ℝ (r - i) (ker n (aSeq n f)) x -
            iteratedFDeriv ℝ (r - i) (ker n (aSeq n f0)) x :=
          iteratedFDeriv_sub_apply
            ((ker_contDiff (n := n) (aSeq_veryGood n f).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            ((ker_contDiff (n := n) (aSeq_veryGood n f0).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        have hri : r - i ∈ range (r + 1) := Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hi; omega)
        rw [hsub]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i x) (Nat.cast_nonneg _))
          (hf (r - i) hri x).le (norm_nonneg _) (by positivity)
    _ = ε / 2 := by
        rw [← sum_mul]; change M * (ε / (2 * M)) = ε / 2
        have h2M : (2 * M : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hM.ne'
        apply (mul_left_inj' h2M).mp
        calc M * (ε / (2 * M)) * (2 * M) = M * ((ε / (2 * M)) * (2 * M)) := by ring
          _ = M * ε := by rw [div_mul_cancel₀ ε h2M]
          _ = ε / 2 * (2 * M) := by ring

lemma continuous_u1Map {n : ℕ} (hn : 0 < n) : Continuous (u1Map hn) := by
  let φK : Test n → 𝓓_{Kbox2 n}(Euc n, ℂ) := fun f =>
    ContDiffMapSupportedIn.of_support_subset
      (phiFun_contDiff (aSeq_veryGood n f).toGoodSeq)
      (Set.Subset.trans subset_closure (phiFun_tsupport _))
  have hφK_cont : ∀ r (f0 : Test n) {δ : ℝ}, 0 < δ → ∀ᶠ f in nhds f0, ∀ x : Euc n,
      ‖iteratedFDeriv ℝ r (phiFun n (aSeq n f)) x -
        iteratedFDeriv ℝ r (phiFun n (aSeq n f0)) x‖ < δ := fun r f0 {δ} hδ => by
    obtain ⟨Cc, _, Bc, _, hcut⟩ := cutoff_gevrey n
    let M : ℝ := ∑ i ∈ range (r + 1), (r.choose i : ℝ) * (Cc * Bc ^ i * (i.factorial : ℝ) ^ 2)
    have hM : 0 < M := lt_of_lt_of_le (by simp; linarith)
      (single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos r)))
    have hall : ∀ j ∈ range (r + 1), ∀ᶠ f in nhds f0, ∀ x : Euc n,
        ‖iteratedFDeriv ℝ j (ker n (aSeq n f)) x -
          iteratedFDeriv ℝ j (ker n (aSeq n f0)) x‖ < δ / (2 * M) := fun j _ =>
      ker_continuous_param (fun f => (aSeq_veryGood n f).toGoodSeq) (aSeq_continuous n) j f0
        (by positivity)
    filter_upwards [(Filter.eventually_all_finset (range (r + 1))).mpr hall] with f hf x
    have hsub_eq : iteratedFDeriv ℝ r (phiFun n (aSeq n f)) x -
        iteratedFDeriv ℝ r (phiFun n (aSeq n f0)) x =
        iteratedFDeriv ℝ r (fun y => cutoff n y *
          (ker n (aSeq n f) y - ker n (aSeq n f0) y)) x := by
      rw [← iteratedFDeriv_sub_apply
        ((phiFun_contDiff (aSeq_veryGood n f).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((phiFun_contDiff (aSeq_veryGood n f0).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      congr 1; ext y; simp [phiFun, mul_sub]
    rw [hsub_eq]
    have hcd := (ker_contDiff (n := n) (aSeq_veryGood n f).toGoodSeq).sub
      (ker_contDiff (n := n) (aSeq_veryGood n f0).toGoodSeq)
    refine lt_of_le_of_lt ((norm_iteratedFDeriv_mul_le (N := ((r : ℕ∞) : WithTop ℕ∞))
      ((cutoff_contDiff n).of_le (WithTop.coe_le_coe.mpr le_top))
      (hcd.of_le (WithTop.coe_le_coe.mpr le_top)) x (by exact_mod_cast le_rfl)).trans ?_)
      (show δ / 2 < δ by linarith)
    calc _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) * (Cc * Bc ^ i * (i.factorial : ℝ) ^ 2) *
          (δ / (2 * M)) := sum_le_sum fun i hi => by
          have hsd : iteratedFDeriv ℝ (r - i) (fun y => ker n (aSeq n f) y - ker n (aSeq n f0) y) x =
              iteratedFDeriv ℝ (r - i) (ker n (aSeq n f)) x -
              iteratedFDeriv ℝ (r - i) (ker n (aSeq n f0)) x :=
            iteratedFDeriv_sub_apply (f := ker n (aSeq n f)) (g := ker n (aSeq n f0))
              ((ker_contDiff (n := n) (aSeq_veryGood n f).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              ((ker_contDiff (n := n) (aSeq_veryGood n f0).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          change (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoff n) x‖ *
              ‖iteratedFDeriv ℝ (r - i) (fun y => ker n (aSeq n f) y - ker n (aSeq n f0) y) x‖ ≤ _
          rw [hsd]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i x) (Nat.cast_nonneg _))
            (hf (r - i) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) x).le
            (norm_nonneg _) (by positivity)
      _ = δ / 2 := by
          rw [← sum_mul]; change M * (δ / (2 * M)) = δ / 2
          have h2M : (2 * M : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hM.ne'
          apply (mul_left_inj' h2M).mp
          calc M * (δ / (2 * M)) * (2 * M) = M * ((δ / (2 * M)) * (2 * M)) := by ring
            _ = M * δ := by rw [div_mul_cancel₀ δ h2M]
            _ = δ / 2 * (2 * M) := by ring
  let ψK : Test n → 𝓓_{Kbox2 n}(Euc n, ℂ) := fun f =>
    ContDiffMapSupportedIn.of_support_subset
      (psiFun_contDiff hn (aSeq_veryGood n f)).neg
      (Set.Subset.trans subset_closure ((tsupport_neg _).trans_subset
        (psiFun_tsupport (aSeq_veryGood n f).toGoodSeq)))
  refine (TestFunction.continuous_ofSupportedIn _).comp ?_
  rw [continuous_iff_continuousAt]; intro f0
  refine ((ContDiffMapSupportedIn.withSeminorms ℝ (Euc n) ℂ (⊤ : ℕ∞) (Kbox2 n)).tendsto_nhds
    ψK (ψK f0)).mpr fun s ε hε => ?_
  obtain ⟨C, hC, B, hB, hphi⟩ := phiFun_off_origin_gevrey n hn
  let dom : ℕ → ℝ := fun m =>
    2 * C * B ^ (s + 2 * m) * (4 ^ s * (s.factorial : ℝ) ^ 2) * 256 ^ m / (m.factorial : ℝ)
  have hdom : Summable dom := summable_gevrey_series C B s
  have htail_lim : Tendsto (fun M : ℕ => ∑' k, dom (k + M)) atTop (nhds 0) :=
    tendsto_sum_nat_add dom
  obtain ⟨M, hM⟩ := (htail_lim.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))).exists
  have hfin : ∀ m ∈ range M, ∀ᶠ f in nhds f0, ∀ x : Euc n, 1 / 3 < ‖x‖ →
      ‖(cInf (aSeq n f) m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
        (cInf (aSeq n f0) m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x‖ <
        ε / (4 * ((M : ℝ) + 1)) := fun m _ => by
    let η : ℝ := ε / (8 * ((M : ℝ) + 1))
    let K1 : ℝ := (n : ℝ) ^ m * (C * B ^ (s + 2 * m) * ((s + 2 * m).factorial : ℝ) ^ 2) + 1
    let K2 : ℝ := 2 * ((n : ℝ) ^ m + 1)
    have hc_ev : ∀ᶠ f in nhds f0, |cInf (aSeq n f) m - cInf (aSeq n f0) m| < η / K1 :=
      (((cInf_aSeq_continuous n m).sub (continuous_const (y := cInf (aSeq n f0) m))).abs.tendsto f0).eventually
        (by simpa using gt_mem_nhds (show 0 < η / K1 by dsimp [η, K1]; positivity))
    have hp_ev := hφK_cont (s + 2 * m) f0 (show 0 < η / K2 by dsimp [η, K2]; positivity)
    filter_upwards [hc_ev, hp_ev] with f hcf hpf x hx
    have hsplit : (cInf (aSeq n f) m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
        (cInf (aSeq n f0) m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x =
        (cInf (aSeq n f) m - cInf (aSeq n f0) m) •
          iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x +
        (cInf (aSeq n f) m) • (iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
          iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x) := by
      rw [sub_smul, smul_sub]; abel
    have hlap_sub : iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x =
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f) - phiFun n (aSeq n f0))) x := by
      have hl : ∀ k (u v : Euc n → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
          (negLap)^[k] (u - v) = (negLap)^[k] u - (negLap)^[k] v := fun k => by
        induction k with
        | zero => intros; rfl
        | succ k ih =>
          intro u v hu hv
          simp only [Function.iterate_succ_apply', ih u v hu hv]
          ext y; simp only [negLap, Pi.sub_apply,
            iteratedFDeriv_sub_apply
              ((iter_negLap_contDiff hu k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              ((iter_negLap_contDiff hv k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            sub_apply, sum_sub_distrib]; ring
      rw [hl m _ _ (phiFun_contDiff (aSeq_veryGood n f).toGoodSeq)
          (phiFun_contDiff (aSeq_veryGood n f0).toGoodSeq),
        iteratedFDeriv_sub_apply
          ((iter_negLap_contDiff (phiFun_contDiff (aSeq_veryGood n f).toGoodSeq) m).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top))
          ((iter_negLap_contDiff (phiFun_contDiff (aSeq_veryGood n f0).toGoodSeq) m).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top))]
    have hc_le2 : cInf (aSeq n f) m ≤ 2 :=
      (cInf_le (aSeq_veryGood n f).toGoodSeq m).trans (mul_le_of_le_one_right zero_le_two
        (prod_le_one (fun j _ => ((aSeq_veryGood n f).pos j).le) fun j _ =>
          ((aSeq_veryGood n f).toGoodSeq.le_pow j).trans (pow_le_one₀ (by norm_num) (by norm_num))))
    have ht1 : ‖(cInf (aSeq n f) m - cInf (aSeq n f0) m) •
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x‖ < η := by
      rw [norm_smul, Real.norm_eq_abs]
      have hbd0 : ‖iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x‖ ≤ K1 :=
        ((norm_iteratedFDeriv_iter_negLap_le
          (phiFun_contDiff (aSeq_veryGood n f0).toGoodSeq) m s x).trans
          (mul_le_mul_of_nonneg_left (hphi (aSeq_veryGood n f0).toGoodSeq hx _) (by positivity))).trans
          (by dsimp [K1]; linarith)
      calc |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
            ‖iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x‖
          ≤ |cInf (aSeq n f) m - cInf (aSeq n f0) m| * K1 :=
            mul_le_mul_of_nonneg_left hbd0 (abs_nonneg _)
        _ < (η / K1) * K1 := mul_lt_mul_of_pos_right hcf (by dsimp [K1]; positivity)
        _ = η := div_mul_cancel₀ η (by dsimp [K1]; positivity)
    have ht2 : ‖(cInf (aSeq n f) m) • (iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x)‖ < η := by
      rw [hlap_sub, norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n f).toGoodSeq m)]
      have hcd_sub := (phiFun_contDiff (n := n) (aSeq_veryGood n f).toGoodSeq).sub
        (phiFun_contDiff (n := n) (aSeq_veryGood n f0).toGoodSeq)
      have hsub_d : ∀ y, iteratedFDeriv ℝ (s + 2 * m)
          (phiFun n (aSeq n f) - phiFun n (aSeq n f0)) y =
          iteratedFDeriv ℝ (s + 2 * m) (phiFun n (aSeq n f)) y -
          iteratedFDeriv ℝ (s + 2 * m) (phiFun n (aSeq n f0)) y := fun y =>
        iteratedFDeriv_sub_apply
          ((phiFun_contDiff (aSeq_veryGood n f).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          ((phiFun_contDiff (aSeq_veryGood n f0).toGoodSeq).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      calc cInf (aSeq n f) m *
            ‖iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f) - phiFun n (aSeq n f0))) x‖
          ≤ 2 * ((n : ℝ) ^ m * ‖iteratedFDeriv ℝ (s + 2 * m)
              (phiFun n (aSeq n f) - phiFun n (aSeq n f0)) x‖) :=
            mul_le_mul hc_le2 (norm_iteratedFDeriv_iter_negLap_le hcd_sub m s x)
              (norm_nonneg _) zero_le_two
        _ ≤ K2 * ‖iteratedFDeriv ℝ (s + 2 * m) (phiFun n (aSeq n f)) x -
              iteratedFDeriv ℝ (s + 2 * m) (phiFun n (aSeq n f0)) x‖ := by
            rw [← hsub_d x]; dsimp [K2]
            nlinarith [norm_nonneg (iteratedFDeriv ℝ (s + 2 * m)
              (phiFun n (aSeq n f) - phiFun n (aSeq n f0)) x)]
        _ < K2 * (η / K2) := mul_lt_mul_of_pos_left (hpf x) (by dsimp [K2]; positivity)
        _ = η := mul_div_cancel₀ η (by dsimp [K2]; positivity)
    rw [hsplit]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have heta : η + η = ε / (4 * ((M : ℝ) + 1)) := by
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have h8 : (8 * ((M : ℝ) + 1)) ≠ 0 := by positivity
      have h4 : (4 * ((M : ℝ) + 1)) ≠ 0 := by positivity
      dsimp [η]; rw [← add_div, div_eq_div_iff h8 h4]; ring
    linarith
  filter_upwards [(Filter.eventually_all_finset (range M)).mpr hfin] with f hf
  refine lt_of_le_of_lt ((ContDiffMapSupportedIn.seminorm_top_le_iff (𝕜 := ℝ)
    (by positivity : 0 ≤ ε / 2) s (ψK f - ψK f0)).mpr fun x _ => ?_) (by linarith)
  have hfn : ((ψK f - ψK f0 : 𝓓_{Kbox2 n}(Euc n, ℂ)) : Euc n → ℂ) =
      fun y => psiFun n (aSeq n f0) y - psiFun n (aSeq n f) y := by
    ext y; change -psiFun n (aSeq n f) y - (-psiFun n (aSeq n f0) y) = _; ring
  rw [hfn]
  by_cases hx : 1 / 3 < ‖x‖
  · have hsd : iteratedFDeriv ℝ s (fun y => psiFun n (aSeq n f0) y - psiFun n (aSeq n f) y) x =
        iteratedFDeriv ℝ s (psiFun n (aSeq n f0)) x - iteratedFDeriv ℝ s (psiFun n (aSeq n f)) x :=
      iteratedFDeriv_sub_apply (f := psiFun n (aSeq n f0)) (g := psiFun n (aSeq n f))
        ((psiFun_contDiff hn (aSeq_veryGood n f0)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((psiFun_contDiff hn (aSeq_veryGood n f)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hsd,
      norm_sub_rev,
      (psiFun_iteratedFDeriv_off_origin hn (aSeq_veryGood n f) s).1 x hx,
      (psiFun_iteratedFDeriv_off_origin hn (aSeq_veryGood n f0) s).1 x hx]
    have hsplit_s : ∀ g : Test n,
        ∑' m, (cInf (aSeq n g) m) • iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n g))) x =
        (∑ m ∈ range M, (cInf (aSeq n g) m) •
          iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n g))) x) +
        (∑' k, (cInf (aSeq n g) (k + M)) •
          iteratedFDeriv ℝ s ((negLap)^[k + M] (phiFun n (aSeq n g))) x) := fun g =>
      (Summable.sum_add_tsum_nat_add M <| Summable.of_norm_bounded hdom fun m => by
        rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n g).toGoodSeq m)]
        exact gevrey_term_le (aSeq_veryGood n g) (by linarith) (by linarith)
          (phiFun_contDiff (aSeq_veryGood n g).toGoodSeq)
          (hphi (aSeq_veryGood n g).toGoodSeq hx) s m).symm
    have htail_g : ∀ g : Test n, ‖∑' k, (cInf (aSeq n g) (k + M)) •
        iteratedFDeriv ℝ s ((negLap)^[k + M] (phiFun n (aSeq n g))) x‖ ≤ ε / 8 := fun g => by
      have hbd_k : ∀ k, ‖(cInf (aSeq n g) (k + M)) •
          iteratedFDeriv ℝ s ((negLap)^[k + M] (phiFun n (aSeq n g))) x‖ ≤ dom (k + M) :=
        fun k => by
          rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n g).toGoodSeq _)]
          exact gevrey_term_le (aSeq_veryGood n g) (by linarith) (by linarith)
            (phiFun_contDiff (aSeq_veryGood n g).toGoodSeq)
            (hphi (aSeq_veryGood n g).toGoodSeq hx) s (k + M)
      have hsm_k : Summable (fun k => dom (k + M)) :=
        hdom.comp_injective (add_left_injective M)
      exact ((norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        hbd_k hsm_k)).trans (Summable.tsum_le_tsum hbd_k
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_k hsm_k) hsm_k)).trans hM.le
    rw [hsplit_s f, hsplit_s f0, show ∀ (a1 b1 a2 b2 :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => Euc n) ℂ),
        (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) from fun _ _ _ _ => by abel,
      ← sum_sub_distrib]
    have hfin_le : ‖∑ m ∈ range M, ((cInf (aSeq n f) m) •
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f))) x -
        (cInf (aSeq n f0) m) •
        iteratedFDeriv ℝ s ((negLap)^[m] (phiFun n (aSeq n f0))) x)‖ ≤ ε / 4 := by
      calc _ ≤ ∑ _m ∈ range M, ε / (4 * ((M : ℝ) + 1)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun m hm => (hf m hm x hx).le)
        _ = (M : ℝ) * (ε / (4 * ((M : ℝ) + 1))) := by simp
        _ ≤ ε / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    exact (norm_add_le _ _).trans ((add_le_add hfin_le
      ((norm_sub_le _ _).trans (add_le_add (htail_g f) (htail_g f0)))).trans (by linarith))
  · have hx1 : ‖x‖ < 1 := by linarith
    have hloc : (fun y => psiFun n (aSeq n f0) y - psiFun n (aSeq n f) y) =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx1)
        fun y hy => by simp [psiFun_eq_zero_on_ball hn (aSeq_veryGood n f0) hy,
          psiFun_eq_zero_on_ball hn (aSeq_veryGood n f) hy]
    rw [(hloc.iteratedFDeriv ℝ s).self_of_nhds]
    simp; positivity

/-! ### Lattice partition of unity and full LF-space continuity of `v0Map` -/

def bumpSym (t : ℝ) : ℝ := expNegInvGlue (1 + t) * expNegInvGlue (1 - t)

lemma bumpSym_contDiff : ContDiff ℝ ∞ bumpSym :=
  (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bumpSym_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bumpSym t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [bumpSym, expNegInvGlue.zero_of_nonpos (by linarith : 1 - t ≤ 0)]
  · simp [bumpSym, expNegInvGlue.zero_of_nonpos (by linarith : 1 + t ≤ 0)]

def pou1 (t : ℝ) : ℝ :=
  bumpSym t / ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - (⌊t⌋ + d : ℤ))

lemma pou1_sum_eq (t : ℝ) (S : Finset ℤ)
    (hS : ∀ k : ℤ, |t - k| < 1 → k ∈ S) :
    ∑ k ∈ S, bumpSym (t - k) = ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - (⌊t⌋ + d : ℤ)) := by
  let T : Finset ℤ := (Finset.Icc (-2 : ℤ) 2).image (fun d => ⌊t⌋ + d)
  have hT : ∀ k : ℤ, |t - k| < 1 → k ∈ T := fun k hk => by
    refine mem_image.mpr ⟨k - ⌊t⌋, Finset.mem_Icc.mpr ?_, by omega⟩
    rw [abs_lt] at hk
    have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hlo : (-2 : ℝ) < (k : ℝ) - ⌊t⌋ := by linarith
    have hhi : (k : ℝ) - ⌊t⌋ < (2 : ℝ) := by linarith
    have hk1 : (-2 : ℤ) ≤ k - ⌊t⌋ := by
      have h1 : (((-2 : ℤ) : ℝ)) < ((k - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith
      have h2 : (-2 : ℤ) < k - ⌊t⌋ := Int.cast_lt.mp h1
      omega
    have hk2 : k - ⌊t⌋ ≤ (2 : ℤ) := by
      have h1 : ((k - ⌊t⌋ : ℤ) : ℝ) < (((2 : ℤ) : ℝ)) := by push_cast; linarith
      have h2 : k - ⌊t⌋ < (2 : ℤ) := Int.cast_lt.mp h1
      omega
    exact ⟨hk1, hk2⟩
  have heqT : ∑ k ∈ T, bumpSym (t - k) =
      ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - (⌊t⌋ + d : ℤ)) := by
    rw [sum_image (fun d1 _ d2 _ h => by omega)]
  rw [← heqT]
  refine sum_subset_zero_on_sdiff (s₁ := S ∩ T) inter_subset_left
    (fun k hk => bumpSym_eq_zero (not_lt.mp fun h => (mem_sdiff.mp hk).2
      (mem_inter.mpr ⟨(mem_sdiff.mp hk).1, hT k h⟩))) (fun _ _ => rfl) |>.symm.trans ?_
  exact sum_subset_zero_on_sdiff inter_subset_right
    (fun k hk => bumpSym_eq_zero (not_lt.mp fun h => (mem_sdiff.mp hk).2
      (mem_inter.mpr ⟨hS k h, (mem_sdiff.mp hk).1⟩))) (fun _ _ => rfl)

lemma pou1_denom_pos (t : ℝ) :
    0 < ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - (⌊t⌋ + d : ℤ)) := by
  let k0 : ℤ := ⌊t + 1 / 2⌋
  have hk0 : |t - k0| < 1 := by
    rw [abs_lt]
    have h1 := Int.floor_le (t + 1 / 2)
    have h2 := Int.lt_floor_add_one (t + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  have hpos0 : 0 < bumpSym (t - k0) := by
    rw [abs_lt] at hk0
    exact mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))
  have hd : k0 - ⌊t⌋ ∈ Finset.Icc (-2 : ℤ) 2 := by
    rw [abs_lt] at hk0
    have h1 := Int.floor_le t; have h2 := Int.lt_floor_add_one t
    have ha : (-2 : ℤ) < k0 - ⌊t⌋ := by exact_mod_cast (show (-2 : ℝ) < (k0 : ℝ) - ⌊t⌋ by linarith)
    have hb : k0 - ⌊t⌋ < (2 : ℤ) := by exact_mod_cast (show (k0 : ℝ) - ⌊t⌋ < (2 : ℝ) by linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine lt_of_lt_of_le hpos0 ?_
  have := single_le_sum (f := fun d : ℤ => bumpSym (t - (⌊t⌋ + d : ℤ)))
    (fun d _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) hd
  simpa [show ⌊t⌋ + (k0 - ⌊t⌋) = k0 from by omega] using this

lemma pou1_contDiff : ContDiff ℝ ∞ pou1 := by
  rw [contDiff_iff_contDiffAt]; intro t0
  let k0 : ℤ := ⌊t0⌋
  let S : Finset ℤ := Finset.Icc (k0 - 3) (k0 + 3)
  have hloc : pou1 =ᶠ[nhds t0] fun t => bumpSym t / ∑ k ∈ S, bumpSym (t - k) := by
    filter_upwards [Metric.ball_mem_nhds t0 zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    simp only [pou1]; congr 1
    refine (pou1_sum_eq t S fun k hk => Finset.mem_Icc.mpr ?_).symm
    rw [abs_lt] at hk
    have h1 := Int.floor_le t0; have h2 := Int.lt_floor_add_one t0
    have ha : (k0 - 3 : ℤ) < k := by
      exact_mod_cast (show ((k0 : ℝ) - 3) < k by dsimp [k0]; linarith)
    have hb : k < (k0 + 3 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (k0 : ℝ) + 3 by dsimp [k0]; linarith)
    exact ⟨by omega, by omega⟩
  have hden_ne : ∑ k ∈ S, bumpSym (t0 - k) ≠ 0 := by
    rw [pou1_sum_eq t0 S fun k hk => Finset.mem_Icc.mpr <| by
      rw [abs_lt] at hk
      have h1 := Int.floor_le t0; have h2 := Int.lt_floor_add_one t0
      have ha : (k0 - 3 : ℤ) < k := by
        exact_mod_cast (show ((k0 : ℝ) - 3) < k by dsimp [k0]; linarith)
      have hb : k < (k0 + 3 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < (k0 : ℝ) + 3 by dsimp [k0]; linarith)
      exact ⟨by omega, by omega⟩]
    exact (pou1_denom_pos t0).ne'
  refine (ContDiffAt.div bumpSym_contDiff.contDiffAt
    ((ContDiff.sum fun k _ => bumpSym_contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffAt) hden_ne).congr_of_eventuallyEq hloc

lemma pou1_partition (t : ℝ) (S : Finset ℤ) (hS : ∀ k : ℤ, |t - k| < 1 → k ∈ S) :
    ∑ k ∈ S, pou1 (t - k) = 1 := by
  have hper : ∀ k : ℤ, ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - k - (⌊t - k⌋ + d : ℤ)) =
      ∑ d ∈ Finset.Icc (-2 : ℤ) 2, bumpSym (t - (⌊t⌋ + d : ℤ)) := fun k =>
    sum_congr rfl fun d _ => by rw [Int.floor_sub_intCast]; push_cast; ring_nf
  simp only [pou1, hper, ← sum_div]
  rw [pou1_sum_eq t S hS, div_self (pou1_denom_pos t).ne']

def cubeK {n : ℕ} (k : Fin n → ℤ) : TopologicalSpace.Compacts (Euc n) where
  carrier := {x | ∀ i : Fin n, |x i - k i| ≤ 1}
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : {x : Euc n | ∀ i : Fin n, |x i - k i| ≤ 1} =
          ⋂ i : Fin n, (fun x : Euc n => |x i - k i|) ⁻¹' Set.Iic 1 := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_Iic.preimage
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs)
    · let xk : Euc n := WithLp.toLp 2 (fun i : Fin n => (k i : ℝ))
      rw [Metric.isBounded_iff_subset_closedBall xk]
      refine ⟨Real.sqrt n, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin n, ‖(x - xk) i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, (1 : ℝ) ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun i _ => by
            simp only [PiLp.sub_apply, xk, Real.norm_eq_abs]
            nlinarith [hx i, abs_nonneg (x i - k i)])
        _ = Real.sqrt n := by simp

def pouN {n : ℕ} (k : Fin n → ℤ) (x : Euc n) : ℂ :=
  ∏ i : Fin n, (pou1 (x i - k i) : ℂ)

lemma pouN_contDiff {n : ℕ} (k : Fin n → ℤ) : ContDiff ℝ ∞ (pouN k) :=
  contDiff_prod fun i _ => Complex.ofRealCLM.contDiff.comp
    (pou1_contDiff.comp ((proj_contDiff i).sub contDiff_const))

lemma pouN_eq_zero_of_notMem {n : ℕ} (k : Fin n → ℤ) {x : Euc n}
    (hx : x ∉ (cubeK k : Set (Euc n))) : pouN k x = 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin n, 1 < |x i - k i| := by simpa [cubeK] using hx
  exact prod_eq_zero (mem_univ i) (by simp [pou1, bumpSym_eq_zero hi.le])

lemma pouN_deriv_bound (n r : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : Fin n → ℤ) (x : Euc n),
      ‖iteratedFDeriv ℝ r (pouN k) x‖ ≤ C := by
  let p0 : Euc n → ℂ := pouN (0 : Fin n → ℤ)
  have hp0 : ContDiff ℝ ∞ p0 := pouN_contDiff 0
  have hcs : HasCompactSupport p0 :=
    HasCompactSupport.of_support_subset_isCompact (cubeK 0).isCompact
      (fun _ (hx : p0 _ ≠ 0) => by_contra fun h => hx (pouN_eq_zero_of_notMem 0 h))
  obtain ⟨M, hM⟩ := ((hp0.continuous_iteratedFDeriv (m := r)
    (WithTop.coe_le_coe.mpr le_top)).norm).bddAbove_range_of_hasCompactSupport
    ((hcs.iteratedFDeriv r).norm)
  refine ⟨max 1 M, le_max_left _ _, fun k x => ?_⟩
  let v : Euc n := WithLp.toLp 2 (fun i : Fin n => -(k i : ℝ))
  have htr : pouN k = fun y => p0 (y + v) := by
    ext y; simp [pouN, p0, v, sub_eq_add_neg]
  rw [htr, iteratedFDeriv_comp_add_right]
  exact (hM (Set.mem_range_self (x + v))).trans (le_max_right _ _)

def latticeBox (n : ℕ) (N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)

lemma compact_inter_cubeK_subset {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ (k : Fin n → ℤ), (K ∩ (cubeK k : Set (Euc n))).Nonempty →
      k ∈ latticeBox n N := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc n)
  obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
  refine ⟨N, fun k ⟨x, hxK, hxk⟩ => Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_⟩
  have hxi : |x i| < R := (Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)
    |>.trans_lt (by simpa using hR hxK)
  have hki : |x i - k i| ≤ 1 := hxk i
  rw [abs_lt] at hxi; rw [abs_le] at hki
  have hlo : -(N : ℝ) < (k i : ℝ) := by linarith
  have hhi : (k i : ℝ) < (N : ℝ) := by linarith
  exact ⟨le_of_lt (by exact_mod_cast hlo), le_of_lt (by exact_mod_cast hhi)⟩

lemma pouN_mul_test_sum {n : ℕ} (h : Test n) {N : ℕ}
    (hN : ∀ k : Fin n → ℤ, (tsupport (h : Euc n → ℂ) ∩ (cubeK k : Set (Euc n))).Nonempty →
      k ∈ latticeBox n N) :
    h = ∑ k ∈ latticeBox n N,
      TestFunction.ofSupportedIn (Set.subset_univ (cubeK k : Set (Euc n)))
        (ContDiffMapSupportedIn.of_support_subset ((pouN_contDiff k).mul h.contDiff)
          (fun x hx => by_contra fun hn' => hx (by simp [pouN_eq_zero_of_notMem k hn']))) := by
  ext x
  have hsum_apply : ∀ (S : Finset (Fin n → ℤ)) (g : (Fin n → ℤ) → Test n),
      ((∑ k ∈ S, g k : Test n) : Euc n → ℂ) x = ∑ k ∈ S, g k x := fun S g => by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S haS ih =>
      rw [sum_insert haS, sum_insert haS]
      change (g a) x + (∑ k ∈ S, g k) x = (g a) x + ∑ k ∈ S, (g k) x
      rw [ih]
  rw [hsum_apply]
  change h x = ∑ k ∈ latticeBox n N, pouN k x * h x
  rw [← sum_mul]
  by_cases hx : h x = 0
  · simp [hx]
  · have hmem : x ∈ tsupport (h : Euc n → ℂ) := subset_closure hx
    have h1 : ∀ i : Fin n, ∀ m : ℤ, |x i - m| < 1 → m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      fun i m hm => by
        let k : Fin n → ℤ := Function.update (fun j => ⌊x j + 1 / 2⌋) i m
        have hxk : x ∈ (cubeK k : Set (Euc n)) := fun j => by
          by_cases hji : j = i
          · subst hji; simp [k, hm.le]
          · simp only [k, Function.update_of_ne hji, abs_le]
            have h1 := Int.floor_le (x j + 1 / 2)
            have h2 := Int.lt_floor_add_one (x j + 1 / 2)
            exact ⟨by linarith, by linarith⟩
        simpa [k] using (Fintype.mem_piFinset.mp (hN k ⟨x, hmem, hxk⟩)) i
    have hprod_sum : ∑ k ∈ latticeBox n N, pouN k x =
        ∏ i : Fin n, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (pou1 (x i - m) : ℂ) :=
      (Finset.prod_univ_sum (t := fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ))
        (f := fun (i : Fin n) (m : ℤ) => (pou1 (x i - m) : ℂ))).symm
    rw [hprod_sum, prod_eq_one fun i _ => by
      rw [← Complex.ofReal_sum, pou1_partition (x i) _ (h1 i), Complex.ofReal_one], one_mul]

def localJetSeminorm {n : ℕ} (k : Fin n → ℤ) (R : ℕ) (h : Euc n → ℂ) : ℝ :=
  ∑ r ∈ range (R + 1), sSup ((fun x => ‖iteratedFDeriv ℝ r h x‖) '' (cubeK k : Set (Euc n)))

lemma norm_le_localJet {n : ℕ} {k : Fin n → ℤ} {R r : ℕ} (hr : r ≤ R)
    {h : Euc n → ℂ} (hh : ContDiff ℝ ∞ h) {x : Euc n} (hx : x ∈ (cubeK k : Set (Euc n))) :
    ‖iteratedFDeriv ℝ r h x‖ ≤ localJetSeminorm k R h := by
  refine (le_csSup ((cubeK k).isCompact.image
    ((hh.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm)).bddAbove
    ⟨x, hx, rfl⟩).trans ?_
  exact single_le_sum (f := fun j => sSup ((fun z => ‖iteratedFDeriv ℝ j h z‖) '' (cubeK k : Set (Euc n))))
    (fun j _ => Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

lemma localJet_eq_zero_of_disjoint {n : ℕ} {k : Fin n → ℤ} (R : ℕ) {h : Euc n → ℂ}
    (hdisj : ¬ (tsupport h ∩ (cubeK k : Set (Euc n))).Nonempty) :
    localJetSeminorm k R h = 0 := by
  refine sum_eq_zero fun r _ => ?_
  have hz : ∀ x ∈ (cubeK k : Set (Euc n)), ‖iteratedFDeriv ℝ r h x‖ = 0 := fun x hx => by
    have hnot : x ∉ tsupport h := fun hm => hdisj ⟨x, hm, hx⟩
    have hloc : h =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot)
        fun y hy => image_eq_zero_of_notMem_tsupport hy
    rw [(hloc.iteratedFDeriv ℝ r).self_of_nhds]; simp
  have hne : (cubeK k : Set (Euc n)).Nonempty :=
    ⟨WithLp.toLp 2 fun i => (k i : ℝ), fun i => by simp⟩
  have himg : (fun x => ‖iteratedFDeriv ℝ r h x‖) '' (cubeK k : Set (Euc n)) = {0} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne.image _, fun v ⟨x, hx, hxv⟩ => hxv ▸ hz x hx⟩
  rw [himg, csSup_singleton]

lemma weightedJetSeminorm_continuous {n : ℕ} (w : (Fin n → ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (R : (Fin n → ℤ) → ℕ) :
    ∃ p : Seminorm ℝ (Test n), Continuous p ∧
      ∀ h : Test n, ∑' k : Fin n → ℤ, w k * localJetSeminorm k (R k) (h : Euc n → ℂ) = p h := by
  have hfin_supp : ∀ h : Test n, ∀ k : Fin n → ℤ,
      ¬ (tsupport (h : Euc n → ℂ) ∩ (cubeK k : Set (Euc n))).Nonempty →
      w k * localJetSeminorm k (R k) (h : Euc n → ℂ) = 0 :=
    fun h k hd => by rw [localJet_eq_zero_of_disjoint (R k) hd, mul_zero]
  have hlj_nonneg : ∀ k m (h : Euc n → ℂ), 0 ≤ localJetSeminorm k m h := fun k m h =>
    sum_nonneg fun r _ => Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hlj_add : ∀ k m (f g : Test n),
      localJetSeminorm k m ((f + g : Test n) : Euc n → ℂ) ≤
        localJetSeminorm k m f + localJetSeminorm k m g := fun k m f g => by
    rw [localJetSeminorm, localJetSeminorm, localJetSeminorm, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have hne : (cubeK k : Set (Euc n)).Nonempty :=
      ⟨WithLp.toLp 2 fun i => (k i : ℝ), fun i => by simp⟩
    refine csSup_le (hne.image _) fun _ ⟨x, hx, hxv⟩ => ?_
    rw [← hxv]
    have hadd : iteratedFDeriv ℝ r ((f + g : Test n) : Euc n → ℂ) x =
        iteratedFDeriv ℝ r (f : Euc n → ℂ) x + iteratedFDeriv ℝ r (g : Euc n → ℂ) x :=
      iteratedFDeriv_add_apply (f := (f : Euc n → ℂ)) (g := (g : Euc n → ℂ))
        (f.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (g.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    change ‖iteratedFDeriv ℝ r ((f + g : Test n) : Euc n → ℂ) x‖ ≤ _
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup ((cubeK k).isCompact.image
        ((f.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm)).bddAbove
        ⟨x, hx, rfl⟩)
      (le_csSup ((cubeK k).isCompact.image
        ((g.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm)).bddAbove
        ⟨x, hx, rfl⟩))
  have hlj_smul : ∀ k m (c : ℝ) (f : Test n),
      localJetSeminorm k m ((c • f : Test n) : Euc n → ℂ) = |c| * localJetSeminorm k m f :=
    fun k m c f => by
      simp only [localJetSeminorm, mul_sum]; refine sum_congr rfl fun r _ => ?_
      have himg : (fun x => ‖iteratedFDeriv ℝ r ((c • f : Test n) : Euc n → ℂ) x‖) ''
          (cubeK k : Set (Euc n)) =
          (fun v => |c| * v) ''
            ((fun x => ‖iteratedFDeriv ℝ r (f : Euc n → ℂ) x‖) '' (cubeK k : Set (Euc n))) := by
        ext u; simp only [Set.mem_image, exists_exists_and_eq_and]; congr! 2 with x
        have hsm : iteratedFDeriv ℝ r ((c • f : Test n) : Euc n → ℂ) x =
            c • iteratedFDeriv ℝ r (f : Euc n → ℂ) x :=
          iteratedFDeriv_const_smul_apply (a := c) (f := (f : Euc n → ℂ))
            (f.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        rw [hsm, norm_smul, Real.norm_eq_abs]
      rw [himg]; exact Real.sSup_smul_of_nonneg (abs_nonneg c) _
  let p : Seminorm ℝ (Test n) :=
    { toFun := fun h => ∑' k : Fin n → ℤ, w k * localJetSeminorm k (R k) (h : Euc n → ℂ)
      map_zero' := by
        convert tsum_zero with k
        exact hfin_supp 0 k (by
          have h0t : tsupport ((0 : Test n) : Euc n → ℂ) = ∅ := by
            change tsupport (0 : Euc n → ℂ) = ∅; simp
          rw [h0t, Set.empty_inter]; exact Set.not_nonempty_empty)
      add_le' := fun f g => by
        obtain ⟨N, hN⟩ := compact_inter_cubeK_subset
          (f.hasCompactSupport.union g.hasCompactSupport)
        have hsub : ∀ h : Test n, tsupport (h : Euc n → ℂ) ⊆
            tsupport (f : Euc n → ℂ) ∪ tsupport (g : Euc n → ℂ) →
            ∑' k, w k * localJetSeminorm k (R k) (h : Euc n → ℂ) =
            ∑ k ∈ latticeBox n N, w k * localJetSeminorm k (R k) (h : Euc n → ℂ) :=
          fun h hh => tsum_eq_sum fun k hk => hfin_supp h k fun ⟨x, hx1, hx2⟩ =>
            hk (hN k ⟨x, hh hx1, hx2⟩)
        have hfg : tsupport ((f + g : Test n) : Euc n → ℂ) ⊆
            tsupport (f : Euc n → ℂ) ∪ tsupport (g : Euc n → ℂ) := tsupport_add _ _
        rw [hsub (f + g) hfg, hsub f Set.subset_union_left, hsub g Set.subset_union_right,
          ← sum_add_distrib]
        exact sum_le_sum fun k _ => by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hlj_add k (R k) f g) (hw k)
      neg' := fun f => by
        have := fun k => hlj_smul k (R k) (-1) f
        simp only [neg_one_smul, abs_neg, abs_one, one_mul] at this
        simp_rw [this]
      smul' := fun c f => by
        simp only [Real.norm_eq_abs, hlj_smul]
        simp_rw [← mul_assoc, mul_comm (w _) |c|, mul_assoc]
        exact tsum_mul_left }
  refine ⟨p, continuous_seminorm_test p fun K => ?_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := compact_inter_cubeK_subset K.isCompact
  let S := latticeBox n N
  let Rmax : ℕ := S.sup R
  let Wsum : ℝ := ∑ k ∈ S, w k * ((R k : ℝ) + 1)
  have hle : ∀ g : 𝓓_{K}(Euc n, ℂ),
      p (TestFunction.ofSupportedIn (Set.subset_univ (K : Set (Euc n))) g) ≤
        Wsum * (Finset.sup (range (Rmax + 1))
          (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g :=
    fun g => by
      have hts : p (TestFunction.ofSupportedIn (Set.subset_univ (K : Set (Euc n))) g) =
          ∑ k ∈ S, w k * localJetSeminorm k (R k) (g : Euc n → ℂ) :=
        tsum_eq_sum fun k hk => hfin_supp _ k fun ⟨x, hx1, hx2⟩ =>
          hk (hN k ⟨x, g.tsupport_subset hx1, hx2⟩)
      rw [hts, sum_mul]
      refine sum_le_sum fun k hk => ?_
      have hne : (cubeK k : Set (Euc n)).Nonempty :=
        ⟨WithLp.toLp 2 fun i => (k i : ℝ), fun i => by simp⟩
      have hlj_le : localJetSeminorm k (R k) (g : Euc n → ℂ) ≤
          ((R k : ℝ) + 1) * (Finset.sup (range (Rmax + 1))
            (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g := by
        calc localJetSeminorm k (R k) (g : Euc n → ℂ)
            ≤ ∑ _r ∈ range (R k + 1), (Finset.sup (range (Rmax + 1))
                (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g :=
              sum_le_sum fun r hr => csSup_le (hne.image _) fun _ ⟨x, _, hxv⟩ => by
                rw [← hxv]
                have hrM : r ∈ range (Rmax + 1) := Finset.mem_range.mpr <|
                  lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_succ (Finset.le_sup (f := R) hk))
                exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
                  (𝕜 := ℝ) (f := g) (x := x)).trans
                  (Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm
                    (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K)) hrM) g)
          _ = ((R k : ℝ) + 1) * _ := by simp
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlj_le (hw k)
  let qK : Seminorm ℝ 𝓓_{K}(Euc n, ℂ) :=
    p.comp (TestFunction.ofSupportedInCLM ℝ (Set.subset_univ (K : Set (Euc n)))).toLinearMap
  have hcont_sup : Continuous (fun g : 𝓓_{K}(Euc n, ℂ) =>
      Wsum * (Finset.sup (range (Rmax + 1))
        (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g) := by
    have hws := ContDiffMapSupportedIn.withSeminorms ℝ (Euc n) ℂ (⊤ : ℕ∞) K
    have hsc : Continuous (fun g : 𝓓_{K}(Euc n, ℂ) => (Finset.sup (range (Rmax + 1))
        (ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g) := by
      classical
      have hT : ∀ T : Finset ℕ, Continuous (fun g : 𝓓_{K}(Euc n, ℂ) =>
          (T.sup (ContDiffMapSupportedIn.seminorm
            (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := K))) g) := fun T => by
        induction T using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a T _ ih =>
          simp only [Finset.sup_insert, Seminorm.sup_apply]
          exact (hws.continuous_seminorm a).max ih
      exact hT (range (Rmax + 1))
    exact continuous_const.mul hsc
  have h0 : ContinuousAt qK 0 := by
    rw [ContinuousAt, map_zero]
    exact squeeze_zero (fun g => apply_nonneg qK g) hle
      (by simpa using hcont_sup.tendsto (0 : 𝓓_{K}(Euc n, ℂ)))
  exact Seminorm.continuous_of_continuousAt_zero h0

lemma continuous_v0Map (n : ℕ) : Continuous (v0Map n) := by
  rw [continuous_iff_continuousAt]; intro f0
  have hws : WithSeminorms (gaugeSeminormFamily ℝ (Test n)) := with_gaugeSeminormFamily
  refine (hws.tendsto_nhds (v0Map n) (v0Map n f0)).mpr fun idx ε hε => ?_
  let q : Seminorm ℝ (Test n) := gaugeSeminormFamily ℝ (Test n) idx
  have hq_cont : Continuous q := hws.continuous_seminorm idx
  have hlocal_bd : ∀ k : Fin n → ℤ, ∃ sk : ℕ, ∃ Bk ≥ (1 : ℝ),
      ∀ (h : Euc n → ℂ) (hh : ContDiff ℝ ∞ h),
        q (TestFunction.ofSupportedIn (Set.subset_univ (cubeK k : Set (Euc n)))
          (ContDiffMapSupportedIn.of_support_subset ((pouN_contDiff k).mul hh)
            (fun x hx => by_contra fun hn' => hx (by simp [pouN_eq_zero_of_notMem k hn'])))) ≤
        Bk * localJetSeminorm k sk h := fun k => by
    let qk : Seminorm ℝ 𝓓_{cubeK k}(Euc n, ℂ) :=
      q.comp (TestFunction.ofSupportedInCLM ℝ (Set.subset_univ (cubeK k : Set (Euc n)))).toLinearMap
    have hqk : Continuous qk := hq_cont.comp (TestFunction.continuous_ofSupportedIn (Set.subset_univ (cubeK k : Set (Euc n))))
    obtain ⟨S, C, _, hle⟩ := Seminorm.bound_of_continuous
      (ContDiffMapSupportedIn.withSeminorms ℝ (Euc n) ℂ (⊤ : ℕ∞) (cubeK k)) qk hqk
    let sk : ℕ := S.sup id
    have hpou_all : ∃ Cp ≥ (1 : ℝ), ∀ i ≤ sk, ∀ x : Euc n,
        ‖iteratedFDeriv ℝ i (pouN k) x‖ ≤ Cp := by
      choose Cf hCf1 hCf using fun i => pouN_deriv_bound n i
      refine ⟨(range (sk + 1)).sup' Finset.nonempty_range_add_one Cf,
        (hCf1 0).trans (le_sup' Cf (Finset.mem_range.mpr (Nat.succ_pos sk))),
        fun i hi x => (hCf i k x).trans (le_sup' Cf (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
    obtain ⟨Cp, hCp1, hCp⟩ := hpou_all
    let Bk : ℝ := max 1 ((C : ℝ) * (2 ^ sk * Cp))
    refine ⟨sk, Bk, le_max_left _ _, fun h hh => ?_⟩
    let gK : 𝓓_{cubeK k}(Euc n, ℂ) := ContDiffMapSupportedIn.of_support_subset
      ((pouN_contDiff k).mul hh)
      (fun x hx => by_contra fun hn' => hx (by simp [pouN_eq_zero_of_notMem k hn']))
    have h1 : qk gK ≤ (C : ℝ) * (S.sup (ContDiffMapSupportedIn.seminorm
        (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := cubeK k))) gK := hle gK
    have h2 : (S.sup (ContDiffMapSupportedIn.seminorm
        (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := cubeK k))) gK ≤
        (2 ^ sk * Cp) * localJetSeminorm k sk h := by
      classical
      have hall_r : ∀ r ∈ S, ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := cubeK k) r gK ≤
          (2 ^ sk * Cp) * localJetSeminorm k sk h := fun r hr => by
        have hrs : r ≤ sk := Finset.le_sup (f := id) hr
        refine (ContDiffMapSupportedIn.seminorm_top_le_iff (𝕜 := ℝ)
          (mul_nonneg (by positivity) (sum_nonneg fun j _ =>
            Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg (iteratedFDeriv ℝ j h y)))) r gK).mpr fun x hxK => ?_
        by_cases hxk : x ∈ (cubeK k : Set (Euc n))
        · calc ‖iteratedFDeriv ℝ r (fun y => pouN k y * h y) x‖
              ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (pouN k) x‖ * ‖iteratedFDeriv ℝ (r - i) h x‖ :=
                norm_iteratedFDeriv_mul_le (N := ((r : ℕ∞) : WithTop ℕ∞))
                  ((pouN_contDiff k).of_le (WithTop.coe_le_coe.mpr le_top))
                  (hh.of_le (WithTop.coe_le_coe.mpr le_top)) x (by exact_mod_cast le_rfl)
            _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℝ) * Cp * localJetSeminorm k sk h :=
                sum_le_sum fun i hi => by
                  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left (hCp i (hir.trans hrs) x) (Nat.cast_nonneg _))
                    (norm_le_localJet (by omega) hh hxk) (norm_nonneg _) (by positivity)
            _ = (∑ i ∈ range (r + 1), (r.choose i : ℝ)) * Cp * localJetSeminorm k sk h := by
                rw [← sum_mul, ← sum_mul]
            _ ≤ (2 ^ sk * Cp) * localJetSeminorm k sk h := by
                have hsum_ch : ∑ i ∈ range (r + 1), (r.choose i : ℝ) = (2 : ℝ) ^ r := by
                  exact_mod_cast Nat.sum_range_choose r
                rw [hsum_ch]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hrs) (by positivity))
                  (sum_nonneg fun j _ => Real.sSup_nonneg
                    (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg (iteratedFDeriv ℝ j h y)))
        · exact absurd hxK hxk
      have hT : ∀ T : Finset ℕ, (∀ r ∈ T,
          ContDiffMapSupportedIn.seminorm (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := cubeK k) r gK ≤
            (2 ^ sk * Cp) * localJetSeminorm k sk h) →
          (T.sup (ContDiffMapSupportedIn.seminorm
            (𝕜 := ℝ) (E := Euc n) (F := ℂ) (n := (⊤ : ℕ∞)) (K := cubeK k))) gK ≤
            (2 ^ sk * Cp) * localJetSeminorm k sk h := fun T hTr => by
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.sup_empty, Seminorm.bot_eq_zero, zero_apply]
          exact mul_nonneg (by positivity) (sum_nonneg fun j _ =>
            Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg (iteratedFDeriv ℝ j h y)))
        | @insert a T _ ih =>
          simp only [Finset.sup_insert, Seminorm.sup_apply]
          exact max_le (hTr a (mem_insert_self a T))
            (ih fun r hr => hTr r (mem_insert_of_mem hr))
      exact hT S hall_r
    calc qk gK ≤ (C : ℝ) * ((2 ^ sk * Cp) * localJetSeminorm k sk h) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
      _ = ((C : ℝ) * (2 ^ sk * Cp)) * localJetSeminorm k sk h := by ring
      _ ≤ Bk * localJetSeminorm k sk h := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (sum_nonneg fun _ _ => Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
  choose sk Bk hBk1 hBk using hlocal_bd
  let δ : (Fin n → ℤ) → ℝ := fun k =>
    (ε / (8 * (3 : ℝ) ^ n)) * ∏ i : Fin n, (1 / 2 : ℝ) ^ (k i).natAbs
  have hδ_pos : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hδ_sum : Summable δ ∧ ∑' k, δ k ≤ ε / 8 := by
    have h1d : Summable (fun m : ℤ => (1 / 2 : ℝ) ^ m.natAbs) ∧
        ∑' m : ℤ, (1 / 2 : ℝ) ^ m.natAbs = 3 := by
      have hg : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ d) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsm : Summable (fun m : ℤ => (1 / 2 : ℝ) ^ m.natAbs) := by
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨by simpa using hg, by simpa using hg⟩
      refine ⟨hsm, ?_⟩
      rw [tsum_int_eq_zero_add_tsum_pnat hsm]
      have hp : ∑' d : ℕ+, (1 / 2 : ℝ) ^ (d : ℤ).natAbs = 1 := by
        have heq : ∑' d : ℕ+, (1 / 2 : ℝ) ^ (d : ℤ).natAbs =
            ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := by
          let ePN : ℕ ≃ ℕ+ :=
            { toFun := fun m => ⟨m + 1, Nat.succ_pos m⟩
              invFun := fun d => (d : ℕ) - 1
              left_inv := fun m => by simp
              right_inv := fun d => PNat.eq (Nat.succ_pred_eq_of_pos d.pos) }
          rw [← ePN.tsum_eq]
          exact tsum_congr fun m => by
            have hm : (ePN m : ℤ).natAbs = m + 1 := rfl
            rw [hm]
        rw [heq]; simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hn' : ∑' d : ℕ+, (1 / 2 : ℝ) ^ (-(d : ℤ)).natAbs = 1 := by
        simp_rw [Int.natAbs_neg]; exact hp
      rw [hp, hn']; norm_num
    have hprod_sm : ∀ (d : ℕ),
        Summable (fun k : Fin d → ℤ => ∏ i : Fin d, (1 / 2 : ℝ) ^ (k i).natAbs) ∧
        ∑' k : Fin d → ℤ, (∏ i : Fin d, (1 / 2 : ℝ) ^ (k i).natAbs) = (3 : ℝ) ^ d := fun d => by
      induction d with
      | zero =>
        refine ⟨Summable.of_finite, ?_⟩
        simp [tsum_fintype]
      | succ d ih =>
        let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun k => (k 0, Fin.tail k)
            left_inv := fun p => by simp
            right_inv := fun k => Fin.cons_self_tail k }
        have hpm := h1d.1.mul_of_nonneg ih.1 (fun _ => by positivity) (fun _ => by positivity)
        have hfn : (fun k : Fin (d + 1) → ℤ => ∏ i : Fin (d + 1), (1 / 2 : ℝ) ^ (k i).natAbs) ∘ e =
            fun p : ℤ × (Fin d → ℤ) =>
              (1 / 2 : ℝ) ^ p.1.natAbs * ∏ i : Fin d, (1 / 2 : ℝ) ^ (p.2 i).natAbs := by
          ext p; change (∏ i : Fin (d + 1), (1 / 2 : ℝ) ^ (Fin.cons (α := fun _ => ℤ) p.1 p.2 i).natAbs) = _
          rw [Fin.prod_univ_succ]; rfl
        have hsm' : Summable (fun k : Fin (d + 1) → ℤ =>
            ∏ i : Fin (d + 1), (1 / 2 : ℝ) ^ (k i).natAbs) :=
          (Equiv.summable_iff e).mp (hpm.congr fun p => congrFun hfn.symm p)
        refine ⟨hsm', ?_⟩
        rw [← e.tsum_eq]
        have htc : ∑' p : ℤ × (Fin d → ℤ), ∏ i : Fin (d + 1), (1 / 2 : ℝ) ^ (e p i).natAbs =
            ∑' p : ℤ × (Fin d → ℤ), (1 / 2 : ℝ) ^ p.1.natAbs *
              ∏ i : Fin d, (1 / 2 : ℝ) ^ (p.2 i).natAbs :=
          tsum_congr fun p => congrFun hfn p
        have htp : ∑' p : ℤ × (Fin d → ℤ), (1 / 2 : ℝ) ^ p.1.natAbs *
              ∏ i : Fin d, (1 / 2 : ℝ) ^ (p.2 i).natAbs =
            ∑' m : ℤ, ∑' u : Fin d → ℤ, (1 / 2 : ℝ) ^ m.natAbs *
              ∏ i : Fin d, (1 / 2 : ℝ) ^ (u i).natAbs :=
          hpm.tsum_prod' fun m => ih.1.mul_left ((1 / 2 : ℝ) ^ m.natAbs)
        rw [htc, htp]; simp_rw [tsum_mul_left, ih.2]
        rw [tsum_mul_right, h1d.2, pow_succ']
    refine ⟨(hprod_sm n).1.mul_left _, ?_⟩
    dsimp [δ]; rw [tsum_mul_left, (hprod_sm n).2]; field_simp; exact le_rfl
  have hchoose_M : ∀ k : Fin n → ℤ, ∃ M : ℕ, max (sk k) 1 ≤ M ∧
      Bk k * (((sk k : ℝ) + 1) * (3 * (1 / 4 : ℝ) ^ M)) < δ k := fun k => by
    have h0 : Tendsto (fun M : ℕ => Bk k * (((sk k : ℝ) + 1) * (3 * (1 / 4 : ℝ) ^ M)))
        atTop (nhds 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 3).const_mul ((sk k : ℝ) + 1)).const_mul (Bk k)
    obtain ⟨M, hM⟩ := ((eventually_ge_atTop (max (sk k) 1)).and
      (h0.eventually (gt_mem_nhds (hδ_pos k)))).exists
    exact ⟨M, hM.1, hM.2⟩
  choose Mk hMk_ge hMk_lt using hchoose_M
  have htail_all : ∀ (f : Test n) (k : Fin n → ℤ),
      Bk k * localJetSeminorm k (sk k)
        (fun x => ∑' d, (cInf (aSeq n f) (d + (Mk k + 1)) : ℂ) *
          (negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ) x) < δ k := fun f k => by
    have htail_fn : (fun x => ∑' d, (cInf (aSeq n f) (d + (Mk k + 1)) : ℂ) *
        (negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ) x) =
        fun x => lapFun n f x - ∑ m ∈ range (Mk k + 1),
          (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) x := by
      ext x; obtain ⟨u0, hu0, hb0⟩ := summable_lapFun_dom n f 0
      have hsm : Summable (fun m => (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) x) :=
        Summable.of_norm_bounded hu0 fun m => by rw [norm_ofReal_mul_eq_smul_zero]; exact hb0 m x
      exact eq_sub_of_add_eq' (hsm.sum_add_tsum_nat_add (Mk k + 1))
    have hne : (cubeK k : Set (Euc n)).Nonempty :=
      ⟨WithLp.toLp 2 fun i => (k i : ℝ), fun i => by simp⟩
    have hpt : ∀ r ≤ sk k, ∀ x : Euc n,
        ‖iteratedFDeriv ℝ r (fun y => ∑' d, (cInf (aSeq n f) (d + (Mk k + 1)) : ℂ) *
          (negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ) y) x‖ ≤ 3 * (1 / 4 : ℝ) ^ (Mk k) :=
      fun r hr x => by
        rw [htail_fn]
        have hcd_fin : ContDiff ℝ ∞ (fun y => ∑ m ∈ range (Mk k + 1),
            (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y) :=
          ContDiff.sum fun m _ => contDiff_const.mul (iter_negLap_contDiff f.contDiff m)
        have hfin_d : iteratedFDeriv ℝ r (fun y => ∑ m ∈ range (Mk k + 1),
            (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y) x =
            ∑ m ∈ range (Mk k + 1), (cInf (aSeq n f) m) •
              iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x := by
          have : ∀ K, iteratedFDeriv ℝ r (fun y => ∑ m ∈ range K,
              (cInf (aSeq n f) m) • (negLap)^[m] (f : Euc n → ℂ) y) x =
              ∑ m ∈ range K, (cInf (aSeq n f) m) •
                iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x := fun K => by
            induction K with
            | zero => simp [iteratedFDeriv_fun_zero]
            | succ K ih =>
              simp_rw [sum_range_succ]
              have hc1 : ContDiff ℝ ∞ (fun y => ∑ m ∈ range K,
                  (cInf (aSeq n f) m) • (negLap)^[m] (f : Euc n → ℂ) y) :=
                ContDiff.sum fun m _ => (contDiff_const (c := cInf (aSeq n f) m)).smul (iter_negLap_contDiff f.contDiff m)
              have hc2 : ContDiff ℝ ∞ (fun y =>
                  (cInf (aSeq n f) K) • (negLap)^[K] (f : Euc n → ℂ) y) :=
                (contDiff_const (c := cInf (aSeq n f) K)).smul (iter_negLap_contDiff f.contDiff K)
              have had := iteratedFDeriv_add_apply
                (f := fun y => ∑ m ∈ range K, (cInf (aSeq n f) m) • (negLap)^[m] (f : Euc n → ℂ) y)
                (g := fun y => (cInf (aSeq n f) K) • (negLap)^[K] (f : Euc n → ℂ) y) (i := r) (x := x)
                (hc1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                  (hc2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              change iteratedFDeriv ℝ r ((fun y => ∑ m ∈ range K, (cInf (aSeq n f) m) • (negLap)^[m] (f : Euc n → ℂ) y) +
                (fun y => (cInf (aSeq n f) K) • (negLap)^[K] (f : Euc n → ℂ) y)) x = _
              rw [had, ih]
              congr 1
              exact iteratedFDeriv_const_smul_apply (a := cInf (aSeq n f) K) (f := (negLap)^[K] (f : Euc n → ℂ))
                ((iter_negLap_contDiff f.contDiff K).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          simpa [Complex.real_smul] using this (Mk k + 1)
        obtain ⟨ur, hur, hbr⟩ := summable_lapFun_dom n f r
        have hsmr : Summable (fun m => (cInf (aSeq n f) m) •
            iteratedFDeriv ℝ r ((negLap)^[m] (f : Euc n → ℂ)) x) :=
          Summable.of_norm_bounded hur fun m => hbr m x
        have heq_d : iteratedFDeriv ℝ r (fun y => lapFun n f y - ∑ m ∈ range (Mk k + 1),
            (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y) x =
            ∑' d, (cInf (aSeq n f) (d + (Mk k + 1))) •
              iteratedFDeriv ℝ r ((negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ)) x := by
          change iteratedFDeriv ℝ r (lapFun n f -
            (fun y => ∑ m ∈ range (Mk k + 1), (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y)) x = _
          rw [iteratedFDeriv_sub_apply (f := lapFun n f)
              (g := fun y => ∑ m ∈ range (Mk k + 1), (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y)
              ((v0Map n f).contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              (hcd_fin.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            (lapFun_iteratedFDeriv n f r).1 x, hfin_d]
          exact (eq_sub_of_add_eq' (hsmr.sum_add_tsum_nat_add (Mk k + 1))).symm
        rw [heq_d]
        have hbd_d : ∀ d, ‖(cInf (aSeq n f) (d + (Mk k + 1))) •
            iteratedFDeriv ℝ r ((negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ)) x‖ ≤
            2 * (1 / 4 : ℝ) ^ (d + (Mk k + 1)) := fun d => by
          rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n f).toGoodSeq _)]
          have h1 := le_of_max_le_left (hMk_ge k)
          exact aSeq_cInf_tail_bound f (by omega) (by omega) x
        have hg_sm : Summable (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + (Mk k + 1))) := by
          have hfn_g : (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + (Mk k + 1))) =
              fun d : ℕ => (2 * (1 / 4 : ℝ) ^ (Mk k + 1)) * (1 / 4 : ℝ) ^ d := by
            ext d; rw [pow_add]; ring
          rw [hfn_g]
          exact (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
        calc ‖∑' d, (cInf (aSeq n f) (d + (Mk k + 1))) •
              iteratedFDeriv ℝ r ((negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ)) x‖
            ≤ ∑' d, 2 * (1 / 4 : ℝ) ^ (d + (Mk k + 1)) :=
              (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_d hg_sm)).trans
                (Summable.tsum_le_tsum hbd_d
                  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_d hg_sm) hg_sm)
          _ = 2 * (1 / 4 : ℝ) ^ (Mk k + 1) * (1 - 1 / 4)⁻¹ := by
              have : (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + (Mk k + 1))) =
                  fun d => (2 * (1 / 4 : ℝ) ^ (Mk k + 1)) * (1 / 4 : ℝ) ^ d := by
                ext d; rw [pow_add]; ring
              rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ ≤ 3 * (1 / 4 : ℝ) ^ (Mk k) := by
              have h4nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (Mk k) := by positivity
              have hps : (1 / 4 : ℝ) ^ (Mk k + 1) = (1 / 4 : ℝ) ^ (Mk k) * (1 / 4) := pow_succ _ _
              rw [hps]; linarith
    have hlj : localJetSeminorm k (sk k) (fun x => ∑' d, (cInf (aSeq n f) (d + (Mk k + 1)) : ℂ) *
        (negLap)^[d + (Mk k + 1)] (f : Euc n → ℂ) x) ≤
        ((sk k : ℝ) + 1) * (3 * (1 / 4 : ℝ) ^ (Mk k)) := by
      calc _ ≤ ∑ _r ∈ range (sk k + 1), (3 * (1 / 4 : ℝ) ^ (Mk k)) :=
            sum_le_sum fun r hr => csSup_le (hne.image _) fun _ ⟨x, _, hxv⟩ => by
              rw [← hxv]; exact hpt r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) x
        _ = ((sk k : ℝ) + 1) * (3 * (1 / 4 : ℝ) ^ (Mk k)) := by simp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlj (by linarith [hBk1 k])) (hMk_lt k)
  let wV : (Fin n → ℤ) → ℝ := fun k => 4 * Bk k
  let RV : (Fin n → ℤ) → ℕ := fun k => sk k + 2 * Mk k
  obtain ⟨pV, hpV_cont, hpV_eq⟩ := weightedJetSeminorm_continuous wV
    (fun k => by dsimp [wV]; linarith [hBk1 k]) RV
  have hV1 : ∀ᶠ f in nhds f0, pV (f - f0) < ε / 4 := by
    have hc : Continuous (fun f : Test n => pV (f - f0)) :=
      hpV_cont.comp (continuous_id.sub continuous_const)
    have h0v : pV (f0 - f0) = 0 := by rw [sub_self, map_zero]
    exact (hc.tendsto f0).eventually (by rw [h0v]; exact gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨N0, hN0⟩ := compact_inter_cubeK_subset f0.hasCompactSupport
  let F0 := latticeBox n N0
  have hV2 : ∀ᶠ f in nhds f0, ∑ k ∈ F0, Bk k *
      (∑ m ∈ range (Mk k + 1), |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
        ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) < ε / 4 := by
    have hc : Continuous (fun f : Test n => ∑ k ∈ F0, Bk k *
        (∑ m ∈ range (Mk k + 1), |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
          ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ)))) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul <|
        continuous_finsetSum _ fun m _ =>
          (((cInf_aSeq_continuous n m).sub continuous_const).abs).mul continuous_const
    exact (hc.tendsto f0).eventually (by simpa using gt_mem_nhds (show 0 < ε / 4 by positivity))
  filter_upwards [hV1, hV2] with f hf1 hf2
  obtain ⟨Nf, hNf⟩ := compact_inter_cubeK_subset
    ((v0Map n f).hasCompactSupport.union (v0Map n f0).hasCompactSupport)
  let N := max N0 Nf
  have hN_sub : ∀ k : Fin n → ℤ,
      (tsupport ((v0Map n f - v0Map n f0 : Test n) : Euc n → ℂ) ∩
        (cubeK k : Set (Euc n))).Nonempty → k ∈ latticeBox n N := fun k ⟨x, hx1, hx2⟩ => by
    have hmem := hNf k ⟨x, (tsupport_sub _ _) hx1, hx2⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmem i)
    have hle : (Nf : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_right N0 Nf
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF0_sub : F0 ⊆ latticeBox n N := fun k hk =>
    Fintype.mem_piFinset.mpr fun i => by
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
      have hle : (N0 : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_left N0 Nf
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [pouN_mul_test_sum (v0Map n f - v0Map n f0) hN_sub]
  have hper_k : ∀ k ∈ latticeBox n N,
      q (TestFunction.ofSupportedIn (Set.subset_univ (cubeK k : Set (Euc n)))
        (ContDiffMapSupportedIn.of_support_subset
          ((pouN_contDiff k).mul (v0Map n f - v0Map n f0).contDiff)
          (fun x hx => by_contra fun hn' => hx (by simp [pouN_eq_zero_of_notMem k hn'])))) ≤
      wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
      (if k ∈ F0 then Bk k * (∑ m ∈ range (Mk k + 1),
        |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
          ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) else 0) +
      2 * δ k := fun k _ => by
    let head : Euc n → ℂ := fun x => ∑ m ∈ range (Mk k + 1),
      ((cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) x -
        (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) x)
    let tail_g : Test n → Euc n → ℂ := fun g x =>
      lapFun n g x - ∑ m ∈ range (Mk k + 1),
        (cInf (aSeq n g) m : ℂ) * (negLap)^[m] (g : Euc n → ℂ) x
    have hcd_head : ContDiff ℝ ∞ head := ContDiff.sum fun m _ =>
      (contDiff_const.mul (iter_negLap_contDiff f.contDiff m)).sub
        (contDiff_const.mul (iter_negLap_contDiff f0.contDiff m))
    have hcd_tail : ∀ g : Test n, ContDiff ℝ ∞ (tail_g g) := fun g =>
      (v0Map n g).contDiff.sub (ContDiff.sum fun m _ =>
        contDiff_const.mul (iter_negLap_contDiff g.contDiff m))
    let mkT : ∀ (u : Euc n → ℂ), ContDiff ℝ ∞ u → Test n := fun u hu =>
      TestFunction.ofSupportedIn (Set.subset_univ (cubeK k : Set (Euc n)))
        (ContDiffMapSupportedIn.of_support_subset ((pouN_contDiff k).mul hu)
          (fun x hx => by_contra fun hn' => hx (by simp [pouN_eq_zero_of_notMem k hn'])))
    have hdecomp : mkT ((v0Map n f - v0Map n f0 : Test n) : Euc n → ℂ)
        (v0Map n f - v0Map n f0).contDiff =
        mkT head hcd_head + mkT (tail_g f) (hcd_tail f) - mkT (tail_g f0) (hcd_tail f0) := by
      ext x
      change pouN k x * (lapFun n f x - lapFun n f0 x) =
        pouN k x * head x + pouN k x * tail_g f x - pouN k x * tail_g f0 x
      simp only [head, tail_g, sum_sub_distrib]; ring
    have hq_tri : q (mkT _ (v0Map n f - v0Map n f0).contDiff) ≤
        Bk k * localJetSeminorm k (sk k) head +
        Bk k * localJetSeminorm k (sk k) (tail_g f) +
        Bk k * localJetSeminorm k (sk k) (tail_g f0) := by
      let tH : Test n := mkT head hcd_head
      let tF : Test n := mkT (tail_g f) (hcd_tail f)
      let tF0 : Test n := mkT (tail_g f0) (hcd_tail f0)
      have h1 : q (tH + tF - tF0) ≤ q tH + q tF + q tF0 :=
        (map_sub_le_add q (tH + tF) tF0).trans (add_le_add_left (map_add_le_add q tH tF) (q tF0))
      rw [hdecomp]
      exact h1.trans (add_le_add (add_le_add (hBk k head hcd_head) (hBk k (tail_g f) (hcd_tail f)))
        (hBk k (tail_g f0) (hcd_tail f0)))
    have htg_eq : ∀ g : Test n, tail_g g = fun x =>
        ∑' d, (cInf (aSeq n g) (d + (Mk k + 1)) : ℂ) *
          (negLap)^[d + (Mk k + 1)] (g : Euc n → ℂ) x := fun g => by
      ext x; obtain ⟨u0, hu0, hb0⟩ := summable_lapFun_dom n g 0
      have hsm : Summable (fun m => (cInf (aSeq n g) m : ℂ) * (negLap)^[m] (g : Euc n → ℂ) x) :=
        Summable.of_norm_bounded hu0 fun m => by rw [norm_ofReal_mul_eq_smul_zero]; exact hb0 m x
      exact (eq_sub_of_add_eq' (hsm.sum_add_tsum_nat_add (Mk k + 1))).symm
    have ht1 : Bk k * localJetSeminorm k (sk k) (tail_g f) ≤ δ k := by
      rw [htg_eq f]; exact (htail_all f k).le
    have ht2 : Bk k * localJetSeminorm k (sk k) (tail_g f0) ≤ δ k := by
      rw [htg_eq f0]; exact (htail_all f0 k).le
    have hhead_le : Bk k * localJetSeminorm k (sk k) head ≤
        wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
        (if k ∈ F0 then Bk k * (∑ m ∈ range (Mk k + 1),
          |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
            ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) else 0) := by
      have hne : (cubeK k : Set (Euc n)).Nonempty :=
        ⟨WithLp.toLp 2 fun i => (k i : ℝ), fun i => by simp⟩
      have hc_bd : ∀ m, cInf (aSeq n f) m * (n : ℝ) ^ m ≤ 2 * (1 / 4 : ℝ) ^ m := fun m => by
        have h1 : ∏ j ∈ range m, aSeq n f j ≤ (1 / (4 * ((n : ℝ) + 1))) ^ m := by
          refine (prod_le_prod (fun j _ => ((aSeq_veryGood n f).pos j).le) fun j _ =>
            ((aSeq_veryGood n f).decay j).trans (one_div_le_one_div_of_le (by positivity)
              (le_mul_of_one_le_right (by positivity)
                (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))))).trans_eq (by simp)
        calc cInf (aSeq n f) m * (n : ℝ) ^ m
            ≤ (2 * (1 / (4 * ((n : ℝ) + 1))) ^ m) * (n : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right ((cInf_le (aSeq_veryGood n f).toGoodSeq m).trans
                (mul_le_mul_of_nonneg_left h1 zero_le_two)) (by positivity)
          _ = 2 * (1 / 4 : ℝ) ^ m * ((n : ℝ) / ((n : ℝ) + 1)) ^ m := by
              simp only [mul_inv_rev, mul_pow, div_eq_mul_inv]; ring
          _ ≤ 2 * (1 / 4 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
              (by positivity)
          _ = 2 * (1 / 4 : ℝ) ^ m := mul_one _
      have hsum_c : ∑ m ∈ range (Mk k + 1), 2 * (1 / 4 : ℝ) ^ m ≤ 4 := by
        have hg : ∑ m ∈ range (Mk k + 1), (1 / 4 : ℝ) ^ m ≤ (1 - 1 / 4)⁻¹ :=
          (Summable.sum_le_tsum _ (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))).trans_eq
            (tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
        rw [← mul_sum]; linarith
      have hl_sub : ∀ m, (negLap)^[m] ((f - f0 : Test n) : Euc n → ℂ) =
          (negLap)^[m] (f : Euc n → ℂ) - (negLap)^[m] (f0 : Euc n → ℂ) := fun m => by
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [Function.iterate_succ_apply']; change negLap ((negLap)^[m] _) = _; rw [ih]
          ext y; simp only [negLap, Pi.sub_apply,
            iteratedFDeriv_sub_apply
              ((iter_negLap_contDiff f.contDiff m).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              ((iter_negLap_contDiff f0.contDiff m).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            sub_apply, sum_sub_distrib]; ring
      have hlj_head : localJetSeminorm k (sk k) head ≤
          ∑ m ∈ range (Mk k + 1), (2 * (1 / 4 : ℝ) ^ m *
            localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
            |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
              ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) := by
        have hr_le : ∀ r ∈ range (sk k + 1),
            sSup ((fun x => ‖iteratedFDeriv ℝ r head x‖) '' (cubeK k : Set (Euc n))) ≤
            ∑ m ∈ range (Mk k + 1), (2 * (1 / 4 : ℝ) ^ m *
              sSup ((fun x => ‖iteratedFDeriv ℝ (r + 2 * m)
                ((f - f0 : Test n) : Euc n → ℂ) x‖) '' (cubeK k : Set (Euc n))) +
              |cInf (aSeq n f) m - cInf (aSeq n f0) m| * ((n : ℝ) ^ m *
                sSup ((fun x => ‖iteratedFDeriv ℝ (r + 2 * m)
                  (f0 : Euc n → ℂ) x‖) '' (cubeK k : Set (Euc n))))) := fun r _ => by
          refine csSup_le (hne.image _) fun _ ⟨x, hx, hxv⟩ => ?_
          rw [← hxv]
          have hhead_d : iteratedFDeriv ℝ r head x = ∑ m ∈ range (Mk k + 1),
              ((cInf (aSeq n f) m) • iteratedFDeriv ℝ r
                ((negLap)^[m] ((f - f0 : Test n) : Euc n → ℂ)) x +
              (cInf (aSeq n f) m - cInf (aSeq n f0) m) •
                iteratedFDeriv ℝ r ((negLap)^[m] (f0 : Euc n → ℂ)) x) := by
            have hterm_eq : ∀ m, (fun y => (cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y -
                (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) y) =
                fun y => (cInf (aSeq n f) m) • (negLap)^[m] ((f - f0 : Test n) : Euc n → ℂ) y +
                  (cInf (aSeq n f) m - cInf (aSeq n f0) m) • (negLap)^[m] (f0 : Euc n → ℂ) y :=
              fun m => by
                ext y; rw [hl_sub m]; simp only [Pi.sub_apply, Complex.real_smul]
                push_cast; ring
            have hsum_it : ∀ K, iteratedFDeriv ℝ r (fun y => ∑ m ∈ range K,
                ((cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y -
                  (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) y)) x =
                ∑ m ∈ range K, ((cInf (aSeq n f) m) • iteratedFDeriv ℝ r
                  ((negLap)^[m] ((f - f0 : Test n) : Euc n → ℂ)) x +
                (cInf (aSeq n f) m - cInf (aSeq n f0) m) •
                  iteratedFDeriv ℝ r ((negLap)^[m] (f0 : Euc n → ℂ)) x) := fun K => by
              induction K with
              | zero => simp [iteratedFDeriv_fun_zero]
              | succ K ih =>
                simp_rw [sum_range_succ]
                have hc1 : ContDiff ℝ ∞ (fun y => ∑ m ∈ range K,
                    ((cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y -
                      (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) y)) :=
                  ContDiff.sum fun m _ =>
                    (contDiff_const.mul (iter_negLap_contDiff f.contDiff m)).sub
                      (contDiff_const.mul (iter_negLap_contDiff f0.contDiff m))
                have hc2 : ContDiff ℝ ∞ (fun y =>
                    (cInf (aSeq n f) K : ℂ) * (negLap)^[K] (f : Euc n → ℂ) y -
                      (cInf (aSeq n f0) K : ℂ) * (negLap)^[K] (f0 : Euc n → ℂ) y) :=
                  (contDiff_const.mul (iter_negLap_contDiff f.contDiff K)).sub
                    (contDiff_const.mul (iter_negLap_contDiff f0.contDiff K))
                have had1 : iteratedFDeriv ℝ r
                    (fun y => (∑ m ∈ range K, ((cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y -
                        (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) y)) +
                      ((cInf (aSeq n f) K : ℂ) * (negLap)^[K] (f : Euc n → ℂ) y -
                        (cInf (aSeq n f0) K : ℂ) * (negLap)^[K] (f0 : Euc n → ℂ) y)) x =
                    iteratedFDeriv ℝ r (fun y => ∑ m ∈ range K, ((cInf (aSeq n f) m : ℂ) * (negLap)^[m] (f : Euc n → ℂ) y -
                      (cInf (aSeq n f0) m : ℂ) * (negLap)^[m] (f0 : Euc n → ℂ) y)) x +
                    iteratedFDeriv ℝ r (fun y => (cInf (aSeq n f) K : ℂ) * (negLap)^[K] (f : Euc n → ℂ) y -
                      (cInf (aSeq n f0) K : ℂ) * (negLap)^[K] (f0 : Euc n → ℂ) y) x :=
                  iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                    (hc2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                rw [had1, ih, hterm_eq K]
                have had2 := iteratedFDeriv_add_apply
                  (f := fun y => (cInf (aSeq n f) K) • (negLap)^[K] ((f - f0 : Test n) : Euc n → ℂ) y)
                  (g := fun y => (cInf (aSeq n f) K - cInf (aSeq n f0) K) • (negLap)^[K] (f0 : Euc n → ℂ) y)
                  (i := r) (x := x)
                  (((contDiff_const (c := cInf (aSeq n f) K)).smul (iter_negLap_contDiff (f - f0).contDiff K)).contDiffAt.of_le
                    (WithTop.coe_le_coe.mpr le_top))
                  (((contDiff_const (c := cInf (aSeq n f) K - cInf (aSeq n f0) K)).smul (iter_negLap_contDiff f0.contDiff K)).contDiffAt.of_le
                    (WithTop.coe_le_coe.mpr le_top))
                have hsmA := iteratedFDeriv_const_smul_apply (a := cInf (aSeq n f) K)
                  (f := (negLap)^[K] ((f - f0 : Test n) : Euc n → ℂ)) (i := r) (x := x)
                  ((iter_negLap_contDiff (f - f0).contDiff K).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                have hsmB := iteratedFDeriv_const_smul_apply (a := cInf (aSeq n f) K - cInf (aSeq n f0) K)
                  (f := (negLap)^[K] (f0 : Euc n → ℂ)) (i := r) (x := x)
                  ((iter_negLap_contDiff f0.contDiff K).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
                congr 1
                exact had2.trans (congrArg₂ (· + ·) hsmA hsmB)
            exact hsum_it (Mk k + 1)
          change ‖iteratedFDeriv ℝ r head x‖ ≤ _
          rw [hhead_d]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_add_le _ _).trans
            (add_le_add ?_ ?_))
          · rw [norm_smul, Real.norm_of_nonneg (cInf_nonneg (aSeq_veryGood n f).toGoodSeq m)]
            calc cInf (aSeq n f) m *
                  ‖iteratedFDeriv ℝ r ((negLap)^[m] ((f - f0 : Test n) : Euc n → ℂ)) x‖
                ≤ (cInf (aSeq n f) m * (n : ℝ) ^ m) *
                  ‖iteratedFDeriv ℝ (r + 2 * m) ((f - f0 : Test n) : Euc n → ℂ) x‖ := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (norm_iteratedFDeriv_iter_negLap_le (f - f0).contDiff m r x)
                    (cInf_nonneg (aSeq_veryGood n f).toGoodSeq m)
              _ ≤ 2 * (1 / 4 : ℝ) ^ m * sSup ((fun y => ‖iteratedFDeriv ℝ (r + 2 * m)
                    ((f - f0 : Test n) : Euc n → ℂ) y‖) '' (cubeK k : Set (Euc n))) :=
                  mul_le_mul (hc_bd m) (le_csSup ((cubeK k).isCompact.image
                    (((f - f0).contDiff.continuous_iteratedFDeriv
                      (WithTop.coe_le_coe.mpr le_top)).norm)).bddAbove ⟨x, hx, rfl⟩)
                    (norm_nonneg _) (by positivity)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              ((norm_iteratedFDeriv_iter_negLap_le f0.contDiff m r x).trans
                (mul_le_mul_of_nonneg_left (le_csSup ((cubeK k).isCompact.image
                  ((f0.contDiff.continuous_iteratedFDeriv
                    (WithTop.coe_le_coe.mpr le_top)).norm)).bddAbove ⟨x, hx, rfl⟩) (by positivity)))
              (abs_nonneg _)
        calc localJetSeminorm k (sk k) head
            ≤ ∑ r ∈ range (sk k + 1), ∑ m ∈ range (Mk k + 1), _ := sum_le_sum hr_le
          _ = ∑ m ∈ range (Mk k + 1), (2 * (1 / 4 : ℝ) ^ m *
                (∑ r ∈ range (sk k + 1), sSup ((fun x => ‖iteratedFDeriv ℝ (r + 2 * m)
                  ((f - f0 : Test n) : Euc n → ℂ) x‖) '' (cubeK k : Set (Euc n)))) +
              |cInf (aSeq n f) m - cInf (aSeq n f0) m| * ((n : ℝ) ^ m *
                (∑ r ∈ range (sk k + 1), sSup ((fun x => ‖iteratedFDeriv ℝ (r + 2 * m)
                  (f0 : Euc n → ℂ) x‖) '' (cubeK k : Set (Euc n)))))) := by
              rw [sum_comm]; refine sum_congr rfl fun m _ => by
                rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
          _ ≤ _ := sum_le_sum fun m hm => by
              have hshift : ∀ g : Euc n → ℂ,
                  ∑ r ∈ range (sk k + 1), sSup ((fun x =>
                    ‖iteratedFDeriv ℝ (r + 2 * m) g x‖) '' (cubeK k : Set (Euc n))) ≤
                  localJetSeminorm k (RV k) g := fun g => by
                have himg : ∑ r ∈ range (sk k + 1), sSup ((fun x =>
                      ‖iteratedFDeriv ℝ (r + 2 * m) g x‖) '' (cubeK k : Set (Euc n))) =
                    ∑ j ∈ (range (sk k + 1)).image (fun r => r + 2 * m),
                      sSup ((fun x => ‖iteratedFDeriv ℝ j g x‖) '' (cubeK k : Set (Euc n))) :=
                  (sum_image (f := fun j => sSup ((fun x => ‖iteratedFDeriv ℝ j g x‖) '' (cubeK k : Set (Euc n))))
                    (g := fun r => r + 2 * m) fun r1 _ r2 _ (h : r1 + 2 * m = r2 + 2 * m) => by omega).symm
                rw [himg]
                refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
                  (fun _ _ _ => Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
                rcases mem_image.mp hj with ⟨r, hr, rfl⟩
                exact Finset.mem_range.mpr (by dsimp only [RV]; have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hm; omega)
              exact add_le_add (mul_le_mul_of_nonneg_left (hshift _) (by positivity))
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hshift _) (by positivity)) (abs_nonneg _))
      have hBk0 : 0 ≤ Bk k := by linarith [hBk1 k]
      have hf0_zero : k ∉ F0 → localJetSeminorm k (RV k) (f0 : Euc n → ℂ) = 0 :=
        fun hk => localJet_eq_zero_of_disjoint (RV k) fun hne' => hk (hN0 k hne')
      calc Bk k * localJetSeminorm k (sk k) head
          ≤ Bk k * ((∑ m ∈ range (Mk k + 1), 2 * (1 / 4 : ℝ) ^ m) *
              localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ)) +
            Bk k * ∑ m ∈ range (Mk k + 1), |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
              ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ)) := by
            have hre : (Bk k * ∑ m ∈ range (Mk k + 1), 2 * (1 / 4 : ℝ) ^ m) *
                  localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
                Bk k * ∑ m ∈ range (Mk k + 1), |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
                  ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ)) =
                Bk k * ∑ m ∈ range (Mk k + 1),
                  (2 * (1 / 4 : ℝ) ^ m * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
                    |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
                      ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) := by
              rw [sum_add_distrib, ← sum_mul]; ring
            rw [← mul_assoc, hre]; exact mul_le_mul_of_nonneg_left hlj_head hBk0
        _ ≤ wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
            (if k ∈ F0 then Bk k * ∑ m ∈ range (Mk k + 1),
              |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
                ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ)) else 0) := by
            refine add_le_add ?_ ?_
            · dsimp [wV]; rw [show 4 * Bk k = Bk k * 4 from mul_comm _ _]
              have hlj0 : 0 ≤ localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) :=
                sum_nonneg fun j _ => Real.sSup_nonneg
                  (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg (iteratedFDeriv ℝ j ((f - f0 : Test n) : Euc n → ℂ) y))
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_c hBk0) hlj0
            · split_ifs with hk
              · exact le_rfl
              · simp [hf0_zero hk]
    linarith
  calc q (∑ k ∈ latticeBox n N, _)
      ≤ ∑ k ∈ latticeBox n N, q _ := by
        classical
        have hs : ∀ (T : Finset (Fin n → ℤ)) (g : (Fin n → ℤ) → Test n), q (∑ k ∈ T, g k) ≤ ∑ k ∈ T, q (g k) := fun T g => by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a T ha ih => rw [sum_insert ha, sum_insert ha]; exact (map_add_le_add q _ _).trans (add_le_add_right ih _)
        exact hs _ _
    _ ≤ (∑ k ∈ latticeBox n N, wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ)) +
        (∑ k ∈ latticeBox n N, if k ∈ F0 then Bk k * (∑ m ∈ range (Mk k + 1),
          |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
            ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) else 0) +
        2 * ∑ k ∈ latticeBox n N, δ k := by
        have hre2 : (∑ k ∈ latticeBox n N, wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ)) +
            (∑ k ∈ latticeBox n N, if k ∈ F0 then Bk k * (∑ m ∈ range (Mk k + 1),
              |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
                ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) else 0) +
            2 * ∑ k ∈ latticeBox n N, δ k =
            ∑ k ∈ latticeBox n N, ((wV k * localJetSeminorm k (RV k) ((f - f0 : Test n) : Euc n → ℂ) +
              (if k ∈ F0 then Bk k * (∑ m ∈ range (Mk k + 1),
                |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
                  ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ))) else 0)) + 2 * δ k) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        rw [hre2]; exact sum_le_sum hper_k
    _ ≤ pV (f - f0) + (∑ k ∈ F0, Bk k * (∑ m ∈ range (Mk k + 1),
          |cInf (aSeq n f) m - cInf (aSeq n f0) m| *
            ((n : ℝ) ^ m * localJetSeminorm k (RV k) (f0 : Euc n → ℂ)))) +
        2 * (ε / 8) := by
        refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
          ((Summable.sum_le_tsum _ (fun k _ => (hδ_pos k).le) hδ_sum.1).trans hδ_sum.2)
          zero_le_two)
        · rw [← hpV_eq (f - f0)]
          refine Summable.sum_le_tsum _ (fun k _ => mul_nonneg (by dsimp [wV]; linarith [hBk1 k])
            (sum_nonneg fun _ _ => Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))) ?_
          obtain ⟨Nd, hNd⟩ := compact_inter_cubeK_subset (f - f0).hasCompactSupport
          exact summable_of_ne_finset_zero (s := latticeBox n Nd) fun k hk => by
            rw [localJet_eq_zero_of_disjoint (RV k) fun h => hk (hNd k h), mul_zero]
        · rw [sum_ite_mem, Finset.inter_eq_right.mpr hF0_sub]
    _ < ε / 4 + ε / 4 + 2 * (ε / 8) := by linarith
    _ < ε := by linarith

/-! ### Main theorem (all `n : ℕ`) -/

theorem main_thm : ∀ n : ℕ, ∃ u v : Fin 2 → Test n → Test n,
    (∀ i, Continuous (u i) ∧ Continuous (v i)) ∧
    (∀ (f : Test n) (x : Euc n), f x = ∑ i : Fin 2, OMA.S_mo_124005.convolve (u i f) (v i f) x) := by
  intro n
  cases n with
  | zero =>
    let one0 : Test 0 :=
      { toFun := fun _ => 1
        contDiff' := contDiff_const
        hasCompactSupport' := HasCompactSupport.of_compactSpace _
        tsupport_subset' := Set.subset_univ _ }
    refine ⟨![id, fun _ => 0], ![fun _ => one0, fun _ => 0], ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨continuous_id, continuous_const⟩
      · exact ⟨continuous_const, continuous_const⟩
    · intro f x
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, OMA.S_mo_124005.convolve]
      have huniq : ∀ y : Euc 0, y = x := fun y => Subsingleton.elim y x
      have hvol : (volume (Set.univ : Set (Euc 0))).toReal = 1 := by
        have hv := (PiLp.volume_preserving_toLp (Fin 0)).map_eq
        rw [← hv, Measure.map_apply (PiLp.volume_preserving_toLp (Fin 0)).measurable
          MeasurableSet.univ, Set.preimage_univ]
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
        simp
      have h1 : ∫ y : Euc 0, f y * one0 (x - y) = f x := by
        have : (fun y : Euc 0 => f y * one0 (x - y)) = fun _ => f x := by
          ext y; change f y * 1 = f x; rw [mul_one, huniq y]
        rw [this, integral_const, Measure.real_def, hvol, one_smul]
      have h2 : ∫ y : Euc 0, (0 : Test 0) y * (0 : Test 0) (x - y) = 0 := by
        change ∫ _ : Euc 0, (0 : ℂ) * 0 = 0; simp
      rw [h1, h2, add_zero]
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    refine ⟨![u0Map hn, u1Map hn], ![v0Map (m + 1), id], ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨continuous_u0Map hn, continuous_v0Map (m + 1)⟩
      · exact ⟨continuous_u1Map hn, continuous_id⟩
    · intro f x
      rw [Fin.sum_univ_two]
      exact factorization_pos hn f x

end MO124005

end

theorem OMA.solution : type_of% @OMA.S_mo_124005.main :=
  MO124005.main_thm
