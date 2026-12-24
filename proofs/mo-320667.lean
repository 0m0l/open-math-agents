import OMAStatements.S_mo_320667

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OMA.P_mo_320667

open OMA.S_mo_320667

/-! ### Section 1: Basic measure and $L^2(0, 1)$ utilities -/

private lemma isFiniteMeasure_μ01 : IsFiniteMeasure μ01 :=
  ⟨by simp [μ01, Real.volume_Ioo]⟩

private lemma l2_inner_eq (u v : L2_01) :
    @inner ℝ L2_01 _ u v = ∫ x in Set.Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [L2.inner_def]
  congr 1; ext x
  simp [RCLike.inner_apply, mul_comm]

private lemma l2_norm_sq_eq (u : L2_01) :
    ‖u‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, ((u : ℝ → ℝ) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq]
  congr 1; ext x; ring

private lemma l2_integrableOn (u : L2_01) :
    IntegrableOn (u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  exact (Lp.memLp u).integrable one_le_two

private lemma l2_mul_integrableOn (u v : L2_01) :
    IntegrableOn (fun x => (u : ℝ → ℝ) x * (v : ℝ → ℝ) x) (Set.Ioo (0 : ℝ) 1) volume :=
  (Lp.memLp u).integrable_mul (Lp.memLp v)

private lemma l2_integral_abs_le_norm (u : L2_01) :
    ∫ x in Set.Ioo (0 : ℝ) 1, |(u : ℝ → ℝ) x| ≤ ‖u‖ := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  let c : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, |(u : ℝ → ℝ) x|
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  have hu2 : Integrable (fun x => ((u : ℝ → ℝ) x) ^ 2) μ01 := by
    have h : Integrable (fun x => (u : ℝ → ℝ) x * (u : ℝ → ℝ) x) μ01 := l2_mul_integrableOn u u
    simpa [sq] using h
  have hu1 : Integrable (fun x => |(u : ℝ → ℝ) x|) μ01 := (l2_integrableOn u).norm
  have hsub_int : Integrable (fun x => ((u : ℝ → ℝ) x) ^ 2 - (2 * c) * |(u : ℝ → ℝ) x|) μ01 :=
    hu2.sub (hu1.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (|(u : ℝ → ℝ) x| - c) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hexpand :
      (∫ x in Set.Ioo (0 : ℝ) 1, (|(u : ℝ → ℝ) x| - c) ^ 2) = ‖u‖ ^ 2 - c ^ 2 := by
    have heq : (fun x => (|(u : ℝ → ℝ) x| - c) ^ 2) =
        fun x => ((u : ℝ → ℝ) x) ^ 2 - (2 * c) * |(u : ℝ → ℝ) x| + c ^ 2 := by
      ext x; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hu2 (hu1.const_mul (2 * c)), integral_const_mul, integral_const,
      ← l2_norm_sq_eq]
    have hvol : μ01.real Set.univ = 1 := by
      simp [μ01, Measure.real, Real.volume_Ioo]
    rw [hvol, smul_eq_mul, one_mul]
    dsimp [c]
    ring
  have hsq : c ^ 2 ≤ ‖u‖ ^ 2 := by linarith
  nlinarith [norm_nonneg u]

/-- Continuous functions on `ℝ` lie in $L^2(0, 1)$. -/
private lemma ofContinuous_memLp (f : ℝ → ℝ) (hf : Continuous f) : MemLp f 2 μ01 := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx =>
      hC x ⟨hx.1.le, hx.2.le⟩))

/-- Embed a globally continuous function into $L^2(0, 1)$. -/
private noncomputable def ofContinuous (f : ℝ → ℝ) (hf : Continuous f) : L2_01 :=
  (ofContinuous_memLp f hf).toLp f

private lemma ofContinuous_coeFn (f : ℝ → ℝ) (hf : Continuous f) :
    (ofContinuous f hf : ℝ → ℝ) =ᵐ[μ01] f :=
  (ofContinuous_memLp f hf).coeFn_toLp

private lemma ofContinuous_norm_le (f : ℝ → ℝ) (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) : ‖ofContinuous f hf‖ ≤ C := by
  have hsq : ‖ofContinuous f hf‖ ^ 2 ≤ C ^ 2 := by
    rw [l2_norm_sq_eq]
    have hae : (fun x => ((ofContinuous f hf : ℝ → ℝ) x) ^ 2) =ᵐ[μ01] (fun x => (f x) ^ 2) :=
      (ofContinuous_coeFn f hf).mono fun x hx => by simp [hx]
    rw [integral_congr_ae hae]
    have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
    have hle : ∀ᵐ x ∂μ01, (f x) ^ 2 ≤ C ^ 2 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (f x)]) (hb x ⟨hx.1.le, hx.2.le⟩))
    have hf2 : Integrable (fun x => (f x) ^ 2) μ01 := by
      have h := l2_mul_integrableOn (ofContinuous f hf) (ofContinuous f hf)
      refine h.congr ((ofContinuous_coeFn f hf).mono fun x hx => by simp [hx, sq])
    calc ∫ x in Set.Ioo (0 : ℝ) 1, (f x) ^ 2
      ≤ ∫ _x in Set.Ioo (0 : ℝ) 1, C ^ 2 := integral_mono_ae hf2 (integrable_const _) hle
      _ = C ^ 2 := by
        rw [integral_const, show μ01.real Set.univ = 1 by simp [μ01, Measure.real, Real.volume_Ioo],
          smul_eq_mul, one_mul]
  nlinarith [norm_nonneg (ofContinuous f hf)]

private lemma integral_Ioo_eq_intervalIntegral {f : ℝ → ℝ} :
    (∫ x in Set.Ioo (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-! ### Section 2: Test function calculus and integration by parts -/

private lemma isTestFun_zero_outside {φ : ℝ → ℝ} (hφ : IsTestFun φ) {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) 1) : φ x = 0 := by
  by_contra hne
  exact hx (hφ.2.2 (subset_tsupport φ hne))

private lemma isTestFun_zero_at_zero {φ : ℝ → ℝ} (hφ : IsTestFun φ) : φ 0 = 0 :=
  isTestFun_zero_outside hφ (by simp)

private lemma isTestFun_zero_at_one {φ : ℝ → ℝ} (hφ : IsTestFun φ) : φ 1 = 0 :=
  isTestFun_zero_outside hφ (by simp)

private lemma contDiff_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  rw [contDiff_infty] at hf ⊢
  intro n
  exact (contDiff_succ_iff_deriv.mp (hf (n + 1))).2.2

private lemma contDiff_top_of_deriv {f : ℝ → ℝ} (hdiff : Differentiable ℝ f)
    (hderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv f)) : ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty] at hderiv ⊢
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m => exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hderiv m⟩

private lemma isTestFun_deriv {φ : ℝ → ℝ} (hφ : IsTestFun φ) : IsTestFun (deriv φ) := by
  have hsub : tsupport (deriv φ) ⊆ tsupport φ := tsupport_deriv_subset
  refine ⟨contDiff_top_deriv hφ.1, ?_, hsub.trans hφ.2.2⟩
  exact hφ.2.1.of_isClosed_subset (isClosed_tsupport (deriv φ)) hsub

private lemma isTestFun_iteratedDeriv {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    ∀ m : ℕ, IsTestFun (iteratedDeriv m φ)
  | 0 => by simpa [iteratedDeriv_zero] using hφ
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact isTestFun_deriv (isTestFun_iteratedDeriv hφ m)

private lemma iteratedDeriv_iteratedDeriv_eq (m k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma isTestFun_zero : IsTestFun (0 : ℝ → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by rw [tsupport_zero]; exact Set.empty_subset _⟩

private lemma isTestFun_add {φ ψ : ℝ → ℝ} (hφ : IsTestFun φ) (hψ : IsTestFun ψ) :
    IsTestFun (fun x => φ x + ψ x) := by
  refine ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, ?_⟩
  exact (tsupport_add (f := φ) (g := ψ)).trans (Set.union_subset hφ.2.2 hψ.2.2)

private lemma isTestFun_const_mul (c : ℝ) {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    IsTestFun (fun x => c * φ x) := by
  refine ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left, ?_⟩
  exact (tsupport_mul_subset_right (f := fun _ => c) (g := φ)).trans hφ.2.2

private lemma isTestFun_sub {φ ψ : ℝ → ℝ} (hφ : IsTestFun φ) (hψ : IsTestFun ψ) :
    IsTestFun (fun x => φ x - ψ x) := by
  have h : (fun x => φ x - ψ x) = fun x => φ x + (-1) * ψ x := by ext x; ring
  rw [h]
  exact isTestFun_add hφ (isTestFun_const_mul (-1) hψ)

private lemma ofTestFun_coeFn (φ : ℝ → ℝ) (hφ : IsTestFun φ) :
    (ofTestFun φ hφ : ℝ → ℝ) =ᵐ[μ01] φ :=
  MemLp.coeFn_toLp _

private lemma ofTestFun_zero : ofTestFun (0 : ℝ → ℝ) isTestFun_zero = 0 := by
  apply Lp.ext
  exact (ofTestFun_coeFn _ _).trans (Lp.coeFn_zero ℝ 2 μ01).symm

private lemma ofTestFun_add {φ ψ : ℝ → ℝ} (hφ : IsTestFun φ) (hψ : IsTestFun ψ) :
    ofTestFun (fun x => φ x + ψ x) (isTestFun_add hφ hψ) = ofTestFun φ hφ + ofTestFun ψ hψ := by
  apply Lp.ext
  filter_upwards [ofTestFun_coeFn _ (isTestFun_add hφ hψ),
    Lp.coeFn_add (ofTestFun φ hφ) (ofTestFun ψ hψ),
    ofTestFun_coeFn φ hφ, ofTestFun_coeFn ψ hψ] with x h1 h2 h3 h4
  simp only [h1, h2, Pi.add_apply, h3, h4]

private lemma ofTestFun_smul (c : ℝ) {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    ofTestFun (fun x => c * φ x) (isTestFun_const_mul c hφ) = c • ofTestFun φ hφ := by
  apply Lp.ext
  filter_upwards [ofTestFun_coeFn _ (isTestFun_const_mul c hφ),
    Lp.coeFn_smul c (ofTestFun φ hφ), ofTestFun_coeFn φ hφ] with x h1 h2 h3
  simp only [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma inner_ofTestFun (u : L2_01) (φ : ℝ → ℝ) (hφ : IsTestFun φ) :
    @inner ℝ L2_01 _ u (ofTestFun φ hφ) = ∫ x in Set.Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * φ x := by
  rw [l2_inner_eq]
  exact integral_congr_ae ((ofTestFun_coeFn φ hφ).mono fun x hx => by simp [hx])

private lemma ofTestFun_hasWeakDeriv {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    ∀ m : ℕ, HasWeakDeriv m (ofTestFun φ hφ)
      (ofTestFun (iteratedDeriv m φ) (isTestFun_iteratedDeriv hφ m))
  | 0 => by
    intro ψ _
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | m + 1 => by
    intro ψ hψ
    have hψm : IsTestFun (iteratedDeriv m ψ) := isTestFun_iteratedDeriv hψ m
    have hφ' : IsTestFun (deriv φ) := isTestFun_deriv hφ
    have hstep1 :
        (∫ x in Set.Ioo (0 : ℝ) 1, (ofTestFun φ hφ : ℝ → ℝ) x * iteratedDeriv (m + 1) ψ x) =
        ∫ x in (0 : ℝ)..1, φ x * deriv (iteratedDeriv m ψ) x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      refine integral_congr_ae ((ofTestFun_coeFn φ hφ).mono fun x hx => ?_)
      simp [hx, iteratedDeriv_succ]
    have hibp :
        (∫ x in (0 : ℝ)..1, φ x * deriv (iteratedDeriv m ψ) x) =
        -(∫ x in (0 : ℝ)..1, deriv φ x * iteratedDeriv m ψ x) := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := φ) (v := iteratedDeriv m ψ) (u' := deriv φ) (v' := deriv (iteratedDeriv m ψ))
        (a := (0 : ℝ)) (b := 1)
        (fun x _ => (hφ.1.differentiable (by simp) x).hasDerivAt)
        (fun x _ => (hψm.1.differentiable (by simp) x).hasDerivAt)
        (hφ'.1.continuous.intervalIntegrable _ _)
        ((isTestFun_deriv hψm).1.continuous.intervalIntegrable _ _)
      rw [isTestFun_zero_at_one hφ, isTestFun_zero_at_zero hφ] at h1
      linarith
    have hih := ofTestFun_hasWeakDeriv hφ' m ψ hψ
    have hstep2 :
        (∫ x in (0 : ℝ)..1, deriv φ x * iteratedDeriv m ψ x) =
        (-1 : ℝ) ^ m * ∫ x in Set.Ioo (0 : ℝ) 1,
          (ofTestFun (iteratedDeriv (m + 1) φ) (isTestFun_iteratedDeriv hφ (m + 1)) : ℝ → ℝ) x * ψ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      have hleft :
          (∫ x in Set.Ioo (0 : ℝ) 1, deriv φ x * iteratedDeriv m ψ x) =
          ∫ x in Set.Ioo (0 : ℝ) 1, (ofTestFun (deriv φ) hφ' : ℝ → ℝ) x * iteratedDeriv m ψ x :=
        integral_congr_ae ((ofTestFun_coeFn (deriv φ) hφ').mono fun x hx => by simp [hx])
      rw [hleft, hih]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ofTestFun_coeFn (iteratedDeriv m (deriv φ)) (isTestFun_iteratedDeriv hφ' m),
        ofTestFun_coeFn (iteratedDeriv (m + 1) φ) (isTestFun_iteratedDeriv hφ (m + 1))] with x h1 h2
      rw [h1, h2, ← iteratedDeriv_succ']
    rw [hstep1, hibp, hstep2, pow_succ]
    ring

/-! ### Section 3: Du Bois-Reymond lemmas (0th and 2nd order) -/

/-- 0th-order du Bois-Reymond lemma on `(0, 1)`. -/
private lemma ae_eq_zero_of_forall_testFun {f : L2_01}
    (hf : ∀ φ : ℝ → ℝ, IsTestFun φ → ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * φ x = 0) :
    f = 0 := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := l2_integrableOn f
  -- Step 1: ∫_{Ioo a b} f = 0 for all 0 < a < b < 1 using ContDiffBump approximation + DCT
  have hIoo_sub : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∫ x in Set.Ioo a b, (f : ℝ → ℝ) x = 0 := by
    intro a b ha hab hb
    let c : ℝ := (a + b) / 2
    let r : ℝ := (b - a) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let ψ : ℕ → ContDiffBump c := fun n =>
      ⟨r * (1 - 1 / ((n : ℝ) + 2)), r,
        mul_pos hr (by
          have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          linarith),
        by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith⟩
    have hψ_test : ∀ n : ℕ, IsTestFun (ψ n) := by
      intro n
      have hsub : tsupport (ψ n) ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        have hmem : x ∈ Metric.closedBall c r := (ψ n).tsupport_eq ▸ hx
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
        dsimp [c, r] at hmem
        exact ⟨by linarith, by linarith⟩
      exact ⟨(ψ n).contDiff, (ψ n).hasCompactSupport, hsub⟩
    have hlim : Tendsto (fun n : ℕ => ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * ψ n x)
        atTop (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (f : ℝ → ℝ) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖(f : ℝ → ℝ) x‖) ?_ hf_int.norm ?_ ?_
      · intro n
        exact ((Lp.memLp f).aestronglyMeasurable.mul (ψ n).continuous.aestronglyMeasurable)
      · intro n
        exact ae_of_all _ fun x => by
          rw [norm_mul, Real.norm_of_nonneg (ψ n).nonneg]
          exact mul_le_of_le_one_right (norm_nonneg _) (ψ n).le_one
      · refine ae_of_all _ fun x => ?_
        by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx]
          have hdist : |x - c| < r := by
            rw [abs_lt]; dsimp [c, r]; constructor <;> linarith [hx.1, hx.2]
          have hgap : 0 < r - |x - c| := sub_pos.mpr hdist
          obtain ⟨N, hN⟩ := exists_nat_gt (r / (r - |x - c|))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hle : |x - c| ≤ r * (1 - 1 / ((n : ℝ) + 2)) := by
            have hn2 : r / (r - |x - c|) < (n : ℝ) + 2 := by
              have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have h1 : r / ((n : ℝ) + 2) < r - |x - c| := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
              have h2 := (div_lt_iff₀ hgap).mp hn2
              linarith
            have h3 : r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) := by ring
            linarith
          have h1 : ψ n x = 1 := (ψ n).one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq]; exact hle)
          rw [h1, mul_one]
        · rw [Set.indicator_of_notMem hx]
          have hdist : r ≤ dist x c := by
            rw [Real.dist_eq]
            by_contra hlt
            push Not at hlt
            have habs := abs_lt.mp hlt
            dsimp [c, r] at habs
            exact hx ⟨by linarith, by linarith⟩
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          rw [(ψ n).zero_of_le_dist hdist, mul_zero]
    have hzero : (fun n : ℕ => ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * ψ n x) = fun _ => 0 := by
      ext n; exact hf (ψ n) (hψ_test n)
    rw [hzero] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    have hind : (∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (f : ℝ → ℝ) x) =
        ∫ x in Set.Ioo a b, (f : ℝ → ℝ) x := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo a b = Set.Ioo a b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
      rw [hset]
    rw [← hind]
    exact heq
  -- Step 2: Extend to all Ioc a b for the zero-extended function f0 = indicator (Ioo 0 1) f
  let f0 : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (f : ℝ → ℝ)
  have hf0_int : Integrable f0 volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf_int
  have hIoc_zero : ∀ a b : ℝ, ∫ x in Set.Ioc a b, f0 x = 0 := by
    intro a b
    rw [integral_Ioc_eq_integral_Ioo]
    by_cases hlt : max a 0 < min b 1
    · let a' := max a 0
      let b' := min b 1
      have ha'0 : 0 ≤ a' := le_max_right _ _
      have hb'1 : b' ≤ 1 := min_le_right _ _
      have hab' : a' < b' := hlt
      have heq_set : (∫ x in Set.Ioo a b, f0 x) = ∫ x in Set.Ioo a' b', (f : ℝ → ℝ) x := by
        dsimp [f0]
        rw [setIntegral_indicator measurableSet_Ioo]
        have hset : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo a' b' := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, a', b', max_lt_iff, lt_min_iff]
          tauto
        rw [hset]
      rw [heq_set]
      let δ : ℕ → ℝ := fun n => (b' - a') / ((n : ℝ) + 3)
      have hlim : Tendsto (fun n : ℕ => ∫ x in Set.Ioo (a' + δ n) (b' - δ n), (f : ℝ → ℝ) x)
          atTop (𝓝 (∫ x in Set.Ioo a' b', (f : ℝ → ℝ) x)) := by
        have hrew : ∀ n : ℕ, (∫ x in Set.Ioo (a' + δ n) (b' - δ n), (f : ℝ → ℝ) x) =
            ∫ x in Set.Ioo a' b', (Set.Ioo (a' + δ n) (b' - δ n)).indicator (f : ℝ → ℝ) x := by
          intro n
          rw [setIntegral_indicator measurableSet_Ioo]
          have hδpos : 0 < δ n := div_pos (by linarith) (by positivity)
          have hset : Set.Ioo a' b' ∩ Set.Ioo (a' + δ n) (b' - δ n) = Set.Ioo (a' + δ n) (b' - δ n) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
            exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
          rw [hset]
        simp_rw [hrew]
        have hf_ab : IntegrableOn (f : ℝ → ℝ) (Set.Ioo a' b') volume :=
          hf_int.mono_set fun x hx => ⟨lt_of_le_of_lt ha'0 hx.1, lt_of_lt_of_le hx.2 hb'1⟩
        refine tendsto_integral_of_dominated_convergence (fun x => ‖(f : ℝ → ℝ) x‖) ?_ hf_ab.norm ?_ ?_
        · intro n
          exact hf_ab.aestronglyMeasurable.indicator measurableSet_Ioo
        · intro n
          exact ae_of_all _ fun x => by
            by_cases hx : x ∈ Set.Ioo (a' + δ n) (b' - δ n)
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx]
        · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_)
          have hgap : 0 < min (x - a') (b' - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
          obtain ⟨N, hN⟩ := exists_nat_gt ((b' - a') / min (x - a') (b' - x))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hδ_lt : δ n < min (x - a') (b' - x) := by
            dsimp [δ]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have h1 := (div_lt_iff₀ hgap).mp hN
            have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          have hx' : x ∈ Set.Ioo (a' + δ n) (b' - δ n) :=
            ⟨by linarith [lt_min_iff.mp hδ_lt], by linarith [lt_min_iff.mp hδ_lt]⟩
          rw [Set.indicator_of_mem hx']
      have hzero : (fun n : ℕ => ∫ x in Set.Ioo (a' + δ n) (b' - δ n), (f : ℝ → ℝ) x) = fun _ => 0 := by
        ext n
        have hδpos : 0 < δ n := div_pos (by linarith) (by positivity)
        have h2δ : 2 * δ n < b' - a' := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          nlinarith
        exact hIoo_sub (a' + δ n) (b' - δ n) (by linarith) (by linarith) (by linarith)
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · have hemp : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have hmax : max a 0 < x := max_lt h1 h3
        have hmin : x < min b 1 := lt_min h2 h4
        exact hlt (lt_trans hmax hmin)
      dsimp [f0]
      rw [setIntegral_indicator measurableSet_Ioo, hemp, setIntegral_empty]
  -- Step 3: Replace f0 with a measurable representative g and compare positive/negative measures
  let g : ℝ → ℝ := hf0_int.aestronglyMeasurable.mk f0
  have hg_meas : Measurable g := hf0_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : f0 =ᵐ[volume] g := hf0_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g volume := hf0_int.congr hg_ae
  let gp : ℝ → ℝ := fun x => max (g x) 0
  let gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgp_meas : Measurable gp := hg_meas.max measurable_const
  have hgm_meas : Measurable gm := hg_meas.neg.max measurable_const
  have hgp_int : Integrable gp volume := hg_int.pos_part
  have hgm_int : Integrable gm volume := hg_int.neg.pos_part
  let ν₁ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gp x))
  let ν₂ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gm x))
  have : IsFiniteMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgp_int.lintegral_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgm_int.lintegral_lt_top⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_Ioc ν₁ ν₂ fun a b _ => ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgm_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
    congr 1
    have hsub : ∀ x : ℝ, gp x - gm x = g x := fun x => by
      dsimp [gp, gm]
      rcases le_total (g x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have h0 : ∫ x in Set.Ioc a b, g x = 0 := by
      rw [← setIntegral_congr_ae measurableSet_Ioc (hg_ae.mono fun x hx _ => hx)]
      exact hIoc_zero a b
    have hdiff : (∫ x in Set.Ioc a b, gp x) - (∫ x in Set.Ioc a b, gm x) = 0 := by
      rw [← integral_sub hgp_int.integrableOn hgm_int.integrableOn]
      simpa [hsub] using h0
    linarith
  have hg_nonpos : ∀ᵐ x ∂volume, g x ≤ 0 := by
    let S : Set ℝ := {x : ℝ | 0 < g x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg_meas
    have hν2_zero : ν₂ S = 0 := by
      rw [withDensity_apply _ hS]
      have h0 : ∀ x ∈ S, ENNReal.ofReal (gm x) = 0 := fun x hx => by
        dsimp [S, gm] at hx ⊢
        rw [max_eq_right (by linarith : -g x ≤ 0), ENNReal.ofReal_zero]
      exact (setLIntegral_eq_zero hS h0)
    have hν1_zero : ∫⁻ x in S, ENNReal.ofReal (gp x) = 0 := by
      rw [← withDensity_apply _ hS]
      change ν₁ S = 0
      rw [hν_eq, hν2_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgp_meas)).mp hν1_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hgt
    push Not at hgt
    have h1 := hx hgt
    dsimp [gp] at h1
    rw [max_eq_left hgt.le, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x := by
    let S : Set ℝ := {x : ℝ | g x < 0}
    have hS : MeasurableSet S := measurableSet_lt hg_meas measurable_const
    have hν1_zero : ν₁ S = 0 := by
      rw [withDensity_apply _ hS]
      have h0 : ∀ x ∈ S, ENNReal.ofReal (gp x) = 0 := fun x hx => by
        dsimp [S, gp] at hx ⊢
        rw [max_eq_right (by linarith : g x ≤ 0), ENNReal.ofReal_zero]
      exact (setLIntegral_eq_zero hS h0)
    have hν2_zero : ∫⁻ x in S, ENNReal.ofReal (gm x) = 0 := by
      rw [← withDensity_apply _ hS]
      change ν₂ S = 0
      rw [← hν_eq, hν1_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgm_meas)).mp hν2_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hlt
    push Not at hlt
    have h1 := hx hlt
    dsimp [gm] at h1
    rw [max_eq_left (by linarith : 0 ≤ -g x), ENNReal.ofReal_eq_zero] at h1
    linarith
  have hg_zero : g =ᵐ[volume] 0 := by
    filter_upwards [hg_nonpos, hg_nonneg] with x h1 h2
    exact le_antisymm h1 h2
  have hf0_zero : f0 =ᵐ[volume] 0 := hg_ae.trans hg_zero
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ01).symm
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf0_zero] with x hx hmem
  simpa [f0, Set.indicator_of_mem hmem, Pi.zero_apply] using hx

/-- Compactly supported test functions on `(0, 1)` have `tsupport ⊆ Icc a b` for some `0 < a, b < 1`. -/
private lemma isTestFun_exists_Icc {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ tsupport φ ⊆ Set.Icc a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨a, haK, hamin⟩ := hφ.2.1.exists_isMinOn hne continuousOn_id
    obtain ⟨b, hbK, hbmax⟩ := hφ.2.1.exists_isMaxOn hne continuousOn_id
    exact ⟨a, b, (hφ.2.2 haK).1, (hφ.2.2 hbK).2, fun x hx => ⟨hamin hx, hbmax hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by simp [hne]⟩

/-- 2nd-order du Bois-Reymond lemma on `(0, 1)`:
if `∫_0^1 f φ'' = 0` for all `φ ∈ C_c^∞(0, 1)`, then `f(x) = a + b x` a.e. on `(0, 1)`. -/
private lemma duBoisReymond2 {f : L2_01}
    (hf : ∀ φ : ℝ → ℝ, IsTestFun φ →
      ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * iteratedDeriv 2 φ x = 0) :
    ∃ a b : ℝ, f = ofContinuous (fun x => a + b * x) (by fun_prop) := by
  -- Construct two normalized disjoint bumps ρ₁ on [1/8, 3/8] and ρ₂ on [5/8, 7/8]
  let b₁ : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hb₁_test : IsTestFun b₁ := by
    refine ⟨b₁.contDiff, b₁.hasCompactSupport, fun x hx => ?_⟩
    have hmem : x ∈ Metric.closedBall (1 / 4 : ℝ) (1 / 8) := b₁.tsupport_eq ▸ hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    exact ⟨by linarith, by linarith⟩
  have hb₂_test : IsTestFun b₂ := by
    refine ⟨b₂.contDiff, b₂.hasCompactSupport, fun x hx => ?_⟩
    have hmem : x ∈ Metric.closedBall (3 / 4 : ℝ) (1 / 8) := b₂.tsupport_eq ▸ hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    exact ⟨by linarith, by linarith⟩
  have hb₁_int_pos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, b₁ x := by
    have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
    have hle : (1 / 8 : ℝ) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, b₁ x := by
      have h1 : (1 / 8 : ℝ) = ∫ _x in Set.Icc (3 / 16 : ℝ) (5 / 16), (1 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
      rw [h1]
      have h2 : ∫ x in Set.Icc (3 / 16 : ℝ) (5 / 16), (1 : ℝ) ≤ ∫ x in Set.Icc (3 / 16 : ℝ) (5 / 16), b₁ x := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          b₁.continuous.integrableOn_Icc measurableSet_Icc fun x hx => ?_
        have hval : b₁ x = 1 := b₁.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        linarith
      refine h2.trans (setIntegral_mono_set (b₁.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ => b₁.nonneg)
        (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    linarith
  have hb₂_int_pos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, b₂ x := by
    have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
    have hle : (1 / 8 : ℝ) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, b₂ x := by
      have h1 : (1 / 8 : ℝ) = ∫ _x in Set.Icc (11 / 16 : ℝ) (13 / 16), (1 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
      rw [h1]
      have h2 : ∫ x in Set.Icc (11 / 16 : ℝ) (13 / 16), (1 : ℝ) ≤ ∫ x in Set.Icc (11 / 16 : ℝ) (13 / 16), b₂ x := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          b₂.continuous.integrableOn_Icc measurableSet_Icc fun x hx => ?_
        have hval : b₂ x = 1 := b₂.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        linarith
      refine h2.trans (setIntegral_mono_set (b₂.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ => b₂.nonneg)
        (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    linarith
  let c₁ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, b₁ x
  let c₂ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, b₂ x
  let ρ₁ : ℝ → ℝ := fun x => c₁⁻¹ * b₁ x
  let ρ₂ : ℝ → ℝ := fun x => c₂⁻¹ * b₂ x
  have hρ₁_test : IsTestFun ρ₁ := isTestFun_const_mul c₁⁻¹ hb₁_test
  have hρ₂_test : IsTestFun ρ₂ := isTestFun_const_mul c₂⁻¹ hb₂_test
  have hρ₁_int : ∫ x in Set.Ioo (0 : ℝ) 1, ρ₁ x = 1 := by
    dsimp [ρ₁]; rw [integral_const_mul]; exact inv_mul_cancel₀ hb₁_int_pos.ne'
  have hρ₂_int : ∫ x in Set.Ioo (0 : ℝ) 1, ρ₂ x = 1 := by
    dsimp [ρ₂]; rw [integral_const_mul]; exact inv_mul_cancel₀ hb₂_int_pos.ne'
  let m₁ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, x * ρ₁ x
  let m₂ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, x * ρ₂ x
  have hm₁_le : m₁ ≤ 3 / 8 := by
    have h1 : m₁ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (3 / 8 : ℝ) * ρ₁ x := by
      refine setIntegral_mono_on
        ((continuous_id.mul hρ₁_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((continuous_const.mul hρ₁_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun x _ => ?_
      by_cases hx : x ≤ 3 / 8
      · exact mul_le_mul_of_nonneg_right hx (mul_nonneg (inv_nonneg.mpr hb₁_int_pos.le) b₁.nonneg)
      · push Not at hx
        have hzero : b₁ x = 0 := b₁.zero_of_le_dist (by
          rw [Real.dist_eq]; linarith [le_abs_self (x - 1 / 4)])
        simp [ρ₁, hzero]
    rw [integral_const_mul, hρ₁_int, mul_one] at h1
    exact h1
  have hm₂_ge : 5 / 8 ≤ m₂ := by
    have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, (5 / 8 : ℝ) * ρ₂ x ≤ m₂ := by
      refine setIntegral_mono_on
        ((continuous_const.mul hρ₂_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((continuous_id.mul hρ₂_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo fun x _ => ?_
      by_cases hx : 5 / 8 ≤ x
      · exact mul_le_mul_of_nonneg_right hx (mul_nonneg (inv_nonneg.mpr hb₂_int_pos.le) b₂.nonneg)
      · push Not at hx
        have hzero : b₂ x = 0 := b₂.zero_of_le_dist (by
          rw [Real.dist_eq]; linarith [neg_le_abs (x - 3 / 4)])
        simp [ρ₂, hzero]
    rw [integral_const_mul, hρ₂_int, mul_one] at h1
    exact h1
  have hm_ne : m₂ - m₁ ≠ 0 := by linarith
  let F₁ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * ρ₁ x
  let F₂ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x * ρ₂ x
  let a : ℝ := (m₂ * F₁ - m₁ * F₂) / (m₂ - m₁)
  let b : ℝ := (F₂ - F₁) / (m₂ - m₁)
  refine ⟨a, b, ?_⟩
  let aff : L2_01 := ofContinuous (fun x => a + b * x) (by fun_prop)
  suffices hsub : f - aff = 0 from sub_eq_zero.mp hsub
  refine ae_eq_zero_of_forall_testFun fun ψ hψ => ?_
  let I₀ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, ψ x
  let I₁ : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, x * ψ x
  let α : ℝ := (m₂ * I₀ - I₁) / (m₂ - m₁)
  let β : ℝ := (I₁ - m₁ * I₀) / (m₂ - m₁)
  let ψt : ℝ → ℝ := fun x => ψ x - α * ρ₁ x - β * ρ₂ x
  have hψt_test : IsTestFun ψt :=
    isTestFun_sub (isTestFun_sub hψ (isTestFun_const_mul α hρ₁_test)) (isTestFun_const_mul β hρ₂_test)
  have hψt_int0 : ∫ x in Set.Ioo (0 : ℝ) 1, ψt x = 0 := by
    have hiψ : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume :=
      hψ.1.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi1 : IntegrableOn (fun x => α * ρ₁ x) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul hρ₁_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x => β * ρ₂ x) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul hρ₂_test.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsub1 : IntegrableOn (fun x => ψ x - α * ρ₁ x) (Set.Ioo (0 : ℝ) 1) volume := hiψ.sub hi1
    dsimp [ψt]
    rw [integral_sub hsub1 hi2, integral_sub hiψ hi1, integral_const_mul α, integral_const_mul β,
      hρ₁_int, hρ₂_int]
    change I₀ - α * 1 - β * 1 = 0
    dsimp [α, β]
    field_simp [hm_ne]
    ring
  have hψt_int1 : ∫ x in Set.Ioo (0 : ℝ) 1, x * ψt x = 0 := by
    have hiψ : IntegrableOn (fun x => x * ψ x) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_id.mul hψ.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi1 : IntegrableOn (fun x => α * (x * ρ₁ x)) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul (continuous_id.mul hρ₁_test.1.continuous)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x => β * (x * ρ₂ x)) (Set.Ioo (0 : ℝ) 1) volume :=
      (continuous_const.mul (continuous_id.mul hρ₂_test.1.continuous)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsub1 : IntegrableOn (fun x => x * ψ x - α * (x * ρ₁ x)) (Set.Ioo (0 : ℝ) 1) volume := hiψ.sub hi1
    have heq : (fun x => x * ψt x) = fun x => x * ψ x - α * (x * ρ₁ x) - β * (x * ρ₂ x) := by
      ext x; dsimp [ψt]; ring
    rw [heq, integral_sub hsub1 hi2, integral_sub hiψ hi1, integral_const_mul α, integral_const_mul β]
    change I₁ - α * m₁ - β * m₂ = 0
    dsimp [α, β]
    field_simp [hm_ne]
    ring
  -- Build double antiderivative φ ∈ C_c^∞(0, 1) with φ'' = ψt
  obtain ⟨u, v, hu0, hv1, hsupp_uv⟩ := isTestFun_exists_Icc hψt_test
  let φ₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, ψt t
  let φ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, φ₁ s
  have hφ₁_deriv : ∀ x : ℝ, HasDerivAt φ₁ (ψt x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψt_test.1.continuous.intervalIntegrable _ _)
      (hψt_test.1.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hψt_test.1.continuous.continuousAt
  have hφ₁_cd : ContDiff ℝ (⊤ : ℕ∞) φ₁ :=
    contDiff_top_of_deriv (fun x => (hφ₁_deriv x).differentiableAt)
      (by
        have : deriv φ₁ = ψt := funext fun x => (hφ₁_deriv x).deriv
        rw [this]; exact hψt_test.1)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ₁ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ₁_cd.continuous.intervalIntegrable _ _)
      (hφ₁_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hφ₁_cd.continuous.continuousAt
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_top_of_deriv (fun x => (hφ_deriv x).differentiableAt)
      (by
        have : deriv φ = φ₁ := funext fun x => (hφ_deriv x).deriv
        rw [this]; exact hφ₁_cd)
  have hψt_zero_out : ∀ x : ℝ, x ∉ Set.Icc u v → ψt x = 0 := fun x hx => by
    by_contra hne; exact hx (hsupp_uv (subset_tsupport ψt hne))
  have hφ₁_zero_left : ∀ x : ℝ, x < u → φ₁ x = 0 := by
    intro x hx
    dsimp [φ₁]
    have h0 : (∫ t in (0 : ℝ)..x, ψt t) = ∫ _t in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      apply hψt_zero_out
      intro hmem
      rcases le_total 0 x with hle | hle
      · rw [Set.uIcc_of_le hle] at ht; linarith [hmem.1, ht.2]
      · rw [Set.uIcc_of_ge hle] at ht; linarith [hmem.1, ht.2]
    rw [h0, intervalIntegral.integral_zero]
  have hφ₁_zero_right : ∀ x : ℝ, v < x → φ₁ x = 0 := by
    intro x hx
    dsimp [φ₁]
    have hsplit : (∫ t in (0 : ℝ)..x, ψt t) = (∫ t in (0 : ℝ)..1, ψt t) + (∫ t in (1 : ℝ)..x, ψt t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hψt_test.1.continuous.intervalIntegrable _ _)
        (hψt_test.1.continuous.intervalIntegrable _ _)).symm
    have h1 : (∫ t in (0 : ℝ)..1, ψt t) = 0 := by rw [← integral_Ioo_eq_intervalIntegral]; exact hψt_int0
    have h2 : (∫ t in (1 : ℝ)..x, ψt t) = 0 := by
      have h0 : (∫ t in (1 : ℝ)..x, ψt t) = ∫ _t in (1 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        apply hψt_zero_out
        intro hmem
        rcases le_total 1 x with hle | hle
        · rw [Set.uIcc_of_le hle] at ht; linarith [hmem.2, ht.1]
        · rw [Set.uIcc_of_ge hle] at ht; linarith [hmem.2, ht.1]
      rw [h0, intervalIntegral.integral_zero]
    linarith
  have hφ₁_int0 : ∫ s in (0 : ℝ)..1, φ₁ s = 0 := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => s) (v := φ₁) (u' := fun _ => (1 : ℝ)) (v' := ψt) (a := (0 : ℝ)) (b := 1)
      (fun s _ => hasDerivAt_id s) (fun s _ => hφ₁_deriv s)
      (continuous_const.intervalIntegrable _ _) (hψt_test.1.continuous.intervalIntegrable _ _)
    have hφ₁_0 : φ₁ 0 = 0 := by simp [φ₁]
    have hφ₁_1 : φ₁ 1 = 0 := hφ₁_zero_right 1 hv1
    have hright : (∫ s in (0 : ℝ)..1, s * ψt s) = 0 := by
      rw [← integral_Ioo_eq_intervalIntegral]; exact hψt_int1
    simp only [one_mul, zero_mul, hφ₁_1, hφ₁_0, sub_zero, hright] at hibp
    linarith
  have hφ_zero_left : ∀ x : ℝ, x < u → φ x = 0 := by
    intro x hx
    dsimp [φ]
    have h0 : (∫ s in (0 : ℝ)..x, φ₁ s) = ∫ _s in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      apply hφ₁_zero_left
      rcases le_total 0 x with hle | hle
      · rw [Set.uIcc_of_le hle] at hs; linarith [hs.2]
      · rw [Set.uIcc_of_ge hle] at hs; linarith [hs.2]
    rw [h0, intervalIntegral.integral_zero]
  have hφ_zero_right : ∀ x : ℝ, v < x → φ x = 0 := by
    intro x hx
    dsimp [φ]
    have hsplit : (∫ s in (0 : ℝ)..x, φ₁ s) = (∫ s in (0 : ℝ)..1, φ₁ s) + (∫ s in (1 : ℝ)..x, φ₁ s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hφ₁_cd.continuous.intervalIntegrable _ _)
        (hφ₁_cd.continuous.intervalIntegrable _ _)).symm
    have h2 : (∫ s in (1 : ℝ)..x, φ₁ s) = 0 := by
      have h0 : (∫ s in (1 : ℝ)..x, φ₁ s) = ∫ _s in (1 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        apply hφ₁_zero_right
        rcases le_total 1 x with hle | hle
        · rw [Set.uIcc_of_le hle] at hs; linarith [hs.1]
        · rw [Set.uIcc_of_ge hle] at hs; linarith [hs.1]
      rw [h0, intervalIntegral.integral_zero]
    linarith
  have hφ_supp : tsupport φ ⊆ Set.Icc u v := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    rw [Function.mem_support] at hx
    constructor
    · by_contra hlt; push Not at hlt; exact hx (hφ_zero_left x hlt)
    · by_contra hgt; push Not at hgt; exact hx (hφ_zero_right x hgt)
  have hφ_test : IsTestFun φ :=
    ⟨hφ_cd, HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport φ |>.trans hφ_supp),
      hφ_supp.trans fun x hx => ⟨lt_of_lt_of_le hu0 hx.1, lt_of_le_of_lt hx.2 hv1⟩⟩
  have hφ_d2 : iteratedDeriv 2 φ = ψt := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv φ = φ₁ := funext fun t => (hφ_deriv t).deriv
    rw [h1]
    exact (hφ₁_deriv x).deriv
  -- Substitute φ into hf and conclude ∫ (f - aff) ψ = 0
  have h0 := hf φ hφ_test
  rw [hφ_d2] at h0
  have hifψ : IntegrableOn (fun x => (f : ℝ → ℝ) x * ψ x) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := l2_mul_integrableOn f (ofTestFun ψ hψ)
    exact h.congr ((ofTestFun_coeFn ψ hψ).mono fun x hx => by simp [hx])
  have hif1 : IntegrableOn (fun x => α * ((f : ℝ → ℝ) x * ρ₁ x)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := l2_mul_integrableOn f (ofTestFun ρ₁ hρ₁_test)
    exact (h.congr ((ofTestFun_coeFn ρ₁ hρ₁_test).mono fun x hx => by simp [hx])).const_mul α
  have hif2 : IntegrableOn (fun x => β * ((f : ℝ → ℝ) x * ρ₂ x)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := l2_mul_integrableOn f (ofTestFun ρ₂ hρ₂_test)
    exact (h.congr ((ofTestFun_coeFn ρ₂ hρ₂_test).mono fun x hx => by simp [hx])).const_mul β
  have hif_sub : IntegrableOn (fun x => (f : ℝ → ℝ) x * ψ x - α * ((f : ℝ → ℝ) x * ρ₁ x))
      (Set.Ioo (0 : ℝ) 1) volume := hifψ.sub hif1
  have hrew : (fun x => (f : ℝ → ℝ) x * ψt x) =
      fun x => (f : ℝ → ℝ) x * ψ x - α * ((f : ℝ → ℝ) x * ρ₁ x) - β * ((f : ℝ → ℝ) x * ρ₂ x) := by
    ext x; dsimp [ψt]; ring
  rw [hrew, integral_sub hif_sub hif2, integral_sub hifψ hif1,
    integral_const_mul, integral_const_mul] at h0
  have haff_int :
      (∫ x in Set.Ioo (0 : ℝ) 1, (aff : ℝ → ℝ) x * ψ x) = a * I₀ + b * I₁ := by
    have hae : (fun x => (aff : ℝ → ℝ) x * ψ x) =ᵐ[μ01] (fun x => a * ψ x + b * (x * ψ x)) :=
      (ofContinuous_coeFn (fun x => a + b * x) (by fun_prop)).mono fun x hx => by
        dsimp only; dsimp [aff]; rw [hx]; ring
    have hi_a : Integrable (fun x => a * ψ x) μ01 :=
      (continuous_const.mul hψ.1.continuous).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi_b : Integrable (fun x => b * (x * ψ x)) μ01 :=
      (continuous_const.mul (continuous_id.mul hψ.1.continuous)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [integral_congr_ae hae, integral_add hi_a hi_b, integral_const_mul a, integral_const_mul b]
  have hsub_ae : (fun x => ((f - aff : L2_01) : ℝ → ℝ) x * ψ x) =ᵐ[μ01]
      (fun x => (f : ℝ → ℝ) x * ψ x - (aff : ℝ → ℝ) x * ψ x) :=
    (Lp.coeFn_sub f aff).mono fun x hx => by dsimp only; rw [hx, Pi.sub_apply, sub_mul]
  have hiaffψ : IntegrableOn (fun x => (aff : ℝ → ℝ) x * ψ x) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := l2_mul_integrableOn aff (ofTestFun ψ hψ)
    exact h.congr ((ofTestFun_coeFn ψ hψ).mono fun x hx => by simp [hx])
  rw [integral_congr_ae hsub_ae, integral_sub hifψ hiaffψ, haff_int]
  have halg : α * F₁ + β * F₂ = a * I₀ + b * I₁ := by
    dsimp [α, β, a, b]
    field_simp [hm_ne]
    ring
  dsimp [F₁, F₂] at halg
  linarith

/-! ### Section 4: Algebra of weak derivatives, $H^k(0, 1)$, $H^2_0(0, 1)$, Poincaré & completeness -/

private lemma hasWeakDeriv_unique {m : ℕ} {u v₁ v₂ : L2_01}
    (h₁ : HasWeakDeriv m u v₁) (h₂ : HasWeakDeriv m u v₂) : v₁ = v₂ := by
  suffices h : v₁ - v₂ = 0 from sub_eq_zero.mp h
  refine ae_eq_zero_of_forall_testFun fun φ hφ => ?_
  have hae : (fun x => ((v₁ - v₂ : L2_01) : ℝ → ℝ) x * φ x) =ᵐ[μ01]
      (fun x => (v₁ : ℝ → ℝ) x * φ x - (v₂ : ℝ → ℝ) x * φ x) :=
    (Lp.coeFn_sub v₁ v₂).mono fun x hx => by dsimp only; rw [hx, Pi.sub_apply, sub_mul]
  have hi1 : IntegrableOn (fun x => (v₁ : ℝ → ℝ) x * φ x) (Set.Ioo (0 : ℝ) 1) volume :=
    (l2_mul_integrableOn v₁ (ofTestFun φ hφ)).congr ((ofTestFun_coeFn φ hφ).mono fun x hx => by simp [hx])
  have hi2 : IntegrableOn (fun x => (v₂ : ℝ → ℝ) x * φ x) (Set.Ioo (0 : ℝ) 1) volume :=
    (l2_mul_integrableOn v₂ (ofTestFun φ hφ)).congr ((ofTestFun_coeFn φ hφ).mono fun x hx => by simp [hx])
  rw [integral_congr_ae hae, integral_sub hi1 hi2]
  have heq : (-1 : ℝ) ^ m * ∫ x in Set.Ioo (0 : ℝ) 1, (v₁ : ℝ → ℝ) x * φ x =
      (-1 : ℝ) ^ m * ∫ x in Set.Ioo (0 : ℝ) 1, (v₂ : ℝ → ℝ) x * φ x :=
    (h₁ φ hφ).symm.trans (h₂ φ hφ)
  have hne : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  exact sub_eq_zero.mpr (mul_left_cancel₀ hne heq)

private lemma weakDeriv_eq_of_hasWeakDeriv {m : ℕ} {u v : L2_01} (h : HasWeakDeriv m u v) :
    weakDeriv m u = v := by
  have hex : ∃ w : L2_01, HasWeakDeriv m u w := ⟨v, h⟩
  simp only [weakDeriv, dif_pos hex]
  exact hasWeakDeriv_unique hex.choose_spec h

private lemma hasWeakDeriv_weakDeriv {m : ℕ} {u : L2_01} (h : ∃ v : L2_01, HasWeakDeriv m u v) :
    HasWeakDeriv m u (weakDeriv m u) := by
  simp only [weakDeriv, dif_pos h]
  exact h.choose_spec

private lemma hasWeakDeriv_zero_order (u : L2_01) : HasWeakDeriv 0 u u := by
  intro φ _; simp [iteratedDeriv_zero]

private lemma weakDeriv_zero_order (u : L2_01) : weakDeriv 0 u = u :=
  weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_order u)

private lemma hasWeakDeriv_zero_fun (m : ℕ) : HasWeakDeriv m 0 0 := by
  intro φ _
  have h1 : (fun x => ((0 : L2_01) : ℝ → ℝ) x * iteratedDeriv m φ x) =ᵐ[μ01] fun _ => 0 :=
    (Lp.coeFn_zero ℝ 2 μ01).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  have h2 : (fun x => ((0 : L2_01) : ℝ → ℝ) x * φ x) =ᵐ[μ01] fun _ => 0 :=
    (Lp.coeFn_zero ℝ 2 μ01).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  simp

private lemma hasWeakDeriv_add {m : ℕ} {u₁ u₂ v₁ v₂ : L2_01}
    (h₁ : HasWeakDeriv m u₁ v₁) (h₂ : HasWeakDeriv m u₂ v₂) :
    HasWeakDeriv m (u₁ + u₂) (v₁ + v₂) := by
  intro φ hφ
  have hφm := isTestFun_iteratedDeriv hφ m
  rw [← inner_ofTestFun (u₁ + u₂) _ hφm, ← inner_ofTestFun (v₁ + v₂) _ hφ,
    inner_add_left, inner_add_left,
    inner_ofTestFun u₁ _ hφm, inner_ofTestFun u₂ _ hφm,
    inner_ofTestFun v₁ _ hφ, inner_ofTestFun v₂ _ hφ, h₁ φ hφ, h₂ φ hφ]
  ring

private lemma hasWeakDeriv_smul {m : ℕ} (c : ℝ) {u v : L2_01} (h : HasWeakDeriv m u v) :
    HasWeakDeriv m (c • u) (c • v) := by
  intro φ hφ
  have hφm := isTestFun_iteratedDeriv hφ m
  rw [← inner_ofTestFun (c • u) _ hφm, ← inner_ofTestFun (c • v) _ hφ,
    inner_smul_left, inner_smul_left,
    inner_ofTestFun u _ hφm, inner_ofTestFun v _ hφ, h φ hφ]
  simp
  ring

private lemma hasWeakDeriv_sub {m : ℕ} {u₁ u₂ v₁ v₂ : L2_01}
    (h₁ : HasWeakDeriv m u₁ v₁) (h₂ : HasWeakDeriv m u₂ v₂) :
    HasWeakDeriv m (u₁ - u₂) (v₁ - v₂) := by
  simpa [sub_eq_add_neg, neg_one_smul] using hasWeakDeriv_add h₁ (hasWeakDeriv_smul (-1) h₂)

private lemma hasWeakDeriv_comp {m k : ℕ} {u v w : L2_01}
    (h₁ : HasWeakDeriv m u v) (h₂ : HasWeakDeriv k v w) :
    HasWeakDeriv (m + k) u w := by
  intro φ hφ
  have hφk : IsTestFun (iteratedDeriv k φ) := isTestFun_iteratedDeriv hφ k
  have h1 := h₁ (iteratedDeriv k φ) hφk
  rw [iteratedDeriv_iteratedDeriv_eq] at h1
  rw [h1, h₂ φ hφ, ← mul_assoc, ← pow_add]

private lemma memHk_zero (k : ℕ) : MemHk k 0 :=
  fun j _ => ⟨0, hasWeakDeriv_zero_fun j⟩

private lemma memHk_add {k : ℕ} {u₁ u₂ : L2_01} (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    MemHk k (u₁ + u₂) := fun j hj => by
  obtain ⟨v₁, hv₁⟩ := h₁ j hj
  obtain ⟨v₂, hv₂⟩ := h₂ j hj
  exact ⟨v₁ + v₂, hasWeakDeriv_add hv₁ hv₂⟩

private lemma memHk_smul {k : ℕ} (c : ℝ) {u : L2_01} (h : MemHk k u) :
    MemHk k (c • u) := fun j hj => by
  obtain ⟨v, hv⟩ := h j hj
  exact ⟨c • v, hasWeakDeriv_smul c hv⟩

private lemma memHk_sub {k : ℕ} {u₁ u₂ : L2_01} (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    MemHk k (u₁ - u₂) := fun j hj => by
  obtain ⟨v₁, hv₁⟩ := h₁ j hj
  obtain ⟨v₂, hv₂⟩ := h₂ j hj
  exact ⟨v₁ - v₂, hasWeakDeriv_sub hv₁ hv₂⟩

private lemma memHk_ofTestFun (k : ℕ) {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    MemHk k (ofTestFun φ hφ) :=
  fun j _ => ⟨ofTestFun (iteratedDeriv j φ) (isTestFun_iteratedDeriv hφ j),
    ofTestFun_hasWeakDeriv hφ j⟩

private lemma weakDeriv_add_of_memHk {k j : ℕ} (hj : j ≤ k) {u₁ u₂ : L2_01}
    (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    weakDeriv j (u₁ + u₂) = weakDeriv j u₁ + weakDeriv j u₂ :=
  weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_add (hasWeakDeriv_weakDeriv (h₁ j hj))
    (hasWeakDeriv_weakDeriv (h₂ j hj)))

private lemma weakDeriv_smul_of_memHk {k j : ℕ} (hj : j ≤ k) (c : ℝ) {u : L2_01}
    (h : MemHk k u) : weakDeriv j (c • u) = c • weakDeriv j u :=
  weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_smul c (hasWeakDeriv_weakDeriv (h j hj)))

private lemma weakDeriv_sub_of_memHk {k j : ℕ} (hj : j ≤ k) {u₁ u₂ : L2_01}
    (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    weakDeriv j (u₁ - u₂) = weakDeriv j u₁ - weakDeriv j u₂ :=
  weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_sub (hasWeakDeriv_weakDeriv (h₁ j hj))
    (hasWeakDeriv_weakDeriv (h₂ j hj)))

private lemma normHk_nonneg (k : ℕ) (u : L2_01) : 0 ≤ normHk k u :=
  Real.sqrt_nonneg _

private lemma norm_weakDeriv_le_normHk {k j : ℕ} (hj : j ≤ k) (u : L2_01) :
    ‖weakDeriv j u‖ ≤ normHk k u := by
  unfold normHk
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle : ‖weakDeriv j u‖ ^ 2 ≤ ∑ i ∈ Finset.range (k + 1), ‖weakDeriv i u‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖weakDeriv i u‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
  calc ‖weakDeriv j u‖ = Real.sqrt (‖weakDeriv j u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ i ∈ Finset.range (k + 1), ‖weakDeriv i u‖ ^ 2) := Real.sqrt_le_sqrt hle

private lemma normHk_add_le {k : ℕ} {u₁ u₂ : L2_01} (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    normHk k (u₁ + u₂) ≤ normHk k u₁ + normHk k u₂ := by
  let x₁ : EuclideanSpace ℝ (Fin (k + 1)) :=
    (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun i => ‖weakDeriv i.1 u₁‖)
  let x₂ : EuclideanSpace ℝ (Fin (k + 1)) :=
    (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun i => ‖weakDeriv i.1 u₂‖)
  have hx₁ : ‖x₁‖ = normHk k u₁ := by
    rw [EuclideanSpace.norm_eq]
    unfold normHk
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; ext i; simp [x₁]
  have hx₂ : ‖x₂‖ = normHk k u₂ := by
    rw [EuclideanSpace.norm_eq]
    unfold normHk
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; ext i; simp [x₂]
  have hsum : normHk k (u₁ + u₂) ≤ ‖x₁ + x₂‖ := by
    rw [EuclideanSpace.norm_eq]
    unfold normHk
    apply Real.sqrt_le_sqrt
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
    rw [weakDeriv_add_of_memHk hi h₁ h₂]
    have htri : ‖weakDeriv i.1 u₁ + weakDeriv i.1 u₂‖ ≤ ‖weakDeriv i.1 u₁‖ + ‖weakDeriv i.1 u₂‖ :=
      norm_add_le _ _
    have hnn : 0 ≤ ‖weakDeriv i.1 u₁‖ + ‖weakDeriv i.1 u₂‖ := by positivity
    simpa [x₁, x₂, Real.norm_of_nonneg hnn] using sq_le_sq' (by linarith [norm_nonneg (weakDeriv i.1 u₁ + weakDeriv i.1 u₂)]) htri
  calc normHk k (u₁ + u₂) ≤ ‖x₁ + x₂‖ := hsum
    _ ≤ ‖x₁‖ + ‖x₂‖ := norm_add_le x₁ x₂
    _ = normHk k u₁ + normHk k u₂ := by rw [hx₁, hx₂]

private lemma normHk_smul {k : ℕ} (c : ℝ) {u : L2_01} (h : MemHk k u) :
    normHk k (c • u) = |c| * normHk k u := by
  unfold normHk
  have hsum : (∑ j ∈ Finset.range (k + 1), ‖weakDeriv j (c • u)‖ ^ 2) =
      c ^ 2 * ∑ j ∈ Finset.range (k + 1), ‖weakDeriv j u‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [weakDeriv_smul_of_memHk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) c h,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma normHk_sub_le {k : ℕ} {u₁ u₂ : L2_01} (h₁ : MemHk k u₁) (h₂ : MemHk k u₂) :
    normHk k (u₁ - u₂) ≤ normHk k u₁ + normHk k u₂ := by
  have h := normHk_add_le h₁ (memHk_smul (-1) h₂)
  rw [normHk_smul (-1) h₂] at h
  simpa [sub_eq_add_neg, neg_one_smul] using h

private lemma normHk_sub_triangle {k : ℕ} {u v w : L2_01}
    (hu : MemHk k u) (hv : MemHk k v) (hw : MemHk k w) :
    normHk k (u - w) ≤ normHk k (u - v) + normHk k (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by abel
  rw [heq]
  exact normHk_add_le (memHk_sub hu hv) (memHk_sub hv hw)

private lemma memH2_0_zero : MemH2_0 0 := by
  refine ⟨memHk_zero 2, fun ε hε => ⟨0, isTestFun_zero, ?_⟩⟩
  rw [ofTestFun_zero, sub_self]
  unfold normHk
  have h0 : ∀ j : ℕ, weakDeriv j (0 : L2_01) = 0 := fun j =>
    weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_fun j)
  simpa [h0] using hε

private lemma memH2_0_ofTestFun {φ : ℝ → ℝ} (hφ : IsTestFun φ) : MemH2_0 (ofTestFun φ hφ) := by
  refine ⟨memHk_ofTestFun 2 hφ, fun ε hε => ⟨φ, hφ, ?_⟩⟩
  rw [sub_self]
  unfold normHk
  have h0 : ∀ j : ℕ, weakDeriv j (0 : L2_01) = 0 := fun j =>
    weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_fun j)
  simpa [h0] using hε

private lemma memH2_0_add {u₁ u₂ : L2_01} (h₁ : MemH2_0 u₁) (h₂ : MemH2_0 u₂) :
    MemH2_0 (u₁ + u₂) := by
  refine ⟨memHk_add h₁.1 h₂.1, fun ε hε => ?_⟩
  obtain ⟨φ₁, hφ₁, h1⟩ := h₁.2 (ε / 2) (by linarith)
  obtain ⟨φ₂, hφ₂, h2⟩ := h₂.2 (ε / 2) (by linarith)
  refine ⟨fun x => φ₁ x + φ₂ x, isTestFun_add hφ₁ hφ₂, ?_⟩
  rw [ofTestFun_add hφ₁ hφ₂]
  have heq : (u₁ + u₂) - (ofTestFun φ₁ hφ₁ + ofTestFun φ₂ hφ₂) =
      (u₁ - ofTestFun φ₁ hφ₁) + (u₂ - ofTestFun φ₂ hφ₂) := by abel
  rw [heq]
  calc normHk 2 ((u₁ - ofTestFun φ₁ hφ₁) + (u₂ - ofTestFun φ₂ hφ₂))
    ≤ normHk 2 (u₁ - ofTestFun φ₁ hφ₁) + normHk 2 (u₂ - ofTestFun φ₂ hφ₂) :=
      normHk_add_le (memHk_sub h₁.1 (memHk_ofTestFun 2 hφ₁)) (memHk_sub h₂.1 (memHk_ofTestFun 2 hφ₂))
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

private lemma memH2_0_smul (c : ℝ) {u : L2_01} (h : MemH2_0 u) : MemH2_0 (c • u) := by
  refine ⟨memHk_smul c h.1, fun ε hε => ?_⟩
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul]
    exact memH2_0_zero.2 ε hε
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨φ, hφ, h1⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
    refine ⟨fun x => c * φ x, isTestFun_const_mul c hφ, ?_⟩
    rw [ofTestFun_smul c hφ, ← smul_sub, normHk_smul c (memHk_sub h.1 (memHk_ofTestFun 2 hφ))]
    have := (lt_div_iff₀' hc_pos).mp h1
    linarith

private lemma memH2_0_sub {u₁ u₂ : L2_01} (h₁ : MemH2_0 u₁) (h₂ : MemH2_0 u₂) :
    MemH2_0 (u₁ - u₂) := by
  simpa [sub_eq_add_neg, neg_one_smul] using memH2_0_add h₁ (memH2_0_smul (-1) h₂)

/-- 1D Poincaré inequality on test functions `C_c^∞(0, 1)`. -/
private lemma poincare_testFun {φ : ℝ → ℝ} (hφ : IsTestFun φ) :
    ‖ofTestFun φ hφ‖ ≤ ‖ofTestFun (deriv φ) (isTestFun_deriv hφ)‖ := by
  have hφ' := isTestFun_deriv hφ
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ ‖ofTestFun (deriv φ) hφ'‖ := by
    intro x hx
    have hftc := intervalIntegral.integral_deriv_eq_sub (f := φ) (a := (0 : ℝ)) (b := x)
      (fun t _ => hφ.1.differentiable (by simp) t)
      (hφ'.1.continuous.intervalIntegrable _ _)
    rw [isTestFun_zero_at_zero hφ, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le hx.1]
    calc
      |∫ t in Set.Ioc 0 x, deriv φ t|
        ≤ ∫ t in Set.Ioc 0 x, |deriv φ t| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => deriv φ t)
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |deriv φ t| := by
          rw [integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_set
            (hφ'.1.continuous.abs.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (ae_of_all _ fun _ => abs_nonneg _)
            (Eventually.of_forall fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
      _ = ∫ t in Set.Ioo (0 : ℝ) 1, |(ofTestFun (deriv φ) hφ' : ℝ → ℝ) t| :=
          integral_congr_ae ((ofTestFun_coeFn (deriv φ) hφ').mono fun t ht => by simp [ht])
      _ ≤ ‖ofTestFun (deriv φ) hφ'‖ := l2_integral_abs_le_norm _
  have heq : ofTestFun φ hφ = ofContinuous φ hφ.1.continuous := by
    apply Lp.ext
    exact (ofTestFun_coeFn φ hφ).trans (ofContinuous_coeFn φ hφ.1.continuous).symm
  rw [heq]
  exact ofContinuous_norm_le φ hφ.1.continuous (norm_nonneg _) hpt

/-- 1D Poincaré inequality on $H^2_0(0, 1)$: `‖u‖ ≤ ‖u'‖ ≤ ‖u''‖`. -/
private lemma poincare_memH2_0 {u : L2_01} (hu : MemH2_0 u) :
    ‖u‖ ≤ ‖weakDeriv 1 u‖ ∧ ‖weakDeriv 1 u‖ ≤ ‖weakDeriv 2 u‖ := by
  have h1 : ∀ ε : ℝ, 0 < ε → ‖u‖ ≤ ‖weakDeriv 1 u‖ + 2 * ε := by
    intro ε hε
    obtain ⟨φ, hφ, hlt⟩ := hu.2 ε hε
    have hφ' := isTestFun_deriv hφ
    have hd0 : ‖u - ofTestFun φ hφ‖ ≤ normHk 2 (u - ofTestFun φ hφ) := by
      simpa [weakDeriv_zero_order] using norm_weakDeriv_le_normHk (k := 2) (j := 0) (by omega) (u - ofTestFun φ hφ)
    have hd1 : ‖weakDeriv 1 u - ofTestFun (deriv φ) hφ'‖ ≤ normHk 2 (u - ofTestFun φ hφ) := by
      have hw : weakDeriv 1 (u - ofTestFun φ hφ) = weakDeriv 1 u - ofTestFun (deriv φ) hφ' := by
        rw [weakDeriv_sub_of_memHk (k := 2) (j := 1) (by omega) hu.1 (memHk_ofTestFun 2 hφ)]
        congr 1
        have := ofTestFun_hasWeakDeriv hφ 1
        simpa [iteratedDeriv_one] using weakDeriv_eq_of_hasWeakDeriv this
      rw [← hw]
      exact norm_weakDeriv_le_normHk (k := 2) (j := 1) (by omega) (u - ofTestFun φ hφ)
    have htri1 : ‖u‖ ≤ ‖u - ofTestFun φ hφ‖ + ‖ofTestFun φ hφ‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - ofTestFun φ hφ) (ofTestFun φ hφ)
    have htri2 : ‖ofTestFun (deriv φ) hφ'‖ ≤ ‖weakDeriv 1 u‖ + ‖weakDeriv 1 u - ofTestFun (deriv φ) hφ'‖ := by
      have : ofTestFun (deriv φ) hφ' = weakDeriv 1 u - (weakDeriv 1 u - ofTestFun (deriv φ) hφ') := by abel
      calc ‖ofTestFun (deriv φ) hφ'‖ = ‖weakDeriv 1 u - (weakDeriv 1 u - ofTestFun (deriv φ) hφ')‖ := by rw [← this]
        _ ≤ ‖weakDeriv 1 u‖ + ‖weakDeriv 1 u - ofTestFun (deriv φ) hφ'‖ := norm_sub_le _ _
    have hp := poincare_testFun hφ
    linarith
  have h2 : ∀ ε : ℝ, 0 < ε → ‖weakDeriv 1 u‖ ≤ ‖weakDeriv 2 u‖ + 2 * ε := by
    intro ε hε
    obtain ⟨φ, hφ, hlt⟩ := hu.2 ε hε
    have hφ' := isTestFun_deriv hφ
    have hφ'' := isTestFun_iteratedDeriv hφ 2
    have hd1 : ‖weakDeriv 1 u - ofTestFun (deriv φ) hφ'‖ ≤ normHk 2 (u - ofTestFun φ hφ) := by
      have hw : weakDeriv 1 (u - ofTestFun φ hφ) = weakDeriv 1 u - ofTestFun (deriv φ) hφ' := by
        rw [weakDeriv_sub_of_memHk (k := 2) (j := 1) (by omega) hu.1 (memHk_ofTestFun 2 hφ)]
        congr 1
        simpa [iteratedDeriv_one] using weakDeriv_eq_of_hasWeakDeriv (ofTestFun_hasWeakDeriv hφ 1)
      rw [← hw]
      exact norm_weakDeriv_le_normHk (k := 2) (j := 1) (by omega) (u - ofTestFun φ hφ)
    have hd2 : ‖weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ''‖ ≤ normHk 2 (u - ofTestFun φ hφ) := by
      have hw : weakDeriv 2 (u - ofTestFun φ hφ) = weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ'' := by
        rw [weakDeriv_sub_of_memHk (k := 2) (j := 2) (by omega) hu.1 (memHk_ofTestFun 2 hφ)]
        congr 1
        exact weakDeriv_eq_of_hasWeakDeriv (ofTestFun_hasWeakDeriv hφ 2)
      rw [← hw]
      exact norm_weakDeriv_le_normHk (k := 2) (j := 2) (by omega) (u - ofTestFun φ hφ)
    have hp : ‖ofTestFun (deriv φ) hφ'‖ ≤ ‖ofTestFun (iteratedDeriv 2 φ) hφ''‖ := by
      have h := poincare_testFun hφ'
      have heq : ofTestFun (deriv (deriv φ)) (isTestFun_deriv hφ') = ofTestFun (iteratedDeriv 2 φ) hφ'' := by
        apply Lp.ext
        filter_upwards [ofTestFun_coeFn _ (isTestFun_deriv hφ'), ofTestFun_coeFn _ hφ''] with x ha hb
        rw [ha, hb, iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at h
    have htri1 : ‖weakDeriv 1 u‖ ≤ ‖weakDeriv 1 u - ofTestFun (deriv φ) hφ'‖ + ‖ofTestFun (deriv φ) hφ'‖ := by
      simpa [sub_add_cancel] using norm_add_le (weakDeriv 1 u - ofTestFun (deriv φ) hφ') (ofTestFun (deriv φ) hφ')
    have htri2 : ‖ofTestFun (iteratedDeriv 2 φ) hφ''‖ ≤
        ‖weakDeriv 2 u‖ + ‖weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ''‖ := by
      have : ofTestFun (iteratedDeriv 2 φ) hφ'' = weakDeriv 2 u - (weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ'') := by abel
      calc ‖ofTestFun (iteratedDeriv 2 φ) hφ''‖
        = ‖weakDeriv 2 u - (weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ'')‖ := by rw [← this]
        _ ≤ ‖weakDeriv 2 u‖ + ‖weakDeriv 2 u - ofTestFun (iteratedDeriv 2 φ) hφ''‖ := norm_sub_le _ _
    linarith
  exact ⟨le_of_forall_pos_le_add fun ε hε => by linarith [h1 (ε / 2) (by linarith)],
    le_of_forall_pos_le_add fun ε hε => by linarith [h2 (ε / 2) (by linarith)]⟩

private lemma normHk2_sq_le_three_mul {u : L2_01} (hu : MemH2_0 u) :
    normHk 2 u ^ 2 ≤ 3 * ‖weakDeriv 2 u‖ ^ 2 := by
  obtain ⟨h01, h12⟩ := poincare_memH2_0 hu
  have h02 : ‖u‖ ≤ ‖weakDeriv 2 u‖ := h01.trans h12
  unfold normHk
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, weakDeriv_zero_order]
  have h0sq : ‖u‖ ^ 2 ≤ ‖weakDeriv 2 u‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) h02
  have h1sq : ‖weakDeriv 1 u‖ ^ 2 ≤ ‖weakDeriv 2 u‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (weakDeriv 1 u)]) h12
  linarith

private lemma hasWeakDeriv_of_tendsto {m : ℕ} {u_seq v_seq : ℕ → L2_01} {u v : L2_01}
    (hwd : ∀ n : ℕ, HasWeakDeriv m (u_seq n) (v_seq n))
    (hu : Tendsto u_seq atTop (𝓝 u)) (hv : Tendsto v_seq atTop (𝓝 v)) :
    HasWeakDeriv m u v := by
  intro φ hφ
  have hφm := isTestFun_iteratedDeriv hφ m
  rw [← inner_ofTestFun u _ hφm, ← inner_ofTestFun v _ hφ]
  have hL : Tendsto (fun n : ℕ => @inner ℝ L2_01 _ (u_seq n) (ofTestFun (iteratedDeriv m φ) hφm))
      atTop (𝓝 (@inner ℝ L2_01 _ u (ofTestFun (iteratedDeriv m φ) hφm))) :=
    hu.inner tendsto_const_nhds
  have hR : Tendsto (fun n : ℕ => (-1 : ℝ) ^ m * @inner ℝ L2_01 _ (v_seq n) (ofTestFun φ hφ))
      atTop (𝓝 ((-1 : ℝ) ^ m * @inner ℝ L2_01 _ v (ofTestFun φ hφ))) :=
    (hv.inner tendsto_const_nhds).const_mul _
  have heq : (fun n : ℕ => @inner ℝ L2_01 _ (u_seq n) (ofTestFun (iteratedDeriv m φ) hφm)) =
      fun n : ℕ => (-1 : ℝ) ^ m * @inner ℝ L2_01 _ (v_seq n) (ofTestFun φ hφ) := by
    ext n
    rw [inner_ofTestFun, inner_ofTestFun]
    exact hwd n φ hφ
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- Completeness of $H^2_0(0, 1)$ under the `‖weakDeriv 2 ·‖` norm. -/
private lemma memH2_0_complete {u_seq : ℕ → L2_01} (hu : ∀ n : ℕ, MemH2_0 (u_seq n))
    (hcauchy : CauchySeq (fun n => weakDeriv 2 (u_seq n))) :
    ∃ u : L2_01, MemH2_0 u ∧
      Tendsto u_seq atTop (𝓝 u) ∧
      Tendsto (fun n => weakDeriv 2 (u_seq n)) atTop (𝓝 (weakDeriv 2 u)) := by
  have hcauchy_1 : CauchySeq (fun n => weakDeriv 1 (u_seq n)) := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsub := memH2_0_sub (hu m) (hu n)
    have hwd1 := weakDeriv_sub_of_memHk (k := 2) (j := 1) (by omega) (hu m).1 (hu n).1
    have hwd2 := weakDeriv_sub_of_memHk (k := 2) (j := 2) (by omega) (hu m).1 (hu n).1
    have hp := (poincare_memH2_0 hsub).2
    rw [hwd1, hwd2] at hp
    exact lt_of_le_of_lt hp (by simpa [dist_eq_norm] using hN m hm n hn)
  have hcauchy_0 : CauchySeq u_seq := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsub := memH2_0_sub (hu m) (hu n)
    have hwd2 := weakDeriv_sub_of_memHk (k := 2) (j := 2) (by omega) (hu m).1 (hu n).1
    have hp := (poincare_memH2_0 hsub).1.trans (poincare_memH2_0 hsub).2
    rw [hwd2] at hp
    exact lt_of_le_of_lt hp (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨u, htu⟩ := cauchySeq_tendsto_of_complete hcauchy_0
  obtain ⟨v₁, htv₁⟩ := cauchySeq_tendsto_of_complete hcauchy_1
  obtain ⟨v₂, htv₂⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwd1 : HasWeakDeriv 1 u v₁ :=
    hasWeakDeriv_of_tendsto (fun n => hasWeakDeriv_weakDeriv ((hu n).1 1 (by omega))) htu htv₁
  have hwd2 : HasWeakDeriv 2 u v₂ :=
    hasWeakDeriv_of_tendsto (fun n => hasWeakDeriv_weakDeriv ((hu n).1 2 (by omega))) htu htv₂
  have huH2 : MemHk 2 u := by
    intro j hj
    match j with
    | 0 => exact ⟨u, hasWeakDeriv_zero_order u⟩
    | 1 => exact ⟨v₁, hwd1⟩
    | 2 => exact ⟨v₂, hwd2⟩
    | _ + 3 => omega
  have hv₁_eq : weakDeriv 1 u = v₁ := weakDeriv_eq_of_hasWeakDeriv hwd1
  have hv₂_eq : weakDeriv 2 u = v₂ := weakDeriv_eq_of_hasWeakDeriv hwd2
  have hnorm_lim : Tendsto (fun n => normHk 2 (u - u_seq n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ‖u - u_seq n‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp htu).norm).pow 2 |> fun h => by
        simpa [norm_sub_rev] using h
    have h1 : Tendsto (fun n => ‖v₁ - weakDeriv 1 (u_seq n)‖ ^ 2) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp htv₁).pow 2
    have h2 : Tendsto (fun n => ‖v₂ - weakDeriv 2 (u_seq n)‖ ^ 2) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp htv₂).pow 2
    have hsum : Tendsto (fun n => ‖u - u_seq n‖ ^ 2 + ‖v₁ - weakDeriv 1 (u_seq n)‖ ^ 2 +
        ‖v₂ - weakDeriv 2 (u_seq n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (h0.add h1).add h2
    have hsqrt : Tendsto (fun n => Real.sqrt (‖u - u_seq n‖ ^ 2 + ‖v₁ - weakDeriv 1 (u_seq n)‖ ^ 2 +
        ‖v₂ - weakDeriv 2 (u_seq n)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using hsum.sqrt
    refine hsqrt.congr fun n => ?_
    unfold normHk
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      weakDeriv_zero_order,
      weakDeriv_sub_of_memHk (k := 2) (j := 1) (by omega) huH2 (hu n).1,
      weakDeriv_sub_of_memHk (k := 2) (j := 2) (by omega) huH2 (hu n).1,
      hv₁_eq, hv₂_eq]
  have huH2_0 : MemH2_0 u := by
    refine ⟨huH2, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (ε / 2) (by linarith)
    have hltN : normHk 2 (u - u_seq N) < ε / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (normHk_nonneg _ _)] at this
      exact this
    obtain ⟨φ, hφ, hltφ⟩ := (hu N).2 (ε / 2) (by linarith)
    refine ⟨φ, hφ, ?_⟩
    calc normHk 2 (u - ofTestFun φ hφ)
      ≤ normHk 2 (u - u_seq N) + normHk 2 (u_seq N - ofTestFun φ hφ) :=
        normHk_sub_triangle huH2 (hu N).1 (memHk_ofTestFun 2 hφ)
      _ < ε / 2 + ε / 2 := add_lt_add hltN hltφ
      _ = ε := by ring
  exact ⟨u, huH2_0, htu, hv₂_eq ▸ htv₂⟩

/-! ### Section 5: Variational resolvent $w_t \in H^2_0(0, 1)$ via orthogonal projection -/

private abbrev HProd : Type := WithLp 2 (L2_01 × L2_01)

private lemma hprod_ext {p q : HProd} (h1 : p.ofLp.1 = q.ofLp.1) (h2 : p.ofLp.2 = q.ofLp.2) :
    p = q :=
  (WithLp.equiv 2 (L2_01 × L2_01)).injective (Prod.ext h1 h2)

private lemma hprod_inner (a₁ b₁ a₂ b₂ : L2_01) :
    @inner ℝ HProd _ (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)) =
    @inner ℝ L2_01 _ a₁ a₂ + @inner ℝ L2_01 _ b₁ b₂ :=
  WithLp.prod_inner_apply _ _

private lemma hprod_norm_sq (a b : L2_01) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hprod_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma hprod_norm_fst_le (p : HProd) : ‖p.ofLp.1‖ ≤ ‖p‖ := by
  have hsq : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := hprod_norm_sq p.ofLp.1 p.ofLp.2
    have hp : WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) = p := hprod_ext rfl rfl
    rw [hp] at h
    linarith [sq_nonneg ‖p.ofLp.2‖]
  nlinarith [norm_nonneg p.ofLp.1, norm_nonneg p]

private lemma hprod_norm_snd_le (p : HProd) : ‖p.ofLp.2‖ ≤ ‖p‖ := by
  have hsq : ‖p.ofLp.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := hprod_norm_sq p.ofLp.1 p.ofLp.2
    have hp : WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) = p := hprod_ext rfl rfl
    rw [hp] at h
    linarith [sq_nonneg ‖p.ofLp.1‖]
  nlinarith [norm_nonneg p.ofLp.2, norm_nonneg p]

private noncomputable def Msub (t : ℝ) : Submodule ℝ HProd where
  carrier := { p | ∃ w : L2_01, MemH2_0 w ∧ p = WithLp.toLp 2 (w, Real.sqrt t • weakDeriv 2 w) }
  zero_mem' := ⟨0, memH2_0_zero, by
    have h0 : weakDeriv 2 (0 : L2_01) = 0 := weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_fun 2)
    exact hprod_ext rfl (by simp [h0])⟩
  add_mem' := by
    rintro p₁ p₂ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    refine ⟨w₁ + w₂, memH2_0_add hw₁ hw₂, hprod_ext rfl ?_⟩
    simp [weakDeriv_add_of_memHk (k := 2) (j := 2) le_rfl hw₁.1 hw₂.1, smul_add]
  smul_mem' := by
    rintro c p ⟨w, hw, rfl⟩
    refine ⟨c • w, memH2_0_smul c hw, hprod_ext rfl ?_⟩
    change c • (Real.sqrt t • weakDeriv 2 w) = Real.sqrt t • weakDeriv 2 (c • w)
    rw [weakDeriv_smul_of_memHk (k := 2) (j := 2) le_rfl c hw.1, smul_comm]

private lemma Msub_isClosed {t : ℝ} (ht : 0 < t) : IsClosed (Msub t : Set HProd) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hmem hlim
  choose w hw hseq using hmem
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hlim_fst : Tendsto (fun n => (seq n).ofLp.1) atTop (𝓝 p.ofLp.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hprod_norm_fst_le (seq n - p)) hlim
  have hlim_snd : Tendsto (fun n => (seq n).ofLp.2) atTop (𝓝 p.ofLp.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hprod_norm_snd_le (seq n - p)) hlim
  have hlim_w2 : Tendsto (fun n => weakDeriv 2 (w n)) atTop (𝓝 ((Real.sqrt t)⁻¹ • p.ofLp.2)) := by
    have h := hlim_snd.const_smul (Real.sqrt t)⁻¹
    refine h.congr fun n => ?_
    simp [hseq n, inv_smul_smul₀ hs_pos.ne']
  obtain ⟨u, huH2_0, htu, htu2⟩ := memH2_0_complete hw hlim_w2.cauchySeq
  have hp1 : u = p.ofLp.1 := tendsto_nhds_unique htu (hlim_fst.congr fun n => by simp [hseq n])
  have hp2 : Real.sqrt t • weakDeriv 2 u = p.ofLp.2 := by
    have h := htu2.const_smul (Real.sqrt t)
    have heq : (fun n => Real.sqrt t • weakDeriv 2 (w n)) = fun n => (seq n).ofLp.2 := by
      ext n; simp [hseq n]
    rw [heq] at h
    exact tendsto_nhds_unique h hlim_snd
  exact ⟨u, huH2_0, hprod_ext hp1.symm hp2.symm⟩

/-- Abstract Hilbert space projection onto a closed linear subspace, yielding both the
variational minimizer property and orthogonality (Euler–Lagrange). -/
private lemma hilbert_proj_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) (x : E) :
    ∃ p ∈ M, (∀ q ∈ M, ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2) ∧ (∀ q ∈ M, @inner ℝ E _ (x - p) q = 0) := by
  have hne : (M : Set E).Nonempty := ⟨0, M.zero_mem⟩
  obtain ⟨p, hp_mem, hp_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne hM.isComplete M.convex x
  have hp_min : ∀ q ∈ M, ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
    intro q hq
    have hle : ‖x - p‖ ≤ ‖x - q‖ := by
      rw [hp_inf]
      exact ciInf_le (f := fun w : (M : Set E) => ‖x - (w : E)‖)
        ⟨(0 : ℝ), by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩
    exact sq_le_sq' (by linarith [norm_nonneg (x - p)]) hle
  have hp_orth : ∀ q ∈ M, @inner ℝ E _ (x - p) q = 0 := by
    intro q hq
    let c : ℝ := @inner ℝ E _ (x - p) q
    have hineq : ∀ ε : ℝ, 2 * ε * c ≤ ε ^ 2 * ‖q‖ ^ 2 := by
      intro ε
      have hmem : p + ε • q ∈ M := M.add_mem hp_mem (M.smul_mem ε hq)
      have h1 := hp_min (p + ε • q) hmem
      have hsub : x - (p + ε • q) = (x - p) - ε • q := by abel
      rw [hsub, norm_sub_sq_real (x - p) (ε • q), inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at h1
      dsimp [c]
      linarith
    have hden : 0 < ‖q‖ ^ 2 + 1 := by positivity
    have h1 := hineq (c / (‖q‖ ^ 2 + 1))
    have h2 : 2 * c ^ 2 * (‖q‖ ^ 2 + 1) ≤ c ^ 2 * ‖q‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖q‖ ^ 2 + 1))
      have hL : 2 * (c / (‖q‖ ^ 2 + 1)) * c * (‖q‖ ^ 2 + 1) ^ 2 = 2 * c ^ 2 * (‖q‖ ^ 2 + 1) := by
        field_simp [hden.ne']
      have hR : (c / (‖q‖ ^ 2 + 1)) ^ 2 * ‖q‖ ^ 2 * (‖q‖ ^ 2 + 1) ^ 2 = c ^ 2 * ‖q‖ ^ 2 := by
        field_simp [hden.ne']
      linarith
    have hcsq : c ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg ‖q‖]
    exact sq_eq_zero_iff.mp hcsq
  exact ⟨p, hp_mem, hp_min, hp_orth⟩

private lemma resolvent_exists (u : L2_01) {t : ℝ} (ht : 0 < t) :
    ∃ w₀ : L2_01, MemH2_0 w₀ ∧
      (∀ φ : L2_01, MemH2_0 φ →
        @inner ℝ L2_01 _ (u - w₀) φ =
        t * @inner ℝ L2_01 _ (weakDeriv 2 w₀) (weakDeriv 2 φ)) ∧
      (∀ w : L2_01, MemH2_0 w →
        ‖u - w₀‖ ^ 2 + t * ‖weakDeriv 2 w₀‖ ^ 2 ≤
        ‖u - w‖ ^ 2 + t * ‖weakDeriv 2 w‖ ^ 2) := by
  let x : HProd := WithLp.toLp 2 (u, (0 : L2_01))
  obtain ⟨p, hp_mem, hp_min, hp_orth⟩ := hilbert_proj_exists (Msub t) (Msub_isClosed ht) x
  rcases hp_mem with ⟨w₀, hw₀, rfl⟩
  refine ⟨w₀, hw₀, ?_, ?_⟩
  · intro φ hφ
    have horth := hp_orth (WithLp.toLp 2 (φ, Real.sqrt t • weakDeriv 2 φ)) ⟨φ, hφ, rfl⟩
    have hsub : x - WithLp.toLp 2 (w₀, Real.sqrt t • weakDeriv 2 w₀) =
        WithLp.toLp 2 (u - w₀, -(Real.sqrt t • weakDeriv 2 w₀)) :=
      hprod_ext rfl (by simp [x])
    rw [hsub, hprod_inner, inner_neg_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, Real.mul_self_sqrt ht.le] at horth
    linarith
  · intro w hw
    have hmin := hp_min (WithLp.toLp 2 (w, Real.sqrt t • weakDeriv 2 w)) ⟨w, hw, rfl⟩
    have hL : ‖x - WithLp.toLp 2 (w₀, Real.sqrt t • weakDeriv 2 w₀)‖ ^ 2 =
        ‖u - w₀‖ ^ 2 + t * ‖weakDeriv 2 w₀‖ ^ 2 := by
      have hsub : x - WithLp.toLp 2 (w₀, Real.sqrt t • weakDeriv 2 w₀) =
          WithLp.toLp 2 (u - w₀, -(Real.sqrt t • weakDeriv 2 w₀)) :=
        hprod_ext rfl (by simp [x])
      rw [hsub, hprod_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
        mul_pow, Real.sq_sqrt ht.le]
    have hR : ‖x - WithLp.toLp 2 (w, Real.sqrt t • weakDeriv 2 w)‖ ^ 2 =
        ‖u - w‖ ^ 2 + t * ‖weakDeriv 2 w‖ ^ 2 := by
      have hsub : x - WithLp.toLp 2 (w, Real.sqrt t • weakDeriv 2 w) =
          WithLp.toLp 2 (u - w, -(Real.sqrt t • weakDeriv 2 w)) :=
        hprod_ext rfl (by simp [x])
      rw [hsub, hprod_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
        mul_pow, Real.sq_sqrt ht.le]
    linarith

/-- The variational resolvent `w_t ∈ H^2_0(0, 1)` minimizing `‖u - w‖² + t ‖w''‖²`. -/
private noncomputable def resolvent (u : L2_01) (t : ℝ) : L2_01 :=
  if ht : 0 < t then (resolvent_exists u ht).choose else 0

private lemma resolvent_spec (u : L2_01) {t : ℝ} (ht : 0 < t) :
    MemH2_0 (resolvent u t) ∧
    (∀ φ : L2_01, MemH2_0 φ →
      @inner ℝ L2_01 _ (u - resolvent u t) φ =
      t * @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u t)) (weakDeriv 2 φ)) ∧
    (∀ w : L2_01, MemH2_0 w →
      ‖u - resolvent u t‖ ^ 2 + t * ‖weakDeriv 2 (resolvent u t)‖ ^ 2 ≤
      ‖u - w‖ ^ 2 + t * ‖weakDeriv 2 w‖ ^ 2) := by
  simp only [resolvent, dif_pos ht]
  exact (resolvent_exists u ht).choose_spec

private lemma resolvent_norm_le (u : L2_01) {t : ℝ} (ht : 0 < t) :
    ‖resolvent u t‖ ≤ ‖u‖ := by
  obtain ⟨hw, hel, _⟩ := resolvent_spec u ht
  have h1 := hel (resolvent u t) hw
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have hcs := abs_real_inner_le_norm u (resolvent u t)
  have h2 : ‖resolvent u t‖ ^ 2 ≤ ‖u‖ * ‖resolvent u t‖ := by
    have : 0 ≤ t * ‖weakDeriv 2 (resolvent u t)‖ ^ 2 := by positivity
    linarith [le_abs_self (@inner ℝ L2_01 _ u (resolvent u t))]
  by_cases h0 : ‖resolvent u t‖ = 0
  · rw [h0]; exact norm_nonneg u
  · have hpos : 0 < ‖resolvent u t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-! ### Section 6: 1D Elliptic Regularity ($w_t \in X_2$ and $H^4$ estimate) -/

/-- Double antiderivatives `G₁(x) = ∫_0^x f`, `G₂(x) = ∫_0^x G₁` in $L^2(0, 1)$ with weak derivatives. -/
private lemma double_primitive_exists (f : L2_01) :
    ∃ g₁ g₂ : L2_01, ‖g₁‖ ≤ ‖f‖ ∧ ‖g₂‖ ≤ ‖f‖ ∧
      HasWeakDeriv 1 g₁ f ∧ HasWeakDeriv 1 g₂ g₁ ∧ HasWeakDeriv 2 g₂ f := by
  have : IsFiniteMeasure μ01 := isFiniteMeasure_μ01
  let f0 : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (f : ℝ → ℝ)
  have hf0_int : Integrable f0 volume := (integrable_indicator_iff measurableSet_Ioo).mpr (l2_integrableOn f)
  let G₁ : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, f0 r
  have hG₁_cont : Continuous G₁ :=
    intervalIntegral.continuous_primitive (fun a b => hf0_int.intervalIntegrable) 0
  have hG₁_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |G₁ x| ≤ ‖f‖ := by
    intro x hx
    dsimp [G₁]
    rw [intervalIntegral.integral_of_le hx.1]
    calc
      |∫ r in Set.Ioc 0 x, f0 r|
        ≤ ∫ r in Set.Ioc 0 x, |f0 r| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f0
      _ ≤ ∫ r : ℝ, |f0 r| := setIntegral_le_integral hf0_int.norm (ae_of_all _ fun _ => abs_nonneg _)
      _ = ∫ r in Set.Ioo (0 : ℝ) 1, |(f : ℝ → ℝ) r| := by
          have heq : (fun r => |f0 r|) = (Set.Ioo (0 : ℝ) 1).indicator (fun r => |(f : ℝ → ℝ) r|) := by
            ext r; by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f0, hr]
          rw [heq, integral_indicator measurableSet_Ioo]
      _ ≤ ‖f‖ := l2_integral_abs_le_norm f
  let g₁ : L2_01 := ofContinuous G₁ hG₁_cont
  have hg₁_norm : ‖g₁‖ ≤ ‖f‖ := ofContinuous_norm_le G₁ hG₁_cont (norm_nonneg f) hG₁_bd
  have hg₁_wd : HasWeakDeriv 1 g₁ f := by
    intro φ hφ
    have hφ' := isTestFun_deriv hφ
    rw [iteratedDeriv_one, pow_one]
    have hL : (∫ x in Set.Ioo (0 : ℝ) 1, (g₁ : ℝ → ℝ) x * deriv φ x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, G₁ x * deriv φ x :=
      integral_congr_ae ((ofContinuous_coeFn G₁ hG₁_cont).mono fun x hx => by
        dsimp only; dsimp [g₁]; rw [hx])
    rw [hL]
    -- Use Fubini on Ioo 0 1 × Ioo 0 1
    let K : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then f0 p.2 * deriv φ p.1 else 0
    have hstep1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        G₁ x * deriv φ x = ∫ r in Set.Ioo (0 : ℝ) 1, K (x, r) := by
      intro x hx
      dsimp [G₁, K]
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      have hrew : (fun r => if r < x then f0 r * deriv φ x else 0) =
          (Set.Ioo (0 : ℝ) x).indicator (fun r => f0 r * deriv φ x) := by
        ext r
        by_cases hr : r ∈ Set.Ioo (0 : ℝ) x
        · simp [hr, hr.2]
        · by_cases hlt : r < x
          · have h0 : r ∉ Set.Ioo (0 : ℝ) 1 := fun h => hr ⟨h.1, hlt⟩
            simp [hr, hlt, f0, Set.indicator_of_notMem h0]
          · simp [hr, hlt]
      rw [hrew, setIntegral_indicator measurableSet_Ioo]
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) x = Set.Ioo (0 : ℝ) x := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨h.1, lt_trans h.2 hx.2⟩, h⟩⟩
      rw [hset]
    have hstep1' : (∫ x in Set.Ioo (0 : ℝ) 1, G₁ x * deriv φ x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, ∫ r in Set.Ioo (0 : ℝ) 1, K (x, r) :=
      setIntegral_congr_fun measurableSet_Ioo hstep1
    have hK_int : Integrable K (μ01.prod μ01) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hφ'.1.continuous.continuousOn
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
      have hM_all : ∀ x : ℝ, |deriv φ x| ≤ M := fun x => by
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
        · simpa [Real.norm_eq_abs] using hM x ⟨hx.1.le, hx.2.le⟩
        · rw [isTestFun_zero_outside hφ' hx, abs_zero]; exact hM0
      have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        measurableSet_lt measurable_snd measurable_fst
      have hK_eq : K = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => f0 p.2 * deriv φ p.1) := by
        ext p; by_cases hp : p.2 < p.1 <;> simp [K, hp]
      have hdom : Integrable (fun p : ℝ × ℝ => M * ‖f0 p.2‖) (μ01.prod μ01) :=
        ((hf0_int.integrableOn.norm.const_mul M).comp_snd μ01)
      have hmeas : AEStronglyMeasurable K (μ01.prod μ01) := by
        rw [hK_eq]
        exact ((hf0_int.integrableOn.aestronglyMeasurable.comp_snd (μ := μ01)).mul
          (hφ'.1.continuous.comp continuous_fst).aestronglyMeasurable).indicator hmeas_lt
      refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
      dsimp [K]
      split_ifs
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_all p.1) (abs_nonneg _)
      · rw [abs_zero]
        exact mul_nonneg hM0 (abs_nonneg _)
    rw [hstep1', integral_integral_swap hK_int]
    have hstep2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x in Set.Ioo (0 : ℝ) 1, K (x, r)) = -(f : ℝ → ℝ) r * φ r := by
      intro r hr
      have hrew : (fun x => K (x, r)) = (Set.Ioo r 1).indicator (fun x => f0 r * deriv φ x) := by
        ext x
        by_cases hx : x ∈ Set.Ioo r 1
        · simp [K, hx, hx.1]
        · by_cases hlt : r < x
          · have hx1 : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hx ⟨hlt, h.2⟩
            simp [K, hx, hlt, isTestFun_zero_outside hφ' hx1]
          · simp [K, hx, hlt]
      rw [hrew, setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo r 1 = Set.Ioo r 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨lt_trans hr.1 h.1, h.2⟩, h⟩⟩
      rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (fun t _ => hφ.1.differentiable (by simp) t)
          (hφ'.1.continuous.intervalIntegrable _ _),
        isTestFun_zero_at_one hφ, zero_sub]
      simp [f0, Set.indicator_of_mem hr]
    rw [setIntegral_congr_fun measurableSet_Ioo hstep2]
    have hneg : (fun r => -(f : ℝ → ℝ) r * φ r) = fun r => (-1 : ℝ) * ((f : ℝ → ℝ) r * φ r) := by
      ext r; ring
    rw [hneg, integral_const_mul]
  -- Second antiderivative G₂
  let G₂ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, G₁ s
  have hG₂_deriv : ∀ x : ℝ, HasDerivAt G₂ (G₁ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hG₁_cont.intervalIntegrable _ _)
      (hG₁_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hG₁_cont.continuousAt
  have hG₂_cont : Continuous G₂ := continuous_iff_continuousAt.mpr fun x => (hG₂_deriv x).continuousAt
  have hG₂_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |G₂ x| ≤ ‖f‖ := by
    intro x hx
    dsimp [G₂]
    rw [intervalIntegral.integral_of_le hx.1]
    calc
      |∫ s in Set.Ioc 0 x, G₁ s|
        ≤ ∫ s in Set.Ioc 0 x, |G₁ s| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm G₁
      _ ≤ ∫ _s in Set.Ioc 0 x, ‖f‖ := by
          refine setIntegral_mono_on hG₁_cont.abs.integrableOn_Ioc (integrableOn_const (by simp))
            measurableSet_Ioc fun s hs => hG₁_bd s ⟨hs.1.le, hs.2.trans hx.2⟩
      _ = x * ‖f‖ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hx.1]),
            sub_zero, smul_eq_mul]
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hx.2 (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  let g₂ : L2_01 := ofContinuous G₂ hG₂_cont
  have hg₂_norm : ‖g₂‖ ≤ ‖f‖ := ofContinuous_norm_le G₂ hG₂_cont (norm_nonneg f) hG₂_bd
  have hg₂_wd1 : HasWeakDeriv 1 g₂ g₁ := by
    intro φ hφ
    have hφ' := isTestFun_deriv hφ
    rw [iteratedDeriv_one, pow_one]
    have hL : (∫ x in Set.Ioo (0 : ℝ) 1, (g₂ : ℝ → ℝ) x * deriv φ x) =
        ∫ x in (0 : ℝ)..1, G₂ x * deriv φ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      exact integral_congr_ae ((ofContinuous_coeFn G₂ hG₂_cont).mono fun x hx => by
        dsimp only; dsimp [g₂]; rw [hx])
    have hR : (∫ x in Set.Ioo (0 : ℝ) 1, (g₁ : ℝ → ℝ) x * φ x) =
        ∫ x in (0 : ℝ)..1, G₁ x * φ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      exact integral_congr_ae ((ofContinuous_coeFn G₁ hG₁_cont).mono fun x hx => by
        dsimp only; dsimp [g₁]; rw [hx])
    rw [hL, hR]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := G₂) (v := φ) (u' := G₁) (v' := deriv φ) (a := (0 : ℝ)) (b := 1)
      (fun x _ => hG₂_deriv x) (fun x _ => (hφ.1.differentiable (by simp) x).hasDerivAt)
      (hG₁_cont.intervalIntegrable _ _) (hφ'.1.continuous.intervalIntegrable _ _)
    rw [isTestFun_zero_at_one hφ, isTestFun_zero_at_zero hφ] at hibp
    linarith
  exact ⟨g₁, g₂, hg₁_norm, hg₂_norm, hg₁_wd, hg₂_wd1, hasWeakDeriv_comp hg₂_wd1 hg₁_wd⟩

/-- Completing-the-square lower bound for the $L^2(0, 1)$ norm of an affine function `a + b x`. -/
private lemma affine_slope_le (a b : ℝ) :
    |b| ≤ 4 * ‖ofContinuous (fun x => a + b * x) (by fun_prop)‖ := by
  have hsq : b ^ 2 / 12 ≤ ‖ofContinuous (fun x => a + b * x) (by fun_prop)‖ ^ 2 := by
    rw [l2_norm_sq_eq]
    have hae : (fun x => ((ofContinuous (fun x => a + b * x) (by fun_prop) : ℝ → ℝ) x) ^ 2) =ᵐ[μ01]
        (fun x => (a + b * x) ^ 2) :=
      (ofContinuous_coeFn (fun x => a + b * x) (by fun_prop)).mono fun x hx => by simp [hx]
    rw [integral_congr_ae hae, integral_Ioo_eq_intervalIntegral]
    have hint : (∫ x in (0 : ℝ)..1, (a + b * x) ^ 2) = a ^ 2 + a * b + b ^ 2 / 3 := by
      let P : ℝ → ℝ := fun x => a ^ 2 * x + a * b * x ^ 2 + b ^ 2 * x ^ 3 / 3
      have hP : ∀ x : ℝ, HasDerivAt P ((a + b * x) ^ 2) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => a ^ 2 * t) (a ^ 2) x := by
          simpa using (hasDerivAt_id x).const_mul (a ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => a * b * t ^ 2) (2 * a * b * x) x := by
          refine (((hasDerivAt_id x).pow 2).const_mul (a * b)).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]; ring
        have h3 : HasDerivAt (fun t : ℝ => b ^ 2 * t ^ 3 / 3) (b ^ 2 * x ^ 2) x := by
          refine ((((hasDerivAt_id x).pow 3).const_mul (b ^ 2)).div_const 3).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq]; ring
        refine ((h1.add h2).add h3).congr_deriv ?_; ring
      have hderiv : deriv P = fun x => (a + b * x) ^ 2 := funext fun x => (hP x).deriv
      have hftc := intervalIntegral.integral_deriv_eq_sub (f := P) (a := (0 : ℝ)) (b := 1)
        (fun x _ => (hP x).differentiableAt)
        (by rw [hderiv]; exact (by fun_prop : Continuous fun x : ℝ => (a + b * x) ^ 2).intervalIntegrable _ _)
      rw [hderiv] at hftc
      rw [hftc]; dsimp [P]; ring
    rw [hint]
    have hcomp : a ^ 2 + a * b + b ^ 2 / 3 - b ^ 2 / 12 = (a + b / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a + b / 2)]
  have h16 : b ^ 2 ≤ (4 * ‖ofContinuous (fun x => a + b * x) (by fun_prop)‖) ^ 2 := by
    nlinarith [sq_nonneg b]
  rw [← sq_abs] at h16
  nlinarith [abs_nonneg b, norm_nonneg (ofContinuous (fun x => a + b * x) (by fun_prop))]

/-- 1D elliptic regularity for the variational resolvent: `w_t ∈ X_2` and `t ‖w_t‖_{H^4} ≤ 12 (‖u - w_t‖ + t ‖u‖)`. -/
private lemma resolvent_regularity (u : L2_01) {t : ℝ} (ht : 0 < t) :
    MemX2 (resolvent u t) ∧
    t * normHk 4 (resolvent u t) ≤ 12 * (‖u - resolvent u t‖ + t * ‖u‖) := by
  let w := resolvent u t
  obtain ⟨hwH2_0, hel, _⟩ := resolvent_spec u ht
  let f := u - w
  obtain ⟨g₁, g₂, hg₁_norm, hg₂_norm, hg₁_wd, hg₂_wd1, hg₂_wd2⟩ := double_primitive_exists f
  -- Show ∫ (t • w'' - g₂) φ'' = 0 for all test functions φ
  have hdb : ∀ φ : ℝ → ℝ, IsTestFun φ →
      ∫ x in Set.Ioo (0 : ℝ) 1, ((t • weakDeriv 2 w - g₂ : L2_01) : ℝ → ℝ) x * iteratedDeriv 2 φ x = 0 := by
    intro φ hφ
    have hφ2 := isTestFun_iteratedDeriv hφ 2
    rw [← inner_ofTestFun (t • weakDeriv 2 w - g₂) _ hφ2, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, inner_ofTestFun g₂ _ hφ2, hg₂_wd2 φ hφ]
    have h1 := hel (ofTestFun φ hφ) (memH2_0_ofTestFun hφ)
    have hwdφ2 : weakDeriv 2 (ofTestFun φ hφ) = ofTestFun (iteratedDeriv 2 φ) hφ2 :=
      weakDeriv_eq_of_hasWeakDeriv (ofTestFun_hasWeakDeriv hφ 2)
    rw [hwdφ2, inner_ofTestFun f φ hφ] at h1
    simp only [even_two, Even.neg_pow, one_pow, one_mul]
    linarith
  obtain ⟨a, b, haff_eq⟩ := duBoisReymond2 hdb
  let aff : L2_01 := ofContinuous (fun x => a + b * x) (by fun_prop)
  let b_const : L2_01 := ofContinuous (fun _ => b) continuous_const
  have haff_wd1 : HasWeakDeriv 1 aff b_const := by
    intro φ hφ
    have hφ' := isTestFun_deriv hφ
    rw [iteratedDeriv_one, pow_one]
    have hL : (∫ x in Set.Ioo (0 : ℝ) 1, (aff : ℝ → ℝ) x * deriv φ x) =
        ∫ x in (0 : ℝ)..1, (a + b * x) * deriv φ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      exact integral_congr_ae ((ofContinuous_coeFn (fun x => a + b * x) (by fun_prop)).mono fun x hx => by
        dsimp [aff]; rw [hx])
    have hR : (∫ x in Set.Ioo (0 : ℝ) 1, (b_const : ℝ → ℝ) x * φ x) =
        ∫ x in (0 : ℝ)..1, b * φ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      exact integral_congr_ae ((ofContinuous_coeFn (fun _ => b) continuous_const).mono fun x hx => by
        dsimp [b_const]; rw [hx])
    rw [hL, hR]
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => a + b * t) b x := fun x => by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => a + b * x) (v := φ) (u' := fun _ => b) (v' := deriv φ) (a := (0 : ℝ)) (b := 1)
      (fun x _ => hd x) (fun x _ => (hφ.1.differentiable (by simp) x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _) (hφ'.1.continuous.intervalIntegrable _ _)
    rw [isTestFun_zero_at_one hφ, isTestFun_zero_at_zero hφ] at hibp
    linarith
  have hb_wd1 : HasWeakDeriv 1 b_const 0 := by
    intro φ hφ
    have hφ' := isTestFun_deriv hφ
    rw [iteratedDeriv_one, pow_one]
    have hL : (∫ x in Set.Ioo (0 : ℝ) 1, (b_const : ℝ → ℝ) x * deriv φ x) =
        ∫ x in (0 : ℝ)..1, b * deriv φ x := by
      rw [← integral_Ioo_eq_intervalIntegral]
      exact integral_congr_ae ((ofContinuous_coeFn (fun _ => b) continuous_const).mono fun x hx => by
        dsimp [b_const]; rw [hx])
    have hR : (∫ x in Set.Ioo (0 : ℝ) 1, ((0 : L2_01) : ℝ → ℝ) x * φ x) = 0 := by
      have hae : (fun x => ((0 : L2_01) : ℝ → ℝ) x * φ x) =ᵐ[μ01] fun _ => (0 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 μ01).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae, integral_zero]
    rw [hL, hR, mul_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.1.differentiable (by simp) x)
        (hφ'.1.continuous.intervalIntegrable _ _),
      isTestFun_zero_at_one hφ, isTestFun_zero_at_zero hφ]
    ring
  have haff_wd2 : HasWeakDeriv 2 aff 0 := hasWeakDeriv_comp haff_wd1 hb_wd1
  have hw2_eq : weakDeriv 2 w = t⁻¹ • (g₂ + aff) := by
    have h1 : t • weakDeriv 2 w = g₂ + aff := eq_add_of_sub_eq' haff_eq
    rw [← h1, inv_smul_smul₀ ht.ne']
  have hw_wd2 : HasWeakDeriv 2 w (weakDeriv 2 w) := hasWeakDeriv_weakDeriv (hwH2_0.1 2 le_rfl)
  have hw_wd3 : HasWeakDeriv 3 w (t⁻¹ • (g₁ + b_const)) := by
    have h1 : HasWeakDeriv 1 (weakDeriv 2 w) (t⁻¹ • (g₁ + b_const)) := by
      rw [hw2_eq]
      exact hasWeakDeriv_smul t⁻¹ (hasWeakDeriv_add hg₂_wd1 haff_wd1)
    exact hasWeakDeriv_comp hw_wd2 h1
  have hw_wd4 : HasWeakDeriv 4 w (t⁻¹ • f) := by
    have h1 : HasWeakDeriv 2 (weakDeriv 2 w) (t⁻¹ • f) := by
      rw [hw2_eq]
      simpa using hasWeakDeriv_smul t⁻¹ (hasWeakDeriv_add hg₂_wd2 haff_wd2)
    exact hasWeakDeriv_comp hw_wd2 h1
  have hwH4 : MemHk 4 w := by
    intro j hj
    match j with
    | 0 => exact hwH2_0.1 0 (by omega)
    | 1 => exact hwH2_0.1 1 (by omega)
    | 2 => exact hwH2_0.1 2 (by omega)
    | 3 => exact ⟨t⁻¹ • (g₁ + b_const), hw_wd3⟩
    | 4 => exact ⟨t⁻¹ • f, hw_wd4⟩
    | _ + 5 => omega
  refine ⟨⟨hwH4, hwH2_0⟩, ?_⟩
  -- Norm estimates on each of the 5 derivatives scaled by t
  have hnorm_w : ‖w‖ ≤ ‖u‖ := resolvent_norm_le u ht
  have hnorm_w2 : t * ‖weakDeriv 2 w‖ ≤ ‖f‖ + t * ‖u‖ := by
    have h1 := hel w hwH2_0
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : t * ‖weakDeriv 2 w‖ ^ 2 ≤ ‖f‖ * ‖w‖ := by
      calc t * ‖weakDeriv 2 w‖ ^ 2 = @inner ℝ L2_01 _ f w := h1.symm
        _ ≤ |@inner ℝ L2_01 _ f w| := le_abs_self _
        _ ≤ ‖f‖ * ‖w‖ := abs_real_inner_le_norm f w
    have h3 : (t * ‖weakDeriv 2 w‖) ^ 2 ≤ ‖f‖ * (t * ‖u‖) := by
      calc (t * ‖weakDeriv 2 w‖) ^ 2 = t * (t * ‖weakDeriv 2 w‖ ^ 2) := by ring
        _ ≤ t * (‖f‖ * ‖w‖) := mul_le_mul_of_nonneg_left h2 ht.le
        _ ≤ t * (‖f‖ * ‖u‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg f)) ht.le
        _ = ‖f‖ * (t * ‖u‖) := by ring
    nlinarith [sq_nonneg (‖f‖ - t * ‖u‖), mul_nonneg ht.le (norm_nonneg (weakDeriv 2 w)),
      norm_nonneg f, mul_nonneg ht.le (norm_nonneg u)]
  obtain ⟨hp01, hp12⟩ := poincare_memH2_0 hwH2_0
  have hnorm_w1 : t * ‖weakDeriv 1 w‖ ≤ ‖f‖ + t * ‖u‖ :=
    (mul_le_mul_of_nonneg_left hp12 ht.le).trans hnorm_w2
  have hb_norm : ‖b_const‖ ≤ |b| :=
    ofContinuous_norm_le (fun _ => b) continuous_const (abs_nonneg b) (fun _ _ => le_rfl)
  have haff_norm : ‖aff‖ ≤ t * ‖weakDeriv 2 w‖ + ‖f‖ := by
    dsimp [aff]
    rw [← haff_eq]
    calc ‖t • weakDeriv 2 w - g₂‖ ≤ ‖t • weakDeriv 2 w‖ + ‖g₂‖ := norm_sub_le _ _
      _ = t * ‖weakDeriv 2 w‖ + ‖g₂‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
      _ ≤ t * ‖weakDeriv 2 w‖ + ‖f‖ := by linarith
  have hb_le : |b| ≤ 4 * (t * ‖weakDeriv 2 w‖ + ‖f‖) :=
    (affine_slope_le a b).trans (mul_le_mul_of_nonneg_left haff_norm (by norm_num))
  have hnorm_w3 : t * ‖weakDeriv 3 w‖ ≤ 9 * ‖f‖ + 4 * (t * ‖u‖) := by
    rw [weakDeriv_eq_of_hasWeakDeriv hw_wd3, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    calc ‖g₁ + b_const‖ ≤ ‖g₁‖ + ‖b_const‖ := norm_add_le _ _
      _ ≤ ‖f‖ + |b| := add_le_add hg₁_norm hb_norm
      _ ≤ ‖f‖ + 4 * (t * ‖weakDeriv 2 w‖ + ‖f‖) := by linarith
      _ ≤ ‖f‖ + 4 * ((‖f‖ + t * ‖u‖) + ‖f‖) := by linarith
      _ = 9 * ‖f‖ + 4 * (t * ‖u‖) := by ring
  have hnorm_w4 : t * ‖weakDeriv 4 w‖ = ‖f‖ := by
    rw [weakDeriv_eq_of_hasWeakDeriv hw_wd4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hnorm_w0 : t * ‖weakDeriv 0 w‖ ≤ t * ‖u‖ := by
    rw [weakDeriv_zero_order]; exact mul_le_mul_of_nonneg_left hnorm_w ht.le
  -- Combine all 5 terms: t * normHk 4 w ≤ ∑ t * ‖w^(j)‖ ≤ 12 * (‖f‖ + t * ‖u‖)
  have hsq : (t * normHk 4 w) ^ 2 ≤ (12 * (‖f‖ + t * ‖u‖)) ^ 2 := by
    unfold normHk
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.mul_sum]
    have hrew : (∑ j ∈ Finset.range 5, t ^ 2 * ‖weakDeriv j w‖ ^ 2) =
        (t * ‖weakDeriv 0 w‖) ^ 2 + (t * ‖weakDeriv 1 w‖) ^ 2 + (t * ‖weakDeriv 2 w‖) ^ 2 +
        (t * ‖weakDeriv 3 w‖) ^ 2 + (t * ‖weakDeriv 4 w‖) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hrew]
    have h0sq : (t * ‖weakDeriv 0 w‖) ^ 2 ≤ (t * ‖u‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg ht.le (norm_nonneg (weakDeriv 0 w))]) hnorm_w0
    have h1sq : (t * ‖weakDeriv 1 w‖) ^ 2 ≤ (‖f‖ + t * ‖u‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg ht.le (norm_nonneg (weakDeriv 1 w))]) hnorm_w1
    have h2sq : (t * ‖weakDeriv 2 w‖) ^ 2 ≤ (‖f‖ + t * ‖u‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg ht.le (norm_nonneg (weakDeriv 2 w))]) hnorm_w2
    have h3sq : (t * ‖weakDeriv 3 w‖) ^ 2 ≤ (9 * ‖f‖ + 4 * (t * ‖u‖)) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg ht.le (norm_nonneg (weakDeriv 3 w))]) hnorm_w3
    have h4sq : (t * ‖weakDeriv 4 w‖) ^ 2 = ‖f‖ ^ 2 := by rw [hnorm_w4]
    have hfn : 0 ≤ ‖f‖ := norm_nonneg f
    have htun : 0 ≤ t * ‖u‖ := mul_nonneg ht.le (norm_nonneg u)
    nlinarith
  nlinarith [mul_nonneg ht.le (normHk_nonneg 4 w), norm_nonneg f, mul_nonneg ht.le (norm_nonneg u)]

/-! ### Section 7: Comparison with $K(t, u)$, Dyadic Telescoping, Strong Cauchy, and Main Theorem -/

private lemma peetreK_nonneg (u : L2_01) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ peetreK t u := by
  apply Real.sInf_nonneg
  rintro r ⟨v, _, rfl⟩
  exact add_nonneg (norm_nonneg _) (mul_nonneg ht (normHk_nonneg 4 v))

private lemma peetreK_le_of_memX2 (u : L2_01) {t : ℝ} (ht : 0 ≤ t) {v : L2_01} (hv : MemX2 v) :
    peetreK t u ≤ ‖u - v‖ + t * normHk 4 v := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg ht (normHk_nonneg 4 w))
  · exact ⟨v, hv, rfl⟩

private lemma peetreK_le_norm (u : L2_01) {t : ℝ} (ht : 0 ≤ t) : peetreK t u ≤ ‖u‖ := by
  have h0 : MemX2 0 := ⟨memHk_zero 4, memH2_0_zero⟩
  have h := peetreK_le_of_memX2 u ht h0
  have hn0 : normHk 4 0 = 0 := by
    unfold normHk
    have hw0 : ∀ j : ℕ, weakDeriv j (0 : L2_01) = 0 := fun j =>
      weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_fun j)
    simp [hw0]
  simpa [hn0] using h

private lemma peetreK_le_resolvent (u : L2_01) {t : ℝ} (ht : 0 < t) :
    peetreK t u ≤ 13 * (‖u - resolvent u t‖ + t * ‖u‖) := by
  obtain ⟨hX2, hreg⟩ := resolvent_regularity u ht
  have h := peetreK_le_of_memX2 u ht.le hX2
  linarith [norm_nonneg (u - resolvent u t), mul_nonneg ht.le (norm_nonneg u)]

/-- Integration by parts `⟨v'', φ''⟩ = ⟨v^(4), φ⟩` for `v ∈ H^4(0, 1)` and `φ ∈ H^2_0(0, 1)`. -/
private lemma inner_weakDeriv2_eq_inner_weakDeriv4 {v φ : L2_01}
    (hv : MemHk 4 v) (hφ : MemH2_0 φ) :
    @inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) =
    @inner ℝ L2_01 _ (weakDeriv 4 v) φ := by
  have htest : ∀ ψ : ℝ → ℝ, (hψ : IsTestFun ψ) →
      @inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (ofTestFun ψ hψ)) =
      @inner ℝ L2_01 _ (weakDeriv 4 v) (ofTestFun ψ hψ) := by
    intro ψ hψ
    have hψ2 := isTestFun_iteratedDeriv hψ 2
    have hwdψ2 : weakDeriv 2 (ofTestFun ψ hψ) = ofTestFun (iteratedDeriv 2 ψ) hψ2 :=
      weakDeriv_eq_of_hasWeakDeriv (ofTestFun_hasWeakDeriv hψ 2)
    rw [hwdψ2, inner_ofTestFun (weakDeriv 2 v) _ hψ2, inner_ofTestFun (weakDeriv 4 v) _ hψ]
    have h2 := hasWeakDeriv_weakDeriv (hv 2 (by omega)) (iteratedDeriv 2 ψ) hψ2
    have h4 := hasWeakDeriv_weakDeriv (hv 4 le_rfl) ψ hψ
    rw [iteratedDeriv_iteratedDeriv_eq] at h2
    simp only [even_two, Even.neg_pow, one_pow, one_mul, show (4 : ℕ) = 2 + 2 by rfl] at h2 h4
    have heq4 : (-1 : ℝ) ^ (2 + 2) = 1 := by norm_num
    rw [heq4, one_mul] at h4
    linarith
  have hdiff : ∀ ε : ℝ, 0 < ε →
      |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ| ≤
      (‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖) * ε := by
    intro ε hε
    obtain ⟨ψ, hψ, hlt⟩ := hφ.2 ε hε
    let p := ofTestFun ψ hψ
    have hp2 : MemHk 2 p := memHk_ofTestFun 2 hψ
    have hsplit : @inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ =
        @inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (φ - p)) - @inner ℝ L2_01 _ (weakDeriv 4 v) (φ - p) := by
      rw [weakDeriv_sub_of_memHk (k := 2) (j := 2) le_rfl hφ.1 hp2, inner_sub_right, inner_sub_right,
        htest ψ hψ]
      ring
    rw [hsplit]
    have h1 : |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (φ - p))| ≤
        ‖weakDeriv 2 v‖ * normHk 2 (φ - p) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_weakDeriv_le_normHk (k := 2) (j := 2) le_rfl _) (norm_nonneg _))
    have h0le : ‖φ - p‖ ≤ normHk 2 (φ - p) := by
      simpa [weakDeriv_zero_order] using norm_weakDeriv_le_normHk (k := 2) (j := 0) (by omega) (φ - p)
    have h2 : |@inner ℝ L2_01 _ (weakDeriv 4 v) (φ - p)| ≤
        ‖weakDeriv 4 v‖ * normHk 2 (φ - p) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h0le (norm_nonneg _))
    calc |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (φ - p)) - @inner ℝ L2_01 _ (weakDeriv 4 v) (φ - p)|
      ≤ |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (φ - p))| + |@inner ℝ L2_01 _ (weakDeriv 4 v) (φ - p)| :=
        abs_sub _ _
      _ ≤ (‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖) * normHk 2 (φ - p) := by linarith
      _ ≤ (‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖) * ε :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have hle0 : |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ| ≤ 0 := by
    by_contra hgt; push Not at hgt
    let M := ‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖ + 1
    have hM : 0 < M := by positivity
    have h := hdiff (|@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ| / (2 * M))
      (div_pos hgt (by positivity))
    have hltM : ‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖ < 2 * M := by dsimp [M]; linarith
    have : (‖weakDeriv 2 v‖ + ‖weakDeriv 4 v‖) *
        (|@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ| / (2 * M)) <
        |@inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 φ) - @inner ℝ L2_01 _ (weakDeriv 4 v) φ| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
      nlinarith
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Lower bound `‖u - w_t‖ ≤ 2 K(t, u)` for all `t > 0`. -/
private lemma resolvent_le_two_peetreK (u : L2_01) {t : ℝ} (ht : 0 < t) :
    ‖u - resolvent u t‖ ≤ 2 * peetreK t u := by
  let w := resolvent u t
  obtain ⟨hw, hel, _⟩ := resolvent_spec u ht
  have hbound : ∀ v : L2_01, MemX2 v → ‖u - w‖ ≤ 2 * (‖u - v‖ + t * normHk 4 v) := by
    intro v hv
    have hsub_mem : MemH2_0 (w - v) := memH2_0_sub hw hv.2
    have h1 := hel (w - v) hsub_mem
    have h2 : t * @inner ℝ L2_01 _ (weakDeriv 2 v) (weakDeriv 2 (w - v)) =
        t * @inner ℝ L2_01 _ (weakDeriv 4 v) (w - v) := by
      rw [inner_weakDeriv2_eq_inner_weakDeriv4 hv.1 hsub_mem]
    have hwd_sub : weakDeriv 2 (w - v) = weakDeriv 2 w - weakDeriv 2 v :=
      weakDeriv_sub_of_memHk (k := 2) (j := 2) le_rfl hw.1 hv.2.1
    have h3 : ‖w - v‖ ^ 2 + t * ‖weakDeriv 2 (w - v)‖ ^ 2 =
        @inner ℝ L2_01 _ (u - v) (w - v) - t * @inner ℝ L2_01 _ (weakDeriv 4 v) (w - v) := by
      have hdecomp : u - w = (u - v) - (w - v) := by abel
      rw [hdecomp, inner_sub_left, real_inner_self_eq_norm_sq] at h1
      have hdecomp2 : weakDeriv 2 w = weakDeriv 2 (w - v) + weakDeriv 2 v := by
        rw [hwd_sub]; abel
      rw [hdecomp2, inner_add_left, real_inner_self_eq_norm_sq, mul_add, h2] at h1
      linarith
    have hle_sq : ‖w - v‖ ^ 2 ≤ (‖u - v‖ + t * ‖weakDeriv 4 v‖) * ‖w - v‖ := by
      have hnonneg : 0 ≤ t * ‖weakDeriv 2 (w - v)‖ ^ 2 := by positivity
      have hcs1 : @inner ℝ L2_01 _ (u - v) (w - v) ≤ ‖u - v‖ * ‖w - v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hcs2 : -@inner ℝ L2_01 _ (weakDeriv 4 v) (w - v) ≤ ‖weakDeriv 4 v‖ * ‖w - v‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hcs3 : -(t * @inner ℝ L2_01 _ (weakDeriv 4 v) (w - v)) ≤ t * (‖weakDeriv 4 v‖ * ‖w - v‖) := by
        have := mul_le_mul_of_nonneg_left hcs2 ht.le
        linarith
      linarith
    have hwv_le : ‖w - v‖ ≤ ‖u - v‖ + t * ‖weakDeriv 4 v‖ := by
      by_cases h0 : ‖w - v‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖w - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖w - v‖ := by
      have heq : u - w = (u - v) - (w - v) := by abel
      rw [heq]; exact norm_sub_le _ _
    have h4 : ‖weakDeriv 4 v‖ ≤ normHk 4 v := norm_weakDeriv_le_normHk (k := 4) (j := 4) le_rfl v
    have : t * ‖weakDeriv 4 v‖ ≤ t * normHk 4 v := mul_le_mul_of_nonneg_left h4 ht.le
    linarith [norm_nonneg (u - v), mul_nonneg ht.le (normHk_nonneg 4 v)]
  have hle : ‖u - w‖ / 2 ≤ peetreK t u := by
    apply le_csInf
    · exact ⟨‖u - 0‖ + t * normHk 4 0, 0, ⟨memHk_zero 4, memH2_0_zero⟩, rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      linarith [hbound v hv]
  linarith

/-- Variational energy $F(t) = t^{-1} \|u - w_t\|^2 + \|w_t''\|^2$. -/
private noncomputable def energyF (u : L2_01) (t : ℝ) : ℝ :=
  t⁻¹ * ‖u - resolvent u t‖ ^ 2 + ‖weakDeriv 2 (resolvent u t)‖ ^ 2

private lemma energyF_nonneg (u : L2_01) {t : ℝ} (ht : 0 < t) : 0 ≤ energyF u t := by
  unfold energyF; positivity

private lemma energyF_le_div (u : L2_01) {t : ℝ} (ht : 0 < t) :
    energyF u t ≤ t⁻¹ * ‖u‖ ^ 2 := by
  obtain ⟨_, _, hmin⟩ := resolvent_spec u ht
  have h0 := hmin 0 memH2_0_zero
  have hw0 : weakDeriv 2 (0 : L2_01) = 0 := weakDeriv_eq_of_hasWeakDeriv (hasWeakDeriv_zero_fun 2)
  rw [sub_zero, hw0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0
  unfold energyF
  have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr ht.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  exact hmul

private lemma energyF_le_of_memH2_0 {u : L2_01} (hu : MemH2_0 u) {t : ℝ} (ht : 0 < t) :
    energyF u t ≤ ‖weakDeriv 2 u‖ ^ 2 := by
  obtain ⟨_, _, hmin⟩ := resolvent_spec u ht
  have h := hmin u hu
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h
  unfold energyF
  have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  exact hmul

/-- Exact algebraic two-sided telescoping inequality for `energyF` and monotonicity of `‖u - w_t‖`. -/
private lemma energyF_telescoping (u : L2_01) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (s⁻¹ - t⁻¹) * ‖u - resolvent u s‖ ^ 2 ≤ energyF u s - energyF u t ∧
    energyF u s - energyF u t ≤ (s⁻¹ - t⁻¹) * ‖u - resolvent u t‖ ^ 2 ∧
    ‖u - resolvent u s‖ ≤ ‖u - resolvent u t‖ := by
  have ht : 0 < t := lt_trans hs hst
  obtain ⟨hws, _, hmins⟩ := resolvent_spec u hs
  obtain ⟨hwt, _, hmint⟩ := resolvent_spec u ht
  have h1 : energyF u t ≤ t⁻¹ * ‖u - resolvent u s‖ ^ 2 + ‖weakDeriv 2 (resolvent u s)‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hmint (resolvent u s) hws) (inv_nonneg.mpr ht.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h
    exact h
  have h2 : energyF u s ≤ s⁻¹ * ‖u - resolvent u t‖ ^ 2 + ‖weakDeriv 2 (resolvent u t)‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hmins (resolvent u t) hwt) (inv_nonneg.mpr hs.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at h
    exact h
  have hlow : (s⁻¹ - t⁻¹) * ‖u - resolvent u s‖ ^ 2 ≤ energyF u s - energyF u t := by
    unfold energyF at h1 ⊢; linarith
  have hhigh : energyF u s - energyF u t ≤ (s⁻¹ - t⁻¹) * ‖u - resolvent u t‖ ^ 2 := by
    unfold energyF at h2 ⊢; linarith
  have hdiff_pos : 0 < s⁻¹ - t⁻¹ := sub_pos.mpr (inv_strictAnti₀ hs hst)
  have hsq : ‖u - resolvent u s‖ ^ 2 ≤ ‖u - resolvent u t‖ ^ 2 := by nlinarith
  have hmono : ‖u - resolvent u s‖ ≤ ‖u - resolvent u t‖ := by
    nlinarith [norm_nonneg (u - resolvent u s), norm_nonneg (u - resolvent u t)]
  exact ⟨hlow, hhigh, hmono⟩

private lemma norm_sub_resolvent_mono (u : L2_01) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖u - resolvent u s‖ ≤ ‖u - resolvent u t‖ := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (energyF_telescoping u hs hlt).2.2

/-- Strong Cauchy identity for `w_t''` as `t ↓ 0`: `‖w_s'' - w_t''‖² ≤ ‖w_s''‖² - ‖w_t''‖²`. -/
private lemma resolvent_cauchy_ineq (u : L2_01) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)‖ ^ 2 ≤
    ‖weakDeriv 2 (resolvent u s)‖ ^ 2 - ‖weakDeriv 2 (resolvent u t)‖ ^ 2 := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have ht : 0 < t := lt_trans hs hlt
    obtain ⟨hws, hels, _⟩ := resolvent_spec u hs
    obtain ⟨hwt, helt, _⟩ := resolvent_spec u ht
    have hdiff_mem := memH2_0_sub hws hwt
    have h1 := hels (resolvent u s - resolvent u t) hdiff_mem
    have h2 := helt (resolvent u s - resolvent u t) hdiff_mem
    have hwd_sub : weakDeriv 2 (resolvent u s - resolvent u t) =
        weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t) :=
      weakDeriv_sub_of_memHk (k := 2) (j := 2) le_rfl hws.1 hwt.1
    rw [hwd_sub] at h1 h2
    -- Subtract h1 from h2: ‖w_s - w_t‖^2 + s ‖w_s'' - w_t''‖^2 = (t - s) ⟨w_t'', w_s'' - w_t''⟩
    have hsub_u : (u - resolvent u t) - (u - resolvent u s) = resolvent u s - resolvent u t := by abel
    have hdiff_eq :
        ‖resolvent u s - resolvent u t‖ ^ 2 +
        s * ‖weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)‖ ^ 2 =
        (t - s) * @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u t))
          (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) := by
      have hL : @inner ℝ L2_01 _ (u - resolvent u t) (resolvent u s - resolvent u t) -
          @inner ℝ L2_01 _ (u - resolvent u s) (resolvent u s - resolvent u t) =
          ‖resolvent u s - resolvent u t‖ ^ 2 := by
        rw [← inner_sub_left, hsub_u, real_inner_self_eq_norm_sq]
      have hR : s * @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u s))
            (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) -
          s * @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u t))
            (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) =
          s * ‖weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)‖ ^ 2 := by
        rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hinner_nonneg : 0 ≤ @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u t))
        (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) := by
      have hts : 0 < t - s := sub_pos.mpr hlt
      have hnn : 0 ≤ ‖resolvent u s - resolvent u t‖ ^ 2 +
          s * ‖weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)‖ ^ 2 := by positivity
      nlinarith
    -- Expand ‖w_s''‖² - ‖w_t''‖² = ‖w_s'' - w_t''‖² + 2 ⟨w_t'', w_s'' - w_t''⟩
    have hexp : ‖weakDeriv 2 (resolvent u s)‖ ^ 2 =
        ‖weakDeriv 2 (resolvent u t)‖ ^ 2 +
        ‖weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)‖ ^ 2 +
        2 * @inner ℝ L2_01 _ (weakDeriv 2 (resolvent u t))
          (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) := by
      have heq : weakDeriv 2 (resolvent u s) =
          weakDeriv 2 (resolvent u t) + (weakDeriv 2 (resolvent u s) - weakDeriv 2 (resolvent u t)) := by abel
      conv_lhs => rw [heq]
      rw [norm_add_sq_real]
      ring
    linarith

/-- Simplify the interpolation integrand `(t ^ (-1/2) * K)^2 / t = K^2 / t^2` for `t > 0`. -/
private lemma interp_integrand_eq {t : ℝ} (ht : 0 < t) (K : ℝ) :
    (t ^ (-(1 / 2 : ℝ)) * K) ^ 2 / t = K ^ 2 / t ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [ht.ne']

/-- Exact Lebesgue integral of `c / t^2` on `Ioc a b` for `0 < a ≤ b` and `c ≥ 0`. -/
private lemma lintegral_const_div_sq_Ioc {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    (∫⁻ t in Set.Ioc a b, ENNReal.ofReal (c / t ^ 2)) = ENNReal.ofReal (c * (a⁻¹ - b⁻¹)) := by
  have hcont : ContinuousOn (fun t : ℝ => c / t ^ 2) (Set.Icc a b) := by
    refine ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn fun t ht => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ => c / t ^ 2) (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => div_nonneg hc (sq_nonneg t))]
  congr 1
  rw [← intervalIntegral.integral_of_le hab]
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(c / x)) (c / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h2 := (h1.const_mul c).neg
    refine h2.congr_deriv ?_
    field_simp [ht0]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hab)
  rw [hftc]
  ring

private lemma lintegral_const_div_sq_Ioi {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (c / t ^ 2)) = ENNReal.ofReal c := by
  have hunion : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      refine ⟨Nat.ceil t - 2, ?_, ?_⟩
      · have h2 : 2 ≤ Nat.ceil t := by
          have : (1 : ℝ) < (Nat.ceil t : ℝ) := lt_of_lt_of_le ht (Nat.le_ceil t)
          have : 1 < Nat.ceil t := by exact_mod_cast this
          omega
        have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)
        have hcast : ((Nat.ceil t - 2 : ℕ) : ℝ) = (Nat.ceil t : ℝ) - 2 := by
          rw [Nat.cast_sub h2]; norm_num
        rw [hcast]; linarith
      · have h2 : 2 ≤ Nat.ceil t := by
          have : (1 : ℝ) < (Nat.ceil t : ℝ) := lt_of_lt_of_le ht (Nat.le_ceil t)
          have : 1 < Nat.ceil t := by exact_mod_cast this
          omega
        have hcast : ((Nat.ceil t - 2 : ℕ) : ℝ) = (Nat.ceil t : ℝ) - 2 := by
          rw [Nat.cast_sub h2]; norm_num
        rw [hcast]
        linarith [Nat.le_ceil t]
    · rintro ⟨n, h1, _⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro t hm hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hm.2, hn.1]
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [hn.2, hm.1]
  rw [hunion, lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
  have hterm : ∀ n : ℕ, (∫⁻ t in Set.Ioc ((n : ℝ) + 1) ((n : ℝ) + 2), ENNReal.ofReal (c / t ^ 2)) =
      ENNReal.ofReal (c * (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹)) := fun n =>
    lintegral_const_div_sq_Ioc (by positivity) (by linarith) hc
  simp_rw [hterm]
  rw [ENNReal.tsum_eq_iSup_nat]
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, ENNReal.ofReal (c * (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹))) =
      ENNReal.ofReal (c * (1 - ((N : ℝ) + 1)⁻¹)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add]
      · congr 1; push_cast; ring
      · exact mul_nonneg hc (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      · exact mul_nonneg hc (sub_nonneg.mpr (inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by linarith)))
  simp_rw [hpart]
  have hsup_ne_top : (⨆ k : ℕ, ENNReal.ofReal (c * (1 - ((k : ℝ) + 1)⁻¹))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c)) (iSup_le fun k => ENNReal.ofReal_le_ofReal (by
      have : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
      nlinarith))
  apply le_antisymm
  · refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    nlinarith
  · rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
    have h1 : c * (1 - ((N : ℝ) + 1)⁻¹) ≤ (⨆ k : ℕ, ENNReal.ofReal (c * (1 - ((k : ℝ) + 1)⁻¹))).toReal := by
      rw [← ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]))))]
      exact ENNReal.toReal_mono hsup_ne_top (le_iSup (fun k : ℕ => ENNReal.ofReal (c * (1 - ((k : ℝ) + 1)⁻¹))) N)
    have h2 : c * ((N : ℝ) + 1)⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hN
      nlinarith
    linarith

/-- Direction 1: Every `u ∈ H^2_0(0, 1)` lies in `(X_0, X_2)_{1/2, 2}` with `interpNorm u ≤ 26 ‖u‖_{H^2}`. -/
private lemma interpNorm_le_of_memH2_0 {u : L2_01} (hu : MemH2_0 u) :
    interpNorm u ≤ ENNReal.ofReal (26 * normHk 2 u) := by
  unfold interpNorm
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht => by rcases le_or_gt t 1 with h | h; exact Or.inl ⟨ht, h⟩; exact Or.inr h,
      fun h => h.elim (fun h1 => h1.1) (fun h2 => by linarith)⟩
  have hdisj01 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro t h1 h2; rw [Set.mem_Ioi] at h2; linarith [h1.2]
  have hrew_int : ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ Set.Ioi (0 : ℝ) →
      (∫⁻ t in s, ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t)) =
      ∫⁻ t in s, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2) := by
    intro s hs hsub
    exact setLIntegral_congr_fun hs fun t ht => by rw [interp_integrand_eq (hsub ht)]
  rw [hrew_int measurableSet_Ioi subset_rfl, hsplit, lintegral_union measurableSet_Ioi hdisj01]
  -- Bound on Ioi 1: peetreK t u ≤ ‖u‖
  have hIoi1 : (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) ≤
      ENNReal.ofReal (‖u‖ ^ 2) := by
    calc
      (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2))
        ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (‖u‖ ^ 2 / t ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
          have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
          have hK0 : 0 ≤ peetreK t u := peetreK_nonneg u (by linarith)
          have hK1 : peetreK t u ≤ ‖u‖ := peetreK_le_norm u (by linarith)
          exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hK1) (sq_nonneg t)
      _ = ENNReal.ofReal (‖u‖ ^ 2) := lintegral_const_div_sq_Ioi (sq_nonneg _)
  -- Bound on Ioc 0 1 via dyadic union ⋃ n : ℕ, Ioc (2^(-(n+1))) (2^(-n))
  let D : ℕ → Set ℝ := fun n => Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))
  have hD_union : Set.Ioc (0 : ℝ) 1 = ⋃ n : ℕ, D n := by
    ext t; simp only [Set.mem_Ioc, Set.mem_iUnion, D]
    constructor
    · intro ⟨ht0, ht1⟩
      -- Pick n = Nat.floor (-Real.logb 2 t) or using archimedean property on 1 / t ≥ 1
      have hinv : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
      obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
      -- Smallest n with 2^n ≥ t⁻¹? Even simpler: let n be the largest nat with (2 : ℝ) ^ n ≤ t⁻¹?
      -- Wait: 2 ^ (-(n+1)) < t ≤ 2 ^ (-n)  ↔  2^n ≤ t⁻¹ < 2^(n+1)!
      have hpow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ j ihj =>
          rw [pow_succ]; push_cast
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
      have hN2 : t⁻¹ < (2 : ℝ) ^ N := lt_of_lt_of_le hN (hpow N)
      have hex : ∃ n : ℕ, (2 : ℝ) ^ n ≤ t⁻¹ ∧ t⁻¹ < (2 : ℝ) ^ (n + 1) := by
        clear hN
        induction N with
        | zero => exfalso; norm_num at hN2; linarith
        | succ k ih =>
          by_cases hlt : t⁻¹ < (2 : ℝ) ^ k
          · exact ih hlt
          · push Not at hlt
            exact ⟨k, hlt, hN2⟩
      obtain ⟨n, h1, h2⟩ := hex
      refine ⟨n, ?_, ?_⟩
      · rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          inv_lt_comm₀ (by positivity) ht0]
        exact h2
      · rw [zpow_neg, zpow_natCast]
        have hmul := mul_le_mul_of_nonneg_right h1 ht0.le
        rw [inv_mul_cancel₀ ht0.ne'] at hmul
        calc t = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * t) := by
              field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = ((2 : ℝ) ^ n)⁻¹ := mul_one _
    · rintro ⟨n, h1, h2⟩
      refine ⟨lt_trans (by positivity) h1, h2.trans ?_⟩
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro t hm hn
    dsimp [D] at hm hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : -(n : ℤ) ≤ -(m + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith [hm.1, hn.2]
    · have hle : -(m : ℤ) ≤ -(n + 1 : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith [hn.1, hm.2]
  have hIoc01 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) ≤
      ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2 + 338 * ‖u‖ ^ 2) := by
    -- Pointwise bound: peetreK t u ^ 2 / t^2 ≤ 338 * (‖u - w_t‖^2 / t^2) + 338 * ‖u‖^2
    have hpt : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) ≤
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2))) +
        (∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (338 * ‖u‖ ^ 2)) := by
      have h1 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2)) + ENNReal.ofReal (338 * ‖u‖ ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hK0 : 0 ≤ peetreK t u := peetreK_nonneg u ht.1.le
        have hKr := peetreK_le_resolvent u ht.1
        have hKsq : peetreK t u ^ 2 ≤ 338 * (‖u - resolvent u t‖ ^ 2 + (t * ‖u‖) ^ 2) := by
          have hsq1 : peetreK t u ^ 2 ≤ (13 * (‖u - resolvent u t‖ + t * ‖u‖)) ^ 2 :=
            sq_le_sq' (by linarith) hKr
          nlinarith [sq_nonneg (‖u - resolvent u t‖ - t * ‖u‖)]
        have hdiv := div_le_div_of_nonneg_right hKsq (sq_nonneg t)
        have heq : 338 * (‖u - resolvent u t‖ ^ 2 + (t * ‖u‖) ^ 2) / t ^ 2 =
            338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2) + 338 * ‖u‖ ^ 2 := by
          field_simp [ht.1.ne']
          try ring
        linarith
      refine h1.trans ?_
      rw [lintegral_add_right _ measurable_const]
    have hconst : (∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (338 * ‖u‖ ^ 2)) =
        ENNReal.ofReal (338 * ‖u‖ ^ 2) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    -- Bound the main term via dyadic union hD_union + telescoping energyF
    have hmain : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2))) ≤
        ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2) := by
      rw [hD_union, lintegral_iUnion (fun _ => measurableSet_Ioc) hD_disj, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      have hterm : ∀ n : ℕ,
          (∫⁻ t in D n, ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2))) ≤
          ENNReal.ofReal (676 * (energyF u ((2 : ℝ) ^ (-(n : ℤ))) - energyF u ((2 : ℝ) ^ (1 - (n : ℤ))))) := by
        intro n
        let a : ℝ := (2 : ℝ) ^ (-(n + 1 : ℤ))
        let b : ℝ := (2 : ℝ) ^ (-(n : ℤ))
        let c_hi : ℝ := (2 : ℝ) ^ (1 - (n : ℤ))
        have ha : 0 < a := by positivity
        have hb : 0 < b := by positivity
        have hab : a ≤ b := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hbc : b < c_hi := zpow_lt_zpow_right₀ (by norm_num) (by omega)
        have h1 : (∫⁻ t in D n, ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2))) ≤
            ∫⁻ t in Set.Ioc a b, ENNReal.ofReal ((338 * ‖u - resolvent u b‖ ^ 2) / t ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
          have hmono := norm_sub_resolvent_mono u (lt_trans ha ht.1) ht.2
          have hsq : ‖u - resolvent u t‖ ^ 2 ≤ ‖u - resolvent u b‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (u - resolvent u t)]) hmono
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (sq_nonneg t)) (by norm_num)
        rw [lintegral_const_div_sq_Ioc ha hab (by positivity)] at h1
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have htel := (energyF_telescoping u hb hbc).1
        have hratio : a⁻¹ - b⁻¹ = 2 * (b⁻¹ - c_hi⁻¹) := by
          dsimp [a, b, c_hi]
          rw [← zpow_neg, ← zpow_neg, ← zpow_neg,
            show -(-(n + 1 : ℤ)) = (n : ℤ) + 1 by omega,
            show -(-(n : ℤ)) = (n : ℤ) by omega,
            show -(1 - (n : ℤ)) = (n : ℤ) - 1 by omega]
          have h2a : (2 : ℝ) ^ ((n : ℤ) + 1) = 2 * (2 : ℝ) ^ (n : ℤ) := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          have h2c : (2 : ℝ) ^ (n : ℤ) = 2 * (2 : ℝ) ^ ((n : ℤ) - 1) := by
            have := zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) ((n : ℤ) - 1)
            rw [sub_add_cancel] at this; linarith
          linarith
        nlinarith
      calc (∑ n ∈ Finset.range N, ∫⁻ t in D n, ENNReal.ofReal (338 * (‖u - resolvent u t‖ ^ 2 / t ^ 2)))
        ≤ ∑ n ∈ Finset.range N,
            ENNReal.ofReal (676 * (energyF u ((2 : ℝ) ^ (-(n : ℤ))) - energyF u ((2 : ℝ) ^ (1 - (n : ℤ))))) :=
          Finset.sum_le_sum fun n _ => hterm n
        _ = ENNReal.ofReal (∑ n ∈ Finset.range N,
              676 * (energyF u ((2 : ℝ) ^ (-(n : ℤ))) - energyF u ((2 : ℝ) ^ (1 - (n : ℤ))))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro n _
          have hlt : (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
          have htel := (energyF_telescoping u (by positivity) hlt).1
          have hdiff_nn : 0 ≤ ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ - ((2 : ℝ) ^ (1 - (n : ℤ)))⁻¹ :=
            sub_nonneg.mpr (inv_anti₀ (by positivity) hlt.le)
          nlinarith [sq_nonneg ‖u - resolvent u ((2 : ℝ) ^ (-(n : ℤ)))‖]
        _ ≤ ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htele : ∀ K : ℕ,
              (∑ n ∈ Finset.range K,
                (energyF u ((2 : ℝ) ^ (-(n : ℤ))) - energyF u ((2 : ℝ) ^ (1 - (n : ℤ))))) ≤
              ‖weakDeriv 2 u‖ ^ 2 := by
            intro K
            cases K with
            | zero => simp
            | succ M =>
              have hsum : (∑ n ∈ Finset.range (M + 1),
                  (energyF u ((2 : ℝ) ^ (-(n : ℤ))) - energyF u ((2 : ℝ) ^ (1 - (n : ℤ))))) =
                  energyF u ((2 : ℝ) ^ (-(M : ℤ))) - energyF u ((2 : ℝ) ^ (1 : ℤ)) := by
                induction M with
                | zero => simp
                | succ k ih =>
                  rw [Finset.sum_range_succ, ih]
                  have heq : 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by omega
                  rw [heq]
                  ring
              rw [hsum]
              have h1 := energyF_le_of_memH2_0 hu (t := (2 : ℝ) ^ (-(M : ℤ))) (by positivity)
              have h2 := energyF_nonneg u (t := (2 : ℝ) ^ (1 : ℤ)) (by positivity)
              linarith
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (htele N) (by norm_num)
    calc
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2))
        ≤ ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2) + ENNReal.ofReal (338 * ‖u‖ ^ 2) := by
          rw [← hconst]; exact hpt.trans (add_le_add hmain le_rfl)
      _ = ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2 + 338 * ‖u‖ ^ 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  -- Combine Ioc 0 1 and Ioi 1 bounds and take square root
  have htotal : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) +
      (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) ≤
      ENNReal.ofReal ((26 * normHk 2 u) ^ 2) := by
    calc _ ≤ ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2 + 338 * ‖u‖ ^ 2) + ENNReal.ofReal (‖u‖ ^ 2) :=
        add_le_add hIoc01 hIoi1
      _ = ENNReal.ofReal (676 * ‖weakDeriv 2 u‖ ^ 2 + 339 * ‖u‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal ((26 * normHk 2 u) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold normHk
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, weakDeriv_zero_order]
        nlinarith [sq_nonneg ‖weakDeriv 1 u‖, sq_nonneg ‖u‖]
  calc ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2)) +
        (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (peetreK t u ^ 2 / t ^ 2))) ^ (1 / 2 : ℝ)
    ≤ (ENNReal.ofReal ((26 * normHk 2 u) ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow htotal (by norm_num)
    _ = ENNReal.ofReal (26 * normHk 2 u) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (by norm_num) (normHk_nonneg 2 u))]

/-- Direction 2: Every `u ∈ (X_0, X_2)_{1/2, 2}` lies in `H^2_0(0, 1)` with `(1/5) ‖u‖_{H^2} ≤ interpNorm u`. -/
private lemma memH2_0_and_le_interpNorm_of_memInterp {u : L2_01} (hu : MemInterp u) :
    MemH2_0 u ∧ ENNReal.ofReal ((1 / 5 : ℝ) * normHk 2 u) ≤ interpNorm u := by
  let J : ENNReal := ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t)
  have hJ_lt_top : J < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have : interpNorm u = ⊤ := by
      unfold interpNorm
      change J ^ (1 / 2 : ℝ) = ⊤
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
    exact (ne_of_lt hu) this
  let I : ℝ := J.toReal
  have hI_nonneg : 0 ≤ I := ENNReal.toReal_nonneg
  have hJ_eq : J = ENNReal.ofReal I := (ENNReal.ofReal_toReal hJ_lt_top.ne).symm
  -- Step 1: Bound F(2^(-N)) - F(2^M) ≤ 8 * I for all N, M : ℕ via dyadic telescoping
  have hF_diff_le : ∀ N M : ℕ,
      energyF u ((2 : ℝ) ^ (-(N : ℤ))) - energyF u ((2 : ℝ) ^ (M : ℤ)) ≤ 8 * I := by
    intro N M
    let k0 : ℕ → ℤ := fun j => (j : ℤ) - (N : ℤ)
    -- Bound each dyadic step F(2^k) - F(2^(k+1)) ≤ 8 * ∫_{2^(k+1)}^{2^(k+2)} K(t,u)^2 / t^2 dt
    have hstep : ∀ k : ℤ,
        ENNReal.ofReal (energyF u ((2 : ℝ) ^ k) - energyF u ((2 : ℝ) ^ (k + 1))) ≤
        8 * ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)),
          ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) := by
      intro k
      let a : ℝ := (2 : ℝ) ^ k
      let b : ℝ := (2 : ℝ) ^ (k + 1)
      let c : ℝ := (2 : ℝ) ^ (k + 2)
      have ha : 0 < a := by positivity
      have hb : 0 < b := by positivity
      have hab : a < b := zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hbc : b ≤ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have htel := (energyF_telescoping u ha hab).2.1
      have hratio : a⁻¹ - b⁻¹ = 2 * (b⁻¹ - c⁻¹) := by
        dsimp [a, b, c]
        rw [← zpow_neg, ← zpow_neg, ← zpow_neg]
        have h1 : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
          have := zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (-(k + 1))
          rw [show -(k + 1) + 1 = -k by omega] at this; linarith
        have h2 : (2 : ℝ) ^ (-(k + 1)) = 2 * (2 : ℝ) ^ (-(k + 2)) := by
          have := zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (-(k + 2))
          rw [show -(k + 2) + 1 = -(k + 1) by omega] at this; linarith
        linarith
      have hle1 : energyF u a - energyF u b ≤ 8 * ((‖u - resolvent u b‖ ^ 2 / 4) * (b⁻¹ - c⁻¹)) := by
        nlinarith
      have hint_low : ENNReal.ofReal ((‖u - resolvent u b‖ ^ 2 / 4) * (b⁻¹ - c⁻¹)) ≤
          ∫⁻ t in Set.Ioc b c, ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) := by
        rw [← lintegral_const_div_sq_Ioc hb hbc (by positivity)]
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht_pos : 0 < t := lt_trans hb ht.1
        rw [interp_integrand_eq ht_pos]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg t))
        have h1 : ‖u - resolvent u b‖ ≤ ‖u - resolvent u t‖ := norm_sub_resolvent_mono u hb ht.1.le
        have h2 : ‖u - resolvent u t‖ ≤ 2 * peetreK t u := resolvent_le_two_peetreK u ht_pos
        have h3 : ‖u - resolvent u b‖ ≤ 2 * peetreK t u := h1.trans h2
        have h4 : ‖u - resolvent u b‖ ^ 2 ≤ (2 * peetreK t u) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (u - resolvent u b)]) h3
        linarith
      calc ENNReal.ofReal (energyF u a - energyF u b)
        ≤ ENNReal.ofReal (8 * ((‖u - resolvent u b‖ ^ 2 / 4) * (b⁻¹ - c⁻¹))) := ENNReal.ofReal_le_ofReal hle1
        _ = 8 * ENNReal.ofReal ((‖u - resolvent u b‖ ^ 2 / 4) * (b⁻¹ - c⁻¹)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ 8 * ∫⁻ t in Set.Ioc b c, ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) := by
          gcongr
    -- Sum from j = 0 to N + M - 1
    let S : ℕ → Set ℝ := fun j => Set.Ioc ((2 : ℝ) ^ (k0 j + 1)) ((2 : ℝ) ^ (k0 j + 2))
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hne
      rw [Function.onFun, Set.disjoint_left]
      intro t hi hj
      dsimp [S, k0] at hi hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (i : ℤ) - N + 2 ≤ (j : ℤ) - N + 1 := by omega
        have hpow : (2 : ℝ) ^ ((i : ℤ) - N + 2) ≤ (2 : ℝ) ^ ((j : ℤ) - N + 1) :=
          zpow_le_zpow_right₀ (by norm_num) hle
        linarith [hi.2, hj.1]
      · have hle : (j : ℤ) - N + 2 ≤ (i : ℤ) - N + 1 := by omega
        have hpow : (2 : ℝ) ^ ((j : ℤ) - N + 2) ≤ (2 : ℝ) ^ ((i : ℤ) - N + 1) :=
          zpow_le_zpow_right₀ (by norm_num) hle
        linarith [hj.2, hi.1]
    have htele : (∑ j ∈ Finset.range (N + M),
        (energyF u ((2 : ℝ) ^ (k0 j)) - energyF u ((2 : ℝ) ^ (k0 j + 1)))) =
        energyF u ((2 : ℝ) ^ (-(N : ℤ))) - energyF u ((2 : ℝ) ^ (M : ℤ)) := by
      have hgen : ∀ K : ℕ, (∑ j ∈ Finset.range K,
          (energyF u ((2 : ℝ) ^ (k0 j)) - energyF u ((2 : ℝ) ^ (k0 j + 1)))) =
          energyF u ((2 : ℝ) ^ (-(N : ℤ))) - energyF u ((2 : ℝ) ^ ((K : ℤ) - (N : ℤ))) := by
        intro K
        induction K with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [k0]
          have h1 : (m : ℤ) - (N : ℤ) + 1 = (m : ℤ) + 1 - (N : ℤ) := by ring
          rw [h1]
          linarith
      rw [hgen (N + M)]
      congr 2; push_cast; ring
    have hsum_enn :
        ENNReal.ofReal (energyF u ((2 : ℝ) ^ (-(N : ℤ))) - energyF u ((2 : ℝ) ^ (M : ℤ))) ≤
        ENNReal.ofReal (8 * I) := by
      rw [← htele, ENNReal.ofReal_sum_of_nonneg]
      · calc (∑ j ∈ Finset.range (N + M),
            ENNReal.ofReal (energyF u ((2 : ℝ) ^ (k0 j)) - energyF u ((2 : ℝ) ^ (k0 j + 1))))
          ≤ ∑ j ∈ Finset.range (N + M), 8 * ∫⁻ t in S j,
              ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) :=
            Finset.sum_le_sum fun j _ => hstep (k0 j)
          _ = 8 * ∑ j ∈ Finset.range (N + M), ∫⁻ t in S j,
              ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) :=
            (Finset.mul_sum _ _ _).symm
          _ = 8 * ∫⁻ t in ⋃ j ∈ Finset.range (N + M), S j,
              ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t) := by
            congr 1
            rw [lintegral_biUnion_finset (fun i _ j _ hij => hS_disj hij) (fun _ _ => measurableSet_Ioc)]
          _ ≤ 8 * J := by
            gcongr
            refine lintegral_mono_set fun t ht => ?_
            simp only [Set.mem_iUnion, Finset.mem_range] at ht
            rcases ht with ⟨j, _, hj⟩
            exact lt_trans (by positivity) hj.1
          _ = ENNReal.ofReal (8 * I) := by
            rw [hJ_eq, ENNReal.ofReal_mul (by norm_num)]; norm_num
      · intro j _
        have hlt : (2 : ℝ) ^ (k0 j) < (2 : ℝ) ^ (k0 j + 1) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
        have htel := (energyF_telescoping u (by positivity) hlt).1
        have hdiff_nn : 0 ≤ ((2 : ℝ) ^ (k0 j))⁻¹ - ((2 : ℝ) ^ (k0 j + 1))⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ (by positivity) hlt.le)
        nlinarith [sq_nonneg ‖u - resolvent u ((2 : ℝ) ^ (k0 j))‖]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_enn
  -- Step 2: Let M → ∞ (F(2^M) ≤ 2^(-M) ‖u‖^2 → 0) to get F(2^(-N)) ≤ 8 * I
  have hF_le : ∀ N : ℕ, energyF u ((2 : ℝ) ^ (-(N : ℤ))) ≤ 8 * I := by
    intro N
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (‖u‖ ^ 2 / ε)
    have hFM : energyF u ((2 : ℝ) ^ (M : ℤ)) ≤ ε := by
      have h1 := energyF_le_div u (t := (2 : ℝ) ^ (M : ℤ)) (by positivity)
      have hpow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
        induction k with
        | zero => norm_num
        | succ j ihj =>
          rw [pow_succ]; push_cast
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
      have h2 : ‖u‖ ^ 2 / ε < (2 : ℝ) ^ (M : ℤ) := by
        rw [zpow_natCast]; exact lt_of_lt_of_le hM (hpow M)
      have h3 : ‖u‖ ^ 2 < (2 : ℝ) ^ (M : ℤ) * ε := (div_lt_iff₀ hε).mp h2
      have h4 : ((2 : ℝ) ^ (M : ℤ))⁻¹ * ‖u‖ ^ 2 ≤ ε := by
        rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
        linarith
      exact h1.trans h4
    linarith [hF_diff_le N M]
  -- Step 3: w_n = resolvent u (2^(-n)) has bounded w_n'', w_n → u in L^2, and w_n'' is Cauchy!
  let wseq : ℕ → L2_01 := fun n => resolvent u ((2 : ℝ) ^ (-(n : ℤ)))
  have hwseq_mem : ∀ n : ℕ, MemH2_0 (wseq n) := fun n => (resolvent_spec u (by positivity)).1
  have hw2_bdd : ∀ n : ℕ, ‖weakDeriv 2 (wseq n)‖ ^ 2 ≤ 8 * I := by
    intro n
    have h1 := hF_le n
    unfold energyF at h1
    have hnn : 0 ≤ ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ * ‖u - wseq n‖ ^ 2 := by positivity
    linarith
  have hw_tendsto_u : Tendsto wseq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖wseq n - u‖ ≤ Real.sqrt (8 * I) / Real.sqrt ((2 : ℝ) ^ n) := by
      intro n
      have h1 := hF_le n
      unfold energyF at h1
      have h2 : ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ * ‖u - wseq n‖ ^ 2 ≤ 8 * I := by
        linarith [sq_nonneg ‖weakDeriv 2 (wseq n)‖]
      rw [zpow_neg, zpow_natCast, inv_inv] at h2
      have h3 : ‖wseq n - u‖ ^ 2 ≤ (8 * I) / (2 : ℝ) ^ n := by
        rw [norm_sub_rev, le_div_iff₀ (by positivity)]
        linarith
      calc ‖wseq n - u‖ = Real.sqrt (‖wseq n - u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((8 * I) / (2 : ℝ) ^ n) := Real.sqrt_le_sqrt h3
        _ = Real.sqrt (8 * I) / Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_div (by positivity) _
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have hsqrt_inf : Tendsto (fun n : ℕ => (Real.sqrt ((2 : ℝ) ^ n))⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hsq : Tendsto (fun n : ℕ => Real.sqrt ((2 : ℝ) ^ n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hpow
      exact tendsto_inv_atTop_zero.comp hsq
    have hmul := hsqrt_inf.const_mul (Real.sqrt (8 * I))
    rw [mul_zero] at hmul
    exact hmul.congr fun n => (div_eq_mul_inv _ _).symm
  -- Monotone convergence of a n = ‖weakDeriv 2 (wseq n)‖^2 implies CauchySeq of weakDeriv 2 (wseq n)
  let aseq : ℕ → ℝ := fun n => ‖weakDeriv 2 (wseq n)‖ ^ 2
  have haseq_mono : Monotone aseq := by
    intro m n hmn
    have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h := resolvent_cauchy_ineq u (s := (2 : ℝ) ^ (-(n : ℤ))) (t := (2 : ℝ) ^ (-(m : ℤ))) (by positivity) hle
    dsimp [aseq, wseq]
    linarith [sq_nonneg ‖weakDeriv 2 (wseq n) - weakDeriv 2 (wseq m)‖]
  have haseq_bdd : BddAbove (Set.range aseq) := ⟨8 * I, by rintro _ ⟨n, rfl⟩; exact hw2_bdd n⟩
  have haseq_cauchy : CauchySeq aseq := (tendsto_atTop_ciSup haseq_mono haseq_bdd).cauchySeq
  have hw2_cauchy : CauchySeq (fun n => weakDeriv 2 (wseq n)) := by
    rw [Metric.cauchySeq_iff] at haseq_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := haseq_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq_lt : ‖weakDeriv 2 (wseq m) - weakDeriv 2 (wseq n)‖ ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hc := resolvent_cauchy_ineq u (s := (2 : ℝ) ^ (-(n : ℤ))) (t := (2 : ℝ) ^ (-(m : ℤ))) (by positivity) hle
        rw [norm_sub_rev]
        have hd := hN n hn m hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (haseq_mono hmn))] at hd
        exact lt_of_le_of_lt hc hd
      · have hle : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hc := resolvent_cauchy_ineq u (s := (2 : ℝ) ^ (-(m : ℤ))) (t := (2 : ℝ) ^ (-(n : ℤ))) (by positivity) hle
        have hd := hN m hm n hn
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (haseq_mono hnm))] at hd
        exact lt_of_le_of_lt hc hd
    nlinarith [norm_nonneg (weakDeriv 2 (wseq m) - weakDeriv 2 (wseq n))]
  -- Complete H^2_0(0, 1) gives limit w = u ∈ H^2_0(0, 1) with ‖u''‖^2 ≤ 8 * I
  obtain ⟨w, hwH2_0, htw, htw2⟩ := memH2_0_complete hwseq_mem hw2_cauchy
  have hu_eq_w : u = w := tendsto_nhds_unique hw_tendsto_u htw
  subst hu_eq_w
  refine ⟨hwH2_0, ?_⟩
  have hu2_sq : ‖weakDeriv 2 u‖ ^ 2 ≤ 8 * I :=
    le_of_tendsto (htw2.norm.pow 2) (Eventually.of_forall hw2_bdd)
  have hnormH2_sq : normHk 2 u ^ 2 ≤ 25 * I := by
    have h3 := normHk2_sq_le_three_mul hwH2_0
    linarith
  have hnormH2 : (1 / 5 : ℝ) * normHk 2 u ≤ Real.sqrt I := by
    have hsq : ((1 / 5 : ℝ) * normHk 2 u) ^ 2 ≤ Real.sqrt I ^ 2 := by
      rw [Real.sq_sqrt hI_nonneg]; nlinarith
    nlinarith [normHk_nonneg 2 u, Real.sqrt_nonneg I]
  unfold interpNorm
  change ENNReal.ofReal ((1 / 5 : ℝ) * normHk 2 u) ≤ J ^ (1 / 2 : ℝ)
  rw [hJ_eq, ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal hnormH2

end OMA.P_mo_320667

theorem OMA.solution : type_of% @OMA.S_mo_320667.main := by
  refine ⟨fun u => ⟨fun h => (OMA.P_mo_320667.memH2_0_and_le_interpNorm_of_memInterp h).1,
      fun h => lt_of_le_of_lt (OMA.P_mo_320667.interpNorm_le_of_memH2_0 h) ENNReal.ofReal_lt_top⟩,
    1 / 5, 26, by norm_num, by norm_num, fun u hu => ?_⟩
  have hup := OMA.P_mo_320667.interpNorm_le_of_memH2_0 hu
  have hmem : OMA.S_mo_320667.MemInterp u := lt_of_le_of_lt hup ENNReal.ofReal_lt_top
  exact ⟨(OMA.P_mo_320667.memH2_0_and_le_interpNorm_of_memInterp hmem).2, hup⟩

