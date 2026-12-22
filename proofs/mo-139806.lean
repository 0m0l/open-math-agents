import OMAStatements.S_mo_139806

open OMA.S_mo_139806 MeasureTheory Set Filter Topology

namespace OMA.P_mo_139806

noncomputable def bump1 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def bump2 : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def chi (n : ℕ) (y : ℝ) : ℝ :=
  bump1 (2 * ((n : ℝ) + 1) * y)

noncomputable def baseFun (m : ℕ) (y : ℝ) : ℝ :=
  bump1 y * y ^ m

noncomputable def pieceDeriv (m j : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then iteratedDeriv j (baseFun m) y else 0

noncomputable def gFun (m : ℕ) (z : ℝ × ℝ) : ℝ :=
  bump1 z.1 * pieceDeriv m 0 z.2

noncomputable def gDeriv (m i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  iteratedDeriv i bump1 z.1 * pieceDeriv m j z.2

lemma bump1_eq_zero_of_abs_ge {x : ℝ} (hx : 1 ≤ |x|) : bump1 x = 0 := by
  by_contra h
  have : x ∈ Function.support (bump1 : ℝ → ℝ) := h
  rw [bump1.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact not_lt.mpr hx this

lemma bump1_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : bump1 x = 1 :=
  bump1.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bump1] using hx)

lemma bump2_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) : bump2 x = 0 := by
  by_contra h
  have : x ∈ Function.support (bump2 : ℝ → ℝ) := h
  rw [bump2.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact not_lt.mpr hx this

lemma bump2_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : bump2 x = 1 :=
  bump2.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bump2] using hx)

lemma bump1_mul_bump2 (x : ℝ) : bump1 x * bump2 x = bump1 x := by
  by_cases h : |x| ≤ 1
  · rw [bump2_eq_one_of_abs_le h, mul_one]
  · rw [bump1_eq_zero_of_abs_ge (le_of_not_ge h), zero_mul]

lemma iteratedDeriv_eq_zero_of_eq_zero_on_open {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ y ∈ U, f y = 0) (n : ℕ) :
    iteratedDeriv n f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hf y hy
  rw [hev.iteratedDeriv_eq n]
  change iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0
  cases n with
  | zero => simp
  | succ k => simp [iteratedDeriv_const]

lemma iteratedDeriv_bump1_eq_zero_of_abs_gt {x : ℝ} (hx : 1 < |x|) (n : ℕ) :
    iteratedDeriv n bump1 x = 0 :=
  iteratedDeriv_eq_zero_of_eq_zero_on_open
    (isOpen_lt continuous_const continuous_abs) hx
    (fun _ hy => bump1_eq_zero_of_abs_ge (le_of_lt hy)) n

lemma iteratedDeriv_baseFun_eq_zero_of_abs_gt {m : ℕ} {x : ℝ} (hx : 1 < |x|) (n : ℕ) :
    iteratedDeriv n (baseFun m) x = 0 :=
  iteratedDeriv_eq_zero_of_eq_zero_on_open
    (isOpen_lt continuous_const continuous_abs) hx
    (fun _ hy => by simp [baseFun, bump1_eq_zero_of_abs_ge (le_of_lt hy)]) n

lemma iteratedDeriv_baseFun_eq_pow {m : ℕ} {x : ℝ} (hx : |x| < 1 / 2) (n : ℕ) :
    iteratedDeriv n (baseFun m) x = iteratedDeriv n (fun t : ℝ => t ^ m) x := by
  have hev : baseFun m =ᶠ[𝓝 x] fun t : ℝ => t ^ m := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    simp [baseFun, bump1_eq_one_of_abs_le (le_of_lt hy)]
  exact hev.iteratedDeriv_eq n

lemma iteratedDeriv_baseFun_zero_of_lt {m j : ℕ} (hj : j < m) :
    iteratedDeriv j (baseFun m) 0 = 0 := by
  rw [iteratedDeriv_baseFun_eq_pow (by norm_num)]
  rw [iteratedDeriv_pow]
  simp [Nat.sub_ne_zero_of_lt hj]

lemma pdx_eq_deriv {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ z) :
    pdx φ z = deriv (fun x => φ (x, z.2)) z.1 := by
  have h1 : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.1 h1
  exact h2.deriv.symm

lemma pdy_eq_deriv {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ z) :
    pdy φ z = deriv (fun y => φ (z.1, y)) z.2 := by
  have h1 : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
  exact h2.deriv.symm

lemma pdx_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdx φ) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hf

lemma pdy_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdy φ) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hf

lemma pdy_iterate_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (pdy^[j] φ)
  | 0 => hφ
  | j + 1 => by
      rw [Function.iterate_succ_apply']
      exact pdy_contDiff (pdy_iterate_contDiff hφ j)

lemma pdx_iterate_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ i : ℕ, ContDiff ℝ (⊤ : ℕ∞) (pdx^[i] φ)
  | 0 => hφ
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact pdx_contDiff (pdx_iterate_contDiff hφ i)

lemma pdx_hasCompactSupport {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (pdx φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.isCompact ?_
  intro z hz
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hnot] with w hw
    exact Function.notMem_support.mp (fun hs => hw (subset_tsupport φ hs))
  have : pdx φ z = 0 := by
    simp [pdx, hzero.fderiv_eq]
  exact hz this

lemma pdy_hasCompactSupport {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (pdy φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.isCompact ?_
  intro z hz
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hnot] with w hw
    exact Function.notMem_support.mp (fun hs => hw (subset_tsupport φ hs))
  have : pdy φ z = 0 := by
    simp [pdy, hzero.fderiv_eq]
  exact hz this

lemma isTestFunction_pdx {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    IsTestFunction (pdx φ) :=
  ⟨pdx_contDiff hφ.1, pdx_hasCompactSupport hφ.2⟩

lemma isTestFunction_pdy {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    IsTestFunction (pdy φ) :=
  ⟨pdy_contDiff hφ.1, pdy_hasCompactSupport hφ.2⟩

lemma isTestFunction_pdy_iterate {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    ∀ j : ℕ, IsTestFunction (pdy^[j] φ)
  | 0 => hφ
  | j + 1 => by
      rw [Function.iterate_succ_apply']
      exact isTestFunction_pdy (isTestFunction_pdy_iterate hφ j)

lemma pdx_iterate_eq_iteratedDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ (i : ℕ) (z : ℝ × ℝ), pdx^[i] φ z = iteratedDeriv i (fun x => φ (x, z.2)) z.1
  | 0, _ => rfl
  | i + 1, z => by
      rw [Function.iterate_succ_apply', iteratedDeriv_succ]
      rw [pdx_eq_deriv ((pdx_iterate_contDiff hφ i).differentiable (by simp) z)]
      have hfun : (fun x => pdx^[i] φ (x, z.2)) = iteratedDeriv i (fun x => φ (x, z.2)) := by
        funext x
        exact pdx_iterate_eq_iteratedDeriv hφ i (x, z.2)
      rw [hfun]

lemma pdy_iterate_eq_iteratedDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ (j : ℕ) (z : ℝ × ℝ), pdy^[j] φ z = iteratedDeriv j (fun y => φ (z.1, y)) z.2
  | 0, _ => rfl
  | j + 1, z => by
      rw [Function.iterate_succ_apply', iteratedDeriv_succ]
      rw [pdy_eq_deriv ((pdy_iterate_contDiff hφ j).differentiable (by simp) z)]
      have hfun : (fun y => pdy^[j] φ (z.1, y)) = iteratedDeriv j (fun y => φ (z.1, y)) := by
        funext y
        exact pdy_iterate_eq_iteratedDeriv hφ j (z.1, y)
      rw [hfun]

lemma pdx_pdy_comm {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    pdx (pdy φ) = pdy (pdx φ) := by
  funext z
  have hsymm : IsSymmSndFDerivAt ℝ φ z :=
    (hφ.contDiffAt).isSymmSndFDerivAt (by
      simp [minSmoothness]
      exact WithTop.coe_le_coe.mpr le_top)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) z
  have h1 : HasFDerivAt (pdy φ)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ φ) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp z hdf.hasFDerivAt
  have h2 : HasFDerivAt (pdx φ)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ φ) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp z hdf.hasFDerivAt
  change fderiv ℝ (pdy φ) z ((1 : ℝ), (0 : ℝ)) = fderiv ℝ (pdx φ) z ((0 : ℝ), (1 : ℝ))
  rw [h1.fderiv, h2.fderiv]
  simpa using hsymm ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

lemma pdx_pdy_iterate_comm {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ j : ℕ, pdx (pdy^[j] φ) = pdy^[j] (pdx φ)
  | 0 => rfl
  | j + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [pdx_pdy_comm (pdy_iterate_contDiff hφ j)]
      rw [pdx_pdy_iterate_comm hφ j]

lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  ContDiff.deriv' (n := (⊤ : ℕ∞)) hf

lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f)
  | 0 => hf
  | n + 1 => by
      rw [iteratedDeriv_succ]
      exact contDiff_deriv_top (contDiff_iteratedDeriv_top hf n)

lemma contDiff_baseFun (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (baseFun m) :=
  bump1.contDiff.mul (contDiff_id.pow m)

lemma contDiff_chi (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chi n) :=
  bump1.contDiff.comp (contDiff_const.mul contDiff_id)

lemma chi_eq_zero_of_abs_ge {n : ℕ} {y : ℝ} (hy : 1 / (2 * ((n : ℝ) + 1)) ≤ |y|) :
    chi n y = 0 := by
  apply bump1_eq_zero_of_abs_ge
  have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [abs_mul, abs_of_pos hpos]
  calc
    1 = 2 * ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
    _ ≤ 2 * ((n : ℝ) + 1) * |y| := by gcongr

lemma chi_eq_zero_of_abs_ge_half {n : ℕ} {y : ℝ} (hy : 1 / 2 ≤ |y|) :
    chi n y = 0 := by
  apply chi_eq_zero_of_abs_ge
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (2 * 1) := by gcongr
    _ = 1 / 2 := by norm_num
    _ ≤ |y| := hy

lemma iteratedDeriv_chi_eq_zero_of_abs_gt_half {n : ℕ} {y : ℝ} (hy : 1 / 2 < |y|) (j : ℕ) :
    iteratedDeriv j (chi n) y = 0 :=
  iteratedDeriv_eq_zero_of_eq_zero_on_open
    (isOpen_lt continuous_const continuous_abs) hy
    (fun _ hz => chi_eq_zero_of_abs_ge_half (le_of_lt hz)) j

lemma chi_hasCompactSupport (n : ℕ) : HasCompactSupport (chi n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
  intro y hy
  by_contra hnot
  have hge : 1 / 2 ≤ |y| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · linarith [neg_le_abs y]
    · linarith [le_abs_self y]
  exact hy (chi_eq_zero_of_abs_ge_half hge)

lemma ibp_bump1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ i : ℕ, ∫ x, bump1 x * iteratedDeriv i φ x = (-1 : ℝ) ^ i * ∫ x, iteratedDeriv i bump1 x * φ x
  | 0 => by simp
  | i + 1 => by
      have hstep := ibp_bump1 (hφ := contDiff_deriv_top hφ) i
      rw [iteratedDeriv_succ']
      change ∫ x, bump1 x * iteratedDeriv i (deriv φ) x = _
      rw [hstep]
      have hsupp1 : ∀ x ∉ Ioc (-2 : ℝ) 2, iteratedDeriv i bump1 x * deriv φ x = 0 := by
        intro x hx
        have hgt : 1 < |x| := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h | h
          · linarith [neg_le_abs x]
          · linarith [le_abs_self x]
        simp [iteratedDeriv_bump1_eq_zero_of_abs_gt hgt i]
      have hsupp2 : ∀ x ∉ Ioc (-2 : ℝ) 2, iteratedDeriv (i + 1) bump1 x * φ x = 0 := by
        intro x hx
        have hgt : 1 < |x| := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h | h
          · linarith [neg_le_abs x]
          · linarith [le_abs_self x]
        simp [iteratedDeriv_bump1_eq_zero_of_abs_gt hgt (i + 1)]
      have h1 : ∫ x, iteratedDeriv i bump1 x * deriv φ x =
          ∫ x in (-2 : ℝ)..2, iteratedDeriv i bump1 x * deriv φ x := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1).symm
      have h2 : ∫ x, iteratedDeriv (i + 1) bump1 x * φ x =
          ∫ x in (-2 : ℝ)..2, iteratedDeriv (i + 1) bump1 x * φ x := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2).symm
      rw [h1, h2]
      have hu : ∀ x ∈ uIcc (-2 : ℝ) 2,
          HasDerivAt (iteratedDeriv i bump1) (iteratedDeriv (i + 1) bump1 x) x := by
        intro x _
        rw [iteratedDeriv_succ (n := i)]
        exact ((contDiff_iteratedDeriv_top bump1.contDiff i).differentiable (by simp) x).hasDerivAt
      have hv : ∀ x ∈ uIcc (-2 : ℝ) 2, HasDerivAt φ (deriv φ x) x := fun x _ =>
        (hφ.differentiable (by simp) x).hasDerivAt
      have hu' : IntervalIntegrable (iteratedDeriv (i + 1) bump1) volume (-2 : ℝ) 2 :=
        ((contDiff_iteratedDeriv_top bump1.contDiff (i + 1)).continuous).intervalIntegrable _ _
      have hv' : IntervalIntegrable (deriv φ) volume (-2 : ℝ) 2 :=
        (contDiff_deriv_top hφ).continuous.intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
      have hb2 : iteratedDeriv i bump1 2 = 0 :=
        iteratedDeriv_bump1_eq_zero_of_abs_gt (by norm_num) i
      have hbm2 : iteratedDeriv i bump1 (-2) = 0 :=
        iteratedDeriv_bump1_eq_zero_of_abs_gt (by norm_num) i
      rw [hb2, hbm2]
      ring

lemma ibp_pieceDeriv {m : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∀ j : ℕ, j ≤ m →
      ∫ y, pieceDeriv m 0 y * iteratedDeriv j φ y = (-1 : ℝ) ^ j * ∫ y, pieceDeriv m j y * φ y
  | 0, _ => by simp
  | j + 1, hjm => by
      have hj : j ≤ m := Nat.le_of_succ_le hjm
      have hstep := ibp_pieceDeriv (m := m) (φ := deriv φ) (contDiff_deriv_top hφ) j hj
      rw [iteratedDeriv_succ']
      change ∫ y, pieceDeriv m 0 y * iteratedDeriv j (deriv φ) y = _
      rw [hstep]
      have hsupp1 : ∀ y ∉ Ioc (0 : ℝ) 2, pieceDeriv m j y * deriv φ y = 0 := by
        intro y hy
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h
        · simp [pieceDeriv, not_lt.mpr h]
        · have hgt : 1 < |y| := by linarith [le_abs_self y]
          simp [pieceDeriv, iteratedDeriv_baseFun_eq_zero_of_abs_gt hgt j]
      have hsupp2 : ∀ y ∉ Ioc (0 : ℝ) 2, pieceDeriv m (j + 1) y * φ y = 0 := by
        intro y hy
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h
        · simp [pieceDeriv, not_lt.mpr h]
        · have hgt : 1 < |y| := by linarith [le_abs_self y]
          simp [pieceDeriv, iteratedDeriv_baseFun_eq_zero_of_abs_gt hgt (j + 1)]
      have h1 : ∫ y, pieceDeriv m j y * deriv φ y =
          ∫ y in (0 : ℝ)..2, iteratedDeriv j (baseFun m) y * deriv φ y := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        simp [pieceDeriv, hy.1]
      have h2 : ∫ y, pieceDeriv m (j + 1) y * φ y =
          ∫ y in (0 : ℝ)..2, iteratedDeriv (j + 1) (baseFun m) y * φ y := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        simp [pieceDeriv, hy.1]
      rw [h1, h2]
      have hu : ∀ y ∈ uIcc (0 : ℝ) 2,
          HasDerivAt (iteratedDeriv j (baseFun m)) (iteratedDeriv (j + 1) (baseFun m) y) y := by
        intro y _
        rw [iteratedDeriv_succ (n := j)]
        exact ((contDiff_iteratedDeriv_top (contDiff_baseFun m) j).differentiable (by simp) y).hasDerivAt
      have hv : ∀ y ∈ uIcc (0 : ℝ) 2, HasDerivAt φ (deriv φ y) y := fun y _ =>
        (hφ.differentiable (by simp) y).hasDerivAt
      have hu' : IntervalIntegrable (iteratedDeriv (j + 1) (baseFun m)) volume (0 : ℝ) 2 :=
        ((contDiff_iteratedDeriv_top (contDiff_baseFun m) (j + 1)).continuous).intervalIntegrable _ _
      have hv' : IntervalIntegrable (deriv φ) volume (0 : ℝ) 2 :=
        (contDiff_deriv_top hφ).continuous.intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
      have hb2 : iteratedDeriv j (baseFun m) 2 = 0 :=
        iteratedDeriv_baseFun_eq_zero_of_abs_gt (by norm_num) j
      have hb0 : iteratedDeriv j (baseFun m) 0 = 0 :=
        iteratedDeriv_baseFun_zero_of_lt (Nat.lt_of_succ_le hjm)
      rw [hb2, hb0]
      ring

lemma integral_pow_mul_iteratedDeriv_chi (n : ℕ) :
    ∀ m : ℕ, ∫ y in (0 : ℝ)..1, y ^ m * iteratedDeriv (m + 1) (chi n) y =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)
  | 0 => by
      simp only [pow_zero, one_mul, zero_add, iteratedDeriv_one, pow_one, Nat.factorial_zero,
        Nat.cast_one, mul_one]
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (chi n) (deriv (chi n) y) y := fun y _ =>
        ((contDiff_chi n).differentiable (by simp) y).hasDerivAt
      have hint : IntervalIntegrable (deriv (chi n)) volume (0 : ℝ) 1 :=
        (contDiff_deriv_top (contDiff_chi n)).continuous.intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [chi_eq_zero_of_abs_ge_half (by norm_num)]
      have h0 : chi n 0 = 1 := by
        simp [chi, bump1_eq_one_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1 / 2)]
      rw [h0]
      norm_num
  | m + 1 => by
      have hu : ∀ y ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ => y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * y ^ m) y := fun y _ => by
        simpa using hasDerivAt_pow (m + 1) y
      have hv : ∀ y ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (iteratedDeriv (m + 1) (chi n)) (iteratedDeriv (m + 2) (chi n) y) y := by
        intro y _
        rw [iteratedDeriv_succ (n := m + 1)]
        exact ((contDiff_iteratedDeriv_top (contDiff_chi n) (m + 1)).differentiable (by simp) y).hasDerivAt
      have hu' : IntervalIntegrable (fun y : ℝ => ((m + 1 : ℕ) : ℝ) * y ^ m) volume (0 : ℝ) 1 :=
        (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
      have hv' : IntervalIntegrable (iteratedDeriv (m + 2) (chi n)) volume (0 : ℝ) 1 :=
        ((contDiff_iteratedDeriv_top (contDiff_chi n) (m + 2)).continuous).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
      have h1 : iteratedDeriv (m + 1) (chi n) 1 = 0 :=
        iteratedDeriv_chi_eq_zero_of_abs_gt_half (by norm_num) (m + 1)
      rw [hibp, h1, zero_pow (Nat.succ_ne_zero m)]
      simp only [mul_zero, zero_mul, sub_self, zero_sub]
      rw [show (fun y : ℝ => ((m + 1 : ℕ) : ℝ) * y ^ m * iteratedDeriv (m + 1) (chi n) y) =
            (fun y : ℝ => ((m + 1 : ℕ) : ℝ) * (y ^ m * iteratedDeriv (m + 1) (chi n) y)) by
            funext y; ring]
      rw [intervalIntegral.integral_const_mul, integral_pow_mul_iteratedDeriv_chi n m]
      rw [Nat.factorial_succ]
      push_cast
      ring

lemma pieceDeriv_bounded_and_meas (m j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y : ℝ, |pieceDeriv m j y| ≤ M) ∧
      (∀ y : ℝ, 1 < |y| → pieceDeriv m j y = 0) ∧
      Measurable (pieceDeriv m j) := by
  have hcont : Continuous (iteratedDeriv j (baseFun m)) :=
    (contDiff_iteratedDeriv_top (contDiff_baseFun m) j).continuous
  have hsupp : HasCompactSupport (iteratedDeriv j (baseFun m)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro y hy
    by_contra hnot
    have hgt : 1 < |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    exact hy (iteratedDeriv_baseFun_eq_zero_of_abs_gt hgt j)
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hcont
  refine ⟨max M 0, le_max_right _ _, ?_, ?_, ?_⟩
  · intro y
    unfold pieceDeriv
    split_ifs with hy
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM y) (le_max_left _ _)
    · simpa using le_max_right M 0
  · intro y hy
    unfold pieceDeriv
    split_ifs
    · exact iteratedDeriv_baseFun_eq_zero_of_abs_gt hy j
    · rfl
  · exact Measurable.ite measurableSet_Ioi hcont.measurable measurable_const

lemma gDeriv_props (m i j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z : ℝ × ℝ, |gDeriv m i j z| ≤ M) ∧
      (∀ z : ℝ × ℝ, z ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → gDeriv m i j z = 0) ∧
      LocallyIntegrable (gDeriv m i j) volume := by
  have hcont1 : Continuous (iteratedDeriv i bump1) :=
    (contDiff_iteratedDeriv_top bump1.contDiff i).continuous
  have hsupp1 : HasCompactSupport (iteratedDeriv i bump1) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro x hx
    by_contra hnot
    have hgt : 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    exact hx (iteratedDeriv_bump1_eq_zero_of_abs_gt hgt i)
  obtain ⟨M1, hM1⟩ := hsupp1.exists_bound_of_continuous hcont1
  obtain ⟨M2, hM2nn, hM2, hM2supp, hM2meas⟩ := pieceDeriv_bounded_and_meas m j
  let M := max M1 0 * M2
  have hMnn : 0 ≤ M := mul_nonneg (le_max_right _ _) hM2nn
  have hbound : ∀ z : ℝ × ℝ, |gDeriv m i j z| ≤ M := by
    intro z
    simp only [gDeriv, abs_mul]
    exact mul_le_mul
      (le_trans (by simpa [Real.norm_eq_abs] using hM1 z.1) (le_max_left _ _))
      (hM2 z.2) (abs_nonneg _) (le_max_right _ _)
  have hzero : ∀ z : ℝ × ℝ, z ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → gDeriv m i j z = 0 := by
    intro z hz
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hz
    rcases hz with (h | h) | (h | h)
    · have hgt : 1 < |z.1| := by linarith [neg_le_abs z.1]
      simp [gDeriv, iteratedDeriv_bump1_eq_zero_of_abs_gt hgt i]
    · have hgt : 1 < |z.1| := by linarith [le_abs_self z.1]
      simp [gDeriv, iteratedDeriv_bump1_eq_zero_of_abs_gt hgt i]
    · have hgt : 1 < |z.2| := by linarith [neg_le_abs z.2]
      simp [gDeriv, hM2supp z.2 hgt]
    · have hgt : 1 < |z.2| := by linarith [le_abs_self z.2]
      simp [gDeriv, hM2supp z.2 hgt]
  have hmeas : Measurable (gDeriv m i j) :=
    (hcont1.measurable.comp measurable_fst).mul (hM2meas.comp measurable_snd)
  have hloc : LocallyIntegrable (gDeriv m i j) volume := by
    let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    refine Integrable.locallyIntegrable ?_
    refine Integrable.mono'
      ((integrableOn_const (s := K)
        (hs := ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
        (C := M)).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc))
      hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
      exact hbound z
    · rw [Set.indicator_of_notMem hz, hzero z hz, norm_zero]
  exact ⟨M, hMnn, hbound, hzero, hloc⟩

lemma hasWeakDeriv_gFun (m i j : ℕ) (hjm : j ≤ m) :
    HasWeakDeriv i j (gFun m) (gDeriv m i j) := by
  have hg_eq : gFun m = gDeriv m 0 0 := by
    funext z; simp [gFun, gDeriv]
  obtain ⟨_, _, _, _, hloc_g⟩ := gDeriv_props m 0 0
  obtain ⟨_, _, _, _, hloc_u⟩ := gDeriv_props m i j
  rw [hg_eq]
  refine ⟨hloc_g, hloc_u, ?_⟩
  intro φ hφ
  have hcont_m : Continuous (mixedDeriv i j φ) :=
    (pdx_iterate_contDiff (pdy_iterate_contDiff hφ.1 j) i).continuous
  have hsupp_m : HasCompactSupport (mixedDeriv i j φ) := by
    have : ∀ k, ∀ ψ, HasCompactSupport ψ → HasCompactSupport (pdy^[k] ψ) := by
      intro k
      induction k with
      | zero => intro ψ h; exact h
      | succ k ih => intro ψ h; rw [Function.iterate_succ_apply']; exact pdy_hasCompactSupport (ih ψ h)
    have h2 : ∀ k, ∀ ψ, HasCompactSupport ψ → HasCompactSupport (pdx^[k] ψ) := by
      intro k
      induction k with
      | zero => intro ψ h; exact h
      | succ k ih => intro ψ h; rw [Function.iterate_succ_apply']; exact pdx_hasCompactSupport (ih ψ h)
    exact h2 i (pdy^[j] φ) (this j φ hφ.2)
  have hint_lhs : Integrable (fun z : ℝ × ℝ => gDeriv m 0 0 z * mixedDeriv i j φ z) volume := by
    have := hloc_g.integrable_smul_right_of_hasCompactSupport hcont_m hsupp_m
    simpa [smul_eq_mul] using this
  have hint_rhs : Integrable (fun z : ℝ × ℝ => gDeriv m i j z * φ z) volume := by
    have := hloc_u.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
    simpa [smul_eq_mul] using this
  have hmid_int : Integrable (fun z : ℝ × ℝ =>
      iteratedDeriv i bump1 z.1 * pieceDeriv m 0 z.2 * pdy^[j] φ z) volume := by
    obtain ⟨_, _, _, _, hloc_mid⟩ := gDeriv_props m i 0
    have hcont_j := (pdy_iterate_contDiff hφ.1 j).continuous
    have hsupp_j := (isTestFunction_pdy_iterate hφ j).2
    have := hloc_mid.integrable_smul_right_of_hasCompactSupport hcont_j hsupp_j
    simpa [gDeriv, smul_eq_mul] using this
  have h1 : ∫ z, gDeriv m 0 0 z * mixedDeriv i j φ z =
      ∫ y, pieceDeriv m 0 y * ∫ x, bump1 x * iteratedDeriv i (fun x => pdy^[j] φ (x, y)) x := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod_symm _ (by simpa [Measure.volume_eq_prod] using hint_lhs)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have heq : (fun x => gDeriv m 0 0 (x, y) * mixedDeriv i j φ (x, y)) =
        fun x => pieceDeriv m 0 y * (bump1 x * iteratedDeriv i (fun x => pdy^[j] φ (x, y)) x) := by
      funext x
      simp only [gDeriv, iteratedDeriv_zero, mixedDeriv]
      rw [pdx_iterate_eq_iteratedDeriv (pdy_iterate_contDiff hφ.1 j) i (x, y)]
      ring
    dsimp only
    rw [heq, integral_const_mul]
  have h2 : ∫ y, pieceDeriv m 0 y * ∫ x, bump1 x * iteratedDeriv i (fun x => pdy^[j] φ (x, y)) x =
      (-1 : ℝ) ^ i * ∫ y, pieceDeriv m 0 y * ∫ x, iteratedDeriv i bump1 x * pdy^[j] φ (x, y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hcy : ContDiff ℝ (⊤ : ℕ∞) (fun x => pdy^[j] φ (x, y)) :=
      (pdy_iterate_contDiff hφ.1 j).comp (contDiff_id.prodMk contDiff_const)
    dsimp only
    rw [ibp_bump1 hcy i]
    ring
  have h3 : ∫ y, pieceDeriv m 0 y * ∫ x, iteratedDeriv i bump1 x * pdy^[j] φ (x, y) =
      ∫ x, iteratedDeriv i bump1 x * ∫ y, pieceDeriv m 0 y * pdy^[j] φ (x, y) := by
    have ha : ∫ y, pieceDeriv m 0 y * ∫ x, iteratedDeriv i bump1 x * pdy^[j] φ (x, y) =
        ∫ z, iteratedDeriv i bump1 z.1 * pieceDeriv m 0 z.2 * pdy^[j] φ z := by
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod_symm _ (by simpa [Measure.volume_eq_prod] using hmid_int)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have hb : ∫ x, iteratedDeriv i bump1 x * ∫ y, pieceDeriv m 0 y * pdy^[j] φ (x, y) =
        ∫ z, iteratedDeriv i bump1 z.1 * pieceDeriv m 0 z.2 * pdy^[j] φ z := by
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod _ (by simpa [Measure.volume_eq_prod] using hmid_int)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    rw [ha, hb]
  have h4 : ∫ x, iteratedDeriv i bump1 x * ∫ y, pieceDeriv m 0 y * pdy^[j] φ (x, y) =
      (-1 : ℝ) ^ j * ∫ z, gDeriv m i j z * φ z := by
    rw [Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ (by simpa [Measure.volume_eq_prod] using hint_rhs),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcx : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (x, y)) :=
      hφ.1.comp (contDiff_const.prodMk contDiff_id)
    have hinner : (fun y => pieceDeriv m 0 y * pdy^[j] φ (x, y)) =
        fun y => pieceDeriv m 0 y * iteratedDeriv j (fun y => φ (x, y)) y := by
      funext y
      rw [pdy_iterate_eq_iteratedDeriv hφ.1 j (x, y)]
    dsimp only
    rw [hinner, ibp_pieceDeriv hcx j hjm]
    have hinner2 : (fun y => gDeriv m i j (x, y) * φ (x, y)) =
        fun y => iteratedDeriv i bump1 x * (pieceDeriv m j y * φ (x, y)) := by
      funext y; simp [gDeriv]; ring
    rw [hinner2, integral_const_mul]
    ring
  rw [h1, h2, h3, h4, ← mul_assoc, ← pow_add]

lemma box_omega_lt_top {ω : ℝ × ℝ → ℝ} {k p : ℕ} (hω : ∀ z, 0 ≤ ω z)
    (hExp : MemW k p ω (fun z => Real.exp z.1)) :
    ∫⁻ z in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ENNReal.ofReal (ω z) < ⊤ := by
  obtain ⟨g0, hwd, hfin⟩ := hExp 0 0 (Nat.zero_le k)
  have hae : g0 =ᵐ[volume] fun z : ℝ × ℝ => Real.exp z.1 := by
    have := ae_eq_of_integral_contDiff_smul_eq hwd.2.1 hwd.1 (fun φ hφc hφs => by
      have h := hwd.2.2 φ ⟨hφc, hφs⟩
      simp only [mixedDeriv, Function.iterate_zero, id_eq, zero_add, pow_zero, one_mul] at h
      simpa [smul_eq_mul, mul_comm] using h.symm)
    exact this
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hmono : ∫⁻ z in K, ENNReal.ofReal (ω z) ≤
      ENNReal.ofReal (Real.exp (p : ℝ)) * weightedInt p ω g0 := by
    rw [weightedInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∫⁻ z in K, ENNReal.ofReal (ω z) ≤
        ∫⁻ z in K, ENNReal.ofReal (Real.exp (p : ℝ)) * ENNReal.ofReal (|g0 z| ^ p * ω z) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)]
        with z hz hmem
      rw [hz, abs_of_pos (Real.exp_pos z.1), ← Real.exp_nat_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbound : 1 ≤ Real.exp (p : ℝ) * Real.exp ((p : ℝ) * z.1) := by
        rw [← Real.exp_add]
        have hx : -1 ≤ z.1 := hmem.1.1
        have hp : 0 ≤ (p : ℝ) * (1 + z.1) := mul_nonneg (Nat.cast_nonneg p) (by linarith)
        have : (p : ℝ) + (p : ℝ) * z.1 = (p : ℝ) * (1 + z.1) := by ring
        rw [this]
        exact Real.one_le_exp hp
      nlinarith [hω z]
    exact h1.trans (setLIntegral_le_lintegral K _)
  exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

lemma memW_gFun {ω : ℝ × ℝ → ℝ} {k p q : ℕ} (hω : ∀ z, 0 ≤ ω z) (hq : 1 ≤ q)
    (hExp : MemW k p ω (fun z => Real.exp z.1)) :
    MemW (k - 1) q ω (gFun (k - 1)) := by
  have hK := box_omega_lt_top hω hExp
  intro i j hij
  refine ⟨gDeriv (k - 1) i j, hasWeakDeriv_gFun (k - 1) i j (by omega), ?_⟩
  obtain ⟨M, hMnn, hM, hMzero, _⟩ := gDeriv_props (k - 1) i j
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hKmeas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hle : weightedInt q ω (gDeriv (k - 1) i j) ≤
      ENNReal.ofReal (M ^ q) * ∫⁻ z in K, ENNReal.ofReal (ω z) := by
    rw [weightedInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_indicator hKmeas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (pow_nonneg hMnn q)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (hM z) q
      exact mul_le_mul_of_nonneg_right this (hω z)
    · rw [Set.indicator_of_notMem hz, hMzero z hz, abs_zero, zero_pow (by omega : q ≠ 0),
        zero_mul, ENNReal.ofReal_zero]
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK)

lemma bump1_integral_pos : 0 < ∫ x : ℝ, bump1 x := by
  have hge : ∀ x : ℝ, (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x ≤ bump1 x := by
    intro x
    by_cases hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [indicator_of_mem hx, bump1_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    · rw [indicator_of_notMem hx]; exact bump1.nonneg
  have hint1 : Integrable ((Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (bump1 : ℝ → ℝ) volume :=
    bump1.continuous.integrable_of_hasCompactSupport bump1.hasCompactSupport
  have h1 : (1 : ℝ) ≤ ∫ x : ℝ, bump1 x := by
    have hval : ∫ x : ℝ, (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x = 1 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      simp [Real.volume_Icc]
      norm_num
    rw [← hval]
    exact integral_mono hint1 hint2 hge
  linarith

end OMA.P_mo_139806

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139806.main) := by
  rintro ⟨ω, k, p, q, hω, hk, _hp, hq, ⟨_hx, hExp, _hy, _hEy, _hmap⟩, _hbd, hsurj⟩
  let m := k - 1
  have hkm : k = m + 1 := by omega
  have hg_mem : MemW m q ω (P_mo_139806.gFun m) := P_mo_139806.memW_gFun hω hq hExp
  obtain ⟨v, hv_mem, hv_dx⟩ := hsurj (P_mo_139806.gFun m) hg_mem
  obtain ⟨h, hv_dy, _⟩ := hv_mem 0 k (by omega)
  let φ : ℕ → ℝ × ℝ → ℝ := fun n z => P_mo_139806.bump2 z.1 * P_mo_139806.chi n z.2
  have hφ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := by
    intro n
    have hb : ContDiff ℝ (⊤ : ℕ∞) (P_mo_139806.bump2 : ℝ → ℝ) := P_mo_139806.bump2.contDiff
    exact (hb.comp contDiff_fst).mul ((P_mo_139806.contDiff_chi n).comp contDiff_snd)
  have hφ_test : ∀ n, IsTestFunction (φ n) := by
    intro n
    refine ⟨hφ_cd n, ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.prod (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))) ?_
    intro z hz
    simp only [Function.mem_support, φ, mul_ne_zero_iff] at hz
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hge : 2 ≤ |z.1| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h1
        · linarith [neg_le_abs z.1]
        · linarith [le_abs_self z.1]
      exact hz.1 (P_mo_139806.bump2_eq_zero_of_abs_ge hge)
    · by_contra hnot
      have hge : 1 / 2 ≤ |z.2| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h1
        · linarith [neg_le_abs z.2]
        · linarith [le_abs_self z.2]
      exact hz.2 (P_mo_139806.chi_eq_zero_of_abs_ge_half hge)
  let c : ℝ := -((∫ x : ℝ, P_mo_139806.bump1 x) * (m.factorial : ℝ))
  have hc_eq : ∀ n, ∫ z, h z * pdx (φ n) z = c := by
    intro n
    have hdx_eq := hv_dx.2.2 (pdy^[k] (φ n)) (P_mo_139806.isTestFunction_pdy_iterate (hφ_test n) k)
    have hdy_eq := hv_dy.2.2 (pdx (φ n)) (P_mo_139806.isTestFunction_pdx (hφ_test n))
    have hcomm : mixedDeriv 1 0 (pdy^[k] (φ n)) = mixedDeriv 0 k (pdx (φ n)) := by
      simp only [mixedDeriv, Function.iterate_zero, Function.iterate_one, id_eq]
      exact P_mo_139806.pdx_pdy_iterate_comm (hφ_cd n) k
    rw [hcomm, hdy_eq] at hdx_eq
    have hlhs_eq : ∫ z, P_mo_139806.gFun m z * pdy^[k] (φ n) z =
        (-1 : ℝ) ^ k * ((∫ x : ℝ, P_mo_139806.bump1 x) * (m.factorial : ℝ)) := by
      have hpdy_val : ∀ z : ℝ × ℝ,
          pdy^[k] (φ n) z = P_mo_139806.bump2 z.1 * iteratedDeriv k (P_mo_139806.chi n) z.2 := by
        intro z
        rw [P_mo_139806.pdy_iterate_eq_iteratedDeriv (hφ_cd n) k z]
        exact iteratedDeriv_const_mul (P_mo_139806.bump2 z.1)
          ((P_mo_139806.contDiff_chi n).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      have hint_gφ : Integrable (fun z : ℝ × ℝ => P_mo_139806.gFun m z * pdy^[k] (φ n) z) volume := by
        obtain ⟨_, _, _, _, hloc_g⟩ := P_mo_139806.gDeriv_props m 0 0
        have hg_eq : P_mo_139806.gFun m = P_mo_139806.gDeriv m 0 0 := by
          funext z; simp [P_mo_139806.gFun, P_mo_139806.gDeriv]
        rw [hg_eq]
        have := hloc_g.integrable_smul_right_of_hasCompactSupport
          (P_mo_139806.isTestFunction_pdy_iterate (hφ_test n) k).1.continuous
          (P_mo_139806.isTestFunction_pdy_iterate (hφ_test n) k).2
        simpa [smul_eq_mul] using this
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by simpa [Measure.volume_eq_prod] using hint_gφ)]
      have hfactor : ∀ x : ℝ,
          ∫ y, P_mo_139806.gFun m (x, y) * pdy^[k] (φ n) (x, y) =
            P_mo_139806.bump1 x *
              ∫ y, P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y := by
        intro x
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hpdy_val]
        simp only [P_mo_139806.gFun]
        calc
          P_mo_139806.bump1 x * P_mo_139806.pieceDeriv m 0 y *
              (P_mo_139806.bump2 x * iteratedDeriv k (P_mo_139806.chi n) y)
            = (P_mo_139806.bump1 x * P_mo_139806.bump2 x) *
              (P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y) := by ring
          _ = P_mo_139806.bump1 x *
              (P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y) := by
              rw [P_mo_139806.bump1_mul_bump2]
      simp_rw [hfactor]
      rw [integral_mul_const]
      have hy_int : ∫ y, P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y =
          (-1 : ℝ) ^ k * (m.factorial : ℝ) := by
        have hsupp : ∀ y ∉ Ioc (0 : ℝ) 1,
            P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y = 0 := by
          intro y hy
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with h1 | h1
          · simp [P_mo_139806.pieceDeriv, not_lt.mpr h1]
          · have hgt : 1 / 2 < |y| := by linarith [le_abs_self y]
            simp [P_mo_139806.iteratedDeriv_chi_eq_zero_of_abs_gt_half hgt k]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hcongr : ∫ y in (0 : ℝ)..1,
            P_mo_139806.pieceDeriv m 0 y * iteratedDeriv k (P_mo_139806.chi n) y =
            ∫ y in (0 : ℝ)..1, y ^ m * iteratedDeriv (m + 1) (P_mo_139806.chi n) y := by
          rw [hkm]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with y hy
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
          by_cases hhalf : y ≤ 1 / 2
          · simp only [P_mo_139806.pieceDeriv, hy.1, ↓reduceIte, iteratedDeriv_zero,
              P_mo_139806.baseFun]
            rw [P_mo_139806.bump1_eq_one_of_abs_le (by rw [abs_of_pos hy.1]; exact hhalf), one_mul]
          · have hgt : 1 / 2 < |y| := by linarith [le_abs_self y]
            simp [P_mo_139806.iteratedDeriv_chi_eq_zero_of_abs_gt_half hgt (m + 1)]
        rw [hcongr, P_mo_139806.integral_pow_mul_iteratedDeriv_chi n m, ← hkm]
      rw [hy_int]
      ring
    simp only [zero_add, add_zero, pow_one, neg_one_mul] at hdx_eq
    rw [hlhs_eq] at hdx_eq
    have hsign : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    apply mul_left_cancel₀ hsign
    linarith [hdx_eq]
  -- Dominated convergence shows ∫ h * pdx (φ n) → 0
  let B : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hbump2_deriv_cont : Continuous (deriv (P_mo_139806.bump2 : ℝ → ℝ)) := by
    have := (P_mo_139806.contDiff_iteratedDeriv_top P_mo_139806.bump2.contDiff 1).continuous
    simpa [iteratedDeriv_one] using this
  obtain ⟨M1, hM1⟩ :=
    (P_mo_139806.bump2.hasCompactSupport.deriv).exists_bound_of_continuous hbump2_deriv_cont
  have htend : Tendsto (fun n => ∫ z, h z * pdx (φ n) z) atTop (nhds 0) := by
    have hpdx_val : ∀ n z, pdx (φ n) z = deriv P_mo_139806.bump2 z.1 * P_mo_139806.chi n z.2 := by
      intro n z
      rw [P_mo_139806.pdx_eq_deriv ((hφ_test n).1.differentiable (by simp) z)]
      change deriv (fun x => P_mo_139806.bump2 x * P_mo_139806.chi n z.2) z.1 = _
      exact deriv_mul_const
        ((show ContDiff ℝ (⊤ : ℕ∞) (P_mo_139806.bump2 : ℝ → ℝ) from
          P_mo_139806.bump2.contDiff).differentiable (by simp) z.1) _
    have hbound_chi : ∀ n y, |P_mo_139806.chi n y| ≤ 1 := by
      intro n y
      unfold P_mo_139806.chi
      rw [abs_of_nonneg P_mo_139806.bump1.nonneg]
      exact P_mo_139806.bump1.le_one
    have hdom_int : Integrable (fun z => B.indicator (fun z => ‖h z‖ * max M1 0) z) volume := by
      have hhB : IntegrableOn h B volume := hv_dy.2.1.integrableOn_isCompact hB_comp
      have : IntegrableOn (fun z => ‖h z‖ * max M1 0) B volume := hhB.norm.mul_const (max M1 0)
      exact this.integrable_indicator hB_meas
    rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun z => B.indicator (fun z => ‖h z‖ * max M1 0) z) ?_ hdom_int ?_ ?_
    · intro n
      exact hv_dy.2.1.aestronglyMeasurable.mul
        (P_mo_139806.isTestFunction_pdx (hφ_test n)).1.continuous.aestronglyMeasurable
    · intro n
      filter_upwards with z
      rw [hpdx_val]
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |deriv P_mo_139806.bump2 z.1| * |P_mo_139806.chi n z.2|
            ≤ max M1 0 * 1 := mul_le_mul
              (le_trans (by simpa [Real.norm_eq_abs] using hM1 z.1) (le_max_left _ _))
              (hbound_chi n z.2) (abs_nonneg _) (le_max_right _ _)
          _ = max M1 0 := mul_one _
      · rw [indicator_of_notMem hz]
        have hzero : deriv P_mo_139806.bump2 z.1 * P_mo_139806.chi n z.2 = 0 := by
          simp only [B, mem_prod, mem_Icc, not_and_or, not_le] at hz
          rcases hz with (h1 | h1) | (h1 | h1)
          · have : deriv P_mo_139806.bump2 z.1 = 0 := by
              have hgt : 2 < |z.1| := by linarith [neg_le_abs z.1]
              have hev : (P_mo_139806.bump2 : ℝ → ℝ) =ᶠ[𝓝 z.1] 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with w hw
                exact P_mo_139806.bump2_eq_zero_of_abs_ge (le_of_lt hw)
              simp [hev.deriv_eq]
            simp [this]
          · have : deriv P_mo_139806.bump2 z.1 = 0 := by
              have hgt : 2 < |z.1| := by linarith [le_abs_self z.1]
              have hev : (P_mo_139806.bump2 : ℝ → ℝ) =ᶠ[𝓝 z.1] 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with w hw
                exact P_mo_139806.bump2_eq_zero_of_abs_ge (le_of_lt hw)
              simp [hev.deriv_eq]
            simp [this]
          · have hge : 1 / 2 ≤ |z.2| := by linarith [neg_le_abs z.2]
            simp [P_mo_139806.chi_eq_zero_of_abs_ge_half hge]
          · have hge : 1 / 2 ≤ |z.2| := by linarith [le_abs_self z.2]
            simp [P_mo_139806.chi_eq_zero_of_abs_ge_half hge]
        simp [hzero]
    · have hae_ne : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
        rw [ae_iff]
        have : {z : ℝ × ℝ | ¬z.2 ≠ 0} = univ ×ˢ {(0 : ℝ)} := by
          ext z; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]
        simp
      filter_upwards [hae_ne] with z hz
      have hpos : 0 < |z.2| := abs_pos.mpr hz
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * |z.2|))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [hpdx_val]
      have hge : 1 / (2 * ((n : ℝ) + 1)) ≤ |z.2| := by
        have hlt : 1 / (2 * |z.2|) < (n : ℝ) + 1 := by
          calc
            1 / (2 * |z.2|) < (N : ℝ) := hN
            _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
            _ < (n : ℝ) + 1 := lt_add_one _
        have h2 : 0 < 2 * |z.2| := by positivity
        have h3 : 0 < 2 * ((n : ℝ) + 1) := by positivity
        rw [div_le_iff₀ h3]
        have := (div_lt_iff₀ h2).mp hlt
        linarith
      simp [P_mo_139806.chi_eq_zero_of_abs_ge hge]
  have hconst_tend : Tendsto (fun n => ∫ z, h z * pdx (φ n) z) atTop (nhds c) := by
    simp_rw [hc_eq]
    exact tendsto_const_nhds
  have hc0 : c = 0 := tendsto_nhds_unique hconst_tend htend
  have hc_ne : c ≠ 0 := by
    simp only [c, neg_ne_zero]
    exact mul_ne_zero (ne_of_gt P_mo_139806.bump1_integral_pos)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact hc_ne hc0
