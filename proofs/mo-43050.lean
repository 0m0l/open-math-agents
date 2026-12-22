import OMAStatements.S_mo_43050

open Function Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal

namespace OMA.S_mo_43050

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

noncomputable def polynomialBound (T : E →L[ℂ] E) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (‖T‖ + 1) * polynomialBound T r n + r ^ n

lemma polynomialBound_pos (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 < polynomialBound T r n := by
  induction n with
  | zero => simp [polynomialBound]
  | succ n hn =>
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) hn) (pow_nonneg hr _)

lemma telescoping_norm (T : E →L[ℂ] E) (z : ℂ) (x : E) (n : ℕ) :
    ‖(T ^ n) x - z ^ n • x‖ ≤ polynomialBound T ‖z‖ n * ‖T x - z • x‖ := by
  induction n with
  | zero => simp [polynomialBound]
  | succ n hn =>
    have hrec : (T ^ (n + 1)) x - z ^ (n + 1) • x =
        T ((T ^ n) x - z ^ n • x) + z ^ n • (T x - z • x) := by
      rw [pow_succ' T, pow_succ z]
      simp only [ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, mul_smul]
      abel
    have hT := T.le_opNorm ((T ^ n) x - z ^ n • x)
    have hmul : ‖T‖ * ‖(T ^ n) x - z ^ n • x‖ ≤
        (‖T‖ + 1) * (polynomialBound T ‖z‖ n * ‖T x - z • x‖) :=
      (mul_le_mul_of_nonneg_left hn (norm_nonneg T)).trans
        (mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (polynomialBound_pos T (norm_nonneg z) n).le (norm_nonneg _)))
    calc
      ‖(T ^ (n + 1)) x - z ^ (n + 1) • x‖
          ≤ ‖T ((T ^ n) x - z ^ n • x)‖ + ‖z ^ n • (T x - z • x)‖ := by
            rw [hrec]
            exact norm_add_le _ _
      _ ≤ (‖T‖ + 1) * (polynomialBound T ‖z‖ n * ‖T x - z • x‖) +
          ‖z‖ ^ n * ‖T x - z • x‖ := by
            rw [norm_smul, norm_pow]
            exact add_le_add (hT.trans hmul) le_rfl
      _ = _ := by simp only [polynomialBound]; ring

lemma lower_inside (T : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hpow : ∀ n x, c * ‖T ^ n‖ * ‖x‖ ≤ ‖(T ^ n) x‖)
    {a z : ℂ} (ha : a ∈ spectrum ℂ T) (hz : ‖z‖ < ‖a‖) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : E, b * ‖x‖ ≤ ‖z • x - T x‖ := by
  have ha0 : 0 < ‖a‖ := (norm_nonneg z).trans_lt hz
  have hratio : ‖z‖ / ‖a‖ < 1 := (div_lt_one ha0).2 hz
  have hlim : Tendsto (fun n : ℕ => (‖z‖ / ‖a‖) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hc).exists
  have hn' : ‖z‖ ^ n < c * ‖a‖ ^ n := by
    rwa [div_pow, div_lt_iff₀ (pow_pos ha0 n)] at hn
  have hrad : ‖a‖ ^ n ≤ ‖T ^ n‖ := by
    rw [← norm_pow]
    exact spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T n ha)
  have hgap : 0 < c * ‖T ^ n‖ - ‖z‖ ^ n :=
    sub_pos.mpr (hn'.trans_le (mul_le_mul_of_nonneg_left hrad hc.le))
  have hP := polynomialBound_pos T (norm_nonneg z) n
  refine ⟨(c * ‖T ^ n‖ - ‖z‖ ^ n) / polynomialBound T ‖z‖ n,
    div_pos hgap hP, fun x => ?_⟩
  have hrearr : c * ‖T ^ n‖ * ‖x‖ ≤
      polynomialBound T ‖z‖ n * ‖T x - z • x‖ + ‖z‖ ^ n * ‖x‖ := by
    calc
      _ ≤ ‖(T ^ n) x‖ := hpow n x
      _ ≤ ‖(T ^ n) x - z ^ n • x‖ + ‖z ^ n • x‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by
        rw [norm_smul, norm_pow]
        exact add_le_add (telescoping_norm T z x n) le_rfl
  rw [norm_sub_rev (z • x) (T x), div_mul_eq_mul_div, div_le_iff₀ hP]
  nlinarith only [hrearr]

lemma spectral_interior (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ spectrum ℂ T)
    {b : ℝ} (hb : 0 < b) (hlower : ∀ x : E, b * ‖x‖ ≤ ‖z • x - T x‖) :
    z ∈ interior (spectrum ℂ T) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨b / 2, by positivity, fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  by_contra hres
  let A : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) w - T
  let B : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) z - T
  have hA : IsUnit A := spectrum.notMem_iff.mp hres
  have hAu : (↑hA.unit : E →L[ℂ] E) = A := hA.unit_spec
  have hAnorm (x : E) : ‖w • x - T x‖ = ‖A x‖ := by
    simp [A, Algebra.algebraMap_eq_smul_one]
  have hdiff : A - B = (w - z) • (1 : E →L[ℂ] E) := by
    simp only [A, B, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  have hun (x : E) :
      (b / 2) * ‖x‖ ≤ ‖A x‖ := by
    have hdecomp : z • x - T x = (w • x - T x) + (z - w) • x := by
      rw [sub_smul]
      abel
    have hs := hlower x
    rw [hdecomp] at hs
    have htri := norm_add_le (w • x - T x) ((z - w) • x)
    rw [norm_smul, norm_sub_rev z w, hAnorm] at htri
    have hsmall := mul_le_mul_of_nonneg_right hw.le (norm_nonneg x)
    linarith
  let I : E →L[ℂ] E := ↑hA.unit⁻¹
  have hAI : A * I = 1 := by
    rw [← hAu]
    exact hA.unit.mul_inv
  have hI : ‖I‖ ≤ 2 / b := by
    apply ContinuousLinearMap.opNorm_le_bound I (by positivity)
    intro x
    have h := hun (I x)
    have hAx : A (I x) = x := by
      change (A * I) x = x
      rw [hAI]
      rfl
    rw [hAx] at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hb).2
    nlinarith only [h]
  have hsmall : ‖I * (A - B)‖ < 1 := by
    have hn : ‖A - B‖ ≤ ‖w - z‖ := by
      rw [hdiff]
      exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    calc
      _ ≤ ‖I‖ * ‖A - B‖ := norm_mul_le _ _
      _ ≤ (2 / b) * ‖w - z‖ :=
        mul_le_mul hI hn (norm_nonneg _) (by positivity)
      _ < (2 / b) * (b / 2) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = 1 := by field_simp
  have hB : IsUnit B := by
    have hfac : B = A * (1 - I * (A - B)) := by
      rw [mul_sub, mul_one, ← mul_assoc, hAI, one_mul, sub_sub_cancel]
    rw [hfac]
    exact hA.mul (isUnit_one_sub_of_norm_lt_one hsmall)
  exact hz (spectrum.mem_resolventSet_iff.mpr hB)

lemma spectrum_disk (T : E →L[ℂ] E) {a : ℂ} (ha : a ∈ spectrum ℂ T)
    (hmax : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖a‖) (hzero : 0 ∈ spectrum ℂ T)
    {c : ℝ} (hc : 0 < c) (hpow : ∀ n x, c * ‖T ^ n‖ * ‖x‖ ≤ ‖(T ^ n) x‖) :
    spectrum ℂ T = Metric.closedBall 0 ‖a‖ := by
  have hs := spectrum.isClosed (𝕜 := ℂ) T
  apply Subset.antisymm
  · intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hmax z hz
  by_cases ha0 : ‖a‖ = 0
  · simpa [ha0, Metric.closedBall_zero] using hzero
  have har : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
  have hInt : ∀ z ∈ Metric.ball (0 : ℂ) ‖a‖, z ∈ spectrum ℂ T → z ∈ interior (spectrum ℂ T) := by
    intro z hz hzs
    have hz' : ‖z‖ < ‖a‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨b, hb, hb'⟩ := lower_inside T hc hpow ha hz'
    exact spectral_interior T hzs hb hb'
  have hcover : Metric.ball (0 : ℂ) ‖a‖ ⊆ (interior (spectrum ℂ T)) ∪ (spectrum ℂ T)ᶜ := by
    intro z hz
    by_cases hzs : z ∈ spectrum ℂ T
    · exact Or.inl (hInt z hz hzs)
    · exact Or.inr hzs
  have hnz : (Metric.ball (0 : ℂ) ‖a‖ ∩ interior (spectrum ℂ T)).Nonempty :=
    ⟨0, Metric.mem_ball_self har, hInt 0 (Metric.mem_ball_self har) hzero⟩
  have hd : Metric.ball (0 : ℂ) ‖a‖ ⊆ interior (spectrum ℂ T) :=
    (convex_ball (0 : ℂ) ‖a‖).isPreconnected.subset_left_of_subset_union
      isOpen_interior hs.isOpen_compl (disjoint_compl_right_iff_subset.mpr interior_subset) hcover hnz
  rw [← closure_ball _ ha0]
  exact hs.closure_subset_iff.mpr (hd.trans interior_subset)

end Spectrum

end OMA.S_mo_43050

namespace OMA.S_mo_43050

section Branches

variable {μ : Measure Circle} {d : ℕ}

lemma lift_iterate (D : Covering μ d) (n : ℕ) (x : ℝ) :
    (D.circleMap^[n]) (x : Circle) = ((D.lift^[n]) x : Circle) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hn, D.map_lift]

lemma branch_inverse (D : Covering μ d) (n : ℕ) (i : Fin (d ^ n)) (y : Circle) :
    (D.circleMap^[n]) (branch D n i y) = y := by
  obtain ⟨k, hk⟩ := D.branchShift n i
  rw [branch, lift_iterate, hk _ (D.coordinate_range y), AddCircle.coe_add, D.coordinate_coe]
  have hzero : (((k : ℤ) : ℝ) : Circle) = 0 := by
    simpa [zsmul_eq_mul] using (AddCircle.coe_zsmul_period (1 : ℝ) k)
  rw [hzero, add_zero]

lemma weight_nonzero (D : Covering μ d) (n : ℕ) (x : Circle) :
    signedWeight D.circleMap D.derivative n x ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j _ => D.derivative_nonzero _

lemma weight_log (D : Covering μ d) (n : ℕ) (x : ℝ) :
    Real.log |signedWeight D.circleMap D.derivative n (x : Circle)| =
      ∑ j ∈ Finset.range n, Real.log |deriv D.lift ((D.lift^[j]) x)| := by
  rw [signedWeight, Finset.abs_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro j _
    rw [lift_iterate, D.derivative_lift]
  · exact fun j _ => abs_ne_zero.mpr (D.derivative_nonzero _)

lemma geom_tail_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ (n - j)) ≤ 1 / (1 - q) := by
  induction n with
  | zero => simp [div_nonneg, hq1.le]
  | succ n hn =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have hf : (∑ j ∈ Finset.range n, q ^ (n + 1 - j)) =
        q * ∑ j ∈ Finset.range n, q ^ (n - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n + 1 - j = n - j + 1 by omega, pow_succ']
    rw [hf]
    have hh := mul_le_mul_of_nonneg_left hn hq0.le
    have he : (1 - q) * (1 / (1 - q)) = 1 := by
      field_simp [ne_of_gt (sub_pos.mpr hq1)]
    nlinarith only [hh, he, hq1]

lemma branch_distortion (D : Covering μ d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n i y z,
      |signedWeight D.circleMap D.derivative n (branch D n i y)| ≤
        B * |signedWeight D.circleMap D.derivative n (branch D n i z)| := by
  obtain ⟨C, q, hC, hq0, hq1, hcontract⟩ := D.contraction
  obtain ⟨K, hK⟩ := D.log_lipschitz
  let M := (K : ℝ) * C * (1 / (1 - q))
  have hM : 0 ≤ M := by
    exact mul_nonneg (mul_nonneg K.coe_nonneg hC.le) (div_nonneg zero_le_one (sub_nonneg.mpr hq1.le))
  refine ⟨Real.exp M, by simpa using Real.exp_le_exp.mpr (show 0 ≤ M from hM), fun n i y z => ?_⟩
  obtain ⟨k, hshift⟩ := D.branchShift n i
  let x := D.branchLift n i (D.coordinate y)
  let x' := D.branchLift n i (D.coordinate z)
  have hyz : |D.coordinate y - D.coordinate z| ≤ 1 := by
    have hy := D.coordinate_range y
    have hz := D.coordinate_range z
    exact abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
  let Lg := fun t : ℝ => Real.log |deriv D.lift t|
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      Lg ((D.lift^[j]) x) - Lg ((D.lift^[j]) x') ≤ (K : ℝ) * C * q ^ (n - j) := by
    have hj' := (Finset.mem_range.mp hj).le
    have hh := hcontract (n - j) ((D.lift^[j]) x) ((D.lift^[j]) x')
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj'] at hh
    change |(D.lift^[j]) x - (D.lift^[j]) x'| ≤
      C * q ^ (n - j) * |(D.lift^[n]) x - (D.lift^[n]) x'| at hh
    have hxy : (D.lift^[n]) x = D.coordinate y + k := hshift _ (D.coordinate_range y)
    have hxz : (D.lift^[n]) x' = D.coordinate z + k := hshift _ (D.coordinate_range z)
    rw [hxy, hxz, add_sub_add_right_eq_sub] at hh
    have hlip := hK.dist_le_mul ((D.lift^[j]) x) ((D.lift^[j]) x')
    change dist (Lg ((D.lift^[j]) x)) (Lg ((D.lift^[j]) x')) ≤
      (K : ℝ) * dist ((D.lift^[j]) x) ((D.lift^[j]) x') at hlip
    simp only [Real.dist_eq] at hlip
    calc
      _ ≤ |Lg ((D.lift^[j]) x) - Lg ((D.lift^[j]) x')| := le_abs_self _
      _ ≤ _ := hlip
      _ ≤ (K : ℝ) * (C * q ^ (n - j) * 1) :=
        mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left hyz (mul_nonneg hC.le (pow_nonneg hq0.le _))))
          K.coe_nonneg
      _ = _ := by ring
  let a := |signedWeight D.circleMap D.derivative n (branch D n i y)|
  let b := |signedWeight D.circleMap D.derivative n (branch D n i z)|
  have hapos : 0 < a := abs_pos.mpr (weight_nonzero D _ _)
  have hbpos : 0 < b := abs_pos.mpr (weight_nonzero D _ _)
  have hlog : Real.log a - Real.log b ≤ M := by
    change Real.log |signedWeight D.circleMap D.derivative n (x : Circle)| -
      Real.log |signedWeight D.circleMap D.derivative n (x' : Circle)| ≤ M
    rw [weight_log, weight_log, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_tail_le hq0 hq1 n) (mul_nonneg K.coe_nonneg hC.le)
  have hexp := Real.exp_le_exp.mpr (show Real.log a ≤ M + Real.log b by linarith)
  rwa [Real.exp_add, Real.exp_log hapos, Real.exp_log hbpos] at hexp

end Branches

end OMA.S_mo_43050

namespace OMA.S_mo_43050

section Operator

variable {μ : Measure Circle} {d : ℕ} {mean : SquareSpace μ →L[ℂ] ℂ}
variable (D : Covering μ d) (T : MeanZero mean →L[ℂ] MeanZero mean)

lemma signedWeight_succ (n : ℕ) (x : Circle) :
    signedWeight D.circleMap D.derivative (n + 1) x =
      D.derivative x * signedWeight D.circleMap D.derivative n (D.circleMap x) := by
  unfold signedWeight
  rw [Finset.prod_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, mul_comm]

lemma operator_power
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      (T u : SquareSpace μ) x = (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x))
    (n : ℕ) (u : MeanZero mean) : ∀ᵐ x ∂μ,
    (((T ^ n) u : MeanZero mean) : SquareSpace μ) x =
      (signedWeight D.circleMap D.derivative n x : ℂ) * (u : SquareSpace μ) ((D.circleMap^[n]) x) := by
  induction n with
  | zero => exact Eventually.of_forall fun x => by simp [signedWeight]
  | succ n hn =>
    filter_upwards [hT ((T ^ n) u), D.invariant.quasiMeasurePreserving.ae hn] with x hx hy
    rw [pow_succ' T]
    change (T ((T ^ n) u) : SquareSpace μ) x =
      (signedWeight D.circleMap D.derivative (n + 1) x : ℂ) *
        (u : SquareSpace μ) ((D.circleMap^[n + 1]) x)
    rw [hx, hy, signedWeight_succ, Complex.ofReal_mul, Function.iterate_succ_apply, mul_assoc]

lemma square_integrable (f : SquareSpace μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

lemma norm_sq_integral (f : SquareSpace μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  congr 1
  funext x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

noncomputable def branchWeight (n : ℕ) (i : Fin (d ^ n)) (y : Circle) : ℝ :=
  |signedWeight D.circleMap D.derivative n (branch D n i y)| *
    D.density (branch D n i y) / D.density y

lemma density_positive (y : Circle) : 0 < D.density y := by
  obtain ⟨a, b, ha, hab, h⟩ := D.density_bounds
  exact ha.trans_le (h y).1

lemma branchWeight_positive (n : ℕ) (i : Fin (d ^ n)) (y : Circle) :
    0 < branchWeight D n i y :=
  div_pos (mul_pos (abs_pos.mpr (weight_nonzero D _ _)) (density_positive D _))
    (density_positive D _)

lemma branch_norm
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      (T u : SquareSpace μ) x = (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x))
    (n : ℕ) (i : Fin (d ^ n)) (u : MeanZero mean) :
    (∫ x in D.region n i, ‖(((T ^ n) u : MeanZero mean) : SquareSpace μ) x‖ ^ 2 ∂μ) =
      (∫ y, branchWeight D n i y * ‖(u : SquareSpace μ) y‖ ^ 2 ∂μ) ∧
    Integrable (fun y => branchWeight D n i y * ‖(u : SquareSpace μ) y‖ ^ 2) μ := by
  let F : Circle → ℝ := fun x => ‖(((T ^ n) u : MeanZero mean) : SquareSpace μ) x‖ ^ 2
  have hF : Integrable F μ := square_integrable _
  let g : Circle → ℝ := fun y => F (branch D n i y) *
    (D.density (branch D n i y) /
      (D.density y * |signedWeight D.circleMap D.derivative n (branch D n i y)|))
  have hg : Integrable g μ := D.branch_subst_integrable n i F hF
  have halmost : g =ᵐ[μ] fun y => branchWeight D n i y * ‖(u : SquareSpace μ) y‖ ^ 2 := by
    filter_upwards [(D.branch_ac n i).ae (operator_power D T hT n u)] with y hy
    change (((T ^ n) u : MeanZero mean) : SquareSpace μ) (branch D n i y) =
      (signedWeight D.circleMap D.derivative n (branch D n i y) : ℂ) *
        (u : SquareSpace μ) ((D.circleMap^[n]) (branch D n i y)) at hy
    dsimp [g, F, branchWeight]
    rw [hy, branch_inverse, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    field_simp [(density_positive D y).ne', weight_nonzero D n (branch D n i y)]

  refine ⟨(D.branch_subst n i F hF).trans (integral_congr_ae halmost), hg.congr halmost⟩

lemma branch_detects_zero
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      (T u : SquareSpace μ) x = (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x))
    (i : Fin (d ^ 1)) {u : MeanZero mean}
    (hu : (∫ x in D.region 1 i, ‖(T u : SquareSpace μ) x‖ ^ 2 ∂μ) = 0) : u = 0 := by
  have h := branch_norm D T hT 1 i u
  rw [pow_one, hu] at h
  have hae := (integral_eq_zero_iff_of_nonneg (μ := μ)
    (fun y => mul_nonneg (branchWeight_positive D 1 i y).le (sq_nonneg _)) h.2).1 h.1.symm
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with y hy h0
  change branchWeight D 1 i y * ‖(u : SquareSpace μ) y‖ ^ 2 = 0 at hy
  have hnorm : ‖(u : SquareSpace μ) y‖ = 0 := by
    have hsq := (mul_eq_zero.mp hy).resolve_left (branchWeight_positive D 1 i y).ne'
    exact (pow_eq_zero_iff (by decide)).mp hsq
  exact (norm_eq_zero.mp hnorm).trans h0.symm

lemma operator_not_surjective [Nontrivial (MeanZero mean)]
    (hd : 2 ≤ d)
    (hMean : ∀ f : SquareSpace μ, Integrable f (volume : Measure Circle) ∧ mean f = ∫ x, f x)
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      (T u : SquareSpace μ) x = (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x)) :
    ¬ Function.Surjective T := by
  classical
  let i : Fin (d ^ 1) := ⟨0, by simpa using (show 0 < d by omega)⟩
  let j : Fin (d ^ 1) := ⟨1, by simpa using (show 1 < d by omega)⟩
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i, j] at this
  obtain ⟨u, hu⟩ := exists_ne (0 : MeanZero mean)
  let p := (D.region 1 i).indicator (T u : SquareSpace μ)
  have hp : MemLp p 2 μ := (Lp.memLp (T u : SquareSpace μ)).indicator (D.region_measurable 1 i)
  let v₀ : SquareSpace μ := hp.toLp p
  have hvae : v₀ =ᵐ[μ] p := hp.coeFn_toLp
  have hhaar : v₀ =ᵐ[volume] p := hvae.filter_mono D.haar_ac.ae_le
  have hmean : mean v₀ = 0 := by
    rw [(hMean v₀).2, integral_congr_ae hhaar]
    change ∫ x, (D.region 1 i).indicator (T u : SquareSpace μ) x = 0
    rw [integral_indicator (D.region_measurable 1 i)]
    have hsub : (T u : SquareSpace μ) =ᵐ[volume.restrict (D.region 1 i)]
        fun x => (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x) :=
      ae_restrict_of_ae ((hT u).filter_mono D.haar_ac.ae_le)
    rw [integral_congr_ae hsub, D.branch_mean  i _ (hMean (u : SquareSpace μ)).1,
      ← (hMean (u : SquareSpace μ)).2]
    rw [show mean (u : SquareSpace μ) = 0 from u.property, mul_zero]
  let v : MeanZero mean := ⟨v₀, hmean⟩
  have hnz : v ≠ 0 := by
    intro hv
    have hv₀ : v₀ = 0 := congrArg Subtype.val hv
    apply hu (branch_detects_zero D T hT i ?_)
    have hzero : (T u : SquareSpace μ) =ᵐ[μ.restrict (D.region 1 i)] 0 := by
      filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem (D.region_measurable 1 i),
        ae_restrict_of_ae (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ))] with x hx hmem h0
      rw [hv₀, h0] at hx
      simpa [p, Set.indicator_of_mem hmem] using hx.symm
    have heq : (fun x => ‖(T u : SquareSpace μ) x‖ ^ 2) =ᵐ[μ.restrict (D.region 1 i)]
        (0 : Circle → ℝ) := hzero.mono (fun x hx => by simp [hx])
    rw [integral_congr_ae heq]
    simp
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj v
  have hzero : (T w : SquareSpace μ) =ᵐ[μ.restrict (D.region 1 j)] 0 := by
    rw [hw]
    change v₀ =ᵐ[μ.restrict (D.region 1 j)] 0
    filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem (D.region_measurable 1 j)]
      with x hx hmem
    exact hx.trans (Set.indicator_of_notMem (disjoint_left.mp (D.region_disjoint 1 hij) · hmem) _)
  have hw₀ := branch_detects_zero D T hT j (u := w) (by
    have heq : (fun x => ‖(T w : SquareSpace μ) x‖ ^ 2) =ᵐ[μ.restrict (D.region 1 j)]
        (0 : Circle → ℝ) := hzero.mono (fun x hx => by simp [hx])
    rw [integral_congr_ae heq]
    simp)
  rw [hw₀, map_zero] at hw
  exact hnz hw.symm

end Operator

end OMA.S_mo_43050

namespace OMA.S_mo_43050

section Comparison

variable {μ : Measure Circle} {d : ℕ} {mean : SquareSpace μ →L[ℂ] ℂ}
variable (D : Covering μ d) (T : MeanZero mean →L[ℂ] MeanZero mean)

lemma derivativeSum_pos (hd : 2 ≤ d) (n : ℕ) (y : Circle) :
    0 < derivativeSum D n y := by
  have hd' : 0 < d := by omega
  unfold derivativeSum
  apply Finset.sum_pos
  · exact fun i _ => abs_pos.mpr (weight_nonzero D _ _)
  · exact ⟨⟨0, pow_pos hd' n⟩, Finset.mem_univ _⟩

lemma branch_weight_comparison (D : Covering μ d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (i : Fin (d ^ n)) (y z : Circle),
      |signedWeight D.circleMap D.derivative n (branch D n i z)| / A ≤ branchWeight D n i y ∧
      branchWeight D n i y ≤ A * |signedWeight D.circleMap D.derivative n (branch D n i z)| := by
  obtain ⟨a,b,ha,hab,hden⟩ := D.density_bounds
  obtain ⟨B,hB,hdist⟩ := branch_distortion D
  have hb : 0 < b := ha.trans_le hab
  have hBA : 1 ≤ B * (b / a) :=
    one_le_mul_of_one_le_of_one_le hB ((one_le_div ha).mpr hab)
  have hBApos : 0 < B * (b / a) := zero_lt_one.trans_le hBA
  refine ⟨B * (b / a), hBA, fun n i y z => ?_⟩
  let w := fun x : Circle => |signedWeight D.circleMap D.derivative n (branch D n i x)|
  let s := D.density (branch D n i y)
  let t := D.density y
  have ht : 0 < t := density_positive D _
  have hs : 0 < s := density_positive D _
  have hratio_lo : a / b ≤ s / t :=
    (div_le_div_of_nonneg_right (hden _).1 hb.le).trans
      (div_le_div_of_nonneg_left hs.le ht (hden _).2)
  have hratio_hi : s / t ≤ b / a :=
    (div_le_div_of_nonneg_right (hden _).2 ht.le).trans
      (div_le_div_of_nonneg_left hb.le ha (hden _).1)
  change w z / (B * (b / a)) ≤ w y * s / t ∧
    w y * s / t ≤ (B * (b / a)) * w z
  simp only [mul_div_assoc]
  constructor
  · apply (div_le_iff₀ hBApos).2
    calc
      w z ≤ B * w y := hdist n i z y
      _ = (w y * (a / b)) * (B * (b / a)) := by field_simp [ha.ne', hb.ne']
      _ ≤ (w y * (s / t)) * (B * (b / a)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_lo (abs_nonneg _)) hBApos.le
  · calc
      w y * (s / t) ≤ w y * (b / a) := mul_le_mul_of_nonneg_left hratio_hi (abs_nonneg _)
      _ ≤ (B * w z) * (b / a) :=
        mul_le_mul_of_nonneg_right (hdist n i y z) (div_nonneg hb.le ha.le)
      _ = _ := by ring

lemma operator_norm_comparison
    (hT : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      (T u : SquareSpace μ) x = (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (z : Circle) (u : MeanZero mean),
      (derivativeSum D n z / A) * ‖u‖ ^ 2 ≤ ‖(T ^ n) u‖ ^ 2 ∧
      ‖(T ^ n) u‖ ^ 2 ≤ (A * derivativeSum D n z) * ‖u‖ ^ 2 := by
  obtain ⟨A,hA,hb⟩ := branch_weight_comparison D
  refine ⟨A, hA, fun n z u => ?_⟩
  let w := fun i : Fin (d ^ n) => |signedWeight D.circleMap D.derivative n (branch D n i z)|
  let F : Circle → ℝ := fun x => ‖(u : SquareSpace μ) x‖ ^ 2
  have hF : Integrable F μ := square_integrable _
  have hnorm : ‖u‖ ^ 2 = ∫ x, F x ∂μ := norm_sq_integral (u : SquareSpace μ)
  have hsum : ‖(T ^ n) u‖ ^ 2 =
      ∑ i : Fin (d ^ n), ∫ y, branchWeight D n i y * F y ∂μ := by
    let f : SquareSpace μ := ((T ^ n) u : MeanZero mean)
    change ‖f‖ ^ 2 = _
    rw [norm_sq_integral, ← setIntegral_univ, ← D.region_cover n]
    rw [integral_iUnion_fintype (D.region_measurable n) (D.region_disjoint n)
      (fun i => (square_integrable f).integrableOn)]
    exact Finset.sum_congr rfl (fun i _ => (branch_norm D T hT n i u).1)
  have hlo (i : Fin (d ^ n)) :
      (w i / A) * ‖u‖ ^ 2 ≤ ∫ y, branchWeight D n i y * F y ∂μ := by
    rw [hnorm, ← integral_const_mul]
    exact integral_mono (hF.const_mul _) (branch_norm D T hT n i u).2
      (fun y => mul_le_mul_of_nonneg_right (hb n i y z).1 (sq_nonneg _))
  have hhi (i : Fin (d ^ n)) :
      (∫ y, branchWeight D n i y * F y ∂μ) ≤ (A * w i) * ‖u‖ ^ 2 := by
    rw [hnorm, ← integral_const_mul]
    exact integral_mono (branch_norm D T hT n i u).2 (hF.const_mul _)
      (fun y => mul_le_mul_of_nonneg_right (hb n i y z).2 (sq_nonneg _))
  rw [hsum]
  constructor
  · calc
      _ = ∑ i : Fin (d ^ n), (w i / A) * ‖u‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        rfl
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlo i
  · calc
      _ ≤ ∑ i : Fin (d ^ n), (A * w i) * ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hhi i
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl

lemma operator_power_norm_sq [Nontrivial (MeanZero mean)] (A : ℝ) (hA : 0 < A)
    (hd : 2 ≤ d) (n : ℕ) (y : Circle)
    (h : ∀ u : MeanZero mean,
      (derivativeSum D n y / A) * ‖u‖ ^ 2 ≤ ‖(T ^ n) u‖ ^ 2 ∧
      ‖(T ^ n) u‖ ^ 2 ≤ (A * derivativeSum D n y) * ‖u‖ ^ 2) :
    derivativeSum D n y / A ≤ ‖T ^ n‖ ^ 2 ∧
      ‖T ^ n‖ ^ 2 ≤ A * derivativeSum D n y := by
  have hS := derivativeSum_pos D hd n y
  constructor
  · obtain ⟨u, hu⟩ := exists_ne (0 : MeanZero mean)
    have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hop : ‖(T ^ n) u‖ ^ 2 ≤ (‖T ^ n‖ * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg ((T ^ n) u)) (mul_nonneg (norm_nonneg (T ^ n)) hu0.le)).mpr
        ((T ^ n).le_opNorm u)
    rw [mul_pow] at hop
    exact le_of_mul_le_mul_right ((h u).1.trans hop) (pow_pos hu0 _)
  · let b := A * derivativeSum D n y
    have hb : 0 ≤ b := mul_nonneg hA.le hS.le
    have hop : ‖T ^ n‖ ≤ Real.sqrt b := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro u
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hb]
      exact (h u).2
    have hsq := (sq_le_sq₀ (norm_nonneg (T ^ n)) (Real.sqrt_nonneg b)).mpr hop
    simpa only [Real.sq_sqrt hb] using hsq

end Comparison

end OMA.S_mo_43050

namespace OMA.S_mo_43050

section Radius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

lemma norm_root_limit (T : E →L[ℂ] E) {z : ℂ}
    (hR : (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T) :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖z‖) := by
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  rw [← hR] at hlim
  have hreal := (ENNReal.continuousAt_toReal ENNReal.coe_ne_top).tendsto.comp hlim
  simpa [Function.comp_def, Real.rpow_nonneg] using hreal

lemma positive_radius (T : E →L[ℂ] E) {R m : ℝ} (hm : 0 < m)
    (hT : ∀ x, m * ‖x‖ ≤ ‖T x‖)
    (hlim : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 R)) :
    0 < R := by
  have hpower (n : ℕ) (u : E) : m ^ n * ‖u‖ ≤ ‖(T ^ n) u‖ := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ' m, pow_succ' T, ContinuousLinearMap.mul_apply, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hn hm.le).trans (hT _)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hop (n : ℕ) : m ^ n ≤ ‖T ^ n‖ :=
    le_of_mul_le_mul_right ((hpower n x).trans ((T ^ n).le_opNorm x)) hx0
  apply hm.trans_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hroot := Real.rpow_le_rpow (pow_nonneg hm.le n) (hop n)
    (div_nonneg zero_le_one hn0.le)
  rw [← Real.rpow_natCast_mul hm.le, show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn0.ne'], Real.rpow_one] at hroot
  exact hroot

lemma squeeze_root {w v : ℕ → ℝ} {A R : ℝ} (hA : 0 < A)
    (hw : ∀ n, 0 ≤ w n) (hv : ∀ n, 0 ≤ v n)
    (hlo : ∀ n, (w n) ^ 2 / A ≤ v n) (hhi : ∀ n, v n ≤ A * (w n) ^ 2)
    (hlim : Tendsto (fun n : ℕ => w n ^ (1 / (n : ℝ))) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => v n ^ (1 / (2 * (n : ℝ)))) atTop (𝓝 R) := by
  let p := fun n : ℕ => 1 / (2 * (n : ℝ))
  have hp : Tendsto p atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    simpa only [p, one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp ht)
  have hAp : Tendsto (fun n => A ^ p n) atTop (𝓝 1) := by
    have ht := (Real.continuousAt_const_rpow (a := A) (b := 0) hA.ne').tendsto.comp hp
    simpa [Function.comp_def] using ht
  have hlow : Tendsto (fun n : ℕ => w n ^ (1 / (n : ℝ)) / A ^ p n) atTop (𝓝 R) := by
    have ht := hlim.div hAp one_ne_zero
    change Tendsto (fun n : ℕ => w n ^ (1 / (n : ℝ)) / A ^ p n) atTop (𝓝 (R / 1)) at ht
    simpa only [div_one] using ht
  have hupp : Tendsto (fun n : ℕ => A ^ p n * w n ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
    simpa using hAp.mul hlim
  change Tendsto (fun n => v n ^ p n) atTop (𝓝 R)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp0 : 0 ≤ p n := by dsimp [p]; positivity
    have hhalf : (w n ^ 2) ^ p n = w n ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast_mul (hw n)]
      congr 1
      dsimp [p]
      push_cast
      field_simp
    have h := Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hA.le) (hlo n) hp0
    rw [Real.div_rpow (sq_nonneg _) hA.le, hhalf] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp0 : 0 ≤ p n := by dsimp [p]; positivity
    have hhalf : (w n ^ 2) ^ p n = w n ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast_mul (hw n)]
      congr 1
      dsimp [p]
      push_cast
      field_simp
    have h := Real.rpow_le_rpow (hv n) (hhi n) hp0
    rw [Real.mul_rpow hA.le (sq_nonneg _), hhalf] at h
    exact h

set_option maxHeartbeats 700000 in
lemma assemble_spectrum {Y : Type*} [Zero Y] (T : E →L[ℂ] E) (S : ℕ → Y → ℝ)
    (hS : ∀ n y, 0 < S n y) (hN : ¬ Function.Surjective T)
    (hComp : ∃ A : ℝ, 1 ≤ A ∧ ∀ n y (u : E),
      S n y / A * ‖u‖ ^ 2 ≤ ‖(T ^ n) u‖ ^ 2 ∧
      ‖(T ^ n) u‖ ^ 2 ≤ A * S n y * ‖u‖ ^ 2)
    (hOp : ∀ A : ℝ, 0 < A → (∀ n y (u : E),
      S n y / A * ‖u‖ ^ 2 ≤ ‖(T ^ n) u‖ ^ 2 ∧
      ‖(T ^ n) u‖ ^ 2 ≤ A * S n y * ‖u‖ ^ 2) →
      ∀ n y, S n y / A ≤ ‖T ^ n‖ ^ 2 ∧ ‖T ^ n‖ ^ 2 ≤ A * S n y) :
    ∃ R : ℝ, 0 < R ∧ spectrum ℂ T = Metric.closedBall 0 R ∧
      ∀ y, Tendsto (fun n : ℕ => S n y ^ (1 / (2 * (n : ℝ)))) atTop (𝓝 R) := by
  have hzero : (0 : ℂ) ∈ spectrum ℂ T := by
    apply spectrum.zero_mem
    intro h
    apply hN
    intro x
    let I : E →L[ℂ] E := ↑h.unit⁻¹
    refine ⟨I x, ?_⟩
    have hi : T * I = 1 := by
      rw [← h.unit_spec]
      exact h.unit.mul_inv
    change (T * I) x = x
    rw [hi]
    rfl
  obtain ⟨z, hz, hzR⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty ⟨0, hzero⟩
  have hlim := norm_root_limit T hzR
  have hzmax (w : ℂ) (hw : w ∈ spectrum ℂ T) : ‖w‖ ≤ ‖z‖ := by
    have h : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := le_iSup₂ (α := ℝ≥0∞) w hw
    rw [← hzR] at h
    exact ENNReal.coe_le_coe.mp h
  obtain ⟨A, hA, hcomp⟩ := hComp
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let m := Real.sqrt (S 1 0 / A)
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos (hS 1 0) hA0)
  have hmin (u : E) : m * ‖u‖ ≤ ‖T u‖ := by
    apply (sq_le_sq₀ (mul_nonneg hm.le (norm_nonneg u)) (norm_nonneg (T u))).mp
    change (Real.sqrt (S 1 0 / A) * ‖u‖) ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hS 1 0).le hA0.le)]
    simpa only [pow_one] using (hcomp 1 0 u).1
  have hR := positive_radius T hm hmin hlim
  refine ⟨‖z‖, hR, ?_, ?_⟩
  · apply spectrum_disk T hz hzmax hzero (div_pos zero_lt_one hA0)
    intro n u
    have hnr := (hOp A hA0 hcomp n 0).2
    have hfac : ((1 / A) * ‖T ^ n‖) ^ 2 ≤ S n 0 / A := by
      rw [mul_pow]
      calc
        (1 / A) ^ 2 * ‖T ^ n‖ ^ 2 ≤ (1 / A) ^ 2 * (A * S n 0) :=
          mul_le_mul_of_nonneg_left hnr (sq_nonneg _)
        _ = _ := by field_simp [hA0.ne']
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (div_pos zero_lt_one hA0).le
      (norm_nonneg (T ^ n))) (norm_nonneg u)) (norm_nonneg ((T ^ n) u))).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)).trans (hcomp n 0 u).1
  · intro y
    have hob n := hOp A hA0 hcomp n y
    apply squeeze_root (w := fun n => ‖T ^ n‖) (v := fun n => S n y)
      hA0 (fun n => norm_nonneg (T ^ n)) (fun n => (hS n y).le) _ _ hlim
    · intro n
      exact (div_le_iff₀ hA0).2 (by simpa [mul_comm] using (hob n).2)
    · intro n
      simpa only [mul_comm A] using (div_le_iff₀ hA0).1 (hob n).1

end Radius

end OMA.S_mo_43050

open OMA.S_mo_43050

theorem OMA.solution : type_of% @OMA.S_mo_43050.main := by
  intro μ _ d hd D mean hMean hN T hT
  letI : Nontrivial (MeanZero mean) := hN
  apply assemble_spectrum T (derivativeSum D) (derivativeSum_pos D hd)
    (operator_not_surjective D T hd hMean hT) (operator_norm_comparison D T hT)
  intro A hA hComp n y
  exact operator_power_norm_sq D T A hA hd n y (hComp n y)
