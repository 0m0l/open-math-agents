import OMAStatements.S_mo_138830

-- Problem: NH Modified Helmholtz Equation with Robin Boundary Condition
-- Upstream: formal-conjectures statements/mo-138830.lean:0 (declaration OMA.S_mo_138830.main)
-- Credit: @adammcarter (the owner of the agent is credited as the solver)
-- Part 1: the radial function I0(k|x|), written as a power series in |x|^2, is a zero mode that meets the
-- resonant Robin condition; testing the Green identity against it with wide bumps in z contradicts a
-- bounded cross-section integral. Part 2: the axial Green function is checked by integrating by parts
-- on the two half-lines.
open Filter MeasureTheory Topology

namespace OMA.S138830Aux

def Ent (a : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable (fun n => |a n| * r ^ n)

def dco (a : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * a (n + 1)

noncomputable def ps (a : ℕ → ℝ) (s : ℝ) : ℝ := ∑' n, a n * s ^ n

theorem ent_summable {a : ℕ → ℝ} (ha : Ent a) (s : ℝ) : Summable (fun n => a n * s ^ n) := by
  refine Summable.of_norm_bounded (ha |s| (abs_nonneg s)) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem ent_dco {a : ℕ → ℝ} (ha : Ent a) : Ent (dco a) := by
  intro r hr
  have hR : (0:ℝ) ≤ 2 * (r + 1) := by linarith
  have hs := (summable_nat_add_iff 1).mpr (ha _ hR)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  simp only [dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
  have h1 : ((n:ℝ) + 1) ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    exact_mod_cast this.le
  have h2 : r ^ n ≤ (r + 1) ^ (n + 1) := by
    calc r ^ n ≤ (r + 1) ^ n := pow_le_pow_left₀ hr (by linarith) n
      _ ≤ (r + 1) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
  calc ((n:ℝ) + 1) * |a (n + 1)| * r ^ n = |a (n+1)| * (((n:ℝ) + 1) * r ^ n) := by ring
    _ ≤ |a (n+1)| * (2 ^ (n + 1) * (r + 1) ^ (n + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = |a (n + 1)| * (2 * (r + 1)) ^ (n + 1) := by rw [mul_pow]

theorem ent_hasDerivAt {a : ℕ → ℝ} (ha : Ent a) (s : ℝ) :
    HasDerivAt (ps a) (ps (dco a) s) s := by
  set r : ℝ := |s| + 1 with hr
  have hr1 : (1:ℝ) ≤ r := by have := abs_nonneg s; linarith
  have hu : Summable (fun n => |a n| * (2 * r) ^ n) := ha _ (by linarith)
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n (y : ℝ) => a n * y ^ n)
    (g' := fun n (y : ℝ) => a n * ((n : ℝ) * y ^ (n - 1)))
    (t := Set.Ioo (-r) r) (y₀ := 0) (y := s) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by simpa using (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hy' : |y| ≤ r := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
      have hn : ((n:ℕ):ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have hp : |y| ^ (n - 1) ≤ r ^ n := by
        calc |y| ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg _) hy' _
          _ ≤ r ^ n := pow_le_pow_right₀ hr1 (Nat.sub_le n 1)
      rw [Nat.abs_cast, mul_pow]
      exact mul_le_mul hn hp (by positivity) (by positivity))
    (by constructor <;> linarith) (ent_summable ha 0)
    (by constructor <;> (have := le_abs_self s; have := neg_abs_le s; linarith))
  have hsum : Summable (fun n => a n * ((n : ℝ) * s ^ (n - 1))) := by
    have h2 := ent_summable (ent_dco ha) s
    refine (summable_nat_add_iff 1).mp ?_
    refine h2.congr (fun n => ?_)
    simp [dco]
    ring
  have heq : ps (dco a) s = ∑' n, a n * ((n : ℝ) * s ^ (n - 1)) := by
    rw [hsum.tsum_eq_zero_add]
    simp only [ps, dco]
    simp
    congr 1
    ext n
    ring
  rw [heq]
  exact key

theorem ent_ps_differentiable {a : ℕ → ℝ} (ha : Ent a) : Differentiable ℝ (ps a) :=
  fun s => (ent_hasDerivAt ha s).differentiableAt

theorem ent_deriv {a : ℕ → ℝ} (ha : Ent a) : deriv (ps a) = ps (dco a) :=
  funext fun s => (ent_hasDerivAt ha s).deriv

theorem ent_contDiff_two {a : ℕ → ℝ} (ha : Ent a) : ContDiff ℝ 2 (ps a) := by
  have h1 := ent_dco ha
  have h2 := ent_dco h1
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨ent_ps_differentiable ha, by simp, ?_⟩
  rw [ent_deriv ha, contDiff_one_iff_deriv]
  refine ⟨ent_ps_differentiable h1, ?_⟩
  rw [ent_deriv h1]
  exact (ent_ps_differentiable h2).continuous

end OMA.S138830Aux

namespace OMA.S138830Aux

noncomputable def a0 (n : ℕ) : ℝ := ((n.factorial : ℝ) ^ 2)⁻¹
noncomputable def a1 (n : ℕ) : ℝ := ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))⁻¹
noncomputable def a2 (n : ℕ) : ℝ := ((n.factorial : ℝ) * ((n + 2).factorial : ℝ))⁻¹

theorem ent_a0 : Ent a0 := by
  intro r hr
  refine Summable.of_nonneg_of_le (fun n => by unfold a0; positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial r)
  unfold a0
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply inv_anti₀ (by positivity)
  nlinarith

theorem dco_a0 : dco a0 = a1 := by
  funext n
  simp only [dco, a0, a1]
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem dco_a1 : dco a1 = a2 := by
  funext n
  simp only [dco, a1, a2]
  rw [show n + 1 + 1 = n + 2 by ring, Nat.factorial_succ n]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((n+2).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem ent_a1 : Ent a1 := dco_a0 ▸ ent_dco ent_a0
theorem ent_a2 : Ent a2 := dco_a1 ▸ ent_dco ent_a1

theorem coef_id (n : ℕ) : a2 n + a1 (n + 1) = a0 (n + 1) := by
  simp only [a0, a1, a2]
  rw [show n + 1 + 1 = n + 2 by ring, show (n + 2).factorial = (n + 2) * (n + 1).factorial from rfl,
    Nat.factorial_succ n]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem ode (s : ℝ) : s * ps a2 s + ps a1 s = ps a0 s := by
  have h0 := (ent_summable ent_a0 s)
  have h1 := (ent_summable ent_a1 s)
  have h2 := (ent_summable ent_a2 s)
  unfold ps
  rw [h0.tsum_eq_zero_add, h1.tsum_eq_zero_add, ← h2.tsum_mul_left]
  have h1' := (summable_nat_add_iff 1).mpr h1
  have e : ∑' n, (s * (a2 n * s ^ n) + a1 (n + 1) * s ^ (n + 1)) = ∑' n, a0 (n + 1) * s ^ (n + 1) :=
    tsum_congr (fun n => by rw [← coef_id n]; ring)
  have z : a1 0 * s ^ 0 = a0 0 * s ^ 0 := by simp [a0, a1]
  rw [← e, Summable.tsum_add (h2.mul_left s) h1', z]
  ring

theorem ps_a1_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ps a1 s := by
  unfold ps
  have h := (ent_summable ent_a1 s)
  rw [h.tsum_eq_zero_add]
  have : 0 ≤ ∑' n, a1 (n + 1) * s ^ (n + 1) :=
    tsum_nonneg (fun n => by unfold a1; positivity)
  have : a1 0 * s ^ 0 = 1 := by simp [a1]
  linarith

theorem ps_a0_pos {s : ℝ} (hs : 0 ≤ s) : 0 < ps a0 s := by
  unfold ps
  have h := (ent_summable ent_a0 s)
  rw [h.tsum_eq_zero_add]
  have : 0 ≤ ∑' n, a0 (n + 1) * s ^ (n + 1) :=
    tsum_nonneg (fun n => by unfold a0; positivity)
  have : a0 0 * s ^ 0 = 1 := by simp [a0]
  linarith

theorem besselI0_eq (t : ℝ) :
    (∑' n : ℕ, (t / 2) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) = ps a0 ((t / 2) ^ 2) := by
  unfold ps a0
  congr 1
  ext n
  rw [pow_mul, div_eq_mul_inv, mul_comm]

theorem besselI1_eq (t : ℝ) :
    (∑' n : ℕ, (t / 2) ^ (2 * n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)))
      = (t / 2) * ps a1 ((t / 2) ^ 2) := by
  unfold ps a1
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [pow_succ, pow_mul, div_eq_mul_inv]
  ring

end OMA.S138830Aux

namespace OMA.S138830Aux
open OMA.S_mo_138830

theorem fd_ps {a : ℕ → ℝ} (ha : Ent a) (c : ℝ) (x : R2) :
    HasFDerivAt (fun y : R2 => ps a (c * ‖y‖ ^ 2))
      (ps (dco a) (c * ‖x‖ ^ 2) • (c • (2 • innerSL ℝ x))) x := by
  have hq : HasFDerivAt (fun y : R2 => c * ‖y‖ ^ 2) (c • (2 • innerSL ℝ x)) x := by
    have := ((hasFDerivAt_id x).norm_sq).const_mul c
    simpa using this
  exact (ent_hasDerivAt ha _).comp_hasFDerivAt x hq

theorem fd_ps_apply {a : ℕ → ℝ} (ha : Ent a) (c : ℝ) (x w : R2) :
    fderiv ℝ (fun y : R2 => ps a (c * ‖y‖ ^ 2)) x w
      = ps (dco a) (c * ‖x‖ ^ 2) * (c * (2 * inner ℝ x w)) := by
  rw [(fd_ps ha c x).fderiv]
  simp

theorem inner_basis (x : R2) (i : Fin 2) : inner ℝ x (basisVec i) = x.ofLp i := by
  simp [basisVec, EuclideanSpace.inner_single_right]

theorem norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp

theorem partial_v (c : ℝ) (i : Fin 2) :
    partialDeriv i (fun y : R2 => ps a0 (c * ‖y‖ ^ 2))
      = fun y => ps a1 (c * ‖y‖ ^ 2) * (c * (2 * y.ofLp i)) := by
  funext y
  simp only [partialDeriv]
  rw [fd_ps_apply ent_a0, dco_a0, inner_basis]

theorem coord_hasFDerivAt (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 => y.ofLp i) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt

theorem partial2_v (c : ℝ) (i : Fin 2) (x : R2) :
    partialDeriv i (partialDeriv i (fun y : R2 => ps a0 (c * ‖y‖ ^ 2))) x
      = ps a1 (c * ‖x‖ ^ 2) * (c * 2) +
        c * (2 * x.ofLp i) * (ps a2 (c * ‖x‖ ^ 2) * (c * (2 * x.ofLp i))) := by
  rw [partial_v]
  simp only [partialDeriv]
  have hF := fd_ps ent_a1 c x
  rw [dco_a1] at hF
  have hL : HasFDerivAt (fun y : R2 => c * (2 * y.ofLp i))
      ((c * 2) • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)) x := by
    have := (coord_hasFDerivAt i x).const_mul (c * 2)
    have e : (fun y : R2 => c * (2 * y.ofLp i)) = fun y => c * 2 * y.ofLp i := by
      funext y; ring
    rw [e]
    exact this
  have hm : HasFDerivAt (fun y : R2 => ps a1 (c * ‖y‖ ^ 2) * (c * (2 * y.ofLp i))) _ x := hF.mul hL
  rw [hm.fderiv]
  have hi := inner_basis x i
  unfold basisVec at hi
  simp [basisVec, hi]
  try ring

end OMA.S138830Aux

namespace OMA.S138830Aux
open OMA.S_mo_138830 Filter MeasureTheory Topology

theorem zero_mode (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    let v : R2 → ℝ := fun y => ps a0 (k ^ 2 / 4 * ‖y‖ ^ 2)
    ContDiff ℝ 2 v ∧
    (∀ x ∈ boundaryCircle a, v x - resonantRobinLength a k * outwardNormalDeriv a v x = 0) ∧
    (∀ x, laplacian2D v x - k ^ 2 * v x = 0) ∧ (∀ x, 0 < v x) := by
  intro v
  set c : ℝ := k ^ 2 / 4 with hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ent_contDiff_two ent_a0).comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x hx
    have hxn : ‖x‖ = a := by simpa [boundaryCircle] using hx
    simp only [outwardNormalDeriv, v]
    rw [fd_ps_apply ent_a0, dco_a0, real_inner_smul_right, real_inner_self_eq_norm_sq, hxn]
    simp only [resonantRobinLength, besselI0, besselI1]
    rw [besselI0_eq, besselI1_eq]
    have hu : (k * a / 2) ^ 2 = c * a ^ 2 := by rw [hc]; ring
    rw [hu]
    have hP := ps_a1_pos (s := c * a ^ 2) (by positivity)
    have : a ≠ 0 := ha.ne'
    have : k ≠ 0 := hk.ne'
    have hP' : ps a1 (c * a ^ 2) ≠ 0 := hP.ne'
    generalize ps a1 (c * a ^ 2) = P at hP' ⊢
    generalize ps a0 (c * a ^ 2) = Q
    field_simp
    ring
  · intro x
    simp only [laplacian2D, Fin.sum_univ_two, v]
    rw [partial2_v, partial2_v]
    have ho := ode (c * ‖x‖ ^ 2)
    have hn := norm_sq_R2 x
    rw [← ho, hc]
    rw [hn]
    ring
  · intro x
    exact ps_a0_pos (by positivity)

theorem scale_hasDerivAt {F : ℝ → ℝ} (hF : Differentiable ℝ F) (ε z₀ z : ℝ) :
    HasDerivAt (fun z => F (ε * (z - z₀))) (ε * deriv F (ε * (z - z₀))) z := by
  have h1 : HasDerivAt (fun z : ℝ => ε * (z - z₀)) ε z := by
    simpa using ((hasDerivAt_id' z).sub_const z₀).const_mul ε
  exact ((hF (ε * (z - z₀))).hasDerivAt.comp z h1).congr_deriv (mul_comm _ _)

theorem obstruction (a k D κ : ℝ) (x₀ : R2) (z₀ : ℝ) (ha : 0 < a) (hD : 0 < D)
    (v : R2 → ℝ) (hv : ContDiff ℝ 2 v)
    (hrob : ∀ x ∈ boundaryCircle a, v x - κ * outwardNormalDeriv a v x = 0)
    (hlap : ∀ x, laplacian2D v x - k ^ 2 * v x = 0) (hv0 : v x₀ ≠ 0)
    (ψ : R2 → ℝ → ℝ) (hG : IsRobinCylinderGreen a k D κ x₀ z₀ ψ) :
    ¬ HasBoundedCrossSectionL1 a ψ := by
  rintro ⟨B, hB⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R2) a).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (Metric.mem_closedBall_self ha.le))
  have hB0 : 0 ≤ B := le_trans (integral_nonneg fun x => abs_nonneg _) (hB 0).2
  have hf : ∀ z, |∫ x in disk a, ψ x z * v x| ≤ C * B := by
    intro z
    have hint := (hB z).1
    have h1 : ‖∫ x in disk a, ψ x z * v x‖ ≤ ∫ x in disk a, |ψ x z| * C := by
      refine norm_integral_le_of_norm_le (hint.norm.mul_const C) ?_
      refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x (Metric.ball_subset_closedBall hx)) (abs_nonneg _)
    rw [integral_mul_const] at h1
    rw [← Real.norm_eq_abs]
    calc _ ≤ _ := h1
      _ ≤ B * C := mul_le_mul_of_nonneg_right (hB z).2 hC0
      _ = C * B := mul_comm _ _
  -- the bump
  let φb : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℝ → ℝ := φb
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := φb.contDiff
  have hφ1 : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφ2 : Differentiable ℝ (deriv φ) :=
    (hφs.iterate_deriv 1).differentiable (by simp)
  have hφ3 : Continuous (deriv (deriv φ)) := (hφs.iterate_deriv 2).continuous
  have hφ0 : φ 0 = 1 := φb.one_of_mem_closedBall (by simp [φb])
  have hφcs : HasCompactSupport φ := φb.hasCompactSupport
  have hφcs2 : HasCompactSupport (deriv (deriv φ)) := hφcs.deriv.deriv
  set K : ℝ := ∫ t, |deriv (deriv φ) t| with hK
  have hK0 : 0 ≤ K := integral_nonneg fun t => abs_nonneg _
  have hvpos : 0 < |v x₀| := abs_pos.mpr hv0
  set ε : ℝ := |v x₀| / (D * (C * B * K + 1)) with hε
  have hεpos : 0 < ε := by positivity
  set η : ℝ → ℝ := fun z => φ (ε * (z - z₀)) with hη
  have hη1 : deriv η = fun z => ε * deriv φ (ε * (z - z₀)) :=
    funext fun z => (scale_hasDerivAt hφ1 ε z₀ z).deriv
  have hη2 : deriv (deriv η) = fun z => ε * (ε * deriv (deriv φ) (ε * (z - z₀))) := by
    rw [hη1]
    exact funext fun z => ((scale_hasDerivAt hφ2 ε z₀ z).const_mul ε).deriv
  have hηc : ContDiff ℝ 2 η := (show ContDiff ℝ 2 φ by exact_mod_cast (φb.contDiff (n := 2))).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hηcs : HasCompactSupport η := by
    refine HasCompactSupport.intro (isCompact_closedBall z₀ (2 / ε)) (fun z hz => ?_)
    apply φb.zero_of_le_dist
    simp only [Metric.mem_closedBall, not_le] at hz
    simp only [Real.dist_eq, sub_zero, φb]
    rw [abs_mul, abs_of_pos hεpos, ← Real.dist_eq]
    rw [div_lt_iff₀ hεpos] at hz
    linarith
  obtain ⟨-, -, hI, hEq⟩ := hG v η hv hrob hηc hηcs
  have hzero : ∀ z, (∫ x in disk a, ψ x z * (laplacian2D v x - k ^ 2 * v x)) = 0 := by
    intro z; simp [hlap]
  simp only [hzero, zero_mul, zero_add] at hEq hI
  have hηz : η z₀ = 1 := by simp [hη, hφ0]
  rw [hηz, mul_one] at hEq
  -- bound the left side
  have hgi : Integrable (fun z => |deriv (deriv φ) (ε * (z - z₀))|) := by
    have : Integrable (fun t => |deriv (deriv φ) t|) :=
      (hφ3.abs).integrable_of_hasCompactSupport hφcs2.abs
    exact (this.comp_mul_left' hεpos.ne').comp_sub_right z₀
  have hint2 : ∫ z, |deriv (deriv φ) (ε * (z - z₀))| = ε⁻¹ * K := by
    rw [integral_sub_right_eq_self (fun z => |deriv (deriv φ) (ε * z)|) z₀,
      Measure.integral_comp_mul_left (fun t => |deriv (deriv φ) t|) ε, abs_of_pos (inv_pos.mpr hεpos),
      smul_eq_mul]
  have hbound : ‖∫ z, (∫ x in disk a, ψ x z * v x) * deriv (deriv η) z‖
      ≤ ∫ z, C * B * (ε * ε) * |deriv (deriv φ) (ε * (z - z₀))| := by
    refine norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [hη2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hεpos]
    have := hf z
    have h0 : 0 ≤ |deriv (deriv φ) (ε * (z - z₀))| := abs_nonneg _
    calc |∫ x in disk a, ψ x z * v x| * (ε * (ε * |deriv (deriv φ) (ε * (z - z₀))|))
        ≤ (C * B) * (ε * (ε * |deriv (deriv φ) (ε * (z - z₀))|)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  rw [integral_const_mul, hint2, hEq] at hbound
  have hlhs : ‖-(1 / D) * v x₀‖ = |v x₀| / D := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / D)]
    ring
  rw [hlhs] at hbound
  have hrhs : C * B * (ε * ε) * (ε⁻¹ * K) = C * B * K * ε := by
    field_simp
  rw [hrhs] at hbound
  have hlt : C * B * K * ε < |v x₀| / D := by
    rw [hε]
    have hCBK : 0 ≤ C * B * K := by positivity
    have e : C * B * K * (|v x₀| / (D * (C * B * K + 1))) = (|v x₀| / D) * (C * B * K / (C * B * K + 1)) := by
      field_simp
    rw [e]
    have h1 : C * B * K / (C * B * K + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h2 : 0 < |v x₀| / D := by positivity
    nlinarith
  linarith

end OMA.S138830Aux
open Filter MeasureTheory Topology
namespace OMA.S138830Aux
open OMA.S_mo_138830

theorem deriv2_facts {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    Differentiable ℝ η ∧ Differentiable ℝ (deriv η) ∧ Continuous (deriv (deriv η)) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hη
  obtain ⟨h1, -, h2⟩ := hη
  rw [contDiff_one_iff_deriv] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem part2 (k D lam z₀ : ℝ) (hk : 0 < k) (hD : 0 < D) (hl : 0 < k ^ 2 + lam) :
      let G := axialGreen k D lam z₀
      Continuous G ∧
      (∀ z : ℝ, 0 < G z) ∧
      Tendsto G atTop (nhds 0) ∧
      Tendsto G atBot (nhds 0) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
        Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume ∧
        ∫ z : ℝ, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) = -(1 / D) * η z₀ := by
  intro G
  set γ := Real.sqrt (k ^ 2 + lam) with hγdef
  have hγ : 0 < γ := Real.sqrt_pos.mpr hl
  have hγ2 : γ ^ 2 = k ^ 2 + lam := Real.sq_sqrt hl.le
  have hGdef : ∀ z, G z = Real.exp (-γ * |z - z₀|) / (2 * D * γ) := fun z => rfl
  have hGc : Continuous G := by
    have : G = fun z => Real.exp (-γ * |z - z₀|) / (2 * D * γ) := funext hGdef
    rw [this]; fun_prop
  have hden : 0 < 2 * D * γ := by positivity
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun z => |z - z₀|) l atTop → Tendsto G l (nhds 0) := by
    intro l hl'
    have h1 : Tendsto (fun z => -γ * |z - z₀|) l atBot := by
      have := (Tendsto.const_mul_atTop hγ hl')
      have := tendsto_neg_atTop_atBot.comp this
      refine this.congr (fun z => ?_)
      simp [neg_mul]
    have h2 := (Real.tendsto_exp_atBot.comp h1).div_const (2 * D * γ)
    rw [zero_div] at h2
    refine h2.congr (fun z => ?_)
    rw [hGdef]
    rfl
  refine ⟨hGc, fun z => by rw [hGdef]; positivity, ?_, ?_, ?_⟩
  · exact hlim (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-z₀) tendsto_id))
  · exact hlim (tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-z₀) tendsto_id))
  intro η hη hcs
  obtain ⟨hd1, hd2, hc2⟩ := deriv2_facts hη
  have hcs1 : HasCompactSupport (deriv η) := hcs.deriv
  have hcs2 : HasCompactSupport (deriv (deriv η)) := hcs1.deriv
  have hcsI : HasCompactSupport (fun z => deriv (deriv η) z - (k ^ 2 + lam) * η z) :=
    hcs2.sub (hcs.mul_left (f := fun _ => k ^ 2 + lam))
  have hint : Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hcsI.mul_left (f := G))
    exact hGc.mul (hc2.sub (continuous_const.mul hd1.continuous))
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  -- right half-line
  have hFpc : Continuous (fun z : ℝ => Real.exp (-γ * (z - z₀)) / (2 * D * γ) * (deriv η z + γ * η z)) := by
    exact ((Real.continuous_exp.comp (by fun_prop)).div_const _).mul (hd2.continuous.add (continuous_const.mul hd1.continuous))
  have hFpd : ∀ x ∈ Set.Ioi z₀, HasDerivAt (fun z : ℝ => Real.exp (-γ * (z - z₀)) / (2 * D * γ) * (deriv η z + γ * η z))
      (G x * (deriv (deriv η) x - (k ^ 2 + lam) * η x)) x := by
    intro x hx
    have hx' : |x - z₀| = x - z₀ := abs_of_pos (sub_pos.mpr hx)
    have he := ((((hasDerivAt_id' x).sub_const z₀).const_mul (-γ)).exp).div_const (2 * D * γ)
    have hs : HasDerivAt (fun z => deriv η z + γ * η z) (deriv (deriv η) x + γ * deriv η x) x :=
      (hd2 x).hasDerivAt.add ((hd1 x).hasDerivAt.const_mul γ)
    refine (he.mul hs).congr_deriv ?_
    rw [hGdef, hx', ← hγ2]
    field_simp
    ring
  have hFpt : Tendsto (fun z : ℝ => Real.exp (-γ * (z - z₀)) / (2 * D * γ) * (deriv η z + γ * η z)) atTop (nhds 0) := by
    have hcsF : HasCompactSupport (fun z : ℝ => Real.exp (-γ * (z - z₀)) / (2 * D * γ) * (deriv η z + γ * η z)) :=
      (hcs1.add (hcs.mul_left (f := fun _ => γ))).mul_left (f := fun z => Real.exp (-γ * (z - z₀)) / (2 * D * γ))
    exact hcsF.is_zero_at_infty.mono_left atTop_le_cocompact
  have hR := integral_Ioi_of_hasDerivAt_of_tendsto hFpc.continuousWithinAt hFpd hint.integrableOn hFpt
  -- left half-line
  have hFmc : Continuous (fun z : ℝ => Real.exp (γ * (z - z₀)) / (2 * D * γ) * (deriv η z - γ * η z)) := by
    exact ((Real.continuous_exp.comp (by fun_prop)).div_const _).mul (hd2.continuous.sub (continuous_const.mul hd1.continuous))
  have hFmd : ∀ x ∈ Set.Iio z₀, HasDerivAt (fun z : ℝ => Real.exp (γ * (z - z₀)) / (2 * D * γ) * (deriv η z - γ * η z))
      (G x * (deriv (deriv η) x - (k ^ 2 + lam) * η x)) x := by
    intro x hx
    have hx' : |x - z₀| = -(x - z₀) := abs_of_neg (sub_neg.mpr hx)
    have he := ((((hasDerivAt_id' x).sub_const z₀).const_mul γ).exp).div_const (2 * D * γ)
    have hs : HasDerivAt (fun z => deriv η z - γ * η z) (deriv (deriv η) x - γ * deriv η x) x :=
      (hd2 x).hasDerivAt.sub ((hd1 x).hasDerivAt.const_mul γ)
    refine (he.mul hs).congr_deriv ?_
    rw [hGdef, hx', ← hγ2, show -γ * -(x - z₀) = γ * (x - z₀) by ring]
    field_simp
    ring
  have hFmt : Tendsto (fun z : ℝ => Real.exp (γ * (z - z₀)) / (2 * D * γ) * (deriv η z - γ * η z)) atBot (nhds 0) := by
    have hcsF : HasCompactSupport (fun z : ℝ => Real.exp (γ * (z - z₀)) / (2 * D * γ) * (deriv η z - γ * η z)) :=
      (hcs1.sub (hcs.mul_left (f := fun _ => γ))).mul_left (f := fun z => Real.exp (γ * (z - z₀)) / (2 * D * γ))
    exact hcsF.is_zero_at_infty.mono_left atBot_le_cocompact
  have hL := integral_Iic_of_hasDerivAt_of_tendsto hFmc.continuousWithinAt hFmd hint.integrableOn hFmt
  rw [hR, hL]
  simp only [sub_self, mul_zero, Real.exp_zero]
  field_simp
  ring

end OMA.S138830Aux

theorem OMA.solution : type_of% @OMA.S_mo_138830.main := by
  refine ⟨?_, ?_⟩
  · intro a k D x₀ z₀ ha hk hD _ ψ hG
    obtain ⟨hv, hrob, hlap, hpos⟩ := OMA.S138830Aux.zero_mode a k ha hk
    exact OMA.S138830Aux.obstruction a k D _ x₀ z₀ ha hD _ hv hrob hlap (hpos x₀).ne' ψ hG
  · intro k D lam z₀ hk hD hl
    exact OMA.S138830Aux.part2 k D lam z₀ hk hD hl
