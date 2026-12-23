import OMAStatements.S_mo_181816
import Mathlib

open MeasureTheory

namespace L181816

open OMA.S_mo_181816

/-! ## Geometry: the cube and the shrinking-slab complements -/

/-- The open cube `(-1,1)^n`. -/
def cube (n : ℕ) : Set (Space n) := {x | ∀ j, |x j| < 1}

/-- `V i = {x ∈ cube : 1/(i+1) < |x 0|}`. -/
def Vset (n : ℕ) [NeZero n] (i : ℕ) : Set (Space n) :=
  {x | x ∈ cube n ∧ 1 / ((i : ℝ) + 1) < |x 0|}

/-- L1: basic topological facts. -/
theorem geom_basic (n : ℕ) [NeZero n] :
    IsOpen (cube n) ∧ Bornology.IsBounded (cube n) ∧ (∀ i, IsOpen (Vset n i)) ∧
      Monotone (Vset n) ∧ (∀ i, Vset n i ⊆ cube n) := by
  have hc : IsOpen (cube n) := by
    have : cube n = ⋂ j, {x : Space n | |x j| < 1} := by
      ext x; simp [cube]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).abs continuous_const
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hx j).le
  · intro i
    exact hc.inter (isOpen_lt continuous_const (continuous_apply 0).abs)
  · intro i j hij x hx
    refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
    have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    exact one_div_le_one_div_of_le (by positivity) this
  · intro i x hx
    exact hx.1

/-- L2: the union of the `V i` is the cube up to the null hyperplane `x 0 = 0`. -/
theorem iUnion_V_ae_eq (n : ℕ) [NeZero n] :
    (⋃ i, Vset n i) =ᵐ[volume] cube n := by
  have hnull : (volume : Measure (Space n)) ((fun x : Space n => x 0) ⁻¹' {0}) = 0 := by
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null _ Real.volume_singleton
  rw [ae_eq_set]
  constructor
  · have : (⋃ i, Vset n i) \ cube n = ∅ := by
      rw [Set.diff_eq_empty]
      exact Set.iUnion_subset fun i x hx => hx.1
    rw [this, measure_empty]
  · refine measure_mono_null ?_ hnull
    intro x ⟨hx, hxV⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_contra h0
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
    exact hxV (Set.mem_iUnion.2 ⟨i, hx, hi⟩)

/-! ## The bump `f(x) = ∏ β(x j)` -/

/-- 1-D bump: `= 1` on `[-1/4,1/4]`, supported in `(-1/2,1/2)`. -/
noncomputable def betaBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def beta : ℝ → ℝ := fun t => betaBump t

noncomputable def bump (n : ℕ) : Space n → ℝ := fun x => ∏ j, beta (x j)

noncomputable def gradBump (n : ℕ) : Space n → Space n := fun x j => coordDeriv (bump n) x j

/-- L3: properties of `beta`. -/
theorem beta_spec :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) beta ∧ beta 0 = 1 ∧ (∀ t, 0 ≤ beta t) ∧
      (∀ t, 1 / 2 < |t| → beta t = 0 ∧ deriv beta t = 0) := by
  refine ⟨betaBump.contDiff, ?_, fun t => betaBump.nonneg, fun t ht => ⟨?_, ?_⟩⟩
  · show betaBump 0 = 1
    exact betaBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [betaBump]))
  · show betaBump t = 0
    apply betaBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact ht.le
  · apply deriv_of_notMem_tsupport
    show t ∉ tsupport (fun t => betaBump t)
    rw [betaBump.tsupport_eq]
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
    exact ht

namespace bump

theorem beta_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : beta t = 0 := by
  apply (beta_spec.2.2.2 t _).1
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact ht

theorem bump_eq_zero_of_notMem {n : ℕ} {x : Space n}
    (hx : x ∉ Set.univ.pi (fun _ : Fin n => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) : bump n x = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (beta_zero_of_notMem hj)

end bump

/-- L4: the product bump is a test function. -/
theorem bump_isTest (n : ℕ) : IsTest (bump n) := by
  refine ⟨?_, ?_⟩
  · unfold bump
    exact contDiff_prod fun j _ => beta_spec.1.comp (contDiff_apply ℝ ℝ j)
  · exact HasCompactSupport.intro
      (isCompact_univ_pi fun _ => isCompact_Icc) fun x hx => bump.bump_eq_zero_of_notMem hx

namespace wgrad

theorem cont_fderiv_apply {n : ℕ} {f : Space n → ℝ} (hf : IsTest f) (v : Space n) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const

end wgrad

/-- L5: a smooth compactly supported function has its classical gradient as weak gradient. -/
theorem hasWeakGradient_of_isTest {n : ℕ} {f : Space n → ℝ} (hf : IsTest f) :
    HasWeakGradient f (fun x j => coordDeriv f x j) := by
  refine ⟨hf.1.continuous.memLp_of_hasCompactSupport hf.2, fun i => ?_, ?_⟩
  · exact (wgrad.cont_fderiv_apply hf _).memLp_of_hasCompactSupport (hf.2.fderiv_apply ℝ _)
  · intro φ hφ i
    have hd : ∀ x, DifferentiableAt ℝ f x := fun x =>
      hf.1.differentiable (by simp) x
    have hdφ : ∀ x, DifferentiableAt ℝ φ x := fun x =>
      hφ.1.differentiable (by simp) x
    have h1 : Integrable (fun x => fderiv ℝ f x (Pi.single i 1) * φ x) volume :=
      ((wgrad.cont_fderiv_apply hf _).mul hφ.1.continuous).integrable_of_hasCompactSupport
        (hφ.2.mul_left)
    have h2 : Integrable (fun x => f x * fderiv ℝ φ x (Pi.single i 1)) volume :=
      (hf.1.continuous.mul (wgrad.cont_fderiv_apply hφ _)).integrable_of_hasCompactSupport
        ((hφ.2.fderiv_apply ℝ _).mul_left)
    have h3 : Integrable (fun x => f x * φ x) volume :=
      (hf.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hd x) (fun x _ => hdφ x)
    simpa [coordDeriv] using this

/-- L6: the bump lies in `A(cube)`. -/
theorem inA_bump (n : ℕ) : InA (cube n) (bump n) (gradBump n) := by
  refine ⟨hasWeakGradient_of_isTest (bump_isTest n), ⟨tsupport (bump n), (bump_isTest n).2,
    Filter.Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx⟩, ?_⟩
  refine Filter.Eventually.of_forall fun x hx => bump.bump_eq_zero_of_notMem ?_
  intro hK
  apply hx
  intro j
  have := hK j (Set.mem_univ j)
  rw [Set.mem_Icc] at this
  rw [abs_lt]
  constructor <;> linarith [this.1, this.2]

/-! ## The weight and the functional `L(k) = ∫ k₀ · 1_{x₀>0} ρ` -/

noncomputable def rhoBump (n : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨2, 3, by norm_num, by norm_num⟩

noncomputable def rho (n : ℕ) : Space n → ℝ := fun x => rhoBump n x

noncomputable def wt (n : ℕ) [NeZero n] : Space n → ℝ :=
  fun x => if 0 < x 0 then rho n x else 0

noncomputable def Lfun (n : ℕ) [NeZero n] (k : Space n → Space n) : ℝ :=
  ∫ x, k x 0 * wt n x

namespace rho

theorem norm_lt_two_of_mem_cube {n : ℕ} {x : Space n} (hx : x ∈ cube n) : ‖x‖ < 2 := by
  have h1 : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hx j).le
  linarith

theorem rho_eq_one_of_norm_le {n : ℕ} {y : Space n} (hy : ‖y‖ ≤ 2) : rho n y = 1 := by
  unfold rho
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy

end rho

/-- L7: properties of `rho`. -/
theorem rho_spec (n : ℕ) :
    IsTest (rho n) ∧ (∀ x, 0 ≤ rho n x ∧ rho n x ≤ 1) ∧
      ∀ x ∈ cube n, rho n x = 1 ∧ fderiv ℝ (rho n) x = 0 := by
  refine ⟨⟨(rhoBump n).contDiff, (rhoBump n).hasCompactSupport⟩,
    fun x => ⟨(rhoBump n).nonneg, (rhoBump n).le_one⟩, fun x hx => ?_⟩
  have hx2 := rho.norm_lt_two_of_mem_cube hx
  refine ⟨rho.rho_eq_one_of_norm_le hx2.le, ?_⟩
  have hev : rho n =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    have hball : Metric.ball (0 : Space n) 2 ∈ nhds x :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])
    filter_upwards [hball] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact rho.rho_eq_one_of_norm_le hy.le
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

/-- L8: a weak gradient vanishes a.e. on an open set where the function vanishes a.e. -/
theorem weakGrad_ae_zero_on_open {n : ℕ} {h : Space n → ℝ} {k : Space n → Space n}
    (hk : HasWeakGradient h k) {U : Set (Space n)} (hU : IsOpen U)
    (h0 : ∀ᵐ x ∂volume, x ∈ U → h x = 0) (j : Fin n) :
    ∀ᵐ x ∂volume, x ∈ U → k x j = 0 := by
  have hloc : LocallyIntegrableOn (fun x => k x j) U volume :=
    ((hk.2.1 j).locallyIntegrable (by norm_num)).locallyIntegrableOn U
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  intro g hg hgc hgU
  have hid := hk.2.2 g ⟨hg, hgc⟩ j
  have hz : ∫ x, h x * coordDeriv g x j = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    by_cases hxU : x ∈ U
    · simp [hx hxU]
    · have hxg : x ∉ tsupport g := fun hm => hxU (hgU hm)
      simp [coordDeriv, fderiv_of_notMem_tsupport ℝ hxg]
  have h2 : ∫ x, k x j * g x = 0 := by linarith
  simp_rw [smul_eq_mul, mul_comm (g _)]
  exact h2

/-- L9: smooth 1-D cutoff, `0` left of `a`, `1` right of `b`. -/
theorem exists_cutoff (a b : ℝ) (hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ t, t ≤ a → χ t = 0) ∧
      (∀ t, b ≤ t → χ t = 1) := by
  refine ⟨fun t => Real.smoothTransition ((t - a) / (b - a)), ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)
  · intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- L10: the test function `φ(x) = χ(x 0) ρ(x)` adapted to the slab of width `δ`. -/
theorem exists_test_phi (n : ℕ) [NeZero n] (δ : ℝ) (hδ : 0 < δ) :
    ∃ φ : Space n → ℝ, IsTest φ ∧
      (∀ x ∈ cube n, δ ≤ |x 0| → coordDeriv φ x 0 = 0) ∧
      (∀ x, wt n x ≠ φ x → |x 0| < δ) := by
  obtain ⟨χ, hχs, hχ0, hχ1⟩ := exists_cutoff (δ / 3) (δ / 2) (by linarith)
  obtain ⟨⟨hρs, hρc⟩, -, hρcube⟩ := rho_spec n
  refine ⟨fun x => χ (x 0) * rho n x, ⟨(hχs.comp (contDiff_apply ℝ ℝ (0 : Fin n))).mul hρs,
    hρc.mul_left⟩, ?_, ?_⟩
  · intro x hx hδx
    unfold coordDeriv
    rcases le_or_gt 0 (x 0) with hx0 | hx0
    · have hpos : δ ≤ x 0 := by rwa [abs_of_nonneg hx0] at hδx
      have hev : (fun y : Space n => χ (y 0) * rho n y) =ᶠ[nhds x] rho n := by
        have hopen : IsOpen {y : Space n | δ / 2 < y 0} :=
          isOpen_lt continuous_const (continuous_apply 0)
        filter_upwards [hopen.mem_nhds (show δ / 2 < x 0 by linarith)] with y hy
        rw [hχ1 _ (le_of_lt hy), one_mul]
      rw [hev.fderiv_eq, (hρcube x hx).2]
      rfl
    · have hneg : δ ≤ -x 0 := by rwa [abs_of_neg hx0] at hδx
      have hev : (fun y : Space n => χ (y 0) * rho n y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : Space n | y 0 < δ / 3} :=
          isOpen_lt (continuous_apply 0) continuous_const
        filter_upwards [hopen.mem_nhds (show x 0 < δ / 3 by linarith)] with y hy
        rw [hχ0 _ (le_of_lt hy), zero_mul]
      rw [hev.fderiv_eq, fderiv_const_apply]
      rfl
  · intro x hne
    by_contra hcon
    push_neg at hcon
    apply hne
    unfold wt
    split_ifs with hx0
    · have hpos : δ ≤ x 0 := by rwa [abs_of_pos hx0] at hcon
      show rho n x = χ (x 0) * rho n x
      rw [hχ1 _ (by linarith), one_mul]
    · push_neg at hx0
      show (0 : ℝ) = χ (x 0) * rho n x
      rw [hχ0 _ (by linarith), zero_mul]

/-- L11: the functional vanishes on every element of `A(V i)` (zero trace). -/
theorem L_eq_zero (n : ℕ) [NeZero n] (i : ℕ) {h : Space n → ℝ} {k : Space n → Space n}
    (hA : InA (Vset n i) h k) : Lfun n k = 0 := by
  set δ : ℝ := 1 / ((i : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hSopen : IsOpen {x : Space n | |x 0| < δ} :=
    isOpen_lt ((continuous_apply 0).abs) continuous_const
  have h0 : ∀ᵐ x ∂volume, x ∈ {x : Space n | |x 0| < δ} → h x = 0 := by
    filter_upwards [hA.2.2] with x hx hxS
    apply hx
    intro hV
    exact absurd hV.2 (not_lt.mpr (le_of_lt hxS))
  have hk0 := weakGrad_ae_zero_on_open hA.1 hSopen h0 0
  obtain ⟨φ, hφ, hd, hw⟩ := exists_test_phi n δ hδ
  have hid := hA.1.2.2 φ hφ 0
  have hlhs : (∫ x, h x * coordDeriv φ x 0) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hA.2.2] with x hx
    by_cases hv : x ∈ Vset n i
    · rw [hd x hv.1 (le_of_lt hv.2), mul_zero]; rfl
    · rw [hx hv, zero_mul]; rfl
  have hphi : (∫ x, k x 0 * φ x) = 0 := by linarith
  unfold Lfun
  rw [← hphi]
  apply integral_congr_ae
  filter_upwards [hk0] with x hx
  by_cases e : wt n x = φ x
  · simp only [e]
  · simp only [hx (hw x e), zero_mul]

namespace gradb

theorem beta_differentiable : Differentiable ℝ beta :=
  (betaBump.contDiff (n := 1)).differentiable (by norm_num)

end gradb

/-- L12: coordinate derivative of the product bump in direction `0`. -/
theorem coordDeriv_bump_zero (n : ℕ) [NeZero n] (x : Space n) :
    coordDeriv (bump n) x 0 = ∏ j, (if j = 0 then deriv beta (x j) else beta (x j)) := by
  have hdiff : Differentiable ℝ beta := L181816.gradb.beta_differentiable
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun y : Space n => beta (y j))
        (deriv beta (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
    fun j _ => (hdiff (x j)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply j x)
  have hF := HasFDerivAt.finsetProd hd
  unfold coordDeriv
  have hb : bump n = fun y : Space n => ∏ j ∈ Finset.univ, beta (y j) := rfl
  rw [hb, hF.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    simp only [if_true, Pi.single_eq_same, mul_one]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- L13: the integrand of `L(gradBump)` is a product of one-variable functions. -/
theorem gradBump_mul_wt (n : ℕ) [NeZero n] (x : Space n) :
    gradBump n x 0 * wt n x =
      ∏ j, (if j = 0 then (if 0 < x j then deriv beta (x j) else 0) else beta (x j)) := by
  have hg : gradBump n x 0 = coordDeriv (bump n) x 0 := rfl
  rw [hg, coordDeriv_bump_zero]
  unfold wt
  by_cases hx : 0 < x 0
  · rw [if_pos hx]
    by_cases hc : x ∈ cube n
    · rw [((rho_spec n).2.2 x hc).1, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · subst hj; rw [if_pos rfl, if_pos rfl, if_pos hx]
      · rw [if_neg hj, if_neg hj]
    · have : ∃ j, 1 ≤ |x j| := by
        by_contra hne
        push_neg at hne
        exact hc hne
      obtain ⟨j, hj⟩ := this
      have hb := beta_spec.2.2.2 (x j) (by linarith)
      rw [Finset.prod_eq_zero (Finset.mem_univ j), Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      · by_cases hj0 : j = 0
        · subst hj0; simp [hb.2]
        · simp [hj0, hb.1]
      · by_cases hj0 : j = 0
        · subst hj0; simp [hb.2]
        · simp [hj0, hb.1]
  · rw [if_neg hx, mul_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hx])

/-- L14. -/
theorem integral_beta_pos : 0 < ∫ t, beta t := by
  exact betaBump.integral_pos

/-- L15: `∫_{t>0} β' = -β(0) = -1`. -/
theorem integral_deriv_beta_pos : ∫ t, (if 0 < t then deriv beta t else 0) = -1 := by
  have h1 : (fun t : ℝ => if 0 < t then deriv beta t else 0) = (Set.Ioi (0 : ℝ)).indicator (deriv beta) := by
    funext t
    simp [Set.indicator, Set.mem_Ioi]
  rw [h1, integral_indicator measurableSet_Ioi]
  have hc : HasCompactSupport beta := betaBump.hasCompactSupport
  have hd : ContDiff ℝ 1 beta := betaBump.contDiff
  rw [hc.integral_Ioi_deriv_eq hd 0, beta_spec.2.1]

/-- L16: value of the functional on the bump's gradient. -/
theorem L_bump (n : ℕ) [NeZero n] : Lfun n (gradBump n) = -(∫ t, beta t) ^ (n - 1) := by
  unfold Lfun
  simp_rw [gradBump_mul_wt]
  have hprod := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : Fin n => ℝ)
    (fun j t => if j = 0 then (if 0 < t then deriv beta t else 0) else beta t)
  rw [hprod]
  have hite : ∀ j : Fin n, (∫ t, (if j = 0 then (if 0 < t then deriv beta t else 0) else beta t))
      = if j = 0 then (∫ t, (if 0 < t then deriv beta t else 0)) else ∫ t, beta t := by
    intro j
    split_ifs <;> rfl
  simp_rw [hite]
  rw [Fintype.prod_eq_mul_prod_compl (0 : Fin n)]
  rw [if_pos rfl, integral_deriv_beta_pos]
  rw [Finset.prod_congr rfl (g := fun _ => ∫ t, beta t) (fun j hj => by
    rw [Finset.mem_compl, Finset.mem_singleton] at hj
    exact if_neg hj)]
  rw [Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  ring

/-- L17: Cauchy–Schwarz in `L²`. -/
theorem sq_integral_mul_le {n : ℕ} {a b : Space n → ℝ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) :
    (∫ x, a x * b x) ^ 2 ≤ (∫ x, a x ^ 2) * (∫ x, b x ^ 2) := by
  have hA : Integrable (fun x => a x ^ 2) volume := ha.integrable_sq
  have hC : Integrable (fun x => b x ^ 2) volume := hb.integrable_sq
  have hB : Integrable (fun x => a x * b x) volume := ha.integrable_mul hb
  have key : ∀ s : ℝ, 0 ≤ (∫ x, a x ^ 2) * (s * s) + (-2 * ∫ x, a x * b x) * s +
      (∫ x, b x ^ 2) := by
    intro s
    have h1 : (∫ x, (s * a x - b x) ^ 2) = (∫ x, a x ^ 2) * (s * s) +
        (-2 * ∫ x, a x * b x) * s + (∫ x, b x ^ 2) := by
      have e : (fun x => (s * a x - b x) ^ 2) =
          fun x => ((s * s) * a x ^ 2 + (-2 * s) * (a x * b x)) + b x ^ 2 := by
        funext x; ring
      have i1 : Integrable (fun x => (s * s) * a x ^ 2) volume := hA.const_mul _
      have i2 : Integrable (fun x => (-2 * s) * (a x * b x)) volume := hB.const_mul _
      have i12 : Integrable (fun x => (s * s) * a x ^ 2 + (-2 * s) * (a x * b x)) volume :=
        i1.add i2
      rw [e, integral_add i12 hC, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

/-- L18. -/
theorem memLp_wt (n : ℕ) [NeZero n] : MemLp (wt n) 2 volume := by
  have hrho : MemLp (rho n) 2 volume :=
    (rhoBump n).continuous.memLp_of_hasCompactSupport (rhoBump n).hasCompactSupport
  have hS : MeasurableSet {x : Space n | 0 < x 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0)
  have heq : wt n = Set.indicator {x : Space n | 0 < x 0} (rho n) := by
    funext x
    simp only [wt, Set.indicator, Set.mem_setOf_eq]
  rw [heq]
  exact hrho.indicator hS

/-- L19: the key estimate. -/
theorem L_sq_le {n : ℕ} [NeZero n] {f h : Space n → ℝ} {g k : Space n → Space n}
    (hg : HasWeakGradient f g) (hk : HasWeakGradient h k) (hL : Lfun n k = 0) :
    Lfun n g ^ 2 ≤ sobolevDistSq f g h k * ∫ x, wt n x ^ 2 := by
  have hw := memLp_wt n
  have hg0 : MemLp (fun x => g x 0) 2 volume := hg.2.1 0
  have hk0 : MemLp (fun x => k x 0) 2 volume := hk.2.1 0
  have hd : MemLp (fun x => g x 0 - k x 0) 2 volume := hg0.sub hk0
  have e : Lfun n g = ∫ x, (g x 0 - k x 0) * wt n x := by
    have i1 : Integrable (fun x => g x 0 * wt n x) volume := hg0.integrable_mul hw
    have i2 : Integrable (fun x => k x 0 * wt n x) volume := hk0.integrable_mul hw
    have : (fun x => (g x 0 - k x 0) * wt n x) =
        fun x => g x 0 * wt n x - k x 0 * wt n x := by
      funext x; ring
    rw [this, integral_sub i1 i2]
    unfold Lfun at hL ⊢
    rw [hL, sub_zero]
  have cs := sq_integral_mul_le hd hw
  have hW : 0 ≤ ∫ x, wt n x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hle : (∫ x, (g x 0 - k x 0) ^ 2) ≤ sobolevDistSq f g h k := by
    unfold sobolevDistSq
    have h1 : (∫ x, (g x 0 - k x 0) ^ 2) ≤ ∑ j, ∫ x, (g x j - k x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => ∫ x, (g x j - k x j) ^ 2)
        (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ 0)
    have h2 : 0 ≤ ∫ x, (f x - h x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
  rw [e]
  exact cs.trans (mul_le_mul_of_nonneg_right hle hW)

theorem sobolevDistSq_nonneg {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n)
    (h : Space n → ℝ) (k : Space n → Space n) : 0 ≤ sobolevDistSq f g h k := by
  unfold sobolevDistSq
  exact add_nonneg (integral_nonneg fun x => sq_nonneg _)
    (Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _)

end L181816

theorem OMA.solution : type_of% @OMA.S_mo_181816.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := L181816.geom_basic n
  refine ⟨L181816.cube n, L181816.Vset n, h1, h2, h3, h4, h5, L181816.iUnion_V_ae_eq n,
    L181816.bump n, L181816.gradBump n, L181816.inA_bump n, ?_⟩
  have hC : 0 ≤ ∫ x, L181816.wt n x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hLne : L181816.Lfun n (L181816.gradBump n) ≠ 0 := by
    rw [L181816.L_bump n]
    exact neg_ne_zero.mpr (pow_ne_zero _ L181816.integral_beta_pos.ne')
  refine ⟨L181816.Lfun n (L181816.gradBump n) ^ 2 / ((∫ x, L181816.wt n x ^ 2) + 1),
    div_pos (by positivity) (by linarith), ?_⟩
  intro i h k hA
  have h0 := L181816.L_eq_zero n i hA
  have hle := L181816.L_sq_le (L181816.inA_bump n).1 hA.1 h0
  have hD := L181816.sobolevDistSq_nonneg (L181816.bump n) (L181816.gradBump n) h k
  rw [div_le_iff₀ (by linarith)]
  nlinarith
