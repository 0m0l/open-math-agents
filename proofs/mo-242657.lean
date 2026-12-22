import OMAStatements.S_mo_242657
import Mathlib
-- Credit: @pankajarm

open Set TopologicalSpace
open scoped Manifold ContDiff lp

namespace OMA.P242657

/-! ### The non-separable Hilbert space -/

lemma lp_single_far (i j : ℝ) (h : i ≠ j) :
    1 ≤ ‖(lp.single 2 i (1 : ℝ) : lp (fun _ : ℝ => ℝ) 2) - lp.single 2 j (1 : ℝ)‖ := by
  have := lp.norm_apply_le_norm (p := 2) (by norm_num)
    ((lp.single 2 i (1 : ℝ) : lp (fun _ : ℝ => ℝ) 2) - lp.single 2 j (1 : ℝ)) i
  simpa [lp.single_apply, Pi.single, Function.update, h] using this

theorem lp_not_sc : ¬ SecondCountableTopology (lp (fun _ : ℝ => ℝ) 2) := by
  intro hsc
  have hc : (Set.univ : Set ℝ).Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun i : ℝ => Metric.ball (lp.single 2 i (1 : ℝ) : lp (fun _ : ℝ => ℝ) 2) (1 / 2))
      ?_ (fun _ _ => Metric.isOpen_ball)
      (fun i _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    have h1 := lp_single_far i j hij
    have h2 : dist (lp.single 2 i (1 : ℝ) : lp (fun _ : ℝ => ℝ) 2) (lp.single 2 j 1) < 1 := by
      calc _ ≤ dist _ z + dist z _ := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hz1) hz2
        _ = 1 := by norm_num
    rw [dist_eq_norm] at h2
    linarith
  exact Cardinal.not_countable_real hc

theorem lp_not_fd : ¬ FiniteDimensional ℝ (lp (fun _ : ℝ => ℝ) 2) := by
  intro h
  haveI : ProperSpace (lp (fun _ : ℝ => ℝ) 2) := FiniteDimensional.proper_real _
  exact lp_not_sc inferInstance

/-! ### A bump function with bounded derivatives -/

section bump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Profile. -/
noncomputable def psiB (t : ℝ) : ℝ := expNegInvGlue (1 - t)

/-- Bump on the unit ball. -/
noncomputable def betaB (y : E) : ℝ := psiB (‖y‖ ^ 2)

lemma psiB_contDiff : ContDiff ℝ ∞ psiB :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

lemma betaB_contDiff : ContDiff ℝ ∞ (betaB : E → ℝ) :=
  psiB_contDiff.comp (contDiff_norm_sq ℝ)

lemma betaB_nonneg (y : E) : 0 ≤ betaB y := expNegInvGlue.nonneg _

lemma betaB_pos_iff (y : E) : 0 < betaB y ↔ ‖y‖ < 1 := by
  constructor
  · intro h
    by_contra hy
    push Not at hy
    have : 1 - ‖y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg y]
    have h0 := expNegInvGlue.zero_of_nonpos this
    rw [betaB, psiB, h0] at h
    exact lt_irrefl _ h
  · intro h
    apply expNegInvGlue.pos_of_pos
    nlinarith [norm_nonneg y]

lemma tsupport_betaB : tsupport (betaB : E → ℝ) ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Function.mem_support] at hy
  have : 0 < betaB y := lt_of_le_of_ne (betaB_nonneg y) (Ne.symm hy)
  rw [betaB_pos_iff] at this
  rw [Metric.mem_closedBall, dist_zero_right]
  exact this.le

lemma norm_iteratedFDeriv_id_le (y : E) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (id : E → E) y‖ ≤ 1 := by
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]
    exact hy
  · rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext x
      exact fderiv_id
    rw [this]
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      simp

lemma norm_iteratedFDeriv_normsq_le (y : E) (hy : ‖y‖ ≤ 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖ ^ 2) y‖ ≤ 2 ^ i := by
  have he : (fun y : E => ‖y‖ ^ 2) = fun y => innerSL ℝ (id y) (id y) := by
    funext z
    simp
  rw [he]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one (innerSL ℝ)
    contDiff_id contDiff_id y (n := i) (N := ∞) (by exact_mod_cast le_top) (norm_innerSL_le ℝ)).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k (id : E → E) y‖ *
        ‖iteratedFDeriv ℝ (i - k) (id : E → E) y‖
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * 1 * 1 := by
        apply Finset.sum_le_sum
        intro k _
        gcongr
        · exact norm_iteratedFDeriv_id_le y hy k
        · exact norm_iteratedFDeriv_id_le y hy (i - k)
    _ = 2 ^ i := by
        simp only [mul_one]
        exact_mod_cast Nat.sum_range_choose i

lemma psiB_bound (i : ℕ) : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i psiB t‖ ≤ B := by
  have hc : Continuous (iteratedFDeriv ℝ i psiB) :=
    psiB_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨B, fun t ht => by simpa using hB t ht⟩

lemma betaB_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E, ‖iteratedFDeriv ℝ k betaB y‖ ≤ C := by
  choose B hB using psiB_bound
  set Cψ : ℝ := ∑ i ∈ Finset.range (k + 1), |B i| with hCψ
  refine ⟨k.factorial * Cψ * 2 ^ k, by positivity, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · have hcomp : (betaB : E → ℝ) = psiB ∘ fun y : E => ‖y‖ ^ 2 := rfl
    rw [hcomp]
    apply norm_iteratedFDeriv_comp_le psiB_contDiff (contDiff_norm_sq ℝ)
      (by exact_mod_cast le_top) y
    · intro i hi
      have ht : ‖y‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith [norm_nonneg y]⟩
      refine (hB i _ ht).trans ((le_abs_self _).trans ?_)
      rw [hCψ]
      exact Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · intro i _ _
      exact norm_iteratedFDeriv_normsq_le y hy i
  · have hy' : y ∉ tsupport (betaB : E → ℝ) := by
      intro hm
      have := tsupport_betaB hm
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact hy this
    have : iteratedFDeriv ℝ k (betaB : E → ℝ) y = 0 :=
      Function.notMem_support.mp (fun hm => hy' (support_iteratedFDeriv_subset k hm))
    rw [this, norm_zero]
    positivity

end bump

/-! ### Smooth functions with prescribed positivity set on a separable Hilbert space -/

section series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescaled translated bump. -/
noncomputable def bumpAt (d : E) (a : ℝ) (y : E) : ℝ := betaB (a • (y - d))

lemma bumpAt_contDiff (d : E) (a : ℝ) : ContDiff ℝ ∞ (bumpAt d a) :=
  betaB_contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

lemma bumpAt_bound (k : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ y : E, ‖iteratedFDeriv ℝ k betaB y‖ ≤ C) (d : E) (a : ℝ) (ha : 0 ≤ a) (y : E) :
    ‖iteratedFDeriv ℝ k (bumpAt d a) y‖ ≤ C * a ^ k := by
  have h1 : bumpAt d a = fun x => (betaB ∘ (a • ContinuousLinearMap.id ℝ E)) (x - d) := by
    funext x
    rfl
  rw [h1, iteratedFDeriv_comp_sub, ContinuousLinearMap.iteratedFDeriv_comp_right _ betaB_contDiff _
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL : ‖a • ContinuousLinearMap.id ℝ E‖ ≤ a := by
    refine (norm_smul_le (a : ℝ) (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le
  gcongr
  exact hC _

theorem exists_smooth_pos_iff [SeparableSpace E] (U : Set E) (hU : IsOpen U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y) ∧ ∀ y, 0 < g y ↔ y ∈ U := by
  classical
  obtain ⟨u, hu⟩ := exists_dense_seq E
  choose C hC0 hC using fun k => betaB_bound (E := E) k
  set a : ℕ → ℝ := fun n => (n.unpair.2 : ℝ) + 1 with ha_def
  set d : ℕ → E := fun n => u n.unpair.1 with hd_def
  set T : ℕ → ℝ := fun n => 1 + ∑ k ∈ Finset.range (n + 1), C k with hT_def
  set coef : ℕ → ℝ := fun n => if Metric.closedBall (d n) (1 / a n) ⊆ U then
    (1 / 2) ^ n / (T n * a n ^ n) else 0 with hcoef_def
  set term : ℕ → E → ℝ := fun n y => coef n • bumpAt (d n) (a n) y with hterm_def
  set v : ℕ → ℕ → ℝ := fun k n => coef n * (C k * a n ^ k) with hv_def
  have ha1 : ∀ n, 1 ≤ a n := fun n => by
    simp only [ha_def]
    linarith [(Nat.cast_nonneg n.unpair.2 : (0 : ℝ) ≤ _)]
  have hTpos : ∀ n, 0 < T n := fun n => by
    simp only [hT_def]
    have := Finset.sum_nonneg (s := Finset.range (n + 1)) (fun k _ => hC0 k)
    linarith
  have hT : ∀ n k, k ≤ n → C k ≤ T n := fun n k hkn => by
    simp only [hT_def]
    have := Finset.single_le_sum (f := C) (fun k _ => hC0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    linarith
  have hcoef0 : ∀ n, 0 ≤ coef n := fun n => by
    simp only [hcoef_def]
    split_ifs
    · have := hTpos n
      have := ha1 n
      positivity
    · exact le_rfl
  have hbound : ∀ k n y, ‖iteratedFDeriv ℝ k (term n) y‖ ≤ v k n := by
    intro k n y
    have : iteratedFDeriv ℝ k (term n) y = coef n • iteratedFDeriv ℝ k (bumpAt (d n) (a n)) y :=
      iteratedFDeriv_const_smul_apply' ((bumpAt_contDiff _ _).contDiffAt.of_le
        (by exact_mod_cast le_top))
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoef0 n)]
    exact mul_le_mul_of_nonneg_left
      (bumpAt_bound k (C k) (hC0 k) (hC k) _ _ (by linarith [ha1 n]) y) (hcoef0 n)
  have hv0 : ∀ k n, 0 ≤ v k n := fun k n =>
    mul_nonneg (hcoef0 n) (mul_nonneg (hC0 k) (pow_nonneg (by linarith [ha1 n]) _))
  have hvle : ∀ k n, k ≤ n → v k n ≤ (1 / 2) ^ n := by
    intro k n hkn
    simp only [hv_def, hcoef_def]
    split_ifs
    · have h1 := hTpos n
      have h2 := ha1 n
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (hT n k hkn) (pow_le_pow_right₀ h2 hkn) (by positivity) h1.le
    · rw [zero_mul]
      positivity
  have hsum : ∀ k, Summable (v k) := by
    intro k
    rw [← summable_nat_add_iff k]
    refine Summable.of_nonneg_of_le (fun n => hv0 k (n + k))
      (fun n => (hvle k (n + k) (by omega)).trans ?_) summable_geometric_two
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hterm0 : ∀ n y, 0 ≤ term n y := fun n y => smul_nonneg (hcoef0 n) (betaB_nonneg _)
  have hsy : ∀ y, Summable (fun n => term n y) := fun y =>
    Summable.of_nonneg_of_le (fun n => hterm0 n y) (fun n => by
      have := hbound 0 n y
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hterm0 n y)] at this)
      (hsum 0)
  refine ⟨fun y => ∑' n, term n y,
    contDiff_tsum (fun n => (bumpAt_contDiff _ _).const_smul _) (fun k _ => hsum k)
      (fun k n y _ => hbound k n y), fun y => tsum_nonneg (fun n => hterm0 n y), fun y => ?_⟩
  constructor
  · intro hpos
    by_contra hyU
    have hz : ∀ n, term n y = 0 := by
      intro n
      simp only [hterm_def, hcoef_def]
      split_ifs with hc
      · have hnot : ¬ ‖a n • (y - d n)‖ < 1 := by
          intro hlt
          apply hyU
          apply hc
          rw [Metric.mem_closedBall, dist_eq_norm]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ha1 n])] at hlt
          rw [le_div_iff₀ (by linarith [ha1 n])]
          linarith
        have h3 := (betaB_pos_iff _).not.mpr hnot
        have h0 : bumpAt (d n) (a n) y = 0 := le_antisymm (not_lt.mp h3) (betaB_nonneg _)
        rw [h0, smul_zero]
      · rw [zero_smul]
    have : (∑' n, term n y) = 0 := by
      rw [tsum_congr hz, tsum_zero]
    exact lt_irrefl _ (this ▸ hpos)
  · intro hyU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hr : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨m, hm⟩ := (Metric.denseRange_iff.mp hu) y _ hr
    have hpa : (Nat.pair m j).unpair = (m, j) := Nat.unpair_pair m j
    have han : a (Nat.pair m j) = (j : ℝ) + 1 := by simp only [ha_def, hpa]
    have hdn : d (Nat.pair m j) = u m := by simp only [hd_def, hpa]
    have hok : Metric.closedBall (d (Nat.pair m j)) (1 / a (Nat.pair m j)) ⊆ U := by
      rw [han, hdn]
      intro z hz
      apply hball
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      calc dist z y ≤ dist z (u m) + dist (u m) y := dist_triangle _ _ _
        _ < 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
            rw [dist_comm (u m) y]; linarith
        _ < ε / 2 + ε / 2 := by
            have : (1 : ℝ) / ((j : ℝ) + 1) = 1 / ((j : ℕ) + 1 : ℝ) := rfl
            linarith
        _ = ε := by ring
    have hcpos : 0 < coef (Nat.pair m j) := by
      simp only [hcoef_def, if_pos hok]
      have := hTpos (Nat.pair m j)
      have := ha1 (Nat.pair m j)
      positivity
    have hbpos : 0 < bumpAt (d (Nat.pair m j)) (a (Nat.pair m j)) y := by
      rw [bumpAt, betaB_pos_iff, han, hdn, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), ← dist_eq_norm]
      rw [← lt_div_iff₀' (by positivity)]
      simpa using hm
    have hterm : 0 < term (Nat.pair m j) y := smul_pos hcpos hbpos
    exact lt_of_lt_of_le hterm ((hsy y).le_tsum _ (fun i _ => hterm0 i y))

end series

/-! ### Smooth partitions of unity on Hilbert manifolds -/

section manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SeparableSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [ParacompactSpace M]

theorem exists_smooth_pos_iff_M (O : Set M) (hO : IsOpen O) :
    ∃ G : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ G ∧ (∀ z, 0 ≤ G z) ∧ ∀ z, 0 < G z ↔ z ∈ O := by
  classical
  have hreg : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ closure W ⊆ (chartAt E x).source := by
    intro x
    obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    exact ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht,
      (closure_minimal interior_subset htc).trans hts⟩
  choose W hWo hxW hWc using hreg
  obtain ⟨V, hVo, hVcov, hVlf, hVW⟩ := precise_refinement W hWo
    (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hxW x⟩)
  have hVc : ∀ x, closure (V x) ⊆ (chartAt E x).source :=
    fun x => (closure_mono (hVW x)).trans (hWc x)
  have hVs : ∀ x, V x ⊆ (chartAt E x).source := fun x => subset_closure.trans (hVc x)
  have himg : ∀ x, IsOpen ((chartAt E x) '' (V x ∩ O)) := fun x =>
    (chartAt E x).isOpen_image_of_subset_source ((hVo x).inter hO)
      (inter_subset_left.trans (hVs x))
  choose g hg using fun x => exists_smooth_pos_iff (E := E) _ (himg x)
  set F : M → M → ℝ := fun x z =>
    if z ∈ (chartAt E x).source then g x (chartAt E x z) else 0 with hF_def
  have hFnn : ∀ x z, 0 ≤ F x z := by
    intro x z
    simp only [hF_def]
    split_ifs
    · exact (hg x).2.1 _
    · exact le_rfl
  have hFpos : ∀ x z, 0 < F x z ↔ z ∈ V x ∩ O := by
    intro x z
    simp only [hF_def]
    split_ifs with hz
    · rw [(hg x).2.2]
      constructor
      · rintro ⟨w, hw, hwe⟩
        have := (chartAt E x).injOn (hVs x hw.1) hz hwe
        rw [← this]
        exact hw
      · intro h
        exact ⟨z, h, rfl⟩
    · constructor
      · intro h
        exact absurd h (lt_irrefl _)
      · intro h
        exact absurd (hVs x h.1) hz
  have hFsupp : ∀ x, Function.support (F x) ⊆ V x := by
    intro x z hz
    have : 0 < F x z := lt_of_le_of_ne (hFnn x z) (Ne.symm hz)
    exact ((hFpos x z).mp this).1
  have hFsmooth : ∀ x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F x) := by
    intro x z
    by_cases hz : z ∈ (chartAt E x).source
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z => g x (chartAt E x z)) z :=
        ((hg x).1.contMDiff.contMDiffAt).comp z
          ((contMDiffOn_chart).contMDiffAt ((chartAt E x).open_source.mem_nhds hz))
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((chartAt E x).open_source.mem_nhds hz) fun w hw => if_pos hw)
    · have hzc : z ∉ closure (V x) := fun h => hz (hVc x h)
      have hev : F x =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw
        by_contra hne
        exact hw (subset_closure (hFsupp x hne))
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hlf : LocallyFinite fun x => Function.support (F x) := hVlf.subset hFsupp
  refine ⟨fun z => ∑ᶠ x, F x z, contMDiff_finsum hFsmooth hlf,
    fun z => finsum_nonneg fun x => hFnn x z, fun z => ?_⟩
  constructor
  · intro hpos
    change 0 < ∑ᶠ x, F x z at hpos
    by_contra hzO
    have : ∀ x, F x z = 0 := by
      intro x
      by_contra hne
      have := (hFpos x z).mp (lt_of_le_of_ne (hFnn x z) (Ne.symm hne))
      exact hzO this.2
    rw [finsum_eq_zero_of_forall_eq_zero this] at hpos
    exact lt_irrefl _ hpos
  · intro hzO
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ z : z ∈ ⋃ x, V x)
    exact finsum_pos (fun x => hFnn x z) ⟨x, (hFpos x z).mpr ⟨hx, hzO⟩⟩
      (hlf.point_finite z)

theorem smooth_urysohn (s t : Set M) (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : C(M, ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨Ga, hGa, hGa0, hGap⟩ := exists_smooth_pos_iff_M (E := E) sᶜ hs.isOpen_compl
  obtain ⟨Gb, hGb, hGb0, hGbp⟩ := exists_smooth_pos_iff_M (E := E) tᶜ ht.isOpen_compl
  have hpos : ∀ z, 0 < Ga z + Gb z := by
    intro z
    by_cases hz : z ∈ s
    · have : z ∉ t := Disjoint.notMem_of_mem_left hd hz
      exact add_pos_of_nonneg_of_pos (hGa0 z) ((hGbp z).mpr this)
    · exact add_pos_of_pos_of_nonneg ((hGap z).mpr hz) (hGb0 z)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z => Ga z / (Ga z + Gb z)) :=
    hGa.div₀ (hGa.add hGb) (fun z => (hpos z).ne')
  refine ⟨⟨_, hsm.continuous⟩, hsm, ?_, ?_, ?_⟩
  · intro z hz
    have : Ga z = 0 := le_antisymm (not_lt.mp (fun h => ((hGap z).mp h) hz)) (hGa0 z)
    show Ga z / (Ga z + Gb z) = 0
    rw [this, zero_div]
  · intro z hz
    have : Gb z = 0 := le_antisymm (not_lt.mp (fun h => ((hGbp z).mp h) hz)) (hGb0 z)
    have hz' : z ∉ s := fun h => Disjoint.notMem_of_mem_left hd h hz
    show Ga z / (Ga z + Gb z) = 1
    rw [this, add_zero, div_self ((hGap z).mpr hz').ne']
  · intro z
    exact ⟨div_nonneg (hGa0 z) (hpos z).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right (hGb0 z)) (hpos z).le⟩

theorem smooth_partitions {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) :
    ∃ f : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ, f.IsSubordinate U := by
  rcases BumpCovering.exists_isSubordinate_of_prop (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞)
      (fun s t hs ht hd => smooth_urysohn s t hs ht hd) isClosed_univ U hU (by rw [hcov])
    with ⟨f, hf, hfU⟩
  exact ⟨f.toSmoothPartitionOfUnity hf, hfU.toSmoothPartitionOfUnity hf⟩

end manifold

end OMA.P242657

open OMA.P242657 in
theorem OMA.solution : type_of% @OMA.S_mo_242657.main := by
  refine ⟨inferInstance, inferInstance, lp_not_fd, lp_not_sc, ?_⟩
  intro E M _ _ _ _ _ _ _ _ _ ι U hU hcov
  exact smooth_partitions U hU hcov
